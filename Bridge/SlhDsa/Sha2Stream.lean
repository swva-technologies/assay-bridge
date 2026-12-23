module

public import Bridge.SlhDsa.Shake
public import Bridge.Sha2.Stream512
import ToMathlib.Data.ByteArray

/-!
# The SHA-2 calls of `fips205`

`fips205` hashes a list of byte strings with `libcrux-sha2`'s streaming SHA-256 and SHA-512: one
`update` per string, each cut into parts of at most `u32::MAX` bytes, then `finish`. This file
proves that `sha2_256` and `sha2_512` of `hashers::sha2_cat_1` and `hashers::sha2_cat_3_5` write
the first bytes of VCVio's SHA-256 or SHA-512 of the strings joined, when there are fewer than
`2^61` bytes in all (`sha2_cat_1_sha2_256_eq` and its siblings).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA SLHDSA.Concrete Bridge.Refine Bridge.Sha2 fips205
open VCVio.Algorithms.Sha2
namespace Bridge.SlhDsa

/-- `u32::MAX as usize`. -/
theorem cast_u32_max : UScalar.cast .Usize core.num.U32.MAX = usz (2 ^ 32 - 1) :=
  (congrArg (UScalar.cast .Usize) (show core.num.U32.MAX = u32 (2 ^ 32 - 1) from rfl)).trans
    (cast_u32 (by omega))

/-- `usize` comparison with `u32::MAX`. -/
theorem gt_u32_max (s : Slice U8) :
    (Slice.len s > usz (2 ^ 32 - 1)) ↔ 2 ^ 32 - 1 < s.val.length := by
  change (usz (2 ^ 32 - 1)).val < (Slice.len s).val ↔ _
  rw [usz_val (by omega), Slice.len_val]

/-- Zeroizing an array of bytes returns. -/
theorem zeroize_bytes_ok {N : Std.Usize} (a : Array Std.U8 N) {β : Type} (x : Result β) :
    (do
      let _ ← Array.Insts.ZeroizeZeroize.zeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a
      x) = x := by
  obtain ⟨l, hl, -⟩ := exists_ok_of_spec (List.mapM_with_length_spec (post := fun _ _ => True)
    (f := (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize)
    (l := a.val) fun _ _ => (WP.spec_ok 0#u8).2 trivial)
  simp only [Array.Insts.ZeroizeZeroize.zeroize]
  rw [hl]
  simp

/-- The first `n` bytes of a digest of at least `n` bytes. -/
theorem toList_byteArrayPrefixOrZero_le {n : ℕ} (d : ByteArray) (h : n ≤ d.size) :
    (byteArrayPrefixOrZero d n).toList = d.data.toList.take n := by
  have hl : (d.extract 0 n).toList = d.data.toList.take n := by
    rw [ByteArray.toList_eq_toList_data]
    simp [ByteArray.data_extract]
  have hlen : (d.extract 0 n).toList.length = n := by
    rw [hl, List.length_take]; simp; omega
  simp only [byteArrayPrefixOrZero, byteArrayPrefixChecked, decodeExact, hlen, ↓reduceDIte]
  simpa [Vector.toList] using hl

/-- The split of a slice whose list is `t :: L`. -/
theorem split_first_cons {T : Type} (parts : Slice T) (t : T) (L : List T)
    (hL : parts.val = t :: L) (hmax : L.length ≤ Std.Usize.max) :
    core.slice.Slice.split_first parts = ok (some (t, Slice.from L hmax)) := by
  unfold core.slice.Slice.split_first
  split
  · simp_all
  · rename_i heq
    rw [hL] at heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rfl

/-- The split of an empty slice. -/
theorem split_first_nil {T : Type} (parts : Slice T) (hL : parts.val = []) :
    core.slice.Slice.split_first parts = ok none := by
  unfold core.slice.Slice.split_first
  split <;> simp_all

/-! ## `sha2_cat_1` -/

/-- The loop of `update_256` feeds the parts of `u32::MAX` bytes and leaves the rest. -/
theorem sha2_cat_1_update_256_loop_eq (data : Slice U8) (h : libcrux_sha2.impl_hacl.Sha256)
    (l : List UInt8) (hs : Streamed256 h.state l) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h' rest l', hashers.sha2_cat_1.update_256_loop h data = ok (h', rest) ∧
      Streamed256 h'.state l' ∧ l' ++ rest.val.map toUInt8 = l ++ data.val.map toUInt8 ∧
      rest.val.length < 2 ^ 32 := by
  induction hk : data.val.length using Nat.strong_induction_on generalizing data h l with
  | _ k ih =>
  rw [hashers.sha2_cat_1.update_256_loop, loop]
  dsimp only
  rw [hashers.sha2_cat_1.update_256_loop.body, hashers.sha2_cat_1.MAX_UPDATE]
  simp only [bind_ok, cast_u32_max]
  by_cases hc : 2 ^ 32 - 1 < k
  · have hm : (usz (2 ^ 32 - 1)).val = 2 ^ 32 - 1 := usz_val (by omega)
    rw [ite_eq_left ((gt_u32_max data).mpr (by omega)), split_at_eq _ _ (by rw [hm]; omega)]
    simp only [bind_ok, uncurry]
    obtain ⟨h1, hu, hs1⟩ := update256_eq h l hs
      (Slice.from (data.val.take (usz (2 ^ 32 - 1)).val)
      (by simp)) (by simp only [Slice.from_val, List.length_take, hm]; omega)
      (by simp only [Slice.from_val, List.length_take, hm]; omega)
    rw [hu]
    simp only [bind_ok]
    obtain ⟨h', rest, l', hloop, hs', hcat, hrest⟩ := ih (k - (2 ^ 32 - 1)) (by omega)
      (Slice.from (data.val.drop (usz (2 ^ 32 - 1)).val) (by simp; scalar_tac)) h1 _ hs1
      (by simp only [List.length_append, List.length_map, Slice.from_val, List.length_take,
        List.length_drop, hm]; omega)
      (by simp only [Slice.from_val, List.length_drop, hm]; omega)
    refine ⟨h', rest, l', hloop, hs', ?_, hrest⟩
    rw [hcat, List.append_assoc, ← List.map_append]
    simp
  · rw [ite_eq_right fun h => hc (hk ▸ (gt_u32_max data).mp h)]
    simp only [bind_ok]
    exact ⟨h, data, l, rfl, hs, rfl, by omega⟩

/-- **`update_256`** appends the bytes of the data. -/
theorem sha2_cat_1_update_256_eq (h : libcrux_sha2.impl_hacl.Sha256) (l : List UInt8)
    (hs : Streamed256 h.state l) (data : Slice U8) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_1.update_256 h data = ok h' ∧
      Streamed256 h'.state (l ++ toBytes data.val) := by
  obtain ⟨h1, rest, l1, hloop, hs1, hcat, hrest⟩ := sha2_cat_1_update_256_loop_eq data h l hs hl
  have hl1 : l1.length + rest.val.length = l.length + data.val.length := by
    have := congrArg List.length hcat; simpa using this
  obtain ⟨h2, hu, hs2⟩ := update256_eq h1 l1 hs1 rest hrest (by omega)
  refine ⟨h2, ?_, by rwa [toBytes, ← hcat]⟩
  simp only [hashers.sha2_cat_1.update_256, hloop, bind_ok, uncurry_apply_pair, hu]

/-- **`update_parts_256`** appends the bytes of each part in turn. -/
theorem sha2_cat_1_update_parts_256_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (h : libcrux_sha2.impl_hacl.Sha256) (l : List UInt8) (hs : Streamed256 h.state l)
    (parts : Slice T) (ps : List (Slice Std.U8)) (hp : parts.val.mapM inst.as_ref = ok ps)
    (hl : l.length + (ps.flatMap fun s => toBytes s.val).length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_1.update_parts_256 inst h parts = ok h' ∧
      Streamed256 h'.state (l ++ ps.flatMap fun s => toBytes s.val) := by
  induction hL : parts.val generalizing parts h l ps with
  | nil =>
    rw [hL, List.mapM_nil] at hp
    obtain rfl : ps = [] := (Result.ok_injective hp).symm
    refine ⟨h, ?_, by simpa using hs⟩
    rw [hashers.sha2_cat_1.update_parts_256, split_first_nil _ hL]
    simp
  | cons t L ih =>
    rw [hL, List.mapM_cons] at hp
    obtain ⟨s, ht, hp⟩ := exists_of_bind_eq_ok hp
    obtain ⟨ps', hr, hp⟩ := exists_of_bind_eq_ok hp
    obtain rfl : ps = s :: ps' := (Result.ok_injective hp).symm
    simp only [List.flatMap_cons, List.length_append] at hl
    obtain ⟨h1, hu, hs1⟩ := sha2_cat_1_update_256_eq h l hs s
      (by simp only [toBytes, List.length_map] at hl; omega)
    have hmax : L.length ≤ Std.Usize.max := by
      have := parts.property; rw [hL, List.length_cons] at this; omega
    obtain ⟨h2, h2e, hs2⟩ := ih h1 _ hs1 (Slice.from L hmax) ps' (by simpa using hr)
      (by simp only [List.length_append] at hl ⊢; omega) (by simp)
    refine ⟨h2, ?_, by simpa [List.append_assoc] using hs2⟩
    rw [hashers.sha2_cat_1.update_parts_256, split_first_cons _ t L hL hmax]
    simp only [bind_ok]
    show Std.bind (inst.as_ref t) (fun s => Std.bind (hashers.sha2_cat_1.update_256 h s)
      fun hasher1 => hashers.sha2_cat_1.update_parts_256 inst hasher1 (Slice.from L hmax)) = ok h2
    rw [ht, bind_ok, hu, bind_ok]
    exact h2e

/-- **`sha2_256` of `sha2_cat_1`** writes the first bytes of VCVio's SHA-256 of the bytes of
`head` and then those of `tail`, when there are fewer than `2^61`. -/
theorem sha2_cat_1_sha2_256_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (head : Slice (Slice Std.U8)) (tail : Slice T) (out : Slice Std.U8)
    (tail' : List (Slice Std.U8)) (ht : tail.val.mapM inst.as_ref = ok tail') (input : ByteArray)
    (hi : input.data.toList = (head.val ++ tail').flatMap fun s => toBytes s.val)
    (hsz : ((head.val ++ tail').flatMap fun s => toBytes s.val).length < 2 ^ 61) {n : ℕ}
    (hn : out.val.length = n)
    (hle : n ≤ (sha256 input).size) :
    ∃ o : Slice Std.U8, hashers.sha2_cat_1.sha2_256 inst head tail out = ok o ∧
      o.val = ofBytes (byteArrayPrefixOrZero (sha256 input) n).toList := by
  have hlen : ((head.val ++ tail').flatMap fun s => toBytes s.val).length = input.size := by
    rw [← hi]; exact Array.length_toList
  rw [hlen] at hsz
  rw [List.flatMap_append, List.length_append] at hlen
  obtain ⟨h0, hn0, hs0⟩ := new256_eq
  obtain ⟨h1, hu1, hs1⟩ := sha2_cat_1_update_parts_256_eq _ h0 [] hs0 head head.val
    (mapM_as_ref_slice _) (by simp only [List.length_nil, Nat.zero_add]; omega)
  obtain ⟨h2, hu2, hs2⟩ := sha2_cat_1_update_parts_256_eq inst h1 _ hs1 tail tail' ht
    (by simp only [List.nil_append]; omega)
  obtain ⟨d, hf, hd⟩ := finish256_eq h2 _ hs2 (Array.repeat 32#usize 0#u8)
  have hin : (⟨((([] : List UInt8) ++ head.val.flatMap fun s => toBytes s.val) ++
      tail'.flatMap fun s => toBytes s.val).toArray⟩ : ByteArray) = input := by
    apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    rw [hi, List.flatMap_append]
    simp
  rw [hin] at hd
  have hdv : d.val = ofBytes (sha256 input).data.toList := by
    rw [← hd, toByteArray_eq]
    exact (ofBytes_toBytes _).symm
  have hd32 : d.val.length = 32 := d.property
  have hle' : n ≤ 32 := by simpa using hle
  obtain ⟨s, hsv, hse⟩ := array_index_range d 0#usize (Slice.len out) (by simp)
    (by simp; omega)
  refine ⟨s, ?_, ?_⟩
  · simp only [hashers.sha2_cat_1.sha2_256, hn0, hu1, hu2, hf, hse, bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [hsv]; omega)]
    simp only [bind_ok, zeroize_bytes_ok]
  · rw [hsv, toList_byteArrayPrefixOrZero_le _ hle, hdv]
    simp [hn, ofBytes, List.map_take]

/-! ## `sha2_cat_3_5`: SHA-256 -/

/-- The loop of `update_256` feeds the parts of `u32::MAX` bytes and leaves the rest. -/
theorem sha2_cat_3_5_update_256_loop_eq (data : Slice U8) (h : libcrux_sha2.impl_hacl.Sha256)
    (l : List UInt8) (hs : Streamed256 h.state l) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h' rest l', hashers.sha2_cat_3_5.update_256_loop h data = ok (h', rest) ∧
      Streamed256 h'.state l' ∧ l' ++ rest.val.map toUInt8 = l ++ data.val.map toUInt8 ∧
      rest.val.length < 2 ^ 32 := by
  induction hk : data.val.length using Nat.strong_induction_on generalizing data h l with
  | _ k ih =>
  rw [hashers.sha2_cat_3_5.update_256_loop, loop]
  dsimp only
  rw [hashers.sha2_cat_3_5.update_256_loop.body, hashers.sha2_cat_3_5.MAX_UPDATE]
  simp only [bind_ok, cast_u32_max]
  by_cases hc : 2 ^ 32 - 1 < k
  · have hm : (usz (2 ^ 32 - 1)).val = 2 ^ 32 - 1 := usz_val (by omega)
    rw [ite_eq_left ((gt_u32_max data).mpr (by omega)), split_at_eq _ _ (by rw [hm]; omega)]
    simp only [bind_ok, uncurry]
    obtain ⟨h1, hu, hs1⟩ := update256_eq h l hs
      (Slice.from (data.val.take (usz (2 ^ 32 - 1)).val)
      (by simp)) (by simp only [Slice.from_val, List.length_take, hm]; omega)
      (by simp only [Slice.from_val, List.length_take, hm]; omega)
    rw [hu]
    simp only [bind_ok]
    obtain ⟨h', rest, l', hloop, hs', hcat, hrest⟩ := ih (k - (2 ^ 32 - 1)) (by omega)
      (Slice.from (data.val.drop (usz (2 ^ 32 - 1)).val) (by simp; scalar_tac)) h1 _ hs1
      (by simp only [List.length_append, List.length_map, Slice.from_val, List.length_take,
        List.length_drop, hm]; omega)
      (by simp only [Slice.from_val, List.length_drop, hm]; omega)
    refine ⟨h', rest, l', hloop, hs', ?_, hrest⟩
    rw [hcat, List.append_assoc, ← List.map_append]
    simp
  · rw [ite_eq_right fun h => hc (hk ▸ (gt_u32_max data).mp h)]
    simp only [bind_ok]
    exact ⟨h, data, l, rfl, hs, rfl, by omega⟩

/-- **`update_256`** appends the bytes of the data. -/
theorem sha2_cat_3_5_update_256_eq (h : libcrux_sha2.impl_hacl.Sha256) (l : List UInt8)
    (hs : Streamed256 h.state l) (data : Slice U8) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_3_5.update_256 h data = ok h' ∧
      Streamed256 h'.state (l ++ toBytes data.val) := by
  obtain ⟨h1, rest, l1, hloop, hs1, hcat, hrest⟩ :=
    sha2_cat_3_5_update_256_loop_eq data h l hs hl
  have hl1 : l1.length + rest.val.length = l.length + data.val.length := by
    have := congrArg List.length hcat; simpa using this
  obtain ⟨h2, hu, hs2⟩ := update256_eq h1 l1 hs1 rest hrest (by omega)
  refine ⟨h2, ?_, by rwa [toBytes, ← hcat]⟩
  simp only [hashers.sha2_cat_3_5.update_256, hloop, bind_ok, uncurry_apply_pair, hu]

/-- **`update_parts_256`** appends the bytes of each part in turn. -/
theorem sha2_cat_3_5_update_parts_256_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (h : libcrux_sha2.impl_hacl.Sha256) (l : List UInt8) (hs : Streamed256 h.state l)
    (parts : Slice T) (ps : List (Slice Std.U8)) (hp : parts.val.mapM inst.as_ref = ok ps)
    (hl : l.length + (ps.flatMap fun s => toBytes s.val).length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_3_5.update_parts_256 inst h parts = ok h' ∧
      Streamed256 h'.state (l ++ ps.flatMap fun s => toBytes s.val) := by
  induction hL : parts.val generalizing parts h l ps with
  | nil =>
    rw [hL, List.mapM_nil] at hp
    obtain rfl : ps = [] := (Result.ok_injective hp).symm
    refine ⟨h, ?_, by simpa using hs⟩
    rw [hashers.sha2_cat_3_5.update_parts_256, split_first_nil _ hL]
    simp
  | cons t L ih =>
    rw [hL, List.mapM_cons] at hp
    obtain ⟨s, ht, hp⟩ := exists_of_bind_eq_ok hp
    obtain ⟨ps', hr, hp⟩ := exists_of_bind_eq_ok hp
    obtain rfl : ps = s :: ps' := (Result.ok_injective hp).symm
    simp only [List.flatMap_cons, List.length_append] at hl
    obtain ⟨h1, hu, hs1⟩ := sha2_cat_3_5_update_256_eq h l hs s
      (by simp only [toBytes, List.length_map] at hl; omega)
    have hmax : L.length ≤ Std.Usize.max := by
      have := parts.property; rw [hL, List.length_cons] at this; omega
    obtain ⟨h2, h2e, hs2⟩ := ih h1 _ hs1 (Slice.from L hmax) ps' (by simpa using hr)
      (by simp only [List.length_append] at hl ⊢; omega) (by simp)
    refine ⟨h2, ?_, by simpa [List.append_assoc] using hs2⟩
    rw [hashers.sha2_cat_3_5.update_parts_256, split_first_cons _ t L hL hmax]
    simp only [bind_ok]
    show Std.bind (inst.as_ref t) (fun s => Std.bind (hashers.sha2_cat_3_5.update_256 h s)
      fun hasher1 => hashers.sha2_cat_3_5.update_parts_256 inst hasher1 (Slice.from L hmax)) = ok h2
    rw [ht, bind_ok, hu, bind_ok]
    exact h2e

/-- **`sha2_256` of `sha2_cat_3_5`** writes the first bytes of VCVio's SHA-256 of the bytes of
`head` and then those of `tail`, when there are fewer than `2^61`. -/
theorem sha2_cat_3_5_sha2_256_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (head : Slice (Slice Std.U8)) (tail : Slice T) (out : Slice Std.U8)
    (tail' : List (Slice Std.U8)) (ht : tail.val.mapM inst.as_ref = ok tail') (input : ByteArray)
    (hi : input.data.toList = (head.val ++ tail').flatMap fun s => toBytes s.val)
    (hsz : ((head.val ++ tail').flatMap fun s => toBytes s.val).length < 2 ^ 61) {n : ℕ}
    (hn : out.val.length = n)
    (hle : n ≤ (sha256 input).size) :
    ∃ o : Slice Std.U8, hashers.sha2_cat_3_5.sha2_256 inst head tail out = ok o ∧
      o.val = ofBytes (byteArrayPrefixOrZero (sha256 input) n).toList := by
  have hlen : ((head.val ++ tail').flatMap fun s => toBytes s.val).length = input.size := by
    rw [← hi]; exact Array.length_toList
  rw [hlen] at hsz
  rw [List.flatMap_append, List.length_append] at hlen
  obtain ⟨h0, hn0, hs0⟩ := new256_eq
  obtain ⟨h1, hu1, hs1⟩ := sha2_cat_3_5_update_parts_256_eq _ h0 [] hs0 head head.val
    (mapM_as_ref_slice _) (by simp only [List.length_nil, Nat.zero_add]; omega)
  obtain ⟨h2, hu2, hs2⟩ := sha2_cat_3_5_update_parts_256_eq inst h1 _ hs1 tail tail' ht
    (by simp only [List.nil_append]; omega)
  obtain ⟨d, hf, hd⟩ := finish256_eq h2 _ hs2 (Array.repeat 32#usize 0#u8)
  have hin : (⟨((([] : List UInt8) ++ head.val.flatMap fun s => toBytes s.val) ++
      tail'.flatMap fun s => toBytes s.val).toArray⟩ : ByteArray) = input := by
    apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    rw [hi, List.flatMap_append]
    simp
  rw [hin] at hd
  have hdv : d.val = ofBytes (sha256 input).data.toList := by
    rw [← hd, toByteArray_eq]
    exact (ofBytes_toBytes _).symm
  have hd32 : d.val.length = 32 := d.property
  have hle' : n ≤ 32 := by simpa using hle
  obtain ⟨s, hsv, hse⟩ := array_index_range d 0#usize (Slice.len out) (by simp)
    (by simp; omega)
  refine ⟨s, ?_, ?_⟩
  · simp only [hashers.sha2_cat_3_5.sha2_256, hn0, hu1, hu2, hf, hse, bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [hsv]; omega)]
    simp only [bind_ok, zeroize_bytes_ok]
  · rw [hsv, toList_byteArrayPrefixOrZero_le _ hle, hdv]
    simp [hn, ofBytes, List.map_take]

/-! ## `sha2_cat_3_5`: SHA-512 -/

/-- The loop of `update_512` feeds the parts of `u32::MAX` bytes and leaves the rest. -/
theorem sha2_cat_3_5_update_512_loop_eq (data : Slice U8) (h : libcrux_sha2.impl_hacl.Sha512)
    (l : List UInt8) (hs : Streamed512 h.state l) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h' rest l', hashers.sha2_cat_3_5.update_512_loop h data = ok (h', rest) ∧
      Streamed512 h'.state l' ∧ l' ++ rest.val.map toUInt8 = l ++ data.val.map toUInt8 ∧
      rest.val.length < 2 ^ 32 := by
  induction hk : data.val.length using Nat.strong_induction_on generalizing data h l with
  | _ k ih =>
  rw [hashers.sha2_cat_3_5.update_512_loop, loop]
  dsimp only
  rw [hashers.sha2_cat_3_5.update_512_loop.body, hashers.sha2_cat_3_5.MAX_UPDATE]
  simp only [bind_ok, cast_u32_max]
  by_cases hc : 2 ^ 32 - 1 < k
  · have hm : (usz (2 ^ 32 - 1)).val = 2 ^ 32 - 1 := usz_val (by omega)
    rw [ite_eq_left ((gt_u32_max data).mpr (by omega)), split_at_eq _ _ (by rw [hm]; omega)]
    simp only [bind_ok, uncurry]
    obtain ⟨h1, hu, hs1⟩ := update512_eq h l hs
      (Slice.from (data.val.take (usz (2 ^ 32 - 1)).val)
      (by simp)) (by simp only [Slice.from_val, List.length_take, hm]; omega)
      (by simp only [Slice.from_val, List.length_take, hm]; omega)
    rw [hu]
    simp only [bind_ok]
    obtain ⟨h', rest, l', hloop, hs', hcat, hrest⟩ := ih (k - (2 ^ 32 - 1)) (by omega)
      (Slice.from (data.val.drop (usz (2 ^ 32 - 1)).val) (by simp; scalar_tac)) h1 _ hs1
      (by simp only [List.length_append, List.length_map, Slice.from_val, List.length_take,
        List.length_drop, hm]; omega)
      (by simp only [Slice.from_val, List.length_drop, hm]; omega)
    refine ⟨h', rest, l', hloop, hs', ?_, hrest⟩
    rw [hcat, List.append_assoc, ← List.map_append]
    simp
  · rw [ite_eq_right fun h => hc (hk ▸ (gt_u32_max data).mp h)]
    simp only [bind_ok]
    exact ⟨h, data, l, rfl, hs, rfl, by omega⟩

/-- **`update_512`** appends the bytes of the data. -/
theorem sha2_cat_3_5_update_512_eq (h : libcrux_sha2.impl_hacl.Sha512) (l : List UInt8)
    (hs : Streamed512 h.state l) (data : Slice U8) (hl : l.length + data.val.length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_3_5.update_512 h data = ok h' ∧
      Streamed512 h'.state (l ++ toBytes data.val) := by
  obtain ⟨h1, rest, l1, hloop, hs1, hcat, hrest⟩ :=
    sha2_cat_3_5_update_512_loop_eq data h l hs hl
  have hl1 : l1.length + rest.val.length = l.length + data.val.length := by
    have := congrArg List.length hcat; simpa using this
  obtain ⟨h2, hu, hs2⟩ := update512_eq h1 l1 hs1 rest hrest (by omega)
  refine ⟨h2, ?_, by rwa [toBytes, ← hcat]⟩
  simp only [hashers.sha2_cat_3_5.update_512, hloop, bind_ok, uncurry_apply_pair, hu]

/-- **`update_parts_512`** appends the bytes of each part in turn. -/
theorem sha2_cat_3_5_update_parts_512_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (h : libcrux_sha2.impl_hacl.Sha512) (l : List UInt8) (hs : Streamed512 h.state l)
    (parts : Slice T) (ps : List (Slice Std.U8)) (hp : parts.val.mapM inst.as_ref = ok ps)
    (hl : l.length + (ps.flatMap fun s => toBytes s.val).length < 2 ^ 61) :
    ∃ h', hashers.sha2_cat_3_5.update_parts_512 inst h parts = ok h' ∧
      Streamed512 h'.state (l ++ ps.flatMap fun s => toBytes s.val) := by
  induction hL : parts.val generalizing parts h l ps with
  | nil =>
    rw [hL, List.mapM_nil] at hp
    obtain rfl : ps = [] := (Result.ok_injective hp).symm
    refine ⟨h, ?_, by simpa using hs⟩
    rw [hashers.sha2_cat_3_5.update_parts_512, split_first_nil _ hL]
    simp
  | cons t L ih =>
    rw [hL, List.mapM_cons] at hp
    obtain ⟨s, ht, hp⟩ := exists_of_bind_eq_ok hp
    obtain ⟨ps', hr, hp⟩ := exists_of_bind_eq_ok hp
    obtain rfl : ps = s :: ps' := (Result.ok_injective hp).symm
    simp only [List.flatMap_cons, List.length_append] at hl
    obtain ⟨h1, hu, hs1⟩ := sha2_cat_3_5_update_512_eq h l hs s
      (by simp only [toBytes, List.length_map] at hl; omega)
    have hmax : L.length ≤ Std.Usize.max := by
      have := parts.property; rw [hL, List.length_cons] at this; omega
    obtain ⟨h2, h2e, hs2⟩ := ih h1 _ hs1 (Slice.from L hmax) ps' (by simpa using hr)
      (by simp only [List.length_append] at hl ⊢; omega) (by simp)
    refine ⟨h2, ?_, by simpa [List.append_assoc] using hs2⟩
    rw [hashers.sha2_cat_3_5.update_parts_512, split_first_cons _ t L hL hmax]
    simp only [bind_ok]
    show Std.bind (inst.as_ref t) (fun s => Std.bind (hashers.sha2_cat_3_5.update_512 h s)
      fun hasher1 => hashers.sha2_cat_3_5.update_parts_512 inst hasher1 (Slice.from L hmax)) = ok h2
    rw [ht, bind_ok, hu, bind_ok]
    exact h2e

/-- **`sha2_512` of `sha2_cat_3_5`** writes the first bytes of VCVio's SHA-512 of the bytes of
`head` and then those of `tail`, when there are fewer than `2^61`. -/
theorem sha2_cat_3_5_sha2_512_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (head : Slice (Slice Std.U8)) (tail : Slice T) (out : Slice Std.U8)
    (tail' : List (Slice Std.U8)) (ht : tail.val.mapM inst.as_ref = ok tail') (input : ByteArray)
    (hi : input.data.toList = (head.val ++ tail').flatMap fun s => toBytes s.val)
    (hsz : ((head.val ++ tail').flatMap fun s => toBytes s.val).length < 2 ^ 61) {n : ℕ}
    (hn : out.val.length = n)
    (hle : n ≤ (sha512 input).size) :
    ∃ o : Slice Std.U8, hashers.sha2_cat_3_5.sha2_512 inst head tail out = ok o ∧
      o.val = ofBytes (byteArrayPrefixOrZero (sha512 input) n).toList := by
  have hlen : ((head.val ++ tail').flatMap fun s => toBytes s.val).length = input.size := by
    rw [← hi]; exact Array.length_toList
  rw [hlen] at hsz
  rw [List.flatMap_append, List.length_append] at hlen
  obtain ⟨h0, hn0, hs0⟩ := new512_eq
  obtain ⟨h1, hu1, hs1⟩ := sha2_cat_3_5_update_parts_512_eq _ h0 [] hs0 head head.val
    (mapM_as_ref_slice _) (by simp only [List.length_nil, Nat.zero_add]; omega)
  obtain ⟨h2, hu2, hs2⟩ := sha2_cat_3_5_update_parts_512_eq inst h1 _ hs1 tail tail' ht
    (by simp only [List.nil_append]; omega)
  obtain ⟨d, hf, hd⟩ := finish512_eq h2 _ hs2 (Array.repeat 64#usize 0#u8)
  have hin : (⟨((([] : List UInt8) ++ head.val.flatMap fun s => toBytes s.val) ++
      tail'.flatMap fun s => toBytes s.val).toArray⟩ : ByteArray) = input := by
    apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    rw [hi, List.flatMap_append]
    simp
  rw [hin] at hd
  have hdv : d.val = ofBytes (sha512 input).data.toList := by
    rw [← hd, toByteArray_eq]
    exact (ofBytes_toBytes _).symm
  have hd32 : d.val.length = 64 := d.property
  have hle' : n ≤ 64 := by simpa using hle
  obtain ⟨s, hsv, hse⟩ := array_index_range d 0#usize (Slice.len out) (by simp)
    (by simp; omega)
  refine ⟨s, ?_, ?_⟩
  · simp only [hashers.sha2_cat_3_5.sha2_512, hn0, hu1, hu2, hf, hse, bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [hsv]; omega)]
    simp only [bind_ok, zeroize_bytes_ok]
  · rw [hsv, toList_byteArrayPrefixOrZero_le _ hle, hdv]
    simp [hn, ofBytes, List.map_take]

end Bridge.SlhDsa
