module

public import Bridge.SlhDsa.Secret
public import Bridge.SlhDsa.Sha2Stream
import ToMathlib.Data.ByteArray

/-!
# The SHA-2 hash functions of `fips205`

The SHA-2 parameter sets of `fips205` hash with SHA-256 in category 1 and with SHA-256 and
SHA-512 in categories 3 and 5 (`hashers::sha2_cat_1` and `hashers::sha2_cat_3_5`). Their calls
into SHA-2 go through `sha2_256` and `sha2_512`, which call `libcrux-sha2`'s streaming hashes and
are proved to compute VCVio's SHA-256 and SHA-512 in `Bridge.SlhDsa.Sha2Stream`. This file proves
that every hash function built on them computes the model's:

* the compressed address `ADRSc` (`to_22_bytes_eq`);
* `F`, `H` and `T_l`, padded to the SHA-256 or SHA-512 block, equal `sha2Thash`;
* `PRF` equals the model's checked `PRF` on the addresses of the domain (`sha2PRF_eq`);
* the crate's HMAC-SHA-256 and HMAC-SHA-512 equal VCVio's, so `PRF_msg` equals `sha2PRFmsg`;
* the crate's MGF1 loop writes the prefix of MGF1-SHA-256 or MGF1-SHA-512 (`sha2_cat_1_mgf1_eq`,
  `sha2_cat_3_5_mgf1_eq`), so `H_msg` equals `sha2Hmsg`.

`sha2Cat1Refines`, `sha2Cat35Refines` and their `RefinesSecret` extensions collect these for the
instances of `Hashers` of the six SHA-2 sets. The streaming code drops input past `2 ^ 61 - 1`
bytes, so `H_msg` and `PRF_msg` are covered on messages of fewer than `2 ^ 59` bytes (`msgOk`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA SLHDSA.Concrete Bridge.Refine fips205
open VCVio.Algorithms.Sha2
namespace Bridge.SlhDsa

/-- A list of four elements. -/
theorem exists_eq_of_length_four (l : List Std.U8) (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- The compressed address `ADRSc` as an array of the translated code. -/
def encodeAdrsc (a : SLHDSA.Adrs) : Array Std.U8 22#usize :=
  Array.from (ofBytes a.compressSha2) (by simp)

/-- **`to_22_bytes` is the compressed address `ADRSc` of FIPS 205.** -/
theorem to_22_bytes_eq (a : SLHDSA.Adrs) :
    helpers.Adrs.to_22_bytes (encodeAdrs a) = ok (encodeAdrsc a) := by
  have hl := toByte_add a.layer 3 1
  have ht := toByte_add a.tree 4 4
  have hy := toByte_add a.type 3 1
  obtain ⟨l0, l1, l2, l3, hl4⟩ := exists_eq_of_length_four (beWord a.layer).val (by simp)
  obtain ⟨t0, t1, t2, t3, ht4⟩ := exists_eq_of_length_four (beWord (a.tree / 256 ^ 4)).val (by simp)
  obtain ⟨u0, u1, u2, u3, hu4⟩ := exists_eq_of_length_four (beWord a.tree).val (by simp)
  obtain ⟨y0, y1, y2, y3, hy4⟩ := exists_eq_of_length_four (beWord a.type).val (by simp)
  obtain ⟨p0, p1, p2, p3, hp4⟩ := exists_eq_of_length_four (beWord a.word1).val (by simp)
  obtain ⟨q0, q1, q2, q3, hq4⟩ := exists_eq_of_length_four (beWord a.word2).val (by simp)
  obtain ⟨r0, r1, r2, r3, hr4⟩ := exists_eq_of_length_four (beWord a.word3).val (by simp)
  simp only [helpers.Adrs.to_22_bytes, encodeAdrs]
  simp (disch := first | decide | simp [Array.to_slice, List.slice, *]) only [index_eq _ _ 0#u8,
    Bridge.Refine.update_eq, array_index_mut_range, copy_from_slice_eq, bind_ok, uncurry, lift]
  have hL : ofBytes (toByte a.layer 1) = [l3] := by
    have h := beWord_val a.layer
    rw [hl4, hl, ofBytes_append] at h
    have h3 : (ofBytes (toByte (a.layer / 256 ^ 1) 3)).length = 3 := by simp
    have h' := congrArg (List.drop 3) h
    rw [List.drop_left' h3] at h'
    exact h'.symm
  have hY : ofBytes (toByte a.type 1) = [y3] := by
    have h := beWord_val a.type
    rw [hy4, hy, ofBytes_append] at h
    have h3 : (ofBytes (toByte (a.type / 256 ^ 1) 3)).length = 3 := by simp
    have h' := congrArg (List.drop 3) h
    rw [List.drop_left' h3] at h'
    exact h'.symm
  have hT : ofBytes (toByte a.tree 8) = [t0, t1, t2, t3, u0, u1, u2, u3] := by
    rw [ht, ofBytes_append, ← beWord_val, ← beWord_val, ht4, hu4]; rfl
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  simp only [encodeAdrsc, Array.from_val, Array.to_slice, Slice.from_val, hl4, hy4, ht4, hu4, hp4,
    hq4, hr4,
    Adrs.compressSha2, Adrs.toBytesBE, ofBytes_append, hL, hY, hT, ← beWord_val, Array.repeat_val]
  simp only [show (22#usize : Std.Usize).val = 22 from rfl, show (0#usize : Std.Usize).val = 0 from
    rfl,
    show (1#usize : Std.Usize).val = 1 from rfl, show (3#usize : Std.Usize).val = 3 from rfl,
    show (5#usize : Std.Usize).val = 5 from rfl, show (9#usize : Std.Usize).val = 9 from rfl,
    show (10#usize : Std.Usize).val = 10 from rfl, show (14#usize : Std.Usize).val = 14 from rfl,
    show (18#usize : Std.Usize).val = 18 from rfl]
  simp [List.setSlice!, List.replicate]

/-- Pushing the images of a list onto a byte array appends them. -/
theorem foldl_push_toList {α : Type} (f : α → UInt8) (l : List α) (b : ByteArray) :
    (l.foldl (fun b a => b.push (f a)) b).data.toList = b.data.toList ++ l.map f := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [ByteArray.push]

/-- The HMAC-SHA-256 key block of a short key: the key padded with zeros to 64 bytes. -/
theorem hmacKey0_toList (key : ByteArray) (h : key.size ≤ 64) :
    (hmacKey0 key).data.toList = key.data.toList ++ List.replicate (64 - key.size) 0 := by
  unfold hmacKey0
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [show ¬ key.size > 64 by omega, ite_false]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b a => b.push ((fun _ => (0 : UInt8)) a)) key
    (List.range' 0 (64 - key.size))).data.toList = _
  rw [foldl_push_toList]
  simp

/-- The HMAC-SHA-512 key block of a short key: the key padded with zeros to 128 bytes. -/
theorem hmacKey0Sha512_toList (key : ByteArray) (h : key.size ≤ 128) :
    (hmacKey0Sha512 key).data.toList = key.data.toList ++ List.replicate (128 - key.size) 0 := by
  unfold hmacKey0Sha512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [show ¬ key.size > 128 by omega, ite_false]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b a => b.push ((fun _ => (0 : UInt8)) a)) key
    (List.range' 0 (128 - key.size))).data.toList = _
  rw [foldl_push_toList]
  simp

/-- XOR with a constant byte, byte by byte. -/
theorem xorConst_toList (b : ByteArray) (c : UInt8) :
    (xorConst b c).data.toList = b.data.toList.map (· ^^^ c) := by
  unfold xorConst
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change (List.foldl (fun b_1 a => b_1.push ((fun a => b[a]! ^^^ c) a)) ByteArray.empty
    (List.range' 0 b.size)).data.toList = _
  rw [foldl_push_toList]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp
  have hi : i < b.size := by simpa using h2
  rw [getElem!_pos b i hi]
  rfl

/-- Appending the byte arrays of a list concatenates their bytes. -/
theorem foldl_append_toList {α : Type} (g : α → ByteArray) (l : List α) (b : ByteArray) :
    (l.foldl (fun b a => b ++ g a) b).data.toList =
      b.data.toList ++ l.flatMap fun a => (g a).data.toList := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, ByteArray.data_append, _root_.Array.toList_append, List.flatMap_cons,
      List.append_assoc]

/-- MGF1-SHA-256 is the prefix of `L` bytes of the hashes of the seed and a counter. -/
theorem mgf1_toList (seed : ByteArray) (L : ℕ) :
    (mgf1 seed L).data.toList = ((List.range' 0 ((L + 31) / 32)).flatMap fun c =>
      (sha256 (seed ++ u32be c.toUInt32)).data.toList).take L := by
  unfold mgf1
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change ((List.foldl (fun b a => b ++ (fun c => sha256 (seed ++ u32be c.toUInt32)) a)
    ByteArray.empty (List.range' 0 ((L + 31) / 32))).extract 0 L).data.toList = _
  rw [ByteArray.data_extract, _root_.Array.toList_extract, foldl_append_toList]
  simp

/-- MGF1-SHA-512 is the prefix of `L` bytes of the hashes of the seed and a counter. -/
theorem mgf1Sha512_toList (seed : ByteArray) (L : ℕ) :
    (mgf1Sha512 seed L).data.toList = ((List.range' 0 ((L + 63) / 64)).flatMap fun c =>
      (sha512 (seed ++ u32be c.toUInt32)).data.toList).take L := by
  unfold mgf1Sha512
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Id.run]
  simp only [Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one]
  change ((List.foldl (fun b a => b ++ (fun c => sha512 (seed ++ u32be c.toUInt32)) a)
    ByteArray.empty (List.range' 0 ((L + 63) / 64))).extract 0 L).data.toList = _
  rw [ByteArray.data_extract, _root_.Array.toList_extract, foldl_append_toList]
  simp

/-- The HMAC pad: `c` xor each byte of the key, then `c` to the end of the block. -/
def hmacPad (B : ℕ) (key : List Std.U8) (c : Std.U8) (j : ℕ) : List Std.U8 :=
  (key.take j).map (c ^^^ ·) ++ List.replicate (B - min j key.length) c

/-- The HMAC pad of a key of at most `B` bytes has `B` bytes. -/
theorem length_hmacPad (B : ℕ) (key : List Std.U8) (c : Std.U8) (j : ℕ) (h : key.length ≤ B) :
    (hmacPad B key c j).length = B := by
  simp [hmacPad]; omega

/-- `hmac_pad` of the SHA-2 sets of category 1. -/
theorem sha2_cat_1_hmac_pad_eq (key : Slice Std.U8) (c : Std.U8) (hk : key.val.length ≤ 64) :
    hashers.sha2_cat_1.hmac_pad key c =
      ok (Array.from (hmacPad 64 key.val c key.val.length) (length_hmacPad _ _ _ _ hk)) := by
  have hL : Slice.len key = usz key.val.length := eq_usz (by simp)
  simp only [hashers.sha2_cat_1.hmac_pad, hashers.sha2_cat_1.hmac_pad_loop, hL]
  have h0 : Array.repeat 64#usize c =
      Array.from (hmacPad 64 key.val c 0) (length_hmacPad _ _ _ _ hk) := by
    apply Aeneas.Std.Array.ext
    simp [hmacPad, Array.repeat_val]
  rw [h0, show (0#usize : Std.Usize) = usz 0 from eq_usz rfl]
  refine loop_of_states _ (fun j => ((⟨usz j, usz key.val.length⟩ : core.ops.range.Range Std.Usize),
    (Array.from (hmacPad 64 key.val c j) (length_hmacPad _ _ _ _ hk) : Array Std.U8 64#usize)))
    key.val.length _ ?_ ?_
  · intro j hj
    have hj' : (usz j).val = j := usz_val (by omega)
    simp only [hashers.sha2_cat_1.hmac_pad_loop.body, next_usz hj (by omega), bind_ok,
      uncurry_apply_pair, lift]
    have hk1 : Slice.index_usize key (usz j) = ok (key.val[j]) := by
      simp [Slice.index_usize, hj', hj]
    rw [hk1, index_eq _ _ c (by rw [hj']; simp; omega)]
    simp only [bind_ok]
    rw [Bridge.Refine.update_eq _ _ _ (by rw [hj']; simp; omega), bind_ok]
    refine congrArg (fun x => ok (cont (_, x))) (Aeneas.Std.Array.ext _ _ ?_)
    simp only [Array.from_val, hj']
    have hA : ((key.val.take j).map (c ^^^ ·)).length = j := by simp; omega
    have hr : List.replicate (64 - min j key.val.length) c =
        c :: List.replicate (64 - min (j + 1) key.val.length) c := by
      rw [← List.replicate_succ]; congr 1; omega
    simp only [hmacPad, hr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [List.set_append_right _ _ (by omega), hA, Nat.sub_self, List.set_cons_zero,
      List.take_succ_eq_append_getElem hj, List.map_append]
    simp
  · simp [hashers.sha2_cat_1.hmac_pad_loop.body, next_usz_done]


/-- `hmac_pad` of the SHA-2 sets of categories 3 and 5. -/
theorem sha2_cat_3_5_hmac_pad_eq (key : Slice Std.U8) (c : Std.U8) (hk : key.val.length ≤ 128) :
    hashers.sha2_cat_3_5.hmac_pad key c =
      ok (Array.from (hmacPad 128 key.val c key.val.length) (length_hmacPad _ _ _ _ hk)) := by
  have hL : Slice.len key = usz key.val.length := eq_usz (by simp)
  simp only [hashers.sha2_cat_3_5.hmac_pad, hashers.sha2_cat_3_5.hmac_pad_loop, hL]
  have h0 : Array.repeat 128#usize c =
      Array.from (hmacPad 128 key.val c 0) (length_hmacPad _ _ _ _ hk) := by
    apply Aeneas.Std.Array.ext
    simp [hmacPad, Array.repeat_val]
  rw [h0, show (0#usize : Std.Usize) = usz 0 from eq_usz rfl]
  refine loop_of_states _ (fun j => ((⟨usz j, usz key.val.length⟩ : core.ops.range.Range Std.Usize),
    (Array.from (hmacPad 128 key.val c j) (length_hmacPad _ _ _ _ hk) : Array Std.U8 128#usize)))
    key.val.length _ ?_ ?_
  · intro j hj
    have hj' : (usz j).val = j := usz_val (by omega)
    simp only [hashers.sha2_cat_3_5.hmac_pad_loop.body, next_usz hj (by omega), bind_ok,
      uncurry_apply_pair, lift]
    have hk1 : Slice.index_usize key (usz j) = ok (key.val[j]) := by
      simp [Slice.index_usize, hj', hj]
    rw [hk1, index_eq _ _ c (by rw [hj']; simp; omega)]
    simp only [bind_ok]
    rw [Bridge.Refine.update_eq _ _ _ (by rw [hj']; simp; omega), bind_ok]
    refine congrArg (fun x => ok (cont (_, x))) (Aeneas.Std.Array.ext _ _ ?_)
    simp only [Array.from_val, hj']
    have hA : ((key.val.take j).map (c ^^^ ·)).length = j := by simp; omega
    have hr : List.replicate (128 - min j key.val.length) c =
        c :: List.replicate (128 - min (j + 1) key.val.length) c := by
      rw [← List.replicate_succ]; congr 1; omega
    simp only [hmacPad, hr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    rw [List.set_append_right _ _ (by omega), hA, Nat.sub_self, List.set_cons_zero,
      List.take_succ_eq_append_getElem hj, List.map_append]
    simp
  · simp [hashers.sha2_cat_3_5.hmac_pad_loop.body, next_usz_done]


/-- The bytes of an HMAC pad: the key padded with zeros to the block, each byte xor `c`. -/
theorem toBytes_hmacPad (B : ℕ) (key : List Std.U8) (c : Std.U8) :
    toBytes (hmacPad B key c key.length) =
      (toBytes key ++ List.replicate (B - key.length) 0).map (· ^^^ toUInt8 c) := by
  simp only [hmacPad, List.take_length, Nat.min_self, toBytes, List.map_append, List.map_map,
    List.map_replicate]
  congr 1
  · refine List.map_congr_left fun k _ => ?_
    change UInt8.ofBitVec (c.bv ^^^ k.bv) = UInt8.ofBitVec (k.bv ^^^ c.bv)
    rw [BitVec.xor_comm]
  · congr 1
    change UInt8.ofBitVec c.bv = UInt8.ofBitVec (0#8 ^^^ c.bv)
    rw [BitVec.zero_xor]

/-- The bytes of a slice as a byte array. -/
def sliceArray (s : Slice Std.U8) : ByteArray := ⟨(toBytes s.val).toArray⟩

/-- **`hmac_sha_256` is HMAC-SHA-256**, for keys of at most one block. -/
theorem sha2_cat_1_hmac_sha_256_eq (key a0 : Slice Std.U8) (m : Slice (Slice Std.U8))
    (hk : key.val.length ≤ 64) (hm : a0.val.length + (messageBytes m).length < 2 ^ 60) :
    hashers.sha2_cat_1.hmac_sha_256 key a0 m =
      ok (Array.from (ofBytes (hmacSha256 (sliceArray key)
        (sliceArray a0 ++ ⟨(messageBytes m).toArray⟩)).data.toList) (by simp [hmacSha256])) := by
  have hK : (sliceArray key).size = key.val.length := by
    simp [sliceArray, toBytes, ByteArray.size]
  have hk0 := hmacKey0_toList (sliceArray key) (by omega)
  have hpad : ∀ (c : Std.U8), toBytes (hmacPad 64 key.val c key.val.length) =
      (xorConst (hmacKey0 (sliceArray key)) (toUInt8 c)).data.toList := fun c => by
    rw [xorConst_toList, hk0, toBytes_hmacPad, hK]
    rfl
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(Array.from (hmacPad 64 key.val 54#u8 key.val.length)
      (length_hmacPad _ _ _ _ hk) : Array Std.U8 64#usize).to_slice, a0]).to_slice m
    (Array.repeat 32#usize 0#u8).to_slice _ (mapM_as_ref_slice _)
    (xorConst (hmacKey0 (sliceArray key)) 0x36 ++ (sliceArray a0 ++ ⟨(messageBytes m).toArray⟩))
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, hpad, ByteArray.data_append, _root_.Array.toList_append]
      rfl)
    (by
      have := hm
      simp only [messageBytes, toBytes, List.length_flatMap, List.length_map] at this
      simp [Array.to_slice, toBytes, length_hmacPad _ _ _ _ hk]; omega)
    (n := 32) (by simp) (by simp)
  obtain ⟨inner, hinner⟩ : ∃ x, x = sha256 (xorConst (hmacKey0 (sliceArray key)) 0x36 ++
    (sliceArray a0 ++ ⟨(messageBytes m).toArray⟩)) := ⟨_, rfl⟩
  have hsz : inner.size = 32 := by rw [hinner]; exact sha256_size _
  have hsz' : (ofBytes inner.data.toList).length = (32#usize : Std.Usize).val := by
    simpa using hsz
  have hin : (Array.repeat 32#usize 0#u8).from_slice o = Array.from (ofBytes inner.data.toList)
    hsz' := by
    apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ (by simp [hov]), hov, toList_byteArrayPrefixOrZero_le _ (by simp),
      Array.from_val, List.take_of_length_le (by simp), hinner]
  obtain ⟨o2, ho2, hov2⟩ := sha2_cat_1_sha2_256_eq (Array.Insts.CoreConvertAsRefSlice Std.U8
    32#usize)
    (Array.make 1#usize [(Array.from (hmacPad 64 key.val 92#u8 key.val.length)
      (length_hmacPad _ _ _ _ hk) : Array Std.U8 64#usize).to_slice]).to_slice
    (Array.make 1#usize [(Array.from (ofBytes inner.data.toList) hsz' :
      Array Std.U8 32#usize)]).to_slice
    (Array.repeat 32#usize 0#u8).to_slice _ (mapM_as_ref_array _)
    (xorConst (hmacKey0 (sliceArray key)) 0x5c ++ inner)
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil, hpad,
        ByteArray.data_append, _root_.Array.toList_append, toBytes_ofBytes, List.append_nil]
      rfl)
    (by simp [Array.to_slice, toBytes, length_hmacPad _ _ _ _ hk, hsz])
    (n := 32) (by simp) (by simp)
  simp only [hashers.sha2_cat_1.hmac_sha_256, sha2_cat_1_hmac_pad_eq key _ hk,
    bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho, hin,
      ho2,
    zeroize_bytes_ok]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  rw [Array.from_slice_val _ _ (by simp [hov2]), hov2, toList_byteArrayPrefixOrZero_le _ (by simp),
    Array.from_val, List.take_of_length_le (by simp), hinner]
  simp only [hmacSha256]

/-- **`hmac_sha_512` is HMAC-SHA-512**, for keys of at most one block. -/
theorem sha2_cat_3_5_hmac_sha_512_eq (key a0 : Slice Std.U8) (m : Slice (Slice Std.U8))
    (hk : key.val.length ≤ 128) (hm : a0.val.length + (messageBytes m).length < 2 ^ 60) :
    hashers.sha2_cat_3_5.hmac_sha_512 key a0 m =
      ok (Array.from (ofBytes (hmacSha512 (sliceArray key)
        (sliceArray a0 ++ ⟨(messageBytes m).toArray⟩)).data.toList) (by simp [hmacSha512])) := by
  have hK : (sliceArray key).size = key.val.length := by
    simp [sliceArray, toBytes, ByteArray.size]
  have hk0 := hmacKey0Sha512_toList (sliceArray key) (by omega)
  have hpad : ∀ (c : Std.U8), toBytes (hmacPad 128 key.val c key.val.length) =
      (xorConst (hmacKey0Sha512 (sliceArray key)) (toUInt8 c)).data.toList := fun c => by
    rw [xorConst_toList, hk0, toBytes_hmacPad, hK]
    rfl
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_512_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(Array.from (hmacPad 128 key.val 54#u8 key.val.length)
      (length_hmacPad _ _ _ _ hk) : Array Std.U8 128#usize).to_slice, a0]).to_slice m
    (Array.repeat 64#usize 0#u8).to_slice _ (mapM_as_ref_slice _)
    (xorConst (hmacKey0Sha512 (sliceArray key)) 0x36 ++ (sliceArray a0 ++ ⟨(messageBytes
      m).toArray⟩))
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, hpad, ByteArray.data_append, _root_.Array.toList_append]
      rfl)
    (by
      have := hm
      simp only [messageBytes, toBytes, List.length_flatMap, List.length_map] at this
      simp [Array.to_slice, toBytes, length_hmacPad _ _ _ _ hk]; omega)
    (n := 64) (by simp) (by simp)
  obtain ⟨inner, hinner⟩ : ∃ x, x = sha512 (xorConst (hmacKey0Sha512 (sliceArray key)) 0x36 ++
    (sliceArray a0 ++ ⟨(messageBytes m).toArray⟩)) := ⟨_, rfl⟩
  have hsz : inner.size = 64 := by rw [hinner]; exact sha512_size _
  have hsz' : (ofBytes inner.data.toList).length = (64#usize : Std.Usize).val := by
    simpa using hsz
  have hin : (Array.repeat 64#usize 0#u8).from_slice o = Array.from (ofBytes inner.data.toList)
    hsz' := by
    apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ (by simp [hov]), hov, toList_byteArrayPrefixOrZero_le _ (by simp),
      Array.from_val, List.take_of_length_le (by simp), hinner]
  obtain ⟨o2, ho2, hov2⟩ := sha2_cat_3_5_sha2_512_eq (Array.Insts.CoreConvertAsRefSlice Std.U8
    64#usize)
    (Array.make 1#usize [(Array.from (hmacPad 128 key.val 92#u8 key.val.length)
      (length_hmacPad _ _ _ _ hk) : Array Std.U8 128#usize).to_slice]).to_slice
    (Array.make 1#usize [(Array.from (ofBytes inner.data.toList) hsz' :
      Array Std.U8 64#usize)]).to_slice
    (Array.repeat 64#usize 0#u8).to_slice _ (mapM_as_ref_array _)
    (xorConst (hmacKey0Sha512 (sliceArray key)) 0x5c ++ inner)
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil, hpad,
        ByteArray.data_append, _root_.Array.toList_append, toBytes_ofBytes, List.append_nil]
      rfl)
    (by simp [Array.to_slice, toBytes, length_hmacPad _ _ _ _ hk, hsz])
    (n := 64) (by simp) (by simp)
  simp only [hashers.sha2_cat_3_5.hmac_sha_512, sha2_cat_3_5_hmac_pad_eq key _ hk,
    bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho, hin,
      ho2,
    zeroize_bytes_ok]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  rw [Array.from_slice_val _ _ (by simp [hov2]), hov2, toList_byteArrayPrefixOrZero_le _ (by simp),
    Array.from_val, List.take_of_length_le (by simp), hinner]
  simp only [hmacSha512]

/-- `min` on `usize`. -/
theorem min_usz {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    core.cmp.min core.cmp.OrdUsize (usz a) (usz b) = ok (usz (min a b)) := by
  simp only [core.cmp.min, liftFun2, core.cmp.impls.OrdUsize.min]
  have hlt : usz b < usz a ↔ b < a := by
    change (usz b).val < (usz a).val ↔ _
    rw [usz_val ha, usz_val hb]
  by_cases h : b < a
  · rw [ite_eq_left (hlt.mpr h), Nat.min_eq_right (by omega)]
  · rw [ite_eq_right (fun h' => h (hlt.mp h')), Nat.min_eq_left (by omega)]

/-- A `u32` below `2 ^ 32` as a `UInt32`. -/
theorem u32_ofUInt32 {c : ℕ} (h : c < 2 ^ 32) : u32 c = Bridge.Sha2.ofUInt32 c.toUInt32 := by
  apply UScalar.eq_of_val_eq
  rw [u32_val h]
  change c = (c.toUInt32).toNat
  simp; omega

/-- The bytes of `u32be`, as the code writes them. -/
theorem to_be_bytes_u32be {c : ℕ} (h : c < 2 ^ 32) :
    toBytes (core.num.U32.to_be_bytes (u32 c)).val = (u32be c.toUInt32).data.toList := by
  rw [u32_ofUInt32 h]
  exact Bridge.Sha2.to_be_bytes32_map _

/-- One block of MGF1-SHA-256, as category 1 computes it. -/
theorem sha2_cat_1_mgf1_block_eq (r pk : Slice Std.U8) (dg : Array Std.U8 32#usize) {c : ℕ}
    (hc : c < 2 ^ 32) (hrp : r.val.length + pk.val.length < 2 ^ 60) :
    hashers.sha2_cat_1.mgf1_block r pk dg (u32 c) =
      ok (Array.from (ofBytes (sha256 (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++
        u32be c.toUInt32)).data.toList) (by simp)) := by
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq
    (Array.Insts.CoreConvertAsRefSlice Std.U8 4#usize)
    (Array.make 3#usize [r, pk, dg.to_slice]).to_slice
    (Array.make 1#usize [core.num.U32.to_be_bytes (u32 c)]).to_slice
    (Array.repeat 32#usize 0#u8).to_slice _ (mapM_as_ref_array _)
    (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++ u32be c.toUInt32)
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil,
        ByteArray.data_append, _root_.Array.toList_append, List.append_nil, List.append_assoc]
      rw [← to_be_bytes_u32be hc]
      simp [sliceArray])
    (by simp [Array.to_slice, toBytes]; omega)
    (n := 32) (by simp) (by simp)
  simp only [hashers.sha2_cat_1.mgf1_block, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, ho]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  rw [Array.from_slice_val _ _ (by simp [hov]), hov, toList_byteArrayPrefixOrZero_le _ (by simp),
    Array.from_val, List.take_of_length_le (by simp)]


/-- One block of MGF1-SHA-512, as categories 3 and 5 computes it. -/
theorem sha2_cat_3_5_mgf1_block_eq (r pk : Slice Std.U8) (dg : Array Std.U8 64#usize) {c : ℕ}
    (hc : c < 2 ^ 32) (hrp : r.val.length + pk.val.length < 2 ^ 60) :
    hashers.sha2_cat_3_5.mgf1_block r pk dg (u32 c) =
      ok (Array.from (ofBytes (sha512 (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++
        u32be c.toUInt32)).data.toList) (by simp)) := by
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_512_eq
    (Array.Insts.CoreConvertAsRefSlice Std.U8 4#usize)
    (Array.make 3#usize [r, pk, dg.to_slice]).to_slice
    (Array.make 1#usize [core.num.U32.to_be_bytes (u32 c)]).to_slice
    (Array.repeat 64#usize 0#u8).to_slice _ (mapM_as_ref_array _)
    (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++ u32be c.toUInt32)
    (by
      simp only [Array.to_slice, Array.make, Slice.from_val, Array.from_val, List.cons_append,
        List.nil_append, List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil,
        ByteArray.data_append, _root_.Array.toList_append, List.append_nil, List.append_assoc]
      rw [← to_be_bytes_u32be hc]
      simp [sliceArray])
    (by simp [Array.to_slice, toBytes]; omega)
    (n := 64) (by simp) (by simp)
  simp only [hashers.sha2_cat_3_5.mgf1_block, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, ho]
  refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
  rw [Array.from_slice_val _ _ (by simp [hov]), hov, toList_byteArrayPrefixOrZero_le _ (by simp),
    Array.from_val, List.take_of_length_le (by simp)]


/-- The blocks of a concatenation of blocks of `B` bytes, read up to the middle of block `j`. -/
theorem take_flatMap_blocks {α : Type} (f : ℕ → List α) (B n j k : ℕ)
    (hf : ∀ c, (f c).length = B) (hj : j < n) (hk : k ≤ B) :
    ((List.range' 0 n).flatMap f).take (B * j + k) =
      ((List.range' 0 n).flatMap f).take (B * j) ++ (f j).take k := by
  have hlen : ∀ m, ((List.range' 0 m).flatMap f).length = B * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range'_concat, List.flatMap_append]; simp [ih, hf]; ring
  have hsplit : List.range' 0 n = List.range' 0 j ++ (j :: List.range' (j + 1) (n - j - 1)) := by
    have h := List.range'_append_1 (s := 0) (m := j) (n := n - j)
    rw [Nat.zero_add, show j + (n - j) = n by omega, show n - j = n - j - 1 + 1 by omega,
      List.range'_succ] at h
    exact h.symm
  have hA := hlen j
  rw [hsplit, List.flatMap_append, List.flatMap_cons, ← hA, List.take_length_add_append,
    List.take_left' rfl, List.take_append_of_le_length (by rw [hf]; omega)]

/-- The length of a concatenation of blocks of `B` bytes. -/
theorem length_flatMap_blocks {α : Type} (f : ℕ → List α) (B n : ℕ) (hf : ∀ c, (f c).length = B) :
    ((List.range' 0 n).flatMap f).length = B * n := by
  induction n with
  | zero => simp
  | succ m ih => rw [List.range'_concat, List.flatMap_append]; simp [ih, hf]; ring

/-- The output buffer of the MGF1 loop after `j` blocks of `B` bytes, of `L` bytes in all. -/
def mgf1Buffer (T : List UInt8) (B L j : ℕ) : List UInt8 :=
  T.take (min (B * j) L) ++ List.replicate (L - min (B * j) L) 0

/-- The MGF1 buffer has `L` bytes. -/
theorem length_mgf1Buffer {T : List UInt8} {B L j : ℕ} (hT : L ≤ T.length) :
    (mgf1Buffer T B L j).length = L := by
  simp [mgf1Buffer]; omega

/-- One block written into the MGF1 buffer. -/
theorem mgf1Buffer_succ (f : ℕ → List UInt8) (B n L j : ℕ) (hf : ∀ c, (f c).length = B)
    (hj : j < n) (hBL : B * j < L) (hLn : L ≤ B * n) :
    (ofBytes (mgf1Buffer ((List.range' 0 n).flatMap f) B L j)).setSlice! (B * j)
        (ofBytes ((f j).take (min (L - B * j) B))) =
      ofBytes (mgf1Buffer ((List.range' 0 n).flatMap f) B L (j + 1)) := by
  have hT := length_flatMap_blocks f B n hf
  have hm : min (B * j) L = B * j := by omega
  have hm' : min (B * (j + 1)) L = B * j + min (L - B * j) B := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  unfold mgf1Buffer
  rw [hm, hm', take_flatMap_blocks f B n j (min (L - B * j) B) hf hj
    (by omega), ofBytes_append, ofBytes_append, ofBytes_append]
  have hp : (ofBytes (List.take (B * j) (List.flatMap f (List.range' 0 n)))).length = B * j := by
    simp only [ofBytes, List.length_map, List.length_take, hT]; omega
  have hs := Bridge.Refine.setSlice!_append
    (ofBytes (List.take (B * j) (List.flatMap f (List.range' 0 n))))
    (ofBytes (List.replicate (L - B * j) 0)) (ofBytes ((f j).take (min (L - B * j) B)))
    (by simp [ofBytes, hf])
  rw [hp] at hs
  rw [hs]
  simp [ofBytes, List.drop_replicate, hf]
  omega

/-- The MGF1-SHA-256 loop of category 1 writes the first `L` bytes of the blocks. -/
theorem sha2_cat_1_mgf1_eq {M : Std.Usize} {L : ℕ} (hM : M.val = L) (hL : L < 2 ^ 31)
    (r pk : Slice Std.U8) (dg : Array Std.U8 32#usize)
    (hrp : r.val.length + pk.val.length < 2 ^ 60) :
    ∃ d : Array Std.U8 M, d.val = ofBytes (mgf1 (sliceArray r ++ sliceArray pk ++
      sliceArray dg.to_slice) L).data.toList ∧ hashers.sha2_cat_1.mgf1 M r pk dg = ok d := by
  obtain rfl : M = usz L := eq_usz hM
  set seed := sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice
  set f : ℕ → List UInt8 := fun c => (sha256 (seed ++ u32be c.toUInt32)).data.toList with hfdef
  set n := (L + 31) / 32 with hn
  have hf : ∀ c, (f c).length = 32 := fun c => by simp [hfdef]
  set T := (List.range' 0 n).flatMap f with hTdef
  have hT : T.length = 32 * n := length_flatMap_blocks f 32 n hf
  have hLT : L ≤ T.length := by omega
  let st : ℕ → Array Std.U8 (usz L) × Std.Usize × Std.U32 := fun j =>
    (Array.from (ofBytes (mgf1Buffer T 32 L j)) (by
      rw [usz_val (by omega), length_ofBytes, length_mgf1Buffer hLT]), usz (32 * j), u32 j)
  refine ⟨st n |>.1, ?_, ?_⟩
  · simp only [st, Array.from_val, mgf1_toList, mgf1Buffer]
    rw [Nat.min_eq_right (by omega), Nat.sub_self, List.replicate_zero, List.append_nil]
  · have h0 : (Array.repeat (usz L) 0#u8, 0#usize, 0#u32) = st 0 := by
      simp only [st, Prod.mk.injEq]
      refine ⟨Aeneas.Std.Array.ext _ _ ?_, eq_usz rfl, eq_u32 rfl⟩
      simp [mgf1Buffer, ofBytes, Array.repeat_val, usz_val (show L < 2 ^ 32 by omega)]
      exact Or.inr rfl
    unfold hashers.sha2_cat_1.mgf1 hashers.sha2_cat_1.mgf1_loop
    simp only []
    rw [h0]
    refine loop_of_states _ st n _ ?_ ?_
    · intro j hj
      have hjL : 32 * j < L := by omega
      have hlt : usz (32 * j) < usz L := by
        change (usz _).val < (usz _).val
        rw [usz_val (by omega), usz_val (by omega)]
        exact hjL
      have hm : min (L - 32 * j) 32 ≤ 32 := Nat.min_le_right _ _
      simp only [st, hashers.sha2_cat_1.mgf1_loop.body, hlt, ↓reduceIte,
        sha2_cat_1_mgf1_block_eq r pk dg (show j < 2 ^ 32 by omega) hrp, bind_ok,
        usz_sub_ok (show L < 2 ^ 32 by omega) hjL.le,
        show (32#usize : Std.Usize) = usz 32 from eq_usz rfl,
        min_usz (show L - 32 * j < 2 ^ 32 by omega) (show 32 < 2 ^ 32 by omega),
        usz_add_ok (show 32 * j + min (L - 32 * j) 32 < 2 ^ 32 by omega),
        usz_add_ok (show 32 * j + 32 < 2 ^ 32 by omega),
        show (1#u32 : Std.U32) = u32 1 from eq_u32 rfl,
        u32_add_ok (show j + 1 < 2 ^ 32 by omega)]
      rw [array_index_mut_range _ _ _ (by rw [usz_val (by omega), usz_val (by omega)]; omega)
        (by rw [usz_val (by omega), usz_val (by omega)]; omega)]
      obtain ⟨s1, hs1, he⟩ := array_index_range
        (Array.from (ofBytes (sha256 (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++
          u32be j.toUInt32)).data.toList) (by simp [ofBytes]) :
          Array Std.U8 32#usize)
        (0#usize) (usz (min (L - 32 * j) 32)) (by simp) (by rw [usz_val (by omega)]; simp)
      simp only [usz_val (show min (L - 32 * j) 32 < 2 ^ 32 by omega),
        show ((0#usize : Std.Usize) : ℕ) = 0 from rfl, Nat.sub_zero, List.drop_zero,
        Array.from_val] at hs1
      simp only [bind_ok, he, uncurry_apply_pair]
      rw [copy_from_slice_eq _ _ _ (by
        rw [hs1]; simp [List.slice, ofBytes, usz_val (show 32 * j < 2 ^ 32 by omega),
          usz_val (show 32 * j + min (L - 32 * j) 32 < 2 ^ 32 by omega), length_mgf1Buffer hLT]),
            bind_ok]
      simp only [show 32 * (j + 1) = 32 * j + 32 by ring]
      refine congrArg (fun x => ok (cont (x, _, _))) (Aeneas.Std.Array.ext _ _ ?_)
      simp only [Array.from_val, usz_val (show 32 * j < 2 ^ 32 by omega), hs1]
      rw [← mgf1Buffer_succ f 32 n L j hf hj hjL (by omega)]
      simp only [ofBytes, List.map_take]
      rfl
    · have hge : ¬ usz (32 * n) < usz L := by
        change ¬ (usz _).val < (usz _).val
        rw [usz_val (by omega), usz_val (by omega)]
        omega
      simp only [st, hashers.sha2_cat_1.mgf1_loop.body, hge, ↓reduceIte]
/-- MGF1-SHA-256 writes `L` bytes. -/
theorem size_mgf1 (seed : ByteArray) (L : ℕ) : (mgf1 seed L).size = L := by
  rw [← ByteArray.size_data, ← _root_.Array.length_toList, mgf1_toList, List.length_take,
    length_flatMap_blocks _ 32 _ (fun c => by simp)]
  omega

/-- The MGF1-SHA-512 loop of categories 3 and 5 writes the first `L` bytes of the blocks. -/
theorem sha2_cat_3_5_mgf1_eq {M : Std.Usize} {L : ℕ} (hM : M.val = L) (hL : L < 2 ^ 31)
    (r pk : Slice Std.U8) (dg : Array Std.U8 64#usize)
    (hrp : r.val.length + pk.val.length < 2 ^ 60) :
    ∃ d : Array Std.U8 M, d.val = ofBytes (mgf1Sha512 (sliceArray r ++ sliceArray pk ++
      sliceArray dg.to_slice) L).data.toList ∧ hashers.sha2_cat_3_5.mgf1 M r pk dg = ok d := by
  obtain rfl : M = usz L := eq_usz hM
  set seed := sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice
  set f : ℕ → List UInt8 := fun c => (sha512 (seed ++ u32be c.toUInt32)).data.toList with hfdef
  set n := (L + 63) / 64 with hn
  have hf : ∀ c, (f c).length = 64 := fun c => by simp [hfdef]
  set T := (List.range' 0 n).flatMap f with hTdef
  have hT : T.length = 64 * n := length_flatMap_blocks f 64 n hf
  have hLT : L ≤ T.length := by omega
  let st : ℕ → Array Std.U8 (usz L) × Std.Usize × Std.U32 := fun j =>
    (Array.from (ofBytes (mgf1Buffer T 64 L j)) (by
      rw [usz_val (by omega), length_ofBytes, length_mgf1Buffer hLT]), usz (64 * j), u32 j)
  refine ⟨st n |>.1, ?_, ?_⟩
  · simp only [st, Array.from_val, mgf1Sha512_toList, mgf1Buffer]
    rw [Nat.min_eq_right (by omega), Nat.sub_self, List.replicate_zero, List.append_nil]
  · have h0 : (Array.repeat (usz L) 0#u8, 0#usize, 0#u32) = st 0 := by
      simp only [st, Prod.mk.injEq]
      refine ⟨Aeneas.Std.Array.ext _ _ ?_, eq_usz rfl, eq_u32 rfl⟩
      simp [mgf1Buffer, ofBytes, Array.repeat_val, usz_val (show L < 2 ^ 32 by omega)]
      exact Or.inr rfl
    unfold hashers.sha2_cat_3_5.mgf1 hashers.sha2_cat_3_5.mgf1_loop
    simp only []
    rw [h0]
    refine loop_of_states _ st n _ ?_ ?_
    · intro j hj
      have hjL : 64 * j < L := by omega
      have hlt : usz (64 * j) < usz L := by
        change (usz _).val < (usz _).val
        rw [usz_val (by omega), usz_val (by omega)]
        exact hjL
      have hm : min (L - 64 * j) 64 ≤ 64 := Nat.min_le_right _ _
      simp only [st, hashers.sha2_cat_3_5.mgf1_loop.body, hlt, ↓reduceIte,
        sha2_cat_3_5_mgf1_block_eq r pk dg (show j < 2 ^ 32 by omega) hrp, bind_ok,
        usz_sub_ok (show L < 2 ^ 32 by omega) hjL.le,
        show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
        min_usz (show L - 64 * j < 2 ^ 32 by omega) (show 64 < 2 ^ 32 by omega),
        usz_add_ok (show 64 * j + min (L - 64 * j) 64 < 2 ^ 32 by omega),
        usz_add_ok (show 64 * j + 64 < 2 ^ 32 by omega),
        show (1#u32 : Std.U32) = u32 1 from eq_u32 rfl,
        u32_add_ok (show j + 1 < 2 ^ 32 by omega)]
      rw [array_index_mut_range _ _ _ (by rw [usz_val (by omega), usz_val (by omega)]; omega)
        (by rw [usz_val (by omega), usz_val (by omega)]; omega)]
      obtain ⟨s1, hs1, he⟩ := array_index_range
        (Array.from (ofBytes (sha512 (sliceArray r ++ sliceArray pk ++ sliceArray dg.to_slice ++
          u32be j.toUInt32)).data.toList) (by simp [ofBytes]) :
          Array Std.U8 64#usize)
        (0#usize) (usz (min (L - 64 * j) 64)) (by simp) (by rw [usz_val (by omega)]; simp)
      simp only [usz_val (show min (L - 64 * j) 64 < 2 ^ 32 by omega),
        show ((0#usize : Std.Usize) : ℕ) = 0 from rfl, Nat.sub_zero, List.drop_zero,
        Array.from_val] at hs1
      simp only [bind_ok, he, uncurry_apply_pair]
      rw [copy_from_slice_eq _ _ _ (by
        rw [hs1]; simp [List.slice, ofBytes, usz_val (show 64 * j < 2 ^ 32 by omega),
          usz_val (show 64 * j + min (L - 64 * j) 64 < 2 ^ 32 by omega), length_mgf1Buffer hLT]),
            bind_ok]
      simp only [show 64 * (j + 1) = 64 * j + 64 by ring]
      refine congrArg (fun x => ok (cont (x, _, _))) (Aeneas.Std.Array.ext _ _ ?_)
      simp only [Array.from_val, usz_val (show 64 * j < 2 ^ 32 by omega), hs1]
      rw [← mgf1Buffer_succ f 64 n L j hf hj hjL (by omega)]
      simp only [ofBytes, List.map_take]
      rfl
    · have hge : ¬ usz (64 * n) < usz L := by
        change ¬ (usz _).val < (usz _).val
        rw [usz_val (by omega), usz_val (by omega)]
        omega
      simp only [st, hashers.sha2_cat_3_5.mgf1_loop.body, hge, ↓reduceIte]
/-- MGF1-SHA-512 writes `L` bytes. -/
theorem size_mgf1Sha512 (seed : ByteArray) (L : ℕ) : (mgf1Sha512 seed L).size = L := by
  rw [← ByteArray.size_data, ← _root_.Array.length_toList, mgf1Sha512_toList, List.length_take,
    length_flatMap_blocks _ 64 _ (fun c => by simp)]
  omega

/-- The compressed address `ADRSc` as a byte vector. -/
def adrsc (a : SLHDSA.Adrs) : Bytes 22 := ⟨a.compressSha2.toArray, by simp⟩

/-- The bytes of zeros. -/
@[simp] theorem toBytes_replicate_zero (k : ℕ) : toBytes (List.replicate k 0#u8) = List.replicate k
    0 := by
  simp only [toBytes, List.map_replicate]
  rfl

/-- `64 - N` and `128 - N` as the code computes them. -/
theorem usize_sub_eq {N : Std.Usize} {n : ℕ} (hn : N.val = n) (c : ℕ) (hc : n ≤ c)
    (hc' : c < 2 ^ 32) : (usz c - N : Result Std.Usize) = ok (usz (c - n)) := by
  have : N = usz n := eq_usz (by rw [hn])
  subst this
  exact usz_sub_ok hc' hc

/-- The first `k` of the zeros that the code keeps for padding the public seed. -/
theorem zeros_slice {Zs : Std.Usize} {Z : ℕ} (hZ : Zs.val = Z) (hZ' : Z < 2 ^ 32) (k : ℕ)
    (hk : k ≤ Z) :
    ∃ z : Slice Std.U8, z.val = List.replicate k 0#u8 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (Array.repeat Zs 0#u8)
        ⟨0#usize, usz k⟩ = ok z := by
  obtain ⟨z, hz, hze⟩ := array_index_range (Array.repeat Zs 0#u8) 0#usize (usz k)
    (by simp [usz_val (show k < 2 ^ 32 by omega)])
    (by simp [usz_val (show k < 2 ^ 32 by omega)]; omega)
  refine ⟨z, ?_, hze⟩
  rw [hz, usz_val (show k < 2 ^ 32 by omega), Array.repeat_val,
    show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, Nat.sub_zero, List.take_replicate,
    hZ, Nat.min_eq_left hk]

/-- HMAC-SHA-256 has 32 bytes. -/
@[simp] theorem hmacSha256_size (k m : ByteArray) : (hmacSha256 k m).size = 32 := by
  simp [hmacSha256]

/-- HMAC-SHA-512 has 64 bytes. -/
@[simp] theorem hmacSha512_size (k m : ByteArray) : (hmacSha512 k m).size = 64 := by
  simp [hmacSha512]

/-- The bytes of an encoded node. -/
theorem sliceArray_encodeBytes {N : Std.Usize} {n : ℕ} (hn : N.val = n) (v : Bytes n) :
    sliceArray (encodeBytes hn v).to_slice = bytesToByteArray v := by
  apply ByteArray.ext
  simp [sliceArray, Array.to_slice, bytesToByteArray, Vector.toList]


/-- On the addresses of the domain, the model's address key is the compressed address. -/
theorem sha2AdrsKey_eq_adrsc {a : SLHDSA.Adrs} (ha : InDomain a) : sha2AdrsKey a = adrsc a :=
  sha2AdrsKey_eq_compressed a ha.canonical (SLHDSA.Adrs.fits_iff.mpr (by simpa using ha.layer))
    (SLHDSA.Adrs.fits_iff.mpr ha.tree)

/-- On the addresses of the domain, the model's checked `PRF` is the hash of the prefix. -/
theorem sha2PRF_eq {n : ℕ} (s sk : Bytes n) {a : SLHDSA.Adrs} (ha : InDomain a) :
    checkedNodeOrZero (sha2PRFChecked s sk a) =
      byteArrayPrefixOrZero (sha256 (sha2Prefix256Key s (adrsc a) ++ bytesToByteArray sk)) n := by
  have hl : SLHDSA.Adrs.Fits 1 a.layer = true := SLHDSA.Adrs.fits_iff.mpr (by simpa using ha.layer)
  have ht : SLHDSA.Adrs.Fits 8 a.tree = true := SLHDSA.Adrs.fits_iff.mpr ha.tree
  have hof : Sha2Address.ofAdrs a = .ok ⟨a, ha.canonical, hl, ht⟩ := by
    simp [Sha2Address.ofAdrs, ha.canonical, hl, ht]
  simp only [sha2PRFChecked, hof, sha2Prefix256, Sha2Address.bytes, adrsc]
  rfl

section Functions

variable {p : Params} {N : Std.Usize} (hn : N.val = p.n)
include hn

/-- The bytes of a list of `m` nodes of `n` bytes. -/
theorem sum_length_encodeNodes {m : ℕ} (ys : Vector (Bytes p.n) m) :
    (List.map ((fun a : Slice Std.U8 => a.val.length) ∘ Array.to_slice ∘ encodeBytes hn)
      ys.toList).sum = m * p.n := by
  have h : ∀ y : Bytes p.n,
      ((fun a : Slice Std.U8 => a.val.length) ∘ Array.to_slice ∘ encodeBytes hn) y = p.n :=
    fun y => by simp [Array.to_slice]
  rw [List.map_congr_left (fun y _ => h y), List.map_const', List.sum_replicate,
    Vector.length_toList, smul_eq_mul]

/-- `F` of the SHA-2 sets of category 1. -/
theorem sha2_cat_1_f_eq (h16 : p.n = 16) (s : Bytes p.n) (a : SLHDSA.Adrs)
    (y : Bytes p.n) :
    hashers.sha2_cat_1.f N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn y).to_slice =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) [y])) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 48#usize) (Z := 48) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix256Key s (adrsc a) ++ concatBytes [y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_1.f, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash]

/-- `PRF` of the SHA-2 sets of category 1. -/
theorem sha2_cat_1_prf_eq (h16 : p.n = 16) (s sk : Bytes p.n)
    (a : SLHDSA.Adrs) :
    hashers.sha2_cat_1.prf N (encodeBytes hn s).to_slice (encodeBytes hn sk).to_slice
      (encodeAdrs a) =
      ok (encodeBytes hn (byteArrayPrefixOrZero (sha256 (sha2Prefix256Key s (adrsc a) ++
        bytesToByteArray sk)) p.n)) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 48#usize) (Z := 48) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn sk).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix256Key s (adrsc a) ++ bytesToByteArray sk)
    (by simp [bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_1.prf, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]

/-- `H` of the SHA-2 sets of category 1. -/
theorem sha2_cat_1_h_eq (h16 : p.n = 16) (s : Bytes p.n) (a : SLHDSA.Adrs)
    (x y : Bytes p.n) :
    hashers.sha2_cat_1.h N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn x).to_slice
      (encodeBytes hn y).to_slice =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) [x, y])) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 48#usize) (Z := 48) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 2#usize [(encodeBytes hn x).to_slice, (encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix256Key s (adrsc a) ++ concatBytes [x, y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_1.h, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash, h16]

/-- `T_l` of the SHA-2 sets of category 1. -/
theorem sha2_cat_1_t_l_eq (h16 : p.n = 16) {X : Std.Usize} {m : ℕ} (hX : X.val = m)
    (hm32 : m < 2 ^ 32) (s : Bytes p.n) (a : SLHDSA.Adrs) (ys : Vector (Bytes p.n) m) :
    hashers.sha2_cat_1.t_l (encodeBytes hn s).to_slice (encodeAdrs a)
      (encodeNodes (encodeBytes hn) hX ys) =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) ys.toList)) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 48#usize) (Z := 48) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Array.Insts.CoreConvertAsRefSlice Std.U8 N)
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (encodeNodes (encodeBytes hn) hX ys).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_array _)
    (sha2Prefix256Key s (adrsc a) ++ concatBytes ys.toList)
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero,
        encodeNodes, List.flatMap_map])
    (by
      have : m * p.n ≤ m * 32 := Nat.mul_le_mul_left _ (by omega)
      simp [Array.to_slice, toBytes, hz, sum_length_encodeNodes]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_1.t_l, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash, h16]

/-- `F` of the SHA-2 sets of categories 3 and 5. -/
theorem sha2_cat_3_5_f_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) (s : Bytes p.n) (a : SLHDSA.Adrs)
    (y : Bytes p.n) :
    hashers.sha2_cat_3_5.f N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn y).to_slice
      =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) [y])) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 40#usize) (Z := 40) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix256Key s (adrsc a) ++ concatBytes [y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_3_5.f, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash]

/-- `PRF` of the SHA-2 sets of categories 3 and 5. -/
theorem sha2_cat_3_5_prf_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) (s sk : Bytes p.n)
    (a : SLHDSA.Adrs) :
    hashers.sha2_cat_3_5.prf N (encodeBytes hn s).to_slice (encodeBytes hn sk).to_slice
      (encodeAdrs a) =
      ok (encodeBytes hn (byteArrayPrefixOrZero (sha256 (sha2Prefix256Key s (adrsc a) ++
        bytesToByteArray sk)) p.n)) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 40#usize) (Z := 40) rfl (by omega) (64 - p.n) (by omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn sk).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix256Key s (adrsc a) ++ bytesToByteArray sk)
    (by simp [bytesToByteArray, Vector.toList, sha2Prefix256Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_3_5.prf, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (64#usize : Std.Usize) = usz 64 from eq_usz rfl,
    usize_sub_eq hn 64 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]

/-- `H` of the SHA-2 sets of categories 3 and 5. -/
theorem sha2_cat_3_5_h_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) (s : Bytes p.n)
    (a : SLHDSA.Adrs) (x y : Bytes p.n) :
    hashers.sha2_cat_3_5.h N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn x).to_slice
      (encodeBytes hn y).to_slice =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) [x, y])) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 104#usize) (Z := 104) rfl (by omega) (128 - p.n) (by
    omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_512_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (Array.make 2#usize [(encodeBytes hn x).to_slice, (encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (sha2Prefix512Key s (adrsc a) ++ concatBytes [x, y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix512Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero])
    (by simp [Array.to_slice, toBytes, hz]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_3_5.h, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (128#usize : Std.Usize) = usz 128 from eq_usz rfl,
    usize_sub_eq hn 128 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash, show p.n ≠ 16 by omega]

/-- `T_l` of the SHA-2 sets of categories 3 and 5, on more than one node. -/
theorem sha2_cat_3_5_t_l_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) {X : Std.Usize} {m : ℕ}
    (hX : X.val = m) (hm : m ≠ 1) (hm32 : m < 2 ^ 32) (s : Bytes p.n) (a : SLHDSA.Adrs)
    (ys : Vector (Bytes p.n) m) :
    hashers.sha2_cat_3_5.t_l (encodeBytes hn s).to_slice (encodeAdrs a)
      (encodeNodes (encodeBytes hn) hX ys) =
      ok (encodeBytes hn (sha2Thash p s (adrsc a) ys.toList)) := by
  obtain ⟨z, hz, hze⟩ := zeros_slice (Zs := 104#usize) (Z := 104) rfl (by omega) (128 - p.n) (by
    omega)
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_512_eq (Array.Insts.CoreConvertAsRefSlice Std.U8 N)
    (Array.make 3#usize [(encodeBytes hn s).to_slice, z, (encodeAdrsc a).to_slice]).to_slice
    (encodeNodes (encodeBytes hn) hX ys).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_array _)
    (sha2Prefix512Key s (adrsc a) ++ concatBytes ys.toList)
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, sha2Prefix512Key, adrsc,
      zeroByteArray, Array.to_slice, hz, encodeAdrsc, toBytes_ofBytes, toBytes_replicate_zero,
        encodeNodes, List.flatMap_map])
    (by
      have : m * p.n ≤ m * 32 := Nat.mul_le_mul_left _ (by omega)
      simp [Array.to_slice, toBytes, hz, sum_length_encodeNodes]; omega)
    (n := p.n) (by simp [hn]) (by simp; omega)
  simp only [hashers.sha2_cat_3_5.t_l, bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, show (128#usize : Std.Usize) = usz 128 from eq_usz rfl,
    usize_sub_eq hn 128 (by omega) (by omega), hze, to_22_bytes_eq, ho]
  rw [from_slice_eq hn _ o _ hov]
  simp [sha2Thash, show p.n ≠ 16 by omega, hm]


/-- **`PRF_msg` of the SHA-2 sets of category 1.** -/
theorem sha2_cat_1_prf_msg_eq (h16 : p.n = 16) (sk r : Bytes p.n) (m : Slice (Slice Std.U8))
    (hmsg : (messageBytes m).length < 2 ^ 59) :
    hashers.sha2_cat_1.prf_msg N (encodeBytes hn sk).to_slice (encodeBytes hn r).to_slice m =
      ok (encodeBytes hn (sha2PRFmsg sk r (messageBytes m))) := by
  have hk : (encodeBytes hn sk).to_slice.val.length ≤ 64 := by simp [Array.to_slice]; omega
  obtain ⟨t, ht, hte⟩ := array_index_range (Array.from (ofBytes (hmacSha256
    (sliceArray (encodeBytes hn sk).to_slice) (sliceArray (encodeBytes hn r).to_slice ++
      ⟨(messageBytes m).toArray⟩)).data.toList) (by simp [hmacSha256]) : Array Std.U8 32#usize)
    0#usize N (by simp) (by simp; omega)
  simp only [hashers.sha2_cat_1.prf_msg, sha2_cat_1_hmac_sha_256_eq (encodeBytes hn sk).to_slice
      (encodeBytes hn r).to_slice m hk (by simp [Array.to_slice]; omega), bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, hte]
  rw [copy_from_slice_eq _ _ _ (by simp [ht, Array.to_slice, hn]; omega)]
  simp only [bind_ok]
  rw [from_slice_eq hn _ t (sha2PRFmsg sk r (messageBytes m))]
  rw [ht, Array.from_val, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero,
    Nat.sub_zero, hn]
  simp only [sha2PRFmsg, h16, ite_true, sliceArray_encodeBytes]
  rw [toList_byteArrayPrefixOrZero_le _ (by simp; omega)]
  simp [ofBytes, List.map_take]
  omega

/-- **`PRF_msg` of the SHA-2 sets of categories 3 and 5.** -/
theorem sha2_cat_3_5_prf_msg_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) (sk r : Bytes p.n)
    (m : Slice (Slice Std.U8)) (hmsg : (messageBytes m).length < 2 ^ 59) :
    hashers.sha2_cat_3_5.prf_msg N (encodeBytes hn sk).to_slice (encodeBytes hn r).to_slice m =
      ok (encodeBytes hn (sha2PRFmsg sk r (messageBytes m))) := by
  have hk : (encodeBytes hn sk).to_slice.val.length ≤ 128 := by simp [Array.to_slice]; omega
  obtain ⟨t, ht, hte⟩ := array_index_range (Array.from (ofBytes (hmacSha512
    (sliceArray (encodeBytes hn sk).to_slice) (sliceArray (encodeBytes hn r).to_slice ++
      ⟨(messageBytes m).toArray⟩)).data.toList) (by simp [hmacSha512]) : Array Std.U8 64#usize)
    0#usize N (by simp) (by simp; omega)
  simp only [hashers.sha2_cat_3_5.prf_msg, sha2_cat_3_5_hmac_sha_512_eq (encodeBytes hn sk).to_slice
      (encodeBytes hn r).to_slice m hk (by simp [Array.to_slice]; omega), bind_ok, lift,
    Array.to_slice_mut, uncurry_apply_pair, hte]
  rw [copy_from_slice_eq _ _ _ (by simp [ht, Array.to_slice, hn]; omega)]
  simp only [bind_ok]
  rw [from_slice_eq hn _ t (sha2PRFmsg sk r (messageBytes m))]
  rw [ht, Array.from_val, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero,
    Nat.sub_zero, hn]
  simp only [sha2PRFmsg, show p.n ≠ 16 by omega, ite_false, sliceArray_encodeBytes]
  rw [toList_byteArrayPrefixOrZero_le _ (by simp; omega)]
  simp [ofBytes, List.map_take]


/-- **`H_msg` of the SHA-2 sets of category 1.** -/
theorem sha2_cat_1_h_msg_eq (h16 : p.n = 16) {M : Std.Usize} (hm : M.val = p.m)
    (hm' : p.m < 2 ^ 31) (r s root : Bytes p.n) (m : Slice (Slice Std.U8))
    (hmsg : (messageBytes m).length < 2 ^ 60) :
    ∃ d : Array Std.U8 M, d.val = ofBytes (sha2Hmsg p r s root (messageBytes m)).toList ∧
      hashers.sha2_cat_1.h_msg M (encodeBytes hn r).to_slice (encodeBytes hn s).to_slice
        (encodeBytes hn root).to_slice m = ok d := by
  obtain ⟨inner, hinner⟩ : ∃ x, x = sha256 (bytesToByteArray r ++ bytesToByteArray s ++
      bytesToByteArray root ++ ByteArray.mk (messageBytes m).toArray) := ⟨_, rfl⟩
  have hsz : inner.size = 32 := by rw [hinner]; simp
  obtain ⟨o, ho, hov⟩ := sha2_cat_1_sha2_256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn r).to_slice, (encodeBytes hn s).to_slice,
      (encodeBytes hn root).to_slice]).to_slice m
    (Array.repeat 32#usize 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray r ++ bytesToByteArray s ++ bytesToByteArray root ++
      ByteArray.mk (messageBytes m).toArray)
    (by simp [bytesToByteArray, Vector.toList, messageBytes, Array.to_slice])
    (by
      have := hmsg
      simp only [messageBytes, toBytes, List.length_flatMap, List.length_map] at this
      simp [Array.to_slice, toBytes]; omega) (n := 32)
    (by simp) (by simp)
  rw [← hinner, toList_byteArrayPrefixOrZero_le _ (by omega),
    List.take_of_length_le (by simp [hsz])] at hov
  have hdg : sliceArray (Array.from o.val (by simp [hov, hsz]) : Array Std.U8 32#usize).to_slice =
      inner := by
    apply ByteArray.ext
    simp [sliceArray, Array.to_slice, hov]
  obtain ⟨d, hd, hde⟩ := sha2_cat_1_mgf1_eq hm hm' (encodeBytes hn r).to_slice
    (encodeBytes hn s).to_slice (Array.from o.val (by simp [hov, hsz]))
    (by simp [Array.to_slice]; omega)
  refine ⟨d, ?_, ?_⟩
  · rw [hd, hdg, sliceArray_encodeBytes hn, sliceArray_encodeBytes hn]
    simp only [sha2Hmsg, h16, ite_true, ← hinner, mgf1Sha256]
    rw [toList_byteArrayPrefixOrZero_le _ (by rw [size_mgf1]),
      List.take_of_length_le (by simp [size_mgf1])]
  · have hfs : (Array.repeat 32#usize 0#u8).from_slice o =
        (Array.from o.val (by simp [hov, hsz]) : Array Std.U8 32#usize) := by
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by simp [hov, hsz]), Array.from_val]
    simp only [hashers.sha2_cat_1.h_msg, bind_ok, lift,
      Array.to_slice_mut, uncurry_apply_pair, ho, hfs]
    exact hde

/-- **`H_msg` of the SHA-2 sets of categories 3 and 5.** -/
theorem sha2_cat_3_5_h_msg_eq (h24 : 24 ≤ p.n) (h32 : p.n ≤ 32) {M : Std.Usize}
    (hm : M.val = p.m) (hm' : p.m < 2 ^ 31) (r s root : Bytes p.n) (m : Slice (Slice Std.U8))
    (hmsg : (messageBytes m).length < 2 ^ 60) :
    ∃ d : Array Std.U8 M, d.val = ofBytes (sha2Hmsg p r s root (messageBytes m)).toList ∧
      hashers.sha2_cat_3_5.h_msg M (encodeBytes hn r).to_slice (encodeBytes hn s).to_slice
        (encodeBytes hn root).to_slice m = ok d := by
  obtain ⟨inner, hinner⟩ : ∃ x, x = sha512 (bytesToByteArray r ++ bytesToByteArray s ++
      bytesToByteArray root ++ ByteArray.mk (messageBytes m).toArray) := ⟨_, rfl⟩
  have hsz : inner.size = 64 := by rw [hinner]; simp
  obtain ⟨o, ho, hov⟩ := sha2_cat_3_5_sha2_512_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn r).to_slice, (encodeBytes hn s).to_slice,
      (encodeBytes hn root).to_slice]).to_slice m
    (Array.repeat 64#usize 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray r ++ bytesToByteArray s ++ bytesToByteArray root ++
      ByteArray.mk (messageBytes m).toArray)
    (by simp [bytesToByteArray, Vector.toList, messageBytes, Array.to_slice])
    (by
      have := hmsg
      simp only [messageBytes, toBytes, List.length_flatMap, List.length_map] at this
      simp [Array.to_slice, toBytes]; omega) (n := 64)
    (by simp) (by simp)
  rw [← hinner, toList_byteArrayPrefixOrZero_le _ (by omega),
    List.take_of_length_le (by simp [hsz])] at hov
  have hdg : sliceArray (Array.from o.val (by simp [hov, hsz]) : Array Std.U8 64#usize).to_slice =
      inner := by
    apply ByteArray.ext
    simp [sliceArray, Array.to_slice, hov]
  obtain ⟨d, hd, hde⟩ := sha2_cat_3_5_mgf1_eq hm hm' (encodeBytes hn r).to_slice
    (encodeBytes hn s).to_slice (Array.from o.val (by simp [hov, hsz]))
    (by simp [Array.to_slice]; omega)
  refine ⟨d, ?_, ?_⟩
  · rw [hd, hdg, sliceArray_encodeBytes hn, sliceArray_encodeBytes hn]
    simp only [sha2Hmsg, show p.n ≠ 16 by omega, ite_false, ← hinner]
    rw [toList_byteArrayPrefixOrZero_le _ (by rw [size_mgf1Sha512]),
      List.take_of_length_le (by simp [size_mgf1Sha512])]
  · have hfs : (Array.repeat 64#usize 0#u8).from_slice o =
        (Array.from o.val (by simp [hov, hsz]) : Array Std.U8 64#usize) := by
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by simp [hov, hsz]), Array.from_val]
    simp only [hashers.sha2_cat_3_5.h_msg, bind_ok, lift,
      Array.to_slice_mut, uncurry_apply_pair, ho, hfs]
    exact hde

end Functions


/-- **The SHA-2 hash functions of `fips205` for category 1 compute VCVio's SHA-2 primitives**, for
an instance of `Hashers` whose functions are those of `hashers::sha2_cat_1`. -/
def sha2Cat1Refines {T : Type} {K LEN M N : Std.Usize} (inst : hashers.Hashers T K LEN M N)
    (hs : T) {p : Params} (hn : N.val = p.n) (hm : M.val = p.m) (h16 : p.n = 16)
    (hm' : p.m < 2 ^ 31) (hlen32 : p.len < 2 ^ 32) (hk32 : p.k < 2 ^ 32)
    (hf : ∀ s a y, inst.f hs s a y = hashers.sha2_cat_1.f N s a y)
    (hh : ∀ s a x y, inst.h hs s a x y = hashers.sha2_cat_1.h N s a x y)
    (hl : ∀ s a ys, inst.t_l hs s a ys = hashers.sha2_cat_1.t_l s a ys)
    (hk : ∀ s a ys, inst.t_len hs s a ys = hashers.sha2_cat_1.t_l s a ys)
    (hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.sha2_cat_1.h_msg M r s root m) :
    Refines inst hs (sha2Primitives p) where
  node := encodeBytes hn
  seed := encodeBytes hn
  node_val y := encodeBytes_val hn y
  f_eq s a y ha := ((hf _ _ _).trans (sha2_cat_1_f_eq hn h16 s a y)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) [y]))
    rw [sha2AdrsKey_eq_adrsc ha])
  h_eq s a x y ha := ((hh _ _ _ _).trans (sha2_cat_1_h_eq hn h16 s a x y)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) [x, y]))
    rw [sha2AdrsKey_eq_adrsc ha])
  t_l_eq s a h ys ha := ((hl _ _ _).trans (sha2_cat_1_t_l_eq hn h16 h hlen32 s a ys)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) ys.toList))
    rw [sha2AdrsKey_eq_adrsc ha]
    rfl)
  t_len_eq s a h ys ha := ((hk _ _ _).trans (sha2_cat_1_t_l_eq hn h16 h hk32 s a ys)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) ys.toList))
    rw [sha2AdrsKey_eq_adrsc ha]
    rfl)
  msgOk n := n < 2 ^ 59
  msgOk_mono _ _ hab hb := lt_of_le_of_lt hab hb
  msgOk_small := by decide
  h_msg_eq r s root m hmsg' := by
    simp only [hmsg]
    exact sha2_cat_1_h_msg_eq hn h16 hm hm' r s root m (by omega)

/-- **The SHA-2 hash functions of `fips205` for categories 3 and 5 compute VCVio's SHA-2
primitives**, for an instance of `Hashers` whose functions are those of `hashers::sha2_cat_3_5`.
`T_l` of the code hashes with SHA-512 on every list, so the lists have more than one node. -/
def sha2Cat35Refines {T : Type} {K LEN M N : Std.Usize} (inst : hashers.Hashers T K LEN M N)
    (hs : T) {p : Params} (hn : N.val = p.n) (hm : M.val = p.m) (h24 : 24 ≤ p.n)
    (h32 : p.n ≤ 32) (hm' : p.m < 2 ^ 31) (hlen : p.len ≠ 1) (hk1 : p.k ≠ 1)
    (hlen32 : p.len < 2 ^ 32) (hk32 : p.k < 2 ^ 32)
    (hf : ∀ s a y, inst.f hs s a y = hashers.sha2_cat_3_5.f N s a y)
    (hh : ∀ s a x y, inst.h hs s a x y = hashers.sha2_cat_3_5.h N s a x y)
    (hl : ∀ s a ys, inst.t_l hs s a ys = hashers.sha2_cat_3_5.t_l s a ys)
    (hk : ∀ s a ys, inst.t_len hs s a ys = hashers.sha2_cat_3_5.t_l s a ys)
    (hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.sha2_cat_3_5.h_msg M r s root m) :
    Refines inst hs (sha2Primitives p) where
  node := encodeBytes hn
  seed := encodeBytes hn
  node_val y := encodeBytes_val hn y
  f_eq s a y ha := ((hf _ _ _).trans (sha2_cat_3_5_f_eq hn h24 h32 s a y)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) [y]))
    rw [sha2AdrsKey_eq_adrsc ha])
  h_eq s a x y ha := ((hh _ _ _ _).trans (sha2_cat_3_5_h_eq hn h24 h32 s a x y)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) [x, y]))
    rw [sha2AdrsKey_eq_adrsc ha])
  t_l_eq s a h ys ha :=
    ((hl _ _ _).trans (sha2_cat_3_5_t_l_eq hn h24 h32 h hlen hlen32 s a ys)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) ys.toList))
    rw [sha2AdrsKey_eq_adrsc ha]
    rfl)
  t_len_eq s a h ys ha :=
    ((hk _ _ _).trans (sha2_cat_3_5_t_l_eq hn h24 h32 h hk1 hk32 s a ys)).trans (by
    show _ = ok (encodeBytes hn (sha2Thash p s (sha2AdrsKey a) ys.toList))
    rw [sha2AdrsKey_eq_adrsc ha]
    rfl)
  msgOk n := n < 2 ^ 59
  msgOk_mono _ _ hab hb := lt_of_le_of_lt hab hb
  msgOk_small := by decide
  h_msg_eq r s root m hmsg' := by
    simp only [hmsg]
    exact sha2_cat_3_5_h_msg_eq hn h24 h32 hm hm' r s root m (by omega)


/-- **The SHA-2 `PRF` and `PRF_msg` of `fips205` for category 1 compute VCVio's.** -/
def sha2Cat1RefinesSecret {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N}
    {hs : T} {p : Params} {hn : N.val = p.n} {hm : M.val = p.m} {h16 : p.n = 16}
    {hm' : p.m < 2 ^ 31} {hlen32 : p.len < 2 ^ 32} {hk32 : p.k < 2 ^ 32}
    {hf : ∀ s a y, inst.f hs s a y = hashers.sha2_cat_1.f N s a y}
    {hh : ∀ s a x y, inst.h hs s a x y = hashers.sha2_cat_1.h N s a x y}
    {hl : ∀ s a ys, inst.t_l hs s a ys = hashers.sha2_cat_1.t_l s a ys}
    {hk : ∀ s a ys, inst.t_len hs s a ys = hashers.sha2_cat_1.t_l s a ys}
    {hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.sha2_cat_1.h_msg M r s root m}
    (hprf : ∀ s sk a, inst.prf hs s sk a = hashers.sha2_cat_1.prf N s sk a)
    (hprfm : ∀ sk r m, inst.prf_msg hs sk r m = hashers.sha2_cat_1.prf_msg N sk r m) :
    RefinesSecret (sha2Cat1Refines inst hs hn hm h16 hm' hlen32 hk32 hf hh hl hk hmsg) where
  skSeed := encodeBytes hn
  skPrf := encodeBytes hn
  prf_eq s sk a ha := ((hprf _ _ _).trans (sha2_cat_1_prf_eq hn h16 s sk a)).trans (by
    show _ = ok (encodeBytes hn (checkedNodeOrZero (sha2PRFChecked s sk a)))
    rw [sha2PRF_eq s sk ha])
  prf_msg_eq sk r m hmsg' := (hprfm _ _ _).trans (sha2_cat_1_prf_msg_eq hn h16 sk r m hmsg')

/-- **The SHA-2 `PRF` and `PRF_msg` of `fips205` for categories 3 and 5 compute VCVio's.** -/
def sha2Cat35RefinesSecret {T : Type} {K LEN M N : Std.Usize}
    {inst : hashers.Hashers T K LEN M N} {hs : T} {p : Params} {hn : N.val = p.n}
    {hm : M.val = p.m} {h24 : 24 ≤ p.n} {h32 : p.n ≤ 32} {hm' : p.m < 2 ^ 31} {hlen : p.len ≠ 1}
    {hk1 : p.k ≠ 1} {hlen32 : p.len < 2 ^ 32} {hk32 : p.k < 2 ^ 32}
    {hf : ∀ s a y, inst.f hs s a y = hashers.sha2_cat_3_5.f N s a y}
    {hh : ∀ s a x y, inst.h hs s a x y = hashers.sha2_cat_3_5.h N s a x y}
    {hl : ∀ s a ys, inst.t_l hs s a ys = hashers.sha2_cat_3_5.t_l s a ys}
    {hk : ∀ s a ys, inst.t_len hs s a ys = hashers.sha2_cat_3_5.t_l s a ys}
    {hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.sha2_cat_3_5.h_msg M r s root m}
    (hprf : ∀ s sk a, inst.prf hs s sk a = hashers.sha2_cat_3_5.prf N s sk a)
    (hprfm : ∀ sk r m, inst.prf_msg hs sk r m = hashers.sha2_cat_3_5.prf_msg N sk r m) :
    RefinesSecret (sha2Cat35Refines inst hs hn hm h24 h32 hm' hlen hk1 hlen32 hk32 hf hh hl hk hmsg)
    where
  skSeed := encodeBytes hn
  skPrf := encodeBytes hn
  prf_eq s sk a ha := ((hprf _ _ _).trans (sha2_cat_3_5_prf_eq hn h24 h32 s sk a)).trans (by
    show _ = ok (encodeBytes hn (checkedNodeOrZero (sha2PRFChecked s sk a)))
    rw [sha2PRF_eq s sk ha])
  prf_msg_eq sk r m hmsg' :=
    (hprfm _ _ _).trans (sha2_cat_3_5_prf_msg_eq hn h24 h32 sk r m hmsg')

end Bridge.SlhDsa
