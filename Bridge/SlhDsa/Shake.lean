module

public import Bridge.Keccak.Xof
public import Bridge.SlhDsa.Hash
public import HashSig.SLHDSA.Concrete.FIPS
import ToMathlib.Data.ByteArray

/-!
# The SHAKE instantiation of the hash functions

`shakeRefines`: the functions of `fips205`'s module `hashers::shake` compute VCVio's
`shakePrimitives`. The crate hashes with the incremental SHAKE256 of `libcrux-sha3`, which
`Bridge.Keccak.Xof` proves equal to VCVio's SHAKE256; `shake256_eq` puts the two together for the
crate's helper `hashers::shake::shake256`, and the rest of this file shows that both sides hash the
same bytes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- A byte vector as an array of the translated code. -/
def encodeBytes {N : Std.Usize} {n : ℕ} (h : N.val = n) : Bytes n ≃ Array Std.U8 N where
  toFun v := Array.from (ofBytes v.toList) (by simp [h])
  invFun a := ⟨(toBytes a.val).toArray, by simp [h]⟩
  left_inv v := by
    apply Vector.toList_inj.mp
    simp [Vector.toList]
  right_inv a := by
    apply Aeneas.Std.Array.ext
    simp [Vector.toList]

/-- The bytes of `encodeBytes`. -/
@[simp] theorem encodeBytes_val {N : Std.Usize} {n : ℕ} (h : N.val = n) (v : Bytes n) :
    (encodeBytes h v).val = ofBytes v.toList := by
  simp [encodeBytes]

/-- Appending nodes one by one appends their bytes. -/
theorem toList_concatBytes {n : ℕ} (l : List (Bytes n)) :
    (concatBytes l).data.toList = l.flatMap (·.toList) := by
  suffices h : ∀ b : ByteArray, (l.foldl (fun out v => out ++ bytesToByteArray v) b).data.toList =
      b.data.toList ++ l.flatMap (·.toList) by simpa [concatBytes] using h ByteArray.empty
  induction l with
  | nil => simp
  | cons v l ih =>
    intro b
    rw [List.foldl_cons, ih, ByteArray.data_append, _root_.Array.toList_append,
      List.flatMap_cons, List.append_assoc]
    rfl

/-- The first `n` bytes of a digest of `n` bytes. -/
theorem toList_byteArrayPrefixOrZero {n : ℕ} (d : ByteArray) (h : d.size = n) :
    (byteArrayPrefixOrZero d n).toList = d.data.toList := by
  have hx : d.extract 0 n = d := by
    subst h
    exact ByteArray.extract_zero_size
  have hl : d.toList = d.data.toList := ByteArray.toList_eq_toList_data d
  have hlen : d.toList.length = n := by rw [hl]; exact h
  simp only [byteArrayPrefixOrZero, byteArrayPrefixChecked, hx, decodeExact, hlen, ↓reduceDIte]
  simpa [Vector.toList] using hl

/-- `as_ref` on slices. -/
theorem mapM_as_ref_slice (l : List (Slice Std.U8)) :
    l.mapM (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref =
      ok l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : (Shared0T.Insts.CoreConvertAsRef
      (Slice.Insts.CoreConvertAsRefSlice Std.U8)).as_ref x = ok x := rfl
    rw [List.mapM_cons, ih, hx]
    simp [pure]

/-- `as_ref` on arrays. -/
theorem mapM_as_ref_array {N : Std.Usize} (l : List (Array Std.U8 N)) :
    l.mapM (Array.Insts.CoreConvertAsRefSlice Std.U8 N).as_ref = ok (l.map Array.to_slice) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : (Array.Insts.CoreConvertAsRefSlice Std.U8 N).as_ref x = ok x.to_slice := rfl
    rw [List.mapM_cons, ih, hx]
    simp [pure]

open libcrux_sha3.portable.incremental.Shake256Xof in
/-- `hashers::shake::absorb` absorbs the parts in order. -/
theorem shake_absorb_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (x : libcrux_sha3.portable.incremental.Shake256Xof) (l : List UInt8)
    (h : Bridge.Keccak.ShakeAbsorbed x l) (parts : Slice T) (ps : List (Slice Std.U8))
    (hp : parts.val.mapM inst.as_ref = ok ps) :
    ∃ x', hashers.shake.absorb inst x parts = ok x' ∧
      Bridge.Keccak.ShakeAbsorbed x' (l ++ ps.flatMap fun s => toBytes s.val) := by
  induction hL : parts.val generalizing parts x l ps with
  | nil =>
    rw [hL, List.mapM_nil] at hp
    obtain rfl : ps = [] := (Result.ok_injective hp).symm
    refine ⟨x, ?_, by simpa using h⟩
    rw [hashers.shake.absorb]
    simp only [core.slice.Slice.split_first]
    split <;> simp_all
  | cons t L ih =>
    rw [hL, List.mapM_cons] at hp
    obtain ⟨s, ht, hp⟩ := exists_of_bind_eq_ok hp
    obtain ⟨ps', hr, hp⟩ := exists_of_bind_eq_ok hp
    obtain rfl : ps = s :: ps' := (Result.ok_injective hp).symm
    obtain ⟨x1, h1, ha1⟩ := Bridge.Keccak.shake256Xof_absorb_eq x l h s
    have hmax : L.length ≤ Std.Usize.max := by
      have := parts.property; rw [hL, List.length_cons] at this; omega
    obtain ⟨x2, h2, ha2⟩ := ih x1 _ ha1 (Slice.from L hmax) ps' (by simpa using hr)
      (by simp)
    refine ⟨x2, ?_, ?_⟩
    · have hsplit : core.slice.Slice.split_first parts = ok (some (t, Slice.from L hmax)) := by
        unfold core.slice.Slice.split_first
        split
        · simp_all
        · rename_i heq
          rw [hL] at heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          rfl
      rw [hashers.shake.absorb, hsplit]
      simp only [bind_ok]
      show Std.bind (inst.as_ref t) (fun s => Std.bind
        (Insts.Libcrux_sha3PortableIncrementalXof136.absorb x s) fun hasher1 =>
        hashers.shake.absorb inst hasher1 (Slice.from L hmax)) = ok x2
      rw [ht, bind_ok, h1, bind_ok]
      exact h2
    · simpa [List.append_assoc, toBytes] using ha2

/-- The call into `libcrux-sha3`: SHAKE256 of the bytes of `head` and then those of `tail`. -/
theorem shake256_eq {T : Type} (inst : core.convert.AsRef T (Slice Std.U8))
    (head : Slice (Slice Std.U8)) (tail : Slice T) (out : Slice Std.U8)
    (tail' : List (Slice Std.U8)) (ht : tail.val.mapM inst.as_ref = ok tail') (input : ByteArray)
    (hi : input.data.toList = (head.val ++ tail').flatMap fun s => toBytes s.val) {n : ℕ}
    (hn : out.val.length = n) :
    ∃ o : Slice Std.U8, hashers.shake.shake256 inst head tail out = ok o ∧ o.val = ofBytes
      (byteArrayPrefixOrZero (VCVio.Algorithms.Keccak.shake256 input n) n).toList := by
  subst hn
  obtain ⟨x0, h0, ha0⟩ := Bridge.Keccak.shake256Xof_new_eq
  obtain ⟨x1, h1, ha1⟩ := shake_absorb_eq _ x0 [] ha0 head head.val (mapM_as_ref_slice _)
  obtain ⟨x2, h2, ha2⟩ := shake_absorb_eq inst x1 _ ha1 tail tail' ht
  obtain ⟨x3, x4, o, h3, h4, hov⟩ := Bridge.Keccak.shake256Xof_finish_eq x2 _ ha2
    (Array.to_slice (Std.Array.empty Std.U8)) (by simp [Std.Array.empty, Array.to_slice]) out
  refine ⟨o, ?_, ?_⟩
  · simp only [hashers.shake.shake256, h0, h1, h2, bind_ok, lift, h3, h4, uncurry_apply_pair]
  · have hin : (⟨(([] ++ head.val.flatMap (fun s : Slice Std.U8 => toBytes s.val)) ++
        tail'.flatMap (fun s : Slice Std.U8 => toBytes s.val)).toArray⟩ : ByteArray) = input := by
      apply ByteArray.ext
      apply _root_.Array.toList_inj.mp
      rw [hi, List.flatMap_append]
      simp
    rw [hin] at hov
    rw [toList_byteArrayPrefixOrZero _ (VCVio.Algorithms.Keccak.shake256_size _ _), ← hov,
      toByteArray_eq]
    simp

/-- Writing a slice of the right length over a whole array. -/
theorem from_slice_eq {N : Std.Usize} {n : ℕ} (h : N.val = n) (a : Array Std.U8 N)
    (o : Slice Std.U8) (v : Bytes n) (ho : o.val = ofBytes v.toList) :
    a.from_slice o = encodeBytes h v := by
  apply Aeneas.Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [ho, h]), ho, encodeBytes_val]

section Functions

variable {p : Params} {N : Std.Usize} (hn : N.val = p.n)
include hn

/-- `F` with SHAKE256. -/
theorem shake_f_eq (s : Bytes p.n) (a : SLHDSA.Adrs) (y : Bytes p.n) :
    hashers.shake.f N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn y).to_slice =
      ok (encodeBytes hn (shakeThash p s a.toVector [y])) := by
  obtain ⟨r, hr, h32⟩ := to_32_bytes_eq a
  obtain ⟨o, ho, hov⟩ := shake256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(encodeBytes hn s).to_slice, r.to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray s ++ shakeAddressKey a.toVector ++ concatBytes [y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, shakeAddressKey, Adrs.toVector, hr,
      Array.to_slice]) (n := p.n) (by simp [hn])
  simp only [hashers.shake.f, h32, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hn _ o _ hov]
  rfl

/-- `H` with SHAKE256. -/
theorem shake_h_eq (s : Bytes p.n) (a : SLHDSA.Adrs) (x y : Bytes p.n) :
    hashers.shake.h N (encodeBytes hn s).to_slice (encodeAdrs a) (encodeBytes hn x).to_slice
      (encodeBytes hn y).to_slice = ok (encodeBytes hn (shakeThash p s a.toVector [x, y])) := by
  obtain ⟨r, hr, h32⟩ := to_32_bytes_eq a
  obtain ⟨o, ho, hov⟩ := shake256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(encodeBytes hn s).to_slice, r.to_slice]).to_slice
    (Array.make 2#usize [(encodeBytes hn x).to_slice, (encodeBytes hn y).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray s ++ shakeAddressKey a.toVector ++ concatBytes [x, y])
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, shakeAddressKey, Adrs.toVector, hr,
      Array.to_slice]) (n := p.n) (by simp [hn])
  simp only [hashers.shake.h, h32, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hn _ o _ hov]
  rfl

/-- `T_l` with SHAKE256. -/
theorem shake_t_l_eq {X : Std.Usize} {m : ℕ} (hX : X.val = m) (s : Bytes p.n) (a : SLHDSA.Adrs)
    (ys : Vector (Bytes p.n) m) :
    hashers.shake.t_l (encodeBytes hn s).to_slice (encodeAdrs a)
      (encodeNodes (encodeBytes hn) hX ys) =
      ok (encodeBytes hn (shakeThash p s a.toVector ys.toList)) := by
  obtain ⟨r, hr, h32⟩ := to_32_bytes_eq a
  obtain ⟨o, ho, hov⟩ := shake256_eq (Array.Insts.CoreConvertAsRefSlice Std.U8 N)
    (Array.make 2#usize [(encodeBytes hn s).to_slice, r.to_slice]).to_slice
    (encodeNodes (encodeBytes hn) hX ys).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_array _)
    (bytesToByteArray s ++ shakeAddressKey a.toVector ++ concatBytes ys.toList)
    (by simp [toList_concatBytes, bytesToByteArray, Vector.toList, shakeAddressKey, Adrs.toVector, hr,
      Array.to_slice, encodeNodes, List.flatMap_map]) (n := p.n) (by simp [hn])
  simp only [hashers.shake.t_l, h32, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hn _ o _ hov]
  rfl

/-- `H_msg` with SHAKE256. -/
theorem shake_h_msg_eq {M : Std.Usize} (hm : M.val = p.m) (r s root : Bytes p.n)
    (m : Slice (Slice Std.U8)) :
    hashers.shake.h_msg M (encodeBytes hn r).to_slice (encodeBytes hn s).to_slice
      (encodeBytes hn root).to_slice m =
      ok (encodeBytes hm (shakeHmsg p r s root (messageBytes m))) := by
  obtain ⟨o, ho, hov⟩ := shake256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 3#usize [(encodeBytes hn r).to_slice, (encodeBytes hn s).to_slice,
      (encodeBytes hn root).to_slice]).to_slice m
    (Array.repeat M 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray r ++ bytesToByteArray s ++ bytesToByteArray root ++
      ByteArray.mk (messageBytes m).toArray)
    (by simp [bytesToByteArray, Vector.toList, messageBytes, Array.to_slice]) (n := p.m) (by simp [hm])
  simp only [hashers.shake.h_msg, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hm _ o _ hov]
  rfl

end Functions

/-- **The SHAKE hash functions of `fips205` compute VCVio's SHAKE primitives**, for an instance of
`Hashers` whose functions are those of `hashers::shake`. -/
def shakeRefines {T : Type} {K LEN M N : Std.Usize} (inst : hashers.Hashers T K LEN M N) (hs : T)
    {p : Params} (hn : N.val = p.n) (hm : M.val = p.m)
    (hf : ∀ s a y, inst.f hs s a y = hashers.shake.f N s a y)
    (hh : ∀ s a x y, inst.h hs s a x y = hashers.shake.h N s a x y)
    (hl : ∀ s a ys, inst.t_l hs s a ys = hashers.shake.t_l s a ys)
    (hk : ∀ s a ys, inst.t_len hs s a ys = hashers.shake.t_l s a ys)
    (hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.shake.h_msg M r s root m) :
    Refines inst hs (shakePrimitives p) where
  node := encodeBytes hn
  seed := encodeBytes hn
  node_val y := encodeBytes_val hn y
  f_eq s a y _ := (hf _ _ _).trans (shake_f_eq hn s a y)
  h_eq s a x y _ := (hh _ _ _ _).trans (shake_h_eq hn s a x y)
  t_l_eq s a h ys _ := (hl _ _ _).trans (shake_t_l_eq hn h s a ys)
  t_len_eq s a h ys _ := (hk _ _ _).trans (shake_t_l_eq hn h s a ys)
  msgOk _ := True
  msgOk_mono _ _ _ _ := trivial
  msgOk_small := trivial
  h_msg_eq r s root m _ :=
    ⟨encodeBytes hm (shakeHmsg p r s root (messageBytes m)), encodeBytes_val hm _,
      (hmsg _ _ _ _).trans (shake_h_msg_eq hn hm r s root m)⟩

end Bridge.SlhDsa
