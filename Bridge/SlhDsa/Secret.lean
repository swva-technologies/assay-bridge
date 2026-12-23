module

public import Bridge.SlhDsa.Shake

/-!
# The functions with a secret key

`Refines` covers the public hash functions, which verification needs. Key generation and signing
also derive secret values with `PRF` and the randomizer with `PRF_msg`. `RefinesSecret` adds these
two, with the encodings of `SK.seed` and `SK.prf`; `shakeRefinesSecret` is the SHAKE instance.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The functions `prf` and `prf_msg` of `inst` compute those of the model, with the nodes and
public seeds encoded as in `R`. -/
structure RefinesSecret {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N}
    {hs : T} {p : Params} {prims : Primitives p} (R : Refines inst hs prims) where
  /-- The encoding of `SK.seed`. -/
  skSeed : prims.SkSeed ≃ Array Std.U8 N
  /-- The encoding of `SK.prf`. -/
  skPrf : prims.SkPrf ≃ Array Std.U8 N
  /-- `PRF`. -/
  prf_eq : ∀ s sk a, InDomain a →
    inst.prf hs (R.seed s).to_slice (skSeed sk).to_slice (encodeAdrs a) =
      ok (R.node (prims.PRF s sk a))
  /-- `PRF_msg`. -/
  prf_msg_eq : ∀ sk r m, R.msgOk (messageBytes m).length →
    inst.prf_msg hs (skPrf sk).to_slice (R.node r).to_slice m =
      ok (R.node (prims.PRFmsg sk r (messageBytes m)))

section Functions

variable {n : ℕ} {N : Std.Usize} (hn : N.val = n)
include hn

/-- `PRF` with SHAKE256. -/
theorem shake_prf_eq (s sk : Bytes n) (a : SLHDSA.Adrs) :
    hashers.shake.prf N (encodeBytes hn s).to_slice (encodeBytes hn sk).to_slice (encodeAdrs a) =
      ok (encodeBytes hn (shakePRF s sk a)) := by
  obtain ⟨r, hr, h32⟩ := to_32_bytes_eq a
  obtain ⟨o, ho, hov⟩ := shake256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(encodeBytes hn s).to_slice, r.to_slice]).to_slice
    (Array.make 1#usize [(encodeBytes hn sk).to_slice]).to_slice
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray s ++ shakeAddressKey a.toVector ++ bytesToByteArray sk)
    (by simp [bytesToByteArray, Vector.toList, shakeAddressKey, Adrs.toVector, hr,
      Array.to_slice]) (n := n) (by simp [hn])
  simp only [hashers.shake.prf, h32, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hn _ o _ hov]
  rfl

/-- `PRF_msg` with SHAKE256. -/
theorem shake_prf_msg_eq (sk r : Bytes n) (m : Slice (Slice Std.U8)) :
    hashers.shake.prf_msg N (encodeBytes hn sk).to_slice (encodeBytes hn r).to_slice m =
      ok (encodeBytes hn (shakePRFmsg sk r (messageBytes m))) := by
  obtain ⟨o, ho, hov⟩ := shake256_eq (Shared0T.Insts.CoreConvertAsRef
    (Slice.Insts.CoreConvertAsRefSlice Std.U8))
    (Array.make 2#usize [(encodeBytes hn sk).to_slice, (encodeBytes hn r).to_slice]).to_slice m
    (Array.repeat N 0#u8).to_slice _ (mapM_as_ref_slice _)
    (bytesToByteArray sk ++ bytesToByteArray r ++ ByteArray.mk (messageBytes m).toArray)
    (by simp [bytesToByteArray, Vector.toList, messageBytes, Array.to_slice]) (n := n)
    (by simp [hn])
  simp only [hashers.shake.prf_msg, bind_ok, lift, Array.to_slice_mut, uncurry_apply_pair, ho]
  rw [from_slice_eq hn _ o _ hov]
  rfl

end Functions

/-- **The secret SHAKE functions of `fips205` compute VCVio's**, for an instance of `Hashers`
whose functions are those of `hashers::shake`. -/
def shakeRefinesSecret {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N}
    {hs : T} {p : Params} {hn : N.val = p.n} {hm : M.val = p.m}
    {hf : ∀ s a y, inst.f hs s a y = hashers.shake.f N s a y}
    {hh : ∀ s a x y, inst.h hs s a x y = hashers.shake.h N s a x y}
    {hl : ∀ s a ys, inst.t_l hs s a ys = hashers.shake.t_l s a ys}
    {hk : ∀ s a ys, inst.t_len hs s a ys = hashers.shake.t_l s a ys}
    {hmsg : ∀ r s root m, inst.h_msg hs r s root m = hashers.shake.h_msg M r s root m}
    (hprf : ∀ s sk a, inst.prf hs s sk a = hashers.shake.prf N s sk a)
    (hprfm : ∀ sk r m, inst.prf_msg hs sk r m = hashers.shake.prf_msg N sk r m) :
    RefinesSecret (shakeRefines inst hs hn hm hf hh hl hk hmsg) where
  skSeed := encodeBytes hn
  skPrf := encodeBytes hn
  prf_eq s sk a _ := (hprf _ _ _).trans (shake_prf_eq hn s sk a)
  prf_msg_eq sk r m _ := (hprfm _ _ _).trans (shake_prf_msg_eq hn sk r m)

end Bridge.SlhDsa
