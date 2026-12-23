module

public import Bridge.SlhDsa.Digest
public import Bridge.SlhDsa.Parse

/-!
# Verification on structured inputs

`slh::slh_verify_internal` is FIPS 205's `slh_verify_internal` (Algorithm 20), for every hash
family that satisfies `Refines` and every parameter set within `Sizes`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {A D H HP K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {vp : ValidatedParams} {prims : Primitives vp.params}

/-- `types::FORS_TREE`. -/
theorem fors_tree_eq : types.FORS_TREE = u32 AddrType.forsTree.toCode := by
  unfold types.FORS_TREE; exact eq_u32 rfl

/-- The FORS address of a digest is in the domain. -/
theorem inDomain_forsAdrs (hp : vp.params.hp ≤ 24) (ht : vp.params.h - vp.params.hp ≤ 64)
    (parts : DigestParts vp.params) : InDomain parts.forsAdrs := by
  have htree : parts.idxTree.val < 2 ^ 64 :=
    parts.idxTree.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) ht)
  have hleaf : parts.idxLeaf.val < 2 ^ 24 :=
    parts.idxLeaf.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hp)
  refine ⟨?_, by simp, by simpa using htree⟩
  simp only [DigestParts.forsAdrs, Adrs.setTreeAddress, Adrs.setTypeAndClear,
    Adrs.setKeyPairAddress, Adrs.zero, Adrs.isCanonical, Adrs.Fits, AddrType.ofCode,
    AddrType.toCode]
  norm_num at htree hleaf ⊢
  omega

/-- A public key of the model as one of the code. -/
def encodePk (R : Refines inst hs prims) (pk : PublicKeyCore prims.core) : types.SlhPublicKey N where
  pk_seed := R.seed pk.pkSeed
  pk_root := R.node pk.pkRoot

/-- **`slh_verify_internal` is FIPS 205's Algorithm 20.** -/
theorem slh_verify_internal_eq [DecidableEq prims.Y] (R : Refines inst hs prims)
    (S : Sizes vp.params A D H HP K LEN M N) (m : Slice (Slice Std.U8))
    (sig : GeneralScheme.SignatureCore vp prims.core) (pk : PublicKeyCore prims.core)
    (hmsg : R.msgOk (messageBytes m).length) :
    slh.slh_verify_internal H inst hs m
        (encodeSig R.node S.a_val S.d_val S.hp_val S.k_val S.len_val sig) (encodePk R pk) =
      ok (GeneralScheme.verifyInternal vp prims (messageBytes m) sig pk) := by
  have hh := S.h_lt
  have hd := S.d_le
  have hhp := S.hp_le
  obtain ⟨dg, hdg, hhash⟩ := R.h_msg_eq sig.randomness pk.pkSeed pk.pkRoot m hmsg
  set digest := prims.Hmsg sig.randomness pk.pkSeed pk.pkRoot (messageBytes m) with hdigest
  obtain ⟨md, tb, lb, t, l, hmdl, hmd, hmdi, htbi, hlbi, ht, htree, hl, hleaf⟩ :=
    digest_parts_eq S dg digest hdg
  set parts := splitDigest vp.params digest with hparts
  have hdom : InDomain parts.forsAdrs := inDomain_forsAdrs hhp S.tree_le parts
  have hllt : parts.idxLeaf.val < 2 ^ 32 :=
    parts.idxLeaf.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htlt : parts.idxTree.val < 256 ^ 8 := hdom.tree
  have hfors := fors_pk_from_sig_eq R S.a_val S.k_val S.valid.a_pos S.a_le S.k_le pk.pkSeed
    parts.forsAdrs hdom rfl sig.fors md hmdl
  have hht := ht_verify_eq R S pk.pkSeed pk.pkRoot parts
    (forsPkFromSig prims sig.fors parts.md.toList pk.pkSeed parts.forsAdrs) sig.hypertree
  have hka := S.k_mul_a_le
  have hdb : vp.params.digestBytes = (vp.params.k * vp.params.a + 7) / 8 := rfl
  have htb := S.treeIdxBytes_le
  have hlb := S.leafIdxBytes_le
  have hadd₁ := usz_add_ok (a := vp.params.digestBytes) (b := vp.params.treeIdxBytes) (by omega)
  have hadd₂ := usz_add_ok (a := vp.params.digestBytes + vp.params.treeIdxBytes)
    (b := vp.params.leafIdxBytes) (by omega)
  have hadr : ((Adrs.zero.setTreeAddress parts.idxTree.val).setTypeAndClear
    .forsTree).setKeyPairAddress parts.idxLeaf.val = parts.forsAdrs := rfl
  rw [hmd] at hfors
  simp only [slh.slh_verify_internal, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.h_val (show vp.params.h < 2 ^ 32 by omega), bind_ok, core.result.Result.unwrap,
    default_adrs_eq, lift, encodeSig, encodePk, hhash]
  simp only [bind_ok, S.usz_k_mul_a, S.digestBytes_eq, S.usz_h_div_d, S.usz_h_sub_hp, S.treeIdxBytes_eq, S.usz_eight_mul_d,
    S.leafIdxBytes_eq, hadd₁, hadd₂, hmdi, htbi, hlbi, S.u32_h_div_d, S.u32_h_sub_hp, S.u32_treeIdxBytes_eq,
    S.u32_eight_mul_d, S.u32_leafIdxBytes_eq, S.sub_tree_bits_eq, S.tree_mask_eq,
    S.sub_leaf_bits_eq, S.leaf_mask_eq, ht, hl, htree, hleaf,
    set_tree_address_eq Adrs.zero _ (by norm_num [Adrs.zero]) htlt, fors_tree_eq,
    set_type_and_clear_eq, try_from_u64 hllt, set_key_pair_address_eq, hadr, hfors, hht]
  rw [GeneralScheme.verifyInternal_eq]

end Bridge.SlhDsa
