module

public import Bridge.SlhDsa.Parse
public import HashSig.SLHDSA.GeneralScheme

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
    (sig : GeneralScheme.SignatureCore vp prims.core) (pk : PublicKeyCore prims.core) :
    slh.slh_verify_internal H inst hs m
        (encodeSig R.node S.a_val S.d_val S.hp_val S.k_val S.len_val sig) (encodePk R pk) =
      ok (GeneralScheme.verifyInternal vp prims (messageBytes m) sig pk) := by
  have hv := S.valid
  have hd := S.d_le
  have hd0 := hv.d_pos
  have hhp := S.hp_le
  have hhp0 := hv.hp_pos
  have ha := S.a_le
  have hk := S.k_le
  have htl := S.tree_le
  have htp := S.tree_pos
  have hh : vp.params.h < 100 := by omega
  have hka : vp.params.k * vp.params.a ≤ 64 * 24 := Nat.mul_le_mul hk ha
  have hdiv : vp.params.h / vp.params.d = vp.params.hp := by rw [hv.h_eq_layers, Nat.mul_div_cancel_left _ hd0]
  obtain ⟨dg, hdg, hhash⟩ := R.h_msg_eq sig.randomness pk.pkSeed pk.pkRoot m
  set digest := prims.Hmsg sig.randomness pk.pkSeed pk.pkRoot (messageBytes m) with hdigest
  set parts := splitDigest vp.params digest with hparts
  have hM : M.val = vp.params.digestBytes + vp.params.treeIdxBytes + vp.params.leafIdxBytes := S.m_val
  have hdb : vp.params.digestBytes = (vp.params.k * vp.params.a + 8 - 1) / 8 := rfl
  have htb : vp.params.treeIdxBytes = (vp.params.h - vp.params.hp + 8 - 1) / 8 := rfl
  have hlb : vp.params.leafIdxBytes = (vp.params.h + 8 * vp.params.d - 1) / (8 * vp.params.d) := rfl
  have hlb' : vp.params.leafIdxBytes < 2 ^ 32 := by
    rw [hlb]; exact (Nat.div_le_self _ _).trans_lt (by omega)
  have hdl : dg.val.length = M.val := by simp
  -- The three parts of the digest.
  have hv1 : (usz vp.params.digestBytes).val = vp.params.digestBytes := usz_val (by omega)
  have hv2 : (usz (vp.params.digestBytes + vp.params.treeIdxBytes)).val = vp.params.digestBytes + vp.params.treeIdxBytes :=
    usz_val (by omega)
  have hv3 : (usz (vp.params.digestBytes + vp.params.treeIdxBytes + vp.params.leafIdxBytes)).val =
      vp.params.digestBytes + vp.params.treeIdxBytes + vp.params.leafIdxBytes := by
    apply usz_val
    have : (vp.params.h + 8 * vp.params.d - 1) / (8 * vp.params.d) ≤ vp.params.h + 8 * vp.params.d - 1 := Nat.div_le_self _ _
    omega
  obtain ⟨md, hmd, hmdi⟩ := array_index_range dg 0#usize (usz vp.params.digestBytes) (by simp) (by omega)
  obtain ⟨tb, htbv, htbi⟩ := array_index_range dg (usz vp.params.digestBytes)
    (usz (vp.params.digestBytes + vp.params.treeIdxBytes)) (by omega) (by omega)
  obtain ⟨lb, hlbv, hlbi⟩ := array_index_range dg (usz (vp.params.digestBytes + vp.params.treeIdxBytes))
    (usz (vp.params.digestBytes + vp.params.treeIdxBytes + vp.params.leafIdxBytes)) (by omega) (by omega)
  rw [hv1] at hmd
  rw [hv1, hv2, Nat.add_sub_cancel_left] at htbv
  rw [hv2, hv3, Nat.add_sub_cancel_left] at hlbv
  have hmd' : toBytes md.val = parts.md.toList := by
    rw [hparts, splitDigest_md_toList, hmd, hdg]
    simp [toBytes, ofBytes, ← List.map_take, Function.comp_def]
  have htree : toInt ((toBytes tb.val).take vp.params.treeIdxBytes) % 2 ^ (vp.params.h - vp.params.hp) =
      parts.idxTree.val := by
    rw [hparts, splitDigest_idxTree_val, htbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]
  have hleaf : toInt ((toBytes lb.val).take vp.params.leafIdxBytes) % 2 ^ vp.params.hp =
      parts.idxLeaf.val := by
    rw [hparts, splitDigest_idxLeaf_val, hlbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]
  have hint1 := to_int_eq tb vp.params.treeIdxBytes (by rw [htbv]; simp; omega) (by omega)
  have hint2 := to_int_eq lb vp.params.leafIdxBytes (by rw [hlbv]; simp; omega) hlb'
  have htlt : parts.idxTree.val < 256 ^ 8 :=
    parts.idxTree.isLt.trans_le ((Nat.pow_le_pow_right (by norm_num) htl).trans (by norm_num))
  have hllt : parts.idxLeaf.val < 2 ^ 32 :=
    parts.idxLeaf.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdom : InDomain parts.forsAdrs := inDomain_forsAdrs hhp htl parts
  have hfors := fors_pk_from_sig_eq R S.a_val S.k_val hv.a_pos ha hk pk.pkSeed parts.forsAdrs hdom
    rfl sig.fors md (by rw [hmd]; simp; omega)
  have hht := ht_verify_eq R S pk.pkSeed pk.pkRoot parts
    (forsPkFromSig prims sig.fors parts.md.toList pk.pkSeed parts.forsAdrs) sig.hypertree
  have hadr : ((Adrs.zero.setTreeAddress parts.idxTree.val).setTypeAndClear
    .forsTree).setKeyPairAddress parts.idxLeaf.val = parts.forsAdrs := rfl
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  have h8' : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  have hKA : Std.Usize.wrapping_mul K A = usz (vp.params.k * vp.params.a) := by
    rw [eq_usz S.k_val, eq_usz S.a_val, usz_mul]
  have hHD : (H / D : Result Std.Usize) = ok (usz vp.params.hp) := by
    rw [eq_usz S.h_val, eq_usz S.d_val, usz_div (by omega) (by omega) hd0.ne', hdiv]
  have hHhp : Std.Usize.wrapping_sub H (usz vp.params.hp) = usz (vp.params.h - vp.params.hp) := by
    rw [eq_usz S.h_val, usz_sub (by omega)]
  have h8D : Std.Usize.wrapping_mul (usz 8) D = usz (8 * vp.params.d) := by
    rw [eq_usz S.d_val, usz_mul]
  have hHceil : core.num.Usize.div_ceil H (usz (8 * vp.params.d)) =
      ok (usz vp.params.leafIdxBytes) := by
    rw [eq_usz S.h_val, usz_div_ceil (by omega) (by omega) (by omega), hlb]
  have h64 : (64#u32 : Std.U32) = u32 64 := eq_u32 rfl
  rw [hmd'] at hfors
  simp only [slh.slh_verify_internal, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.h_val (show vp.params.h < 2 ^ 32 by omega), bind_ok, core.result.Result.unwrap,
    default_adrs_eq, lift, encodeSig, encodePk, hhash]
  simp only [bind_ok, hKA, hHD, hHhp, h8D, u32_div (show vp.params.h < 2 ^ 32 by omega)
    (show vp.params.d < 2 ^ 32 by omega) hd0.ne', hdiv, h8, h8', h64,
    usz_div_ceil (show vp.params.k * vp.params.a < 2 ^ 32 by omega)
      (show 8 < 2 ^ 32 by norm_num) (by norm_num), ← hdb,
    usz_div_ceil (show vp.params.h - vp.params.hp < 2 ^ 32 by omega)
      (show 8 < 2 ^ 32 by norm_num) (by norm_num), ← htb,
    hHceil, usz_add, hmdi, htbi, hlbi,
    u32_sub (show vp.params.hp ≤ vp.params.h by omega), u32_mul,
    u32_div_ceil (show vp.params.h - vp.params.hp < 2 ^ 32 by omega)
      (show 8 < 2 ^ 32 by norm_num) (by norm_num),
    u32_div_ceil (show vp.params.h < 2 ^ 32 by omega)
      (show 8 * vp.params.d < 2 ^ 32 by omega) (by omega), ← hlb, hint1, hint2,
    u32_sub htl, u32_sub (show vp.params.hp ≤ 64 by omega), u64_max_shr htp htl,
    u64_max_shr hhp0 (show vp.params.hp ≤ 64 by omega), u64_and_mask _ htl,
    u64_and_mask _ (show vp.params.hp ≤ 64 by omega), htree, hleaf,
    set_tree_address_eq Adrs.zero _ (by norm_num [Adrs.zero]) htlt, fors_tree_eq,
    set_type_and_clear_eq, try_from_u64 hllt, set_key_pair_address_eq, hadr, hfors, hht]
  rw [GeneralScheme.verifyInternal_eq]

end Bridge.SlhDsa
