module

public import Bridge.SlhDsa.Digest
public import Bridge.SlhDsa.ForsSign
public import Bridge.SlhDsa.HypertreeSign
public import Bridge.SlhDsa.Verify

/-!
# Key generation and signing from explicit seeds

`slh::slh_keygen_internal` is FIPS 205's `slh_keygen_internal` (Algorithm 18), and
`slh::slh_sign_internal` is `slh_sign_internal` (Algorithm 19), for every hash family that
satisfies `Refines` and `RefinesSecret` and every parameter set within `Sizes`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {A D H HP K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {vp : ValidatedParams} {prims : Primitives vp.params} {R : Refines inst hs prims}

/-! ## Key generation -/

/-- A secret key of the model as one of the code. -/
def encodeSk (Q : RefinesSecret R) (sk : SecretKeyCore prims.core) : types.SlhPrivateKey N where
  sk_seed := Q.skSeed sk.skSeed
  sk_prf := Q.skPrf sk.skPrf
  pk_seed := R.seed sk.pkSeed
  pk_root := R.node sk.pkRoot

/-- The address of the top tree is in the domain. -/
theorem inDomain_layerAdrs {l : ℕ} (hl : l < 256) :
    InDomain (GeneralHypertree.layerAdrs l 0) := by
  refine ⟨?_, hl, by norm_num [GeneralHypertree.layerAdrs, Adrs.setTreeAddress]⟩
  simp only [GeneralHypertree.layerAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress, Adrs.zero,
    Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  simp only [Bool.and_true, Bool.and_eq_true, Option.isSome_some]
  norm_num
  omega

/-- **`slh_keygen_internal` is FIPS 205's Algorithm 18.** The code returns the secret key first,
the model the public key. -/
theorem slh_keygen_internal_eq (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    slh.slh_keygen_internal D H HP inst hs (Q.skSeed skSeed) (Q.skPrf skPrf) (R.seed pkSeed) =
      ok (encodeSk Q (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2,
        encodePk R (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1) := by
  have hd := S.d_le
  have hd0 := S.valid.d_pos
  have hhp := S.hp_le
  have hn := S.n_le
  have hl1 : vp.params.len1 = 2 * vp.params.n := by simp only [Params.len1, S.lgw]; omega
  have hL : vp.params.len < 2 ^ 32 := by rw [Params.len, hl1, S.len2_eq]; omega
  have hpow : (0 + 1) * 2 ^ vp.params.hp ≤ 2 ^ 32 := by
    rw [Nat.zero_add, Nat.one_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
  have hadr : Adrs.zero.setLayerAddress (vp.params.d - 1) =
    GeneralHypertree.layerAdrs (vp.params.d - 1) 0 := rfl
  simp only [slh.slh_keygen_internal, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.hp_val (show vp.params.hp < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, default_adrs_eq, lift, h0, h1,
    u32_sub_ok (show vp.params.d < 2 ^ 32 by omega) (show 1 ≤ vp.params.d from hd0),
    set_layer_address_eq, hadr,
    xmss_node_eq H HP Q S.len_val hL S.lgw skSeed pkSeed _
      (inDomain_layerAdrs (show vp.params.d - 1 < 256 by omega)) vp.params.hp (by omega) 0 hpow]
  rw [GeneralScheme.keygenInternal_fst, GeneralScheme.keygenInternal_snd,
    GeneralHypertree.root_eq_xmssRoot, xmssRoot_eq_node]
  rfl

/-! ## Signing -/

/-- FIPS 205's Algorithm 19 in one equation. -/
theorem signInternal_eq (msg : List UInt8) (sk : SecretKeyCore prims.core) (addrnd : prims.Y) :
    GeneralScheme.signInternal vp prims msg sk addrnd =
      (let r := prims.PRFmsg sk.skPrf addrnd msg
       let parts := splitDigest vp.params (prims.Hmsg r sk.pkSeed sk.pkRoot msg)
       let sig := forsSign prims parts.md.toList sk.skSeed sk.pkSeed parts.forsAdrs
       ⟨r, sig, GeneralHypertree.sign vp prims
         (forsPkFromSig prims sig parts.md.toList sk.pkSeed parts.forsAdrs) sk.skSeed sk.pkSeed
         parts⟩) := by
  unfold GeneralScheme.signInternal GeneralScheme.signInternalM
    GeneralScheme.signInternalWithRandomizerM Scheme.Program.sign GeneralHypertree.sign
  simp only [simulateQ_bind, PublicHash.simulateQ_hmsg, simulateQ_pure]
  rfl

/-- **`slh_sign_internal` is FIPS 205's Algorithm 19.** -/
theorem slh_sign_internal_eq (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (m : Slice (Slice Std.U8)) (sk : SecretKeyCore prims.core) (addrnd : prims.Y)
    (hmsg : R.msgOk (messageBytes m).length) :
    slh.slh_sign_internal A D H HP inst hs m (encodeSk Q sk) (R.node addrnd) =
      ok (.Ok (encodeSig R.node S.a_val S.d_val S.hp_val S.k_val S.len_val
        (GeneralScheme.signInternal vp prims (messageBytes m) sk addrnd))) := by
  have hh := S.h_lt
  have hd := S.d_le
  have hhp := S.hp_le
  rw [signInternal_eq]
  set r := prims.PRFmsg sk.skPrf addrnd (messageBytes m) with hr
  obtain ⟨dg, hdg, hhash⟩ := R.h_msg_eq r sk.pkSeed sk.pkRoot m hmsg
  set digest := prims.Hmsg r sk.pkSeed sk.pkRoot (messageBytes m) with hdigest
  obtain ⟨md, tb, lb, t, l, hmdl, hmd, hmdi, htbi, hlbi, ht, htree, hl, hleaf⟩ :=
    digest_parts_eq S dg digest hdg
  set parts := splitDigest vp.params digest with hparts
  have hdom : InDomain parts.forsAdrs := inDomain_forsAdrs hhp S.tree_le parts
  have hllt : parts.idxLeaf.val < 2 ^ 32 :=
    parts.idxLeaf.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have htlt : parts.idxTree.val < 256 ^ 8 := hdom.tree
  have hsign := fors_sign_eq Q S.a_val S.k_val S.valid.a_pos S.a_le S.k_le sk.skSeed sk.pkSeed
    parts.forsAdrs hdom rfl md hmdl
  rw [hmd] at hsign
  set sig := forsSign prims parts.md.toList sk.skSeed sk.pkSeed parts.forsAdrs with hsig
  have hfors := fors_pk_from_sig_eq R S.a_val S.k_val S.valid.a_pos S.a_le S.k_le sk.pkSeed
    parts.forsAdrs hdom rfl sig md hmdl
  rw [hmd] at hfors
  have hht := ht_sign_eq Q S sk.skSeed sk.pkSeed parts
    (forsPkFromSig prims sig parts.md.toList sk.pkSeed parts.forsAdrs)
  have hka := S.k_mul_a_le
  have hdb : vp.params.digestBytes = (vp.params.k * vp.params.a + 7) / 8 := rfl
  have htb := S.treeIdxBytes_le
  have hlb := S.leafIdxBytes_le
  have hadd₁ := usz_add_ok (a := vp.params.digestBytes) (b := vp.params.treeIdxBytes) (by omega)
  have hadd₂ := usz_add_ok (a := vp.params.digestBytes + vp.params.treeIdxBytes)
    (b := vp.params.leafIdxBytes) (by omega)
  have hadr : ((Adrs.zero.setTreeAddress parts.idxTree.val).setTypeAndClear
    .forsTree).setKeyPairAddress parts.idxLeaf.val = parts.forsAdrs := rfl
  have hfn₁ : core.array.from_fn K
      (slh.slh_sign_internal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeAuth A D H HP inst) () =
      ok (Array.repeat K ⟨Array.repeat A (Array.repeat N 0#u8)⟩) := from_fn_const _ _ _ fun _ => rfl
  have hfn₂ : core.array.from_fn D
      (slh.slh_sign_internal.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeXmssSig A D H HP
        inst) () =
      ok (Array.repeat D ⟨⟨Array.repeat LEN (Array.repeat N 0#u8)⟩,
        Array.repeat HP (Array.repeat N 0#u8)⟩) := from_fn_const _ _ _ fun _ => rfl
  simp only [slh.slh_sign_internal, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.h_val (show vp.params.h < 2 ^ 32 by omega), bind_ok, core.result.Result.unwrap,
    default_adrs_eq, lift, encodeSk, Q.prf_msg_eq _ _ _ hmsg, ← hr, hfn₁, hfn₂, hhash]
  simp only [bind_ok, S.usz_k_mul_a, S.digestBytes_eq, S.usz_h_div_d, S.usz_h_sub_hp,
    S.treeIdxBytes_eq, S.usz_eight_mul_d, S.leafIdxBytes_eq, hadd₁, hadd₂, hmdi, htbi, hlbi, S.u32_h_div_d, S.u32_h_sub_hp, S.u32_treeIdxBytes_eq,
    S.u32_eight_mul_d, S.u32_leafIdxBytes_eq, S.sub_tree_bits_eq, S.tree_mask_eq,
    S.sub_leaf_bits_eq, S.leaf_mask_eq, ht, hl, htree, hleaf,
    set_tree_address_eq Adrs.zero _ (by norm_num [Adrs.zero]) htlt, fors_tree_eq,
    set_type_and_clear_eq, cast_u64 hllt, set_key_pair_address_eq, hadr, hsign, hfors, hht,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

end Bridge.SlhDsa
