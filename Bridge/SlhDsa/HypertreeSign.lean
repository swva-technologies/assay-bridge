module

public import Bridge.SlhDsa.Hypertree
public import Bridge.SlhDsa.XmssSign

/-!
# Hypertree signing

`hypertree::ht_sign` is FIPS 205's `ht_sign` (Algorithm 12). The code writes the signature of each
layer into an array and keeps the root it leads to; the model signs by recursion on the layers that
are left.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N HP D A H : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {vp : ValidatedParams} {prims : Primitives vp.params} {R : Refines inst hs prims}

/-- An assertion that holds. -/
theorem massert_eq {P : Prop} [Decidable P] (h : P) : massert P = ok () := by
  simp [massert, h]

/-- Inserting at the front of a vector. -/
theorem toList_insertIdx_zero {α : Type} {n : ℕ} (v : Vector α n) (x : α) :
    (v.insertIdx 0 x).toList = x :: v.toList := by
  rcases v with ⟨a, rfl⟩
  simp [Vector.insertIdx, Vector.toList]

/-- The loop of `ht_sign`, entered after the layer of `pos` is signed and its signature written
behind those of the layers below, `pre`. -/
theorem ht_sign_loop_eq (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (sk : prims.SkSeed) (sd : prims.PkSeed) (n : ℕ) :
    ∀ (pos : LayerPosition vp) (rem : pos.layer.val + (n + 1) = vp.params.d) (msg : prims.Y)
      (recoverFinal : Bool) (sigs : Array (types.XmssSig HP LEN N) D)
      (pre post : List (types.XmssSig HP LEN N)) (tmp : types.XmssSig HP LEN N),
      pre.length = pos.layer.val →
      sigs.val = pre ++ encodeXmss R.node S.len_val S.hp_val
        (xmssSign prims msg sk sd pos.toAdrs pos.leaf.val) :: post →
      ∃ o : Array (types.XmssSig HP LEN N) D,
        o.val = pre ++ (GeneralHypertree.signFromPosition vp prims sk sd recoverFinal pos (n + 1)
          rem msg).toList.map (encodeXmss R.node S.len_val S.hp_val) ∧
        hypertree.ht_sign_loop H inst ⟨u32 (pos.layer.val + 1), u32 vp.params.d⟩ hs
          (Q.skSeed sk).to_slice (R.seed sd).to_slice (u64 pos.tree.val) (u32 vp.params.hp)
          (encodeAdrs pos.toAdrs) tmp sigs (R.node (xmssPkFromSig prims pos.leaf.val
            (xmssSign prims msg sk sd pos.toAdrs pos.leaf.val) msg sd pos.toAdrs)) =
          ok (.Ok ⟨o⟩) := by
  have hd := S.d_le
  have hhp := S.hp_le
  have htree := S.tree_le
  induction n with
  | zero =>
    intro pos rem msg recoverFinal sigs pre post tmp hpre hsigs
    have hlen : sigs.val.length = vp.params.d := by simp [S.d_val]
    have hpost : post = [] := by
      rw [hsigs] at hlen
      simp only [List.length_append, List.length_cons] at hlen
      exact List.length_eq_zero_iff.1 (by omega)
    refine ⟨sigs, ?_, ?_⟩
    · rw [hsigs, hpost, GeneralHypertree.signFromPosition_one]
      cases recoverFinal <;> rfl
    · rw [hypertree.ht_sign_loop, loop]
      simp only [hypertree.ht_sign_loop.body]
      rw [show pos.layer.val + 1 = vp.params.d from rem, next_u32_done]
      simp only [bind_ok, uncurry_apply_pair, core.hint.black_box]
  | succ n ih =>
    intro pos rem msg recoverFinal sigs pre post tmp hpre hsigs
    have hj : pos.layer.val + 1 < vp.params.d := by omega
    set pos' := pos.next hj with hpos'
    set sig := xmssSign prims msg sk sd pos.toAdrs pos.leaf.val with hsig
    set m' := xmssPkFromSig prims pos.leaf.val sig msg sd pos.toAdrs with hm'
    set sig' := xmssSign prims m' sk sd pos'.toAdrs pos'.leaf.val with hsig'
    have hlen : sigs.val.length = vp.params.d := by simp [S.d_val]
    obtain ⟨x, post', rfl⟩ : ∃ x post', post = x :: post' := by
      cases post with
      | nil =>
        rw [hsigs] at hlen
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      | cons x post' => exact ⟨x, post', rfl⟩
    have hv : (usz (pos.layer.val + 1)).val = pos.layer.val + 1 := usz_val (by omega)
    let enc := encodeXmss (prims := prims) R.node S.len_val S.hp_val
    let sigs' : Array (types.XmssSig HP LEN N) D :=
      Array.from (sigs.val.set (pos.layer.val + 1) (enc sig')) (by simp)
    have hsigs' : sigs'.val = (pre ++ [enc sig]) ++ enc sig' :: post' := by
      simp only [sigs', Array.from_val, hsigs]
      rw [List.set_append_right _ _ (by omega), hpre, Nat.add_sub_cancel_left]
      simp [enc]
    obtain ⟨o, ho, hrec⟩ := ih pos' (by simp [hpos']; omega) m' false sigs' (pre ++ [enc sig])
      post' (enc sig') (by simp [hpos', hpre]) hsigs'
    have hdom := inDomain_toAdrs hd htree pos'
    have hdom₀ := inDomain_toAdrs hd htree pos
    have htv : pos.tree.val < 256 ^ 8 := hdom₀.tree
    have hpow : 2 ^ vp.params.hp ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hhp
    have hleaf₀ : pos.tree.val % 2 ^ vp.params.hp < 2 ^ vp.params.hp :=
      Nat.mod_lt _ (by positivity)
    have hleaf : pos.tree.val % 2 ^ vp.params.hp < 2 ^ 32 :=
      hleaf₀.trans_le (hpow.trans (by norm_num))
    have h1 : (1#u64 : Std.U64) = u64 1 := (u64_of_val _).symm.trans (congrArg u64 rfl)
    have hx := xmss_sign_eq H Q S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq
      (by omega) sk sd pos'.toAdrs hdom (pos.tree.val % 2 ^ vp.params.hp) hleaf₀ m'
    have hy := xmss_pk_from_sig_eq R S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq
      (by omega) sd pos'.toAdrs hdom (pos.tree.val % 2 ^ vp.params.hp) hleaf m' sig'
    have hadr : (pos.toAdrs.setLayerAddress (pos.layer.val + 1)).setTreeAddress
        (pos.tree.val / 2 ^ vp.params.hp) = pos'.toAdrs := rfl
    have hsta := set_tree_address_eq (pos.toAdrs.setLayerAddress (pos.layer.val + 1))
      (pos.tree.val / 2 ^ vp.params.hp) htv ((Nat.div_le_self _ _).trans_lt htv)
    rw [hadr] at hsta
    have hup : Array.update (sigs.set (usz (pos.layer.val + 1)) x) (usz (pos.layer.val + 1))
        (enc sig') = ok sigs' := by
      rw [update_eq _ _ _ (by rw [hv, S.d_val]; exact hj)]
      refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
      simp [sigs', hv, List.set_set]
    have hget : sigs.val.getD (usz (pos.layer.val + 1)).val x = x := by
      rw [hv, hsigs]
      simp [List.getD_eq_getElem?_getD, hpre]
    have hmut := index_mut_eq sigs (usz (pos.layer.val + 1)) x (by rw [hv, S.d_val]; exact hj)
    rw [hget] at hmut
    have hbody : hypertree.ht_sign_loop.body H inst hs (Q.skSeed sk).to_slice
        (R.seed sd).to_slice (u32 vp.params.hp) ⟨u32 (pos.layer.val + 1), u32 vp.params.d⟩
        (u64 pos.tree.val) (encodeAdrs pos.toAdrs) tmp sigs (R.node m') =
        ok (cont (⟨u32 (pos'.layer.val + 1), u32 vp.params.d⟩, u64 pos'.tree.val,
          encodeAdrs pos'.toAdrs, enc sig', sigs',
          R.node (xmssPkFromSig prims pos'.leaf.val sig' m' sd pos'.toAdrs))) := by
      simp only [hypertree.ht_sign_loop.body]
      rw [next_u32 hj (by omega)]
      simp only [bind_ok, uncurry_apply_pair, lift, h1,
        u64_shl _ (show vp.params.hp < 64 by omega), Nat.one_mul,
        u64_sub (Nat.one_le_two_pow (n := vp.params.hp)),
        u64_and_mask _ (show vp.params.hp ≤ 64 by omega), try_from_u64 hleaf,
        core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        set_layer_address_eq,
        u64_shr (show pos.tree.val < 2 ^ 64 by omega) (show vp.params.hp < 64 by omega),
        cast_u32 (show pos.layer.val + 1 < 2 ^ 32 by omega)]
      rw [hsta]
      simp only [bind_ok, hx, clone_xmss]
      rw [massert_eq (show usz (pos.layer.val + 1) < D by
        change (usz (pos.layer.val + 1)).val < D.val
        rw [hv, S.d_val]; exact hj)]
      simp only [bind_ok]
      rw [hmut]
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
      refine (congrArg (· >>= _) hy).trans ((bind_ok _ _).trans ?_)
      rfl
    refine ⟨o, ?_, ?_⟩
    · rw [ho, GeneralHypertree.signFromPosition_add_two]
      change _ = pre ++ (Vector.toList (Vector.insertIdx (GeneralHypertree.signFromPosition vp prims
        sk sd false pos' (n + 1) _ m') 0 sig)).map enc
      rw [toList_insertIdx_zero, List.map_cons, List.append_assoc]
      rfl
    · rw [hypertree.ht_sign_loop, loop]
      refine (congrArg (· >>= _) hbody).trans ((bind_ok _ _).trans ?_)
      exact hrec

/-- **`ht_sign` is FIPS 205's Algorithm 12.** -/
theorem ht_sign_eq (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (sk : prims.SkSeed) (sd : prims.PkSeed) (parts : DigestParts vp.params) (msg : prims.Y) :
    hypertree.ht_sign D H HP inst hs (R.node msg).to_slice (Q.skSeed sk).to_slice
        (R.seed sd).to_slice (u64 parts.idxTree.val) (u32 parts.idxLeaf.val) =
      ok (.Ok (encodeHt R.node S.len_val S.hp_val S.d_val
        (GeneralHypertree.sign vp prims msg sk sd parts))) := by
  have hd := S.d_le
  have hd0 := vp.valid.d_pos
  have hhp := S.hp_le
  set pos := LayerPosition.initial vp parts with hpos
  have hdom := inDomain_toAdrs hd S.tree_le pos
  have hpow : 2 ^ vp.params.hp ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hhp
  have hleaf : parts.idxLeaf.val < 2 ^ 32 := parts.idxLeaf.isLt.trans (by omega)
  have htree : parts.idxTree.val < 256 ^ 8 := hdom.tree
  set sig := xmssSign prims msg sk sd pos.toAdrs parts.idxLeaf.val with hsig
  let e : types.XmssSig HP LEN N := ⟨⟨Array.repeat LEN (Array.repeat N 0#u8)⟩,
    Array.repeat HP (Array.repeat N 0#u8)⟩
  let enc := encodeXmss (prims := prims) R.node S.len_val S.hp_val
  have hfn : core.array.from_fn D
      (hypertree.ht_sign.closure.Insts.CoreOpsFunctionFnMutTupleUsizeXmssSig D H HP inst) () =
      ok (Array.repeat D e) := from_fn_const _ _ _ fun _ => rfl
  let sigs : Array (types.XmssSig HP LEN N) D :=
    Array.from (enc sig :: List.replicate (vp.params.d - 1) e) (by simp [S.d_val]; omega)
  have hrep : (Array.repeat D e).val = e :: List.replicate (vp.params.d - 1) e := by
    rw [Array.repeat_val, S.d_val, ← List.replicate_succ, Nat.sub_add_cancel hd0]
  have h0D : (0#usize : Std.Usize).val < D.val := by rw [S.d_val]; exact hd0
  have hmut := index_mut_eq (Array.repeat D e) 0#usize e h0D
  rw [show (Array.repeat D e).val.getD (0#usize : Std.Usize).val e = e by rw [hrep]; rfl] at hmut
  have hup : Array.update ((Array.repeat D e).set 0#usize e) 0#usize (enc sig) = ok sigs := by
    rw [update_eq _ _ _ h0D]
    refine congrArg ok (Aeneas.Std.Array.ext _ _ ?_)
    simp [sigs, hrep]
  obtain ⟨l, hl⟩ : ∃ l, vp.params.d = l + 1 := ⟨vp.params.d - 1, by omega⟩
  have hx := xmss_sign_eq H Q S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq (by omega)
    sk sd pos.toAdrs hdom parts.idxLeaf.val parts.idxLeaf.isLt msg
  have hy := xmss_pk_from_sig_eq R S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq (by omega)
    sd pos.toAdrs hdom parts.idxLeaf.val hleaf msg sig
  have hadr : Adrs.zero.setTreeAddress parts.idxTree.val = pos.toAdrs := rfl
  have h1 : (1#u32 : Std.U32) = u32 (pos.layer.val + 1) := eq_u32 rfl
  have key : ∀ (n : ℕ) (hn : n = l + 1) (rem : pos.layer.val + n = vp.params.d) (b : Bool),
      ∃ o : Array (types.XmssSig HP LEN N) D,
        o.val = (GeneralHypertree.signFromPosition vp prims sk sd b pos n rem msg).toList.map
          enc ∧
        hypertree.ht_sign_loop H inst ⟨1#u32, u32 vp.params.d⟩ hs
          (Q.skSeed sk).to_slice (R.seed sd).to_slice (u64 parts.idxTree.val) (u32 vp.params.hp)
          (encodeAdrs pos.toAdrs) (enc sig) sigs
          (R.node (xmssPkFromSig prims parts.idxLeaf.val sig msg sd pos.toAdrs)) =
          ok (.Ok ⟨o⟩) := by
    rintro n rfl rem b
    rw [h1]
    exact ht_sign_loop_eq Q S sk sd l pos rem msg b sigs [] _ (enc sig) rfl (by
      simp only [sigs, Array.from_val, List.nil_append]; rfl)
  obtain ⟨o, ho, hloop⟩ := key vp.params.d hl (by simp [hpos]) (vp.params.d == 1)
  have hres : o = (encodeHt R.node S.len_val S.hp_val S.d_val
      (GeneralHypertree.sign vp prims msg sk sd parts)).xmss_sigs := by
    apply Aeneas.Std.Array.ext
    rw [ho, encodeHt, Array.from_val, GeneralHypertree.sign_eq_signFromPosition]
  rw [hres] at hloop
  simp only [hypertree.ht_sign, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.hp_val (show vp.params.hp < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, default_adrs_eq,
    set_tree_address_eq Adrs.zero _ (by norm_num [Adrs.zero]) htree, hadr, hx, hfn, clone_xmss]
  rw [massert_eq (show (0#usize : Std.Usize) < D from h0D)]
  simp only [bind_ok]
  rw [hmut]
  simp only [bind_ok, uncurry_apply_pair]
  refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
  refine (congrArg (· >>= _) hy).trans ((bind_ok _ _).trans ?_)
  exact hloop

end Bridge.SlhDsa
