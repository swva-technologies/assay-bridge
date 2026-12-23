module

public import Bridge.SlhDsa.Xmss
public import HashSig.SLHDSA.HypertreeGeneral

/-!
# Hypertree verification

`hypertree::ht_verify` is FIPS 205's `ht_verify` (Algorithm 13). The model recovers the public key
by recursion on the layers that are left, the code by a loop with the layer in the address.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N HP D : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}

/-- The comparison of two byte lists entry by entry. -/
theorem allM_eq_bytes : ∀ l l' : List Std.U8, l.length = l'.length →
    List.allM (fun (x, y) => do
      let b ← core.cmp.PartialEqU8.ne x y
      (ok (¬ b) : Result Bool)) (List.zip l l') = ok (decide (l = l')) := by
  intro l
  induction l with
  | nil => intro l' h; cases l' with
    | nil => simp [pure]
    | cons _ _ => simp at h
  | cons x l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons y l' =>
      have := ih l' (by simpa using h)
      by_cases hxy : x = y
      · subst hxy
        simp_all
      · simp_all [pure]

/-- `==` for byte arrays. -/
theorem eq_bytes {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  rw [core.array.equality.PartialEqArray.eq, ite_eq_left (by simp)]
  refine (allM_eq_bytes a.val b.val (by simp)).trans ?_
  refine congrArg ok (decide_eq_decide.2 ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => by rw [h]⟩)

/-- `u32::try_from` on a `u64` that fits. -/
theorem try_from_u64 {n : ℕ} (h : n < 2 ^ 32) :
    U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (u64 n) = ok (.Ok (u32 n)) := by
  have hv : (u64 n).val = n := u64_val (by omega)
  have hle : (u64 n).val ≤ UScalar.max .U32 := by
    rw [hv]
    scalar_tac
  rw [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
    ite_eq_left hle, cast_u64 h]

/-- The base address of a position is in the domain. -/
theorem inDomain_toAdrs {vp : ValidatedParams} (hd : vp.params.d ≤ 64)
    (ht : vp.params.h - vp.params.hp ≤ 64) (pos : LayerPosition vp) :
    InDomain pos.toAdrs := by
  have hl := pos.layer.isLt
  have htree : pos.tree.val < 256 ^ 8 := by
    refine pos.tree.isLt.trans_le ?_
    rw [show (256 : ℕ) ^ 8 = 2 ^ 64 by norm_num]
    refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ ht)
    rw [layerTreeHeight, vp.valid.h_eq_layers, ← Nat.sub_one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, by simp; omega, by simpa using htree⟩
  simp only [LayerPosition.toAdrs, Adrs.setLayerAddress, Adrs.setTreeAddress, Adrs.zero,
    Adrs.isCanonical, Adrs.Fits, AddrType.ofCode]
  simp only [Bool.and_true, Bool.and_eq_true, Option.isSome_some]
  norm_num at htree ⊢
  omega

/-- A hypertree signature of the model as one of the code. -/
def encodeHt {p : Params} {prims : Primitives p} (node : prims.Y ≃ Array Std.U8 N)
    (hlen : LEN.val = p.len) (hhp : HP.val = p.hp) (hD : D.val = p.d)
    (s : Vector (XmssSigCore p prims.core) p.d) : types.HtSig D HP LEN N :=
  ⟨Array.from (s.toList.map (encodeXmss node hlen hhp)) (by simp [hD])⟩

variable {vp : ValidatedParams} {prims : Primitives vp.params} {A H : Std.Usize}

/-- The loop of `ht_verify`, entered after the layer of `pos`. -/
theorem ht_loop_eq [DecidableEq prims.Y] (R : Refines inst hs prims)
    (S : Sizes vp.params A D H HP K LEN M N) (sd : prims.PkSeed) (root : prims.Y)
    (sigs : Array (types.XmssSig HP LEN N) D) (n : ℕ) :
    ∀ (pos : LayerPosition vp) (rem : pos.layer.val + (n + 1) = vp.params.d) (msg : prims.Y)
      (s : Vector (XmssSig vp.params prims.core) (n + 1)),
      sigs.val.drop pos.layer.val = s.toList.map (encodeXmss R.node S.len_val S.hp_val) →
      hypertree.ht_verify_loop inst ⟨u32 (pos.layer.val + 1), u32 vp.params.d⟩ hs sigs
          (R.seed sd).to_slice (R.node root) (u64 pos.tree.val) (u32 vp.params.hp)
          (encodeAdrs pos.toAdrs)
          (R.node (xmssPkFromSig prims pos.leaf.val s.head msg sd pos.toAdrs)) =
        ok (decide (GeneralHypertree.recoverFromPosition vp prims sd pos (n + 1) rem msg s =
          root)) := by
  have hd := S.d_le
  have hhp := S.hp_le
  have htree := S.tree_le
  induction n with
  | zero =>
    intro pos rem msg s hsig
    rw [GeneralHypertree.recoverFromPosition_one, hypertree.ht_verify_loop, loop]
    simp only [hypertree.ht_verify_loop.body]
    rw [show pos.layer.val + 1 = vp.params.d from rem, next_u32_done]
    simp only [bind_ok, uncurry_apply_pair, eq_bytes, R.node.injective.eq_iff]
  | succ n ih =>
    intro pos rem msg s hsig
    have hj : pos.layer.val + 1 < vp.params.d := by omega
    set pos' := pos.next hj with hpos'
    set m' := xmssPkFromSig prims pos.leaf.val s.head msg sd pos.toAdrs with hm'
    let t : Vector (XmssSig vp.params prims.core) (n + 1) := s.tail
    have ht : t.toList = s.toList.tail := by
      simp [t, Vector.toList_cast, Vector.toList_extract]
    have hdrop : sigs.val.drop (pos.layer.val + 1) =
        t.toList.map (encodeXmss R.node S.len_val S.hp_val) := by
      rw [← List.drop_drop, hsig, ht]
      simp
    have hrec := ih pos' (by simp [hpos']; omega) m' t hdrop
    have hdom := inDomain_toAdrs hd htree pos'
    have hdom₀ := inDomain_toAdrs hd htree pos
    have htv : pos.tree.val < 256 ^ 8 := hdom₀.tree
    have hpow : 2 ^ vp.params.hp ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hhp
    have hleaf : pos.tree.val % 2 ^ vp.params.hp < 2 ^ 32 :=
      (Nat.mod_lt _ (by positivity)).trans_le (hpow.trans (by norm_num))
    have hv : (usz (pos.layer.val + 1)).val = pos.layer.val + 1 := usz_val (by omega)
    have hhead : sigs.val.getD (usz (pos.layer.val + 1)).val
        (encodeXmss R.node S.len_val S.hp_val t.head) =
        encodeXmss R.node S.len_val S.hp_val t.head := by
      have h := congrArg (fun l => l.getD 0 (encodeXmss R.node S.len_val S.hp_val t.head))
        hdrop
      simpa [hv, List.getD_eq_getElem?_getD, Vector.head] using h
    have h1 : (1#u64 : Std.U64) = u64 1 := (u64_of_val _).symm.trans (congrArg u64 rfl)
    have hx := xmss_pk_from_sig_eq R S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq
      (by omega) sd pos'.toAdrs hdom (pos.tree.val % 2 ^ vp.params.hp) hleaf m' t.head
    have hadr : (pos.toAdrs.setLayerAddress (pos.layer.val + 1)).setTreeAddress
        (pos.tree.val / 2 ^ vp.params.hp) = pos'.toAdrs := rfl
    have hsta := set_tree_address_eq (pos.toAdrs.setLayerAddress (pos.layer.val + 1))
      (pos.tree.val / 2 ^ vp.params.hp) htv ((Nat.div_le_self _ _).trans_lt htv)
    rw [hadr] at hsta
    have hbody : hypertree.ht_verify_loop.body inst hs sigs (R.seed sd).to_slice (R.node root)
        (u32 vp.params.hp) ⟨u32 (pos.layer.val + 1), u32 vp.params.d⟩ (u64 pos.tree.val)
        (encodeAdrs pos.toAdrs) (R.node m') =
        ok (cont (⟨u32 (pos'.layer.val + 1), u32 vp.params.d⟩, u64 pos'.tree.val,
          encodeAdrs pos'.toAdrs,
          R.node (xmssPkFromSig prims pos'.leaf.val t.head m' sd pos'.toAdrs))) := by
      simp only [hypertree.ht_verify_loop.body]
      rw [next_u32 hj (by omega)]
      simp only [bind_ok, uncurry_apply_pair, lift, h1,
        u64_shl_ok _ (show vp.params.hp < 64 by omega), Nat.one_mul,
        u64_sub_ok (show 2 ^ vp.params.hp < 2 ^ 64 by omega)
          (Nat.one_le_two_pow (n := vp.params.hp)),
        u64_and_mask _ (show vp.params.hp ≤ 64 by omega), try_from_u64 hleaf,
        core.result.Result.is_err, core.result.Result.unwrap, set_layer_address_eq,
        u64_shr_ok (show pos.tree.val < 2 ^ 64 by omega) (show vp.params.hp < 64 by omega),
        Bool.false_eq_true, ↓reduceIte,
        cast_u32 (show pos.layer.val + 1 < 2 ^ 32 by omega)]
      rw [hsta]
      simp only [bind_ok]
      rw [index_eq _ _ (encodeXmss R.node S.len_val S.hp_val t.head)
        (by rw [hv, S.d_val]; exact hj), hhead]
      simp only [bind_ok, clone_xmss, hx]
      rfl
    rw [GeneralHypertree.recoverFromPosition_add_two, hypertree.ht_verify_loop, loop]
    refine (congrArg (· >>= _) hbody).trans ((bind_ok _ _).trans ?_)
    exact hrec

/-- `ht_loop_eq` for a positive number of layers that is not written as a successor. -/
theorem ht_loop_eq_of_pos [DecidableEq prims.Y] (R : Refines inst hs prims)
    (S : Sizes vp.params A D H HP K LEN M N) (sd : prims.PkSeed) (root : prims.Y)
    (sigs : Array (types.XmssSig HP LEN N) D) (l : ℕ) (hl : 0 < l) (pos : LayerPosition vp)
    (rem : pos.layer.val + l = vp.params.d) (msg : prims.Y)
    (s : Vector (XmssSig vp.params prims.core) l)
    (hs' : sigs.val.drop pos.layer.val = s.toList.map (encodeXmss R.node S.len_val S.hp_val)) :
    ∃ x, s.toList.head? = some x ∧
      hypertree.ht_verify_loop inst ⟨u32 (pos.layer.val + 1), u32 vp.params.d⟩ hs sigs
          (R.seed sd).to_slice (R.node root) (u64 pos.tree.val) (u32 vp.params.hp)
          (encodeAdrs pos.toAdrs)
          (R.node (xmssPkFromSig prims pos.leaf.val x msg sd pos.toAdrs)) =
        ok (decide (GeneralHypertree.recoverFromPosition vp prims sd pos l rem msg s = root)) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  refine ⟨s.head, ?_, ht_loop_eq R S sd root sigs n pos rem msg s hs'⟩
  simp [Vector.head, List.head?_eq_getElem?]

/-- **`ht_verify` is FIPS 205's Algorithm 13.** -/
theorem ht_verify_eq [DecidableEq prims.Y] (R : Refines inst hs prims)
    (S : Sizes vp.params A D H HP K LEN M N) (sd : prims.PkSeed) (root : prims.Y)
    (parts : DigestParts vp.params) (msg : prims.Y)
    (sig : GeneralHypertree.Signature vp prims.core) :
    hypertree.ht_verify inst hs (R.node msg).to_slice (encodeHt R.node S.len_val S.hp_val S.d_val sig)
        (R.seed sd).to_slice (u64 parts.idxTree.val) (u32 parts.idxLeaf.val) (R.node root) =
      ok (GeneralHypertree.verify vp prims msg sig sd parts root) := by
  have hd := S.d_le
  have hhp := S.hp_le
  set pos := LayerPosition.initial vp parts with hpos
  have hdom := inDomain_toAdrs hd S.tree_le pos
  have hpow : 2 ^ vp.params.hp ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hhp
  have hleaf : parts.idxLeaf.val < 2 ^ 32 := parts.idxLeaf.isLt.trans (by omega)
  have htree : parts.idxTree.val < 256 ^ 8 := hdom.tree
  have hval : (encodeHt R.node S.len_val S.hp_val S.d_val sig).xmss_sigs.val =
      sig.toList.map (encodeXmss R.node S.len_val S.hp_val) := by
    rw [encodeHt, Array.from_val]
  obtain ⟨x, hx, hloop⟩ := ht_loop_eq_of_pos R S sd root
    (encodeHt R.node S.len_val S.hp_val S.d_val sig).xmss_sigs vp.params.d vp.valid.d_pos pos
    (by simp [hpos]) msg sig (by simp [hpos, hval])
  have hfst : Array.index_usize (encodeHt R.node S.len_val S.hp_val S.d_val sig).xmss_sigs
      0#usize = ok (encodeXmss R.node S.len_val S.hp_val x) := by
    rw [index_eq _ _ (encodeXmss R.node S.len_val S.hp_val x)
      (by rw [S.d_val]; exact vp.valid.d_pos), hval]
    rw [List.head?_eq_getElem?] at hx
    simp [List.getD_eq_getElem?_getD, hx]
  have hxm := xmss_pk_from_sig_eq R S.len_val S.hp_val S.n_val S.n_le S.lgw S.len2_eq (by omega)
    sd pos.toAdrs hdom parts.idxLeaf.val hleaf msg x
  have hadr : Adrs.zero.setTreeAddress parts.idxTree.val = pos.toAdrs := rfl
  have h1 : (1#u32 : Std.U32) = u32 (pos.layer.val + 1) := eq_u32 rfl
  rw [GeneralHypertree.verify_eq_decide, GeneralHypertree.pkFromSig_eq_recoverFromPosition]
  simp only [hypertree.ht_verify, try_from_usize S.d_val (show vp.params.d < 2 ^ 32 by omega),
    try_from_usize S.hp_val (show vp.params.hp < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, default_adrs_eq,
    set_tree_address_eq Adrs.zero _ (by norm_num [Adrs.zero]) htree, hadr, hfst, clone_xmss, hxm]
  rw [h1]
  exact hloop

end Bridge.SlhDsa
