module

public import Bridge.SlhDsa.Climb
public import Bridge.SlhDsa.Wots
public import HashSig.SLHDSA.XmssConformance

/-!
# XMSS public keys from signatures

`xmss::xmss_pk_from_sig` is FIPS 205's `xmss_pkFromSig` (Algorithm 11). The code keeps the index
of the current node in the address, and halves it on the way up; the model computes every address
from the leaf index.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N HP : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p}

/-! ## Addresses -/

/-- The address of a WOTS+ leaf is in the domain. -/
theorem InDomain.wotsLeaf {a : SLHDSA.Adrs} (h : InDomain a) {t : ℕ} (ht : t < 2 ^ 32) :
    InDomain (wotsLeafAdrs a t) :=
  ⟨XmssConformance.wotsLeafAdrs_isCanonical a t h.canonical (Adrs.fits_iff.2 (by omega)), h.layer, h.tree⟩

/-- The address of an XMSS node is in the domain. -/
theorem InDomain.xmssNode {a : SLHDSA.Adrs} (h : InDomain a) {z t : ℕ} (hz : z < 2 ^ 32)
    (ht : t < 2 ^ 32) : InDomain (xmssNodeAdrs a z t) :=
  ⟨XmssConformance.xmssNodeAdrs_isCanonical a z t h.canonical (Adrs.fits_iff.2 (by omega))
    (Adrs.fits_iff.2 (by omega)), h.layer, h.tree⟩

/-- `types::WOTS_HASH`. -/
theorem wots_hash_eq : types.WOTS_HASH = u32 AddrType.wotsHash.toCode := by
  unfold types.WOTS_HASH; exact eq_u32 rfl

/-- `types::TREE`. -/
theorem tree_eq : types.TREE = u32 AddrType.tree.toCode := by
  unfold types.TREE; exact eq_u32 rfl

/-! ## Signatures -/

/-- An XMSS signature of the model as one of the code. -/
def encodeXmss (node : prims.Y ≃ Array Std.U8 N) (hlen : LEN.val = p.len) (hhp : HP.val = p.hp)
    (s : XmssSigCore p prims.core) : types.XmssSig HP LEN N :=
  ⟨⟨encodeNodes node hlen s.wots⟩, encodeNodes node hhp s.auth⟩

/-- `Clone` for XMSS signatures. -/
@[simp] theorem clone_xmss (s : types.XmssSig HP LEN N) :
    types.XmssSig.Insts.CoreCloneClone.clone s = ok s := by
  simp [types.XmssSig.Insts.CoreCloneClone.clone, types.WotsSig.Insts.CoreCloneClone.clone]

/-! ## The public key -/

/-- The loop of `xmss_pk_from_sig` climbs from the leaf to the root. -/
theorem xmss_climb_eq (R : Refines inst hs prims) (hhp : HP.val = p.hp) (hp : p.hp < 32)
    (sd : prims.PkSeed) (a : SLHDSA.Adrs) (ha : InDomain a) (idx : ℕ) (hidx : idx < 2 ^ 32)
    (leaf : prims.Y) (auth : Vector prims.Y p.hp) :
    xmss.xmss_pk_from_sig_loop inst ⟨0#u32, u32 p.hp⟩ hs (u32 idx) (R.seed sd).to_slice
        (encodeAdrs (xmssNodeAdrs a 0 idx)) (encodeNodes R.node hhp auth) (R.node leaf) =
      ok (R.node (PerfectMerkleTree.climb (xmssNodeHash prims sd a) idx leaf auth.toList)) := by
  rw [climb_eq_climbTo _ _ _ _ leaf, Vector.length_toList]
  set c := climbTo (xmssNodeHash prims sd a) idx leaf auth.toList leaf with hc
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
  have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
  have hstart : xmssNodeAdrs a 0 idx = xmssNodeAdrs a 0 (idx / 2 ^ 0) := by simp
  rw [xmss.xmss_pk_from_sig_loop, h0, hstart]
  refine loop_of_states _ (fun k => ((⟨u32 k, u32 p.hp⟩,
    encodeAdrs (xmssNodeAdrs a k (idx / 2 ^ k)), R.node (c k)) :
    core.ops.range.Range Std.U32 × types.Adrs × Array Std.U8 N)) p.hp _ ?_ ?_
  · intro k hk
    have hv : (usz k).val = k := usz_val (by omega)
    have hdiv : idx / 2 ^ k < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt hidx
    have hnext : idx / 2 ^ (k + 1) = idx / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hauth := index_encodeNodes R.node hhp auth (usz k) (by omega)
    simp only [hv] at hauth
    have hcs : c (k + 1) = climbStep (xmssNodeHash prims sd a) idx k (c k) auth[k] := by
      rw [hc, climbTo]
      simp [List.getD_eq_getElem?_getD, hk]
    have hget : ((xmssNodeAdrs a k (idx / 2 ^ k)).setTreeHeight (k + 1)).getTreeIndex =
        idx / 2 ^ k := rfl
    have hset : ((xmssNodeAdrs a k (idx / 2 ^ k)).setTreeHeight (k + 1)).setTreeIndex
        (idx / 2 ^ k / 2) = xmssNodeAdrs a (k + 1) (idx / 2 ^ (k + 1)) := by
      rw [hnext]; rfl
    have hdom : InDomain (xmssNodeAdrs a (k + 1) (idx / 2 ^ (k + 1))) :=
      ha.xmssNode (by omega) ((Nat.div_le_self _ _).trans_lt hidx)
    simp only [xmss.xmss_pk_from_sig_loop.body]
    rw [next_u32 hk (by omega)]
    simp only [bind_ok, uncurry_apply_pair, lift, h1, u32_add_ok (show k + 1 < 2 ^ 32 by omega),
      set_tree_height_eq, u32_shr_ok hidx (show k < 32 by omega), get_tree_index_eq, hget]
    rw [← h1, u32_and_one]
    by_cases hbit : idx / 2 ^ k % 2 = 0
    · rw [ite_eq_left ((u32_eq_zero (by omega)).2 hbit), h2, u32_div hdiv (by norm_num)
        (by norm_num)]
      simp only [bind_ok, set_tree_index_eq, hset, cast_u32 (show k < 2 ^ 32 by omega), hauth,
        R.h_eq _ _ _ _ hdom, hcs, climbStep, hbit, ↓reduceIte, xmssNodeHash_eq_h]
    · have hsub : (idx / 2 ^ k - 1) / 2 = idx / 2 ^ k / 2 := by omega
      rw [ite_eq_right (fun h => hbit ((u32_eq_zero (by omega)).1 h)), h1, h2,
        u32_sub_ok hdiv (by omega)]
      simp only [bind_ok]
      rw [u32_div (by omega) (by norm_num) (by norm_num)]
      simp only [bind_ok, set_tree_index_eq, hsub, hset, cast_u32 (show k < 2 ^ 32 by omega),
        hauth, R.h_eq _ _ _ _ hdom, hcs, climbStep, hbit, ↓reduceIte, xmssNodeHash_eq_h]
  · simp only [xmss.xmss_pk_from_sig_loop.body]
    rw [next_u32_done]
    simp only [bind_ok, uncurry_apply_pair]

/-- **`xmss_pk_from_sig` is FIPS 205's Algorithm 11.** -/
theorem xmss_pk_from_sig_eq (R : Refines inst hs prims) (hlen : LEN.val = p.len)
    (hhp : HP.val = p.hp) (hN : N.val = p.n) (hn : p.n ≤ 32) (hw : p.lgw = 4)
    (hl2 : p.len2 = 3) (hp : p.hp < 32) (sd : prims.PkSeed) (a : SLHDSA.Adrs) (ha : InDomain a)
    (idx : ℕ) (hidx : idx < 2 ^ 32) (m : prims.Y) (sig : XmssSigCore p prims.core) :
    xmss.xmss_pk_from_sig inst hs (u32 idx) (encodeXmss R.node hlen hhp sig) (R.node m).to_slice
        (R.seed sd).to_slice (encodeAdrs a) =
      ok (R.node (xmssPkFromSig prims idx sig m sd a)) := by
  have hwots := wots_pk_from_sig_eq R hlen hN hn hw hl2 sd (wotsLeafAdrs a idx)
    (ha.wotsLeaf hidx) m sig.wots
  have hadr : wotsHashAdrs (wotsLeafAdrs a idx) =
    (a.setTypeAndClear .wotsHash).setKeyPairAddress idx := rfl
  rw [hadr] at hwots
  simp only [xmss.xmss_pk_from_sig, try_from_usize hhp (show p.hp < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, clone_adrs, wots_hash_eq, set_type_and_clear_eq,
    set_key_pair_address_eq, types.XmssSig.get_wots_sig, types.XmssSig.get_xmss_auth, encodeXmss,
    hwots, tree_eq, set_tree_index_eq]
  rw [xmssPkFromSig_eq_climb, ← xmss_climb_eq R hhp hp sd a ha idx hidx]
  rfl

end Bridge.SlhDsa
