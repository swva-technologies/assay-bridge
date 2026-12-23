module

public import Bridge.SlhDsa.AuthPath
public import Bridge.SlhDsa.WotsSign
public import Bridge.SlhDsa.Xmss

/-!
# XMSS trees and signatures

`xmss::xmss_node` is FIPS 205's `xmss_node` (Algorithm 9), and `xmss::xmss_sign` is `xmss_sign`
(Algorithm 10). `xmss_node` calls itself; the proof is by induction on the height, which also shows
that it terminates.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N HP : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p} {R : Refines inst hs prims}

/-- **`xmss_node` is FIPS 205's Algorithm 9**, for a node whose leaves have 32-bit indices. -/
theorem xmss_node_eq (H HP : Std.Usize) (Q : RefinesSecret R) (hlen : LEN.val = p.len)
    (hL : p.len < 2 ^ 32) (hw : p.lgw = 4) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a) (z : ℕ) (hz : z ≤ 32) :
    ∀ t, (t + 1) * 2 ^ z ≤ 2 ^ 32 →
      xmss.xmss_node H HP inst hs (Q.skSeed sk).to_slice (u32 t) (u32 z) (R.seed sd).to_slice
          (encodeAdrs a) =
        ok (R.node (xmssNode prims sk sd a z t)) := by
  induction z with
  | zero =>
    intro t ht
    have hadr : (a.setTypeAndClear .wotsHash).setKeyPairAddress t =
      wotsHashAdrs (wotsLeafAdrs a t) := rfl
    rw [xmss.xmss_node]
    simp only [clone_adrs, bind_ok]
    rw [ite_eq_left ((u32_eq_zero (by norm_num)).2 rfl)]
    simp only [wots_hash_eq, set_type_and_clear_eq, bind_ok, set_key_pair_address_eq, hadr]
    rw [wots_pkgen_eq Q hlen hL hw sk sd _ (ha.wotsLeaf (by omega)), xmssNode_zero,
      xmssLeaf_eq_wotsPkGen]
  | succ z ih =>
    intro t ht
    have hpos : 0 < 2 ^ z := by positivity
    have hle : (2 * t + 1 + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [pow_succ] at ht; nlinarith
    have hle' : (2 * t + 1) * 2 ^ z ≤ 2 ^ 32 := by nlinarith
    have ht2 : 2 * t + 1 + 1 ≤ 2 ^ 32 := (Nat.le_mul_of_pos_right _ hpos).trans hle
    have ht32 : t < 2 ^ 32 := by omega
    have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
    have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
    have hadr : ((a.setTypeAndClear .tree).setTreeHeight (z + 1)).setTreeIndex t =
      xmssNodeAdrs a (z + 1) t := rfl
    rw [xmss.xmss_node]
    simp only [clone_adrs, bind_ok]
    rw [ite_eq_right (fun h => by
      have := (u32_eq_zero (show z + 1 < 2 ^ 32 by omega)).1 h
      omega)]
    simp only [lift, bind_ok, h1, h2, u32_mul_ok (show 2 < 2 ^ 32 by norm_num) ht32
        (show 2 * t < 2 ^ 32 by omega), u32_add_ok (show 2 * t + 1 < 2 ^ 32 by omega),
      u32_sub_ok (show z + 1 < 2 ^ 32 by omega) (show 1 ≤ z + 1 by omega),
      Nat.add_sub_cancel, ih (by omega) (2 * t) hle', ih (by omega) (2 * t + 1) hle, tree_eq,
      set_type_and_clear_eq, set_tree_height_eq, set_tree_index_eq, hadr,
      R.h_eq _ _ _ _ (ha.xmssNode (show z + 1 < 2 ^ 32 by omega) ht32), xmssNode_succ]

/-- **`xmss_sign` is FIPS 205's Algorithm 10.** -/
theorem xmss_sign_eq (H : Std.Usize) (Q : RefinesSecret R) (hlen : LEN.val = p.len)
    (hhp : HP.val = p.hp) (hN : N.val = p.n) (hn : p.n ≤ 32) (hw : p.lgw = 4)
    (hl2 : p.len2 = 3) (hp : p.hp < 32) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a) (idx : ℕ) (hidx : idx < 2 ^ p.hp) (m : prims.Y) :
    xmss.xmss_sign H HP inst hs (R.node m).to_slice (Q.skSeed sk).to_slice (u32 idx)
        (R.seed sd).to_slice (encodeAdrs a) =
      ok (encodeXmss R.node hlen hhp (xmssSign prims m sk sd a idx)) := by
  have hl1 : p.len1 = 2 * p.n := by simp only [Params.len1, hw]; omega
  have hL : p.len < 2 ^ 32 := by rw [Params.len, hl1, hl2]; omega
  have hidx32 : idx < 2 ^ 32 := hidx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set auth := PerfectMerkleTree.intrinsicAuthPath (xmssLeaf prims sk sd a)
    (xmssNodeHash prims sd a) idx p.hp with hauth
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have hlast : encodeNodes R.node hhp auth = filled HP (auth.toList.map R.node) d p.hp := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hhp]) hhp.symm, encodeNodes_val]
  have hloop : xmss.xmss_sign_loop H inst ⟨0#u32, u32 p.hp⟩ hs (Q.skSeed sk).to_slice (u32 idx)
      (R.seed sd).to_slice (encodeAdrs a) (Array.repeat HP d) =
      ok (encodeNodes R.node hhp auth) := by
    rw [hlast, ← filled_zero (auth.toList.map R.node) d, xmss.xmss_sign_loop, h0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 p.hp⟩,
      filled HP (auth.toList.map R.node) d i) :
      core.ops.range.Range Std.U32 × Array (Array Std.U8 N) HP)) p.hp _ ?_ ?_
    · intro i hi
      have hv : (usz i).val = i := usz_val (by omega)
      have hsplit : 2 ^ p.hp = 2 * 2 ^ (p.hp - i - 1) * 2 ^ i := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hsib : PerfectMerkleTree.sibling (idx / 2 ^ i) < 2 * 2 ^ (p.hp - i - 1) :=
        sibling_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hsplit]; exact hidx))
      have hbound : (PerfectMerkleTree.sibling (idx / 2 ^ i) + 1) * 2 ^ i ≤ 2 ^ 32 := by
        refine (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsib)).trans ?_
        rw [← hsplit]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have htop : (auth.toList.map R.node).getD i d = R.node (xmssNode prims sk sd a i
          (PerfectMerkleTree.sibling (idx / 2 ^ i))) := by
        rw [xmssNode_eq_merkleRoot, ← intrinsicAuthPath_getElem _ _ _ p.hp _ hi, ← hauth]
        simp [List.getD_eq_getElem?_getD, hi]
      have hup := update_filled (n := HP) (auth.toList.map R.node) d (usz i)
        (by rw [hv, hhp]; exact hi)
      rw [hv, htop] at hup
      simp only [xmss.xmss_sign_loop.body]
      rw [next_u32 hi (by omega)]
      simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show i < 2 ^ 32 by omega),
        u32_shr_ok hidx32 (show i < 32 by omega), u32_xor_one_eq_sibling,
        xmss_node_eq H HP Q hlen hL hw sk sd a ha i (by omega) _ hbound]
      refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
      rfl
    · simp only [xmss.xmss_sign_loop.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]
  have hadr : (a.setTypeAndClear .wotsHash).setKeyPairAddress idx =
    wotsHashAdrs (wotsLeafAdrs a idx) := rfl
  simp only [xmss.xmss_sign, try_from_usize hhp (show p.hp < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, clone_adrs, ← hd, hloop, wots_hash_eq, set_type_and_clear_eq,
    set_key_pair_address_eq, hadr,
    wots_sign_eq Q hlen hN hn hw hl2 sk sd _ (ha.wotsLeaf hidx32) m, xmssSign_eq_pair,
    encodeXmss, encodeWots, ← hauth]

end Bridge.SlhDsa
