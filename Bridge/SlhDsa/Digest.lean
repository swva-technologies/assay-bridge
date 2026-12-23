module

public import Bridge.SlhDsa.Digits
public import Bridge.SlhDsa.Hash
public import HashSig.SLHDSA.GeneralScheme

/-!
# Splitting the message digest

`slh_sign_internal` and `slh_verify_internal` cut the digest of a message into the message of FORS,
the index of the tree and the index of the leaf, and then find the address of the FORS key.
The steps are the same in both functions and are stated once here. The lengths of the
parts come from the const generic parameters of the code.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {A D H HP K LEN M N : Std.Usize} {p : Params}

/-! ## Lengths -/

namespace Sizes

variable (S : Sizes p A D H HP K LEN M N)
include S

/-- The height of the hypertree is small. -/
theorem h_lt : p.h < 100 := by
  have := S.tree_le
  have := S.hp_le
  omega

/-- The number of digest bits for FORS is small. -/
theorem k_mul_a_le : p.k * p.a ≤ 64 * 15 := Nat.mul_le_mul S.k_le S.a_le

/-- The height of a tree is `h / d`. -/
theorem h_div_d : p.h / p.d = p.hp := by
  rw [S.valid.h_eq_layers, Nat.mul_div_cancel_left _ S.valid.d_pos]

/-- The tree index fits in 8 bytes. -/
theorem treeIdxBytes_le : p.treeIdxBytes ≤ 8 := by
  have h1 := S.tree_le
  have h2 : p.treeIdxBytes = (p.h - p.hp + 7) / 8 := rfl
  omega

/-- The leaf index fits in 8 bytes. -/
theorem leafIdxBytes_le : p.leafIdxBytes ≤ 8 := by
  have h1 := S.valid.d_pos
  have h2 : p.leafIdxBytes = (p.h + 8 * p.d - 1) / (8 * p.d) := rfl
  have h3 : p.h ≤ p.d * 24 := by
    rw [S.valid.h_eq_layers]
    exact Nat.mul_le_mul_left _ S.hp_le
  rw [h2, Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- `K * A`. -/
theorem usz_k_mul_a : (K * A : Result Std.Usize) = ok (usz (p.k * p.a)) := by
  have := S.k_mul_a_le
  have := S.k_le
  have := S.a_le
  rw [eq_usz S.k_val, eq_usz S.a_val, usz_mul_ok (by omega) (by omega) (by omega)]

/-- `(K * A).div_ceil(8)`. -/
theorem digestBytes_eq :
    core.num.Usize.div_ceil (usz (p.k * p.a)) 8#usize = ok (usz p.digestBytes) := by
  have := S.k_mul_a_le
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [h8, usz_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `H / D`. -/
theorem usz_h_div_d : (H / D : Result Std.Usize) = ok (usz p.hp) := by
  have := S.h_lt
  have := S.d_le
  rw [eq_usz S.h_val, eq_usz S.d_val, usz_div (by omega) (by omega) S.valid.d_pos.ne', S.h_div_d]

/-- `H - H / D`. -/
theorem usz_h_sub_hp : (H - usz p.hp : Result Std.Usize) = ok (usz (p.h - p.hp)) := by
  have := S.h_lt
  have := S.tree_pos
  rw [eq_usz S.h_val, usz_sub_ok (by omega) (by omega)]

/-- `(H - H / D).div_ceil(8)`. -/
theorem treeIdxBytes_eq :
    core.num.Usize.div_ceil (usz (p.h - p.hp)) 8#usize =
      ok (usz p.treeIdxBytes) := by
  have := S.h_lt
  have := S.tree_pos
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [h8, usz_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `8 * D`. -/
theorem usz_eight_mul_d : (8#usize * D : Result Std.Usize) = ok (usz (8 * p.d)) := by
  have := S.d_le
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [eq_usz S.d_val, h8, usz_mul_ok (by norm_num) (by omega) (by omega)]

/-- `H.div_ceil(8 * D)`. -/
theorem leafIdxBytes_eq :
    core.num.Usize.div_ceil H (usz (8 * p.d)) = ok (usz p.leafIdxBytes) := by
  have := S.h_lt
  have := S.d_le
  have := S.valid.d_pos
  rw [eq_usz S.h_val, usz_div_ceil (by omega) (by omega) (by omega)]
  rfl

/-- `h / d` on `u32`. -/
theorem u32_h_div_d : (u32 p.h / u32 p.d : Result Std.U32) = ok (u32 p.hp) := by
  have := S.h_lt
  have := S.d_le
  rw [u32_div (by omega) (by omega) S.valid.d_pos.ne', S.h_div_d]

/-- `h - h / d` on `u32`. -/
theorem u32_h_sub_hp : (u32 p.h - u32 p.hp : Result Std.U32) = ok (u32 (p.h - p.hp)) :=
  u32_sub_ok (by have := S.h_lt; omega) (by have := S.tree_pos; omega)

/-- `(h - h / d).div_ceil(8)` on `u32`. -/
theorem u32_treeIdxBytes_eq :
    core.num.U32.div_ceil (u32 (p.h - p.hp)) 8#u32 = ok (u32 p.treeIdxBytes) := by
  have := S.h_lt
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  rw [h8, u32_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `8 * d` on `u32`. -/
theorem u32_eight_mul_d : (8#u32 * u32 p.d : Result Std.U32) = ok (u32 (8 * p.d)) := by
  have := S.d_le
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  rw [h8, u32_mul_ok (by norm_num) (by omega) (by omega)]

/-- `h.div_ceil(8 * d)` on `u32`. -/
theorem u32_leafIdxBytes_eq :
    core.num.U32.div_ceil (u32 p.h) (u32 (8 * p.d)) =
      ok (u32 p.leafIdxBytes) := by
  have := S.h_lt
  have := S.d_le
  have := S.valid.d_pos
  rw [u32_div_ceil (by omega) (by omega) (by omega)]
  rfl

/-- `64 - (h - h / d)`. -/
theorem sub_tree_bits_eq :
    (64#u32 - u32 (p.h - p.hp) : Result Std.U32) = ok (u32 (64 - (p.h - p.hp))) := by
  have h64 : (64#u32 : Std.U32) = u32 64 := eq_u32 rfl
  rw [h64, u32_sub_ok (by norm_num) S.tree_le]

/-- The mask of the tree index. -/
theorem tree_mask_eq :
    core.num.U64.MAX >>> u32 (64 - (p.h - p.hp)) = ok (u64 (2 ^ (p.h - p.hp) - 1)) :=
  u64_max_shr_ok S.tree_pos S.tree_le

/-- `64 - h / d`. -/
theorem sub_leaf_bits_eq : (64#u32 - u32 p.hp : Result Std.U32) = ok (u32 (64 - p.hp)) := by
  have := S.hp_le
  have h64 : (64#u32 : Std.U32) = u32 64 := eq_u32 rfl
  rw [h64, u32_sub_ok (by norm_num) (by omega)]

/-- The mask of the leaf index. -/
theorem leaf_mask_eq : core.num.U64.MAX >>> u32 (64 - p.hp) = ok (u64 (2 ^ p.hp - 1)) :=
  u64_max_shr_ok S.valid.hp_pos (by have := S.hp_le; omega)

end Sizes

/-! ## The parts -/

/-- **The three parts of a digest**, as the code reads them. -/
theorem digest_parts_eq (S : Sizes p A D H HP K LEN M N) (dg : Array Std.U8 M)
    (digest : Bytes p.m) (hdg : dg.val = ofBytes digest.toList) :
    ∃ (md tb lb : Slice Std.U8) (t l : ℕ),
      md.val.length = p.digestBytes ∧
      toBytes md.val = (splitDigest p digest).md.toList ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) dg
        { start := 0#usize, «end» := usz p.digestBytes } = ok md ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) dg
        { start := usz p.digestBytes, «end» := usz (p.digestBytes + p.treeIdxBytes) } = ok tb ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) dg
        { start := usz (p.digestBytes + p.treeIdxBytes),
          «end» := usz (p.digestBytes + p.treeIdxBytes + p.leafIdxBytes) } = ok lb ∧
      helpers.to_int tb (u32 p.treeIdxBytes) = ok (u64 t) ∧
      u64 t &&& u64 (2 ^ (p.h - p.hp) - 1) = u64 (splitDigest p digest).idxTree.val ∧
      helpers.to_int lb (u32 p.leafIdxBytes) = ok (u64 l) ∧
      u64 l &&& u64 (2 ^ p.hp - 1) = u64 (splitDigest p digest).idxLeaf.val := by
  have hka := S.k_mul_a_le
  have hh := S.h_lt
  have hhp := S.hp_le
  have hM : M.val = p.digestBytes + p.treeIdxBytes + p.leafIdxBytes := S.m_val
  have hdb : p.digestBytes = (p.k * p.a + 8 - 1) / 8 := rfl
  have htb : p.treeIdxBytes = (p.h - p.hp + 8 - 1) / 8 := rfl
  have hlb := S.leafIdxBytes_le
  have hdl : dg.val.length = M.val := by simp
  have hv1 : (usz p.digestBytes).val = p.digestBytes := usz_val (by omega)
  have hv2 : (usz (p.digestBytes + p.treeIdxBytes)).val = p.digestBytes + p.treeIdxBytes :=
    usz_val (by omega)
  have hv3 : (usz (p.digestBytes + p.treeIdxBytes + p.leafIdxBytes)).val =
      p.digestBytes + p.treeIdxBytes + p.leafIdxBytes := by
    apply usz_val
    have h1 := S.d_le
    have h2 : p.leafIdxBytes ≤ p.h + 8 * p.d - 1 := Nat.div_le_self _ _
    omega
  obtain ⟨md, hmd, hmdi⟩ := array_index_range dg 0#usize (usz p.digestBytes) (by simp) (by omega)
  obtain ⟨tb, htbv, htbi⟩ := array_index_range dg (usz p.digestBytes)
    (usz (p.digestBytes + p.treeIdxBytes)) (by omega) (by omega)
  obtain ⟨lb, hlbv, hlbi⟩ := array_index_range dg (usz (p.digestBytes + p.treeIdxBytes))
    (usz (p.digestBytes + p.treeIdxBytes + p.leafIdxBytes)) (by omega) (by omega)
  rw [hv1] at hmd
  rw [hv1, hv2, Nat.add_sub_cancel_left] at htbv
  rw [hv2, hv3, Nat.add_sub_cancel_left] at hlbv
  refine ⟨md, tb, lb, _, _, by rw [hmd]; simp; omega, ?_, hmdi, htbi, hlbi,
    to_int_eq tb p.treeIdxBytes (by rw [htbv]; simp [hM]; omega) S.treeIdxBytes_le, ?_,
    to_int_eq lb p.leafIdxBytes (by rw [hlbv]; simp [hM]) hlb, ?_⟩
  · rw [splitDigest_md_toList, hmd, hdg]
    simp [toBytes, ofBytes, ← List.map_take, Function.comp_def]
  · rw [u64_and_mask _ S.tree_le, splitDigest_idxTree_val, htbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]
  · rw [u64_and_mask _ (by omega), splitDigest_idxLeaf_val, hlbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]

end Bridge.SlhDsa
