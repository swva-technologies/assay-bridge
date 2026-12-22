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
theorem k_mul_a_le : p.k * p.a ≤ 64 * 24 := Nat.mul_le_mul S.k_le S.a_le

/-- The height of a tree is `h / d`. -/
theorem h_div_d : p.h / p.d = p.hp := by
  rw [S.valid.h_eq_layers, Nat.mul_div_cancel_left _ S.valid.d_pos]

/-- The number of bytes of the leaf index is small. -/
theorem leafIdxBytes_lt : p.leafIdxBytes < 2 ^ 32 := by
  have := S.h_lt
  have := S.d_le
  exact (Nat.div_le_self _ _).trans_lt (by omega)

/-- `(K * A).div_ceil(8)`. -/
theorem digestBytes_eq :
    core.num.Usize.div_ceil (Std.Usize.wrapping_mul K A) 8#usize = ok (usz p.digestBytes) := by
  have := S.k_mul_a_le
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [eq_usz S.k_val, eq_usz S.a_val, usz_mul, h8,
    usz_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `H / D`. -/
theorem usz_h_div_d : (H / D : Result Std.Usize) = ok (usz p.hp) := by
  have := S.h_lt
  have := S.d_le
  rw [eq_usz S.h_val, eq_usz S.d_val, usz_div (by omega) (by omega) S.valid.d_pos.ne', S.h_div_d]

/-- `(H - H / D).div_ceil(8)`. -/
theorem treeIdxBytes_eq :
    core.num.Usize.div_ceil (Std.Usize.wrapping_sub H (usz p.hp)) 8#usize =
      ok (usz p.treeIdxBytes) := by
  have := S.h_lt
  have := S.tree_pos
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [eq_usz S.h_val, usz_sub (by omega), h8, usz_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `H.div_ceil(8 * D)`. -/
theorem leafIdxBytes_eq :
    core.num.Usize.div_ceil H (Std.Usize.wrapping_mul 8#usize D) = ok (usz p.leafIdxBytes) := by
  have := S.h_lt
  have := S.d_le
  have := S.valid.d_pos
  have h8 : (8#usize : Std.Usize) = usz 8 := eq_usz rfl
  rw [eq_usz S.h_val, eq_usz S.d_val, h8, usz_mul,
    usz_div_ceil (by omega) (by omega) (by omega)]
  rfl

/-- `h / d` on `u32`. -/
theorem u32_h_div_d : (u32 p.h / u32 p.d : Result Std.U32) = ok (u32 p.hp) := by
  have := S.h_lt
  have := S.d_le
  rw [u32_div (by omega) (by omega) S.valid.d_pos.ne', S.h_div_d]

/-- `h - h / d` on `u32`. -/
theorem u32_h_sub_hp : Std.U32.wrapping_sub (u32 p.h) (u32 p.hp) = u32 (p.h - p.hp) :=
  u32_sub (by have := S.tree_pos; omega)

/-- `(h - h / d).div_ceil(8)` on `u32`. -/
theorem u32_treeIdxBytes_eq :
    core.num.U32.div_ceil (u32 (p.h - p.hp)) 8#u32 = ok (u32 p.treeIdxBytes) := by
  have := S.h_lt
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  rw [h8, u32_div_ceil (by omega) (by norm_num) (by norm_num)]
  rfl

/-- `h.div_ceil(8 * d)` on `u32`. -/
theorem u32_leafIdxBytes_eq :
    core.num.U32.div_ceil (u32 p.h) (Std.U32.wrapping_mul 8#u32 (u32 p.d)) =
      ok (u32 p.leafIdxBytes) := by
  have := S.h_lt
  have := S.d_le
  have := S.valid.d_pos
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  rw [h8, u32_mul, u32_div_ceil (by omega) (by omega) (by omega)]
  rfl

/-- The mask of the tree index. -/
theorem tree_mask_eq : Std.U64.wrapping_shr core.num.U64.MAX
    (Std.U32.wrapping_sub 64#u32 (u32 (p.h - p.hp))) = u64 (2 ^ (p.h - p.hp) - 1) := by
  have h64 : (64#u32 : Std.U32) = u32 64 := eq_u32 rfl
  rw [h64, u32_sub S.tree_le, u64_max_shr S.tree_pos S.tree_le]

/-- The mask of the leaf index. -/
theorem leaf_mask_eq : Std.U64.wrapping_shr core.num.U64.MAX
    (Std.U32.wrapping_sub 64#u32 (u32 p.hp)) = u64 (2 ^ p.hp - 1) := by
  have := S.hp_le
  have h64 : (64#u32 : Std.U32) = u32 64 := eq_u32 rfl
  rw [h64, u32_sub (by omega), u64_max_shr S.valid.hp_pos (by omega)]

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
  have hlb := S.leafIdxBytes_lt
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
    to_int_eq tb p.treeIdxBytes (by rw [htbv]; simp; omega) (by omega), ?_,
    to_int_eq lb p.leafIdxBytes (by rw [hlbv]; simp; omega) hlb, ?_⟩
  · rw [splitDigest_md_toList, hmd, hdg]
    simp [toBytes, ofBytes, ← List.map_take, Function.comp_def]
  · rw [u64_and_mask _ S.tree_le, splitDigest_idxTree_val, htbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]
  · rw [u64_and_mask _ (by omega), splitDigest_idxLeaf_val, hlbv, hdg]
    simp [toBytes, ofBytes, ← List.map_take, ← List.map_drop, Function.comp_def, List.take_take]

end Bridge.SlhDsa
