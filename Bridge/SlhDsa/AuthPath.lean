module

public import Bridge.Refine.Nat
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Monadic

/-!
# Honest authentication paths, entry by entry

Entry `j` of the path of leaf `idx` is the node next to the ancestor of the leaf at height `j`.
The code computes its index as `(idx >> j) ^ 1`.
-/

@[expose] public section

open PerfectMerkleTree Bridge.Refine

universe u

namespace Bridge.SlhDsa

variable {Y : Type u}

/-- Entry `j` of an authentication path. -/
theorem intrinsicAuthPath_getElem (leaf : ℕ → Y) (nodeHash : ℕ → ℕ → Y → Y → Y) (idx z j : ℕ)
    (hj : j < z) :
    (intrinsicAuthPath leaf nodeHash idx z)[j] =
      merkleRoot leaf nodeHash j (sibling (idx / 2 ^ j)) := by
  rw [← authPath_getElem_eq_merkleRoot leaf nodeHash idx z j hj, ← Vector.getElem_toList]
  · simp only [intrinsicAuthPath_toList]
  · simpa using hj

/-- The index of the node next to node `i`, as the code computes it. -/
theorem u32_xor_one_eq_sibling (i : ℕ) : u32 i ^^^ 1#u32 = u32 (sibling i) := by
  rw [u32_xor_one, sibling_eq_xor]

/-- The node next to one of the leftmost `2 * n` nodes is one of them. -/
theorem sibling_lt {i n : ℕ} (h : i < 2 * n) : sibling i < 2 * n := by
  unfold sibling
  split_ifs <;> omega

end Bridge.SlhDsa
