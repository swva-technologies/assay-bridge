module

public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed

/-!
# Climbing a Merkle tree, one level at a time

VCVio defines `PerfectMerkleTree.climb`, the root recovered from a leaf and an authentication
path, by recursion on the tree from the root down. An implementation goes from the leaf up, in a
loop. `climb_eq_foldl` states the model in that form, for every path, honest or not.
-/

@[expose] public section

open BinaryTree AddressedMerkleTree InductiveMerkleTree PerfectMerkleTree

universe u

namespace Bridge.SlhDsa

variable {Y : Type u}

/-- One level of the climb from the leaf at `idx`: the node at height `j` and its sibling `s`,
in the order given by bit `j` of `idx`, are hashed to the node at height `j + 1`. -/
def climbStep (nodeHash : ℕ → ℕ → Y → Y → Y) (idx j : ℕ) (node s : Y) : Y :=
  if idx / 2 ^ j % 2 = 0 then nodeHash (j + 1) (idx / 2 ^ (j + 1)) node s
  else nodeHash (j + 1) (idx / 2 ^ (j + 1)) s node

/-- Without siblings the climb stays at the leaf. -/
@[simp] theorem climb_nil (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) :
    climb nodeHash idx node [] = node := rfl

/-- The last sibling of the path is used at the root. -/
theorem climb_concat (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y)
    (s : Y) :
    climb nodeHash idx node (auth ++ [s]) =
      climbStep nodeHash idx auth.length (climb nodeHash idx node auth) s := by
  have hlen : (auth ++ [s]).length = auth.length + 1 := by simp
  have hdiv : idx / 2 ^ (auth.length + 1) = idx / 2 ^ auth.length / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have key : ∀ (i : SkeletonLeafIndex (Skeleton.perfect (auth.length + 1)))
      (_ : i = SkeletonLeafIndex.ofNat (auth.length + 1) idx)
      (h : (s :: auth.reverse).length = i.depth),
      getPutativeRootAddressedWithHash (nodeHashAt nodeHash (auth.length + 1)
        (idx / 2 ^ (auth.length + 1))) i node ⟨s :: auth.reverse, h⟩ =
      climbStep nodeHash idx auth.length (climb nodeHash idx node auth) s := by
    intro i hi h
    rw [SkeletonLeafIndex.ofNat] at hi
    unfold climbStep
    split_ifs at hi ⊢ with hbit
    · subst hi
      have ht : idx / 2 ^ auth.length = 2 * (idx / 2 ^ (auth.length + 1)) := by omega
      rw [climb, ht]
      rfl
    · subst hi
      have ht : idx / 2 ^ auth.length = 2 * (idx / 2 ^ (auth.length + 1)) + 1 := by omega
      rw [climb, ht]
      rfl
  rw [climb_eq nodeHash idx node _ hlen]
  have hrev : (auth ++ [s]).reverse = s :: auth.reverse := by simp
  simp only [hrev]
  exact key _ rfl _

/-- **The climb as a loop** over the levels, from the leaf up. -/
theorem climb_eq_foldl (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y)
    (d : Y) :
    climb nodeHash idx node auth =
      (List.range auth.length).foldl
        (fun x j => climbStep nodeHash idx j x (auth.getD j d)) node := by
  induction auth using List.reverseRecOn with
  | nil => rfl
  | append_singleton auth s ih =>
    rw [climb_concat, ih, List.length_append, List.length_singleton, List.range_succ,
      List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    · refine List.foldl_ext _ _ _ fun x j hj => ?_
      have : j < auth.length := List.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    · simp

/-- The climb over the first `k` levels, siblings read with the default value `d`. -/
def climbTo (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y) (d : Y) :
    ℕ → Y
  | 0 => node
  | k + 1 => climbStep nodeHash idx k (climbTo nodeHash idx node auth d k) (auth.getD k d)

/-- The climb over all levels. -/
theorem climb_eq_climbTo (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) (auth : List Y)
    (d : Y) : climb nodeHash idx node auth = climbTo nodeHash idx node auth d auth.length := by
  rw [climb_eq_foldl nodeHash idx node auth d]
  generalize auth.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

end Bridge.SlhDsa
