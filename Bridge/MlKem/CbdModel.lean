module

public import LatticeCrypto.MLKEM.Concrete.CBD
import all LatticeCrypto.MLKEM.Concrete.CBD

/-!
# The model's centred binomial sampler, coefficient by coefficient
-/

@[expose] public section

open MLKEM MLKEM.Concrete

namespace Bridge.MlKem

/-- Bit `k` of a byte string, as `0` or `1`; `0` past the end. -/
def streamBit (b : ByteArray) (k : ℕ) : ℕ := if (b[k / 8]!).toNat.testBit (k % 8) then 1 else 0

private theorem foldl_push_list (g : ℕ → ℕ) (acc : Array ℕ) (l : List ℕ) :
    List.foldl (fun a j => a.push (g j)) acc l = acc ++ (l.map g).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp

private theorem fold_bits (f : ℕ → ℕ → ℕ) (acc : Array ℕ) (n : ℕ) :
    List.foldl (fun a k => List.foldl (fun a j => a.push (f k j)) a (List.range' 0 8)) acc
      (List.range' 0 n) = acc ++ Array.ofFn (fun k : Fin (n * 8) => f (k / 8) (k % 8)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat (s := 0) (n := n), List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, foldl_push_list, Array.append_assoc]
    congr 1
    apply Array.ext (by simp; ring)
    intro k h1 h2
    simp only [Array.getElem_append, Array.getElem_ofFn, List.getElem_toArray, List.getElem_map,
      List.getElem_range', Array.size_ofFn]
    split
    · rfl
    · simp only [Array.size_ofFn] at h1 h2 ⊢
      congr 1 <;> omega

private theorem bits_eq (b : ByteArray) :
    (Id.run do
      let mut acc := Array.mkEmpty (b.size * 8)
      for k in [0:b.size] do
        for j in [0:8] do
          acc := acc.push (bitOf (getByteD b k) j)
      return acc) = Array.ofFn (fun k : Fin (b.size * 8) => bitOf (getByteD b (k / 8)) (k % 8)) := by
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind,
    bind_pure]
  have h8 : [:8].size = 8 := rfl
  have hs : [:b.size].size = b.size := by simp [Std.Legacy.Range.size]
  rw [h8, hs, fold_bits (fun k j => bitOf (getByteD b k) j)]
  simp [Array.mkEmpty]
  rfl

private theorem bitOf_eq (b : UInt8) (j : ℕ) (hj : j < 8) :
    bitOf b j = if b.toNat.testBit j then 1 else 0 := by
  have hj' : j.toUInt8.toNat % 8 = j := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  simp only [bitOf, UInt8.toNat_and, UInt8.toNat_shiftRight, UInt8.toNat_one]
  rw [hj', Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (b.toNat >>> j) with h | h <;>
    simp [Nat.one_and_eq_mod_two, h]

private theorem getByteD_eq (b : ByteArray) (i : ℕ) : getByteD b i = b[i]! := by
  unfold getByteD
  by_cases h : i < b.size
  · rw [getElem!_pos b i h]; simp [h]
  · rw [getElem!_neg b i h]; simp [h]; rfl

private theorem bits_getD (b : ByteArray) (k : ℕ) :
    (Array.ofFn (fun k : Fin (b.size * 8) => bitOf (getByteD b (k / 8)) (k % 8))).getD k 0 =
      streamBit b k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  unfold streamBit
  by_cases hk : k < b.size * 8
  · simp only [hk, ↓reduceDIte, Option.getD_some]
    rw [bitOf_eq _ _ (Nat.mod_lt _ (by decide)), getByteD_eq]
  · simp only [hk, ↓reduceDIte, Option.getD_none]
    rw [getElem!_neg b _ (by omega)]
    simp [show (default : UInt8) = 0 from rfl]

/-- **`SamplePolyCBD_2`, coefficient `i`**: the sum of bits `4i, 4i + 1` minus the sum of bits
`4i + 2, 4i + 3`. -/
theorem samplePolyCBD_two_get (b : ByteArray) (i : ℕ) (hi : i < 256) :
    (samplePolyCBD 2 b).get ⟨i, hi⟩ =
      ((streamBit b (4 * i) + streamBit b (4 * i + 1) : ℕ) : Coeff) -
        ((streamBit b (4 * i + 2) + streamBit b (4 * i + 3) : ℕ) : Coeff) := by
  unfold samplePolyCBD
  rw [Vector.get_ofFn]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure]
  have hb := bits_eq b
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure] at hb
  rw [hb]
  have h2 : [:2].size = 2 := rfl
  simp only [h2, List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, bits_getD]
  simp only [show 2 * i * 2 = 4 * i by ring, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  rfl

/-- **`SamplePolyCBD_3`, coefficient `i`**: the sum of bits `6i, 6i + 1, 6i + 2` minus the sum of
bits `6i + 3, 6i + 4, 6i + 5`. -/
theorem samplePolyCBD_three_get (b : ByteArray) (i : ℕ) (hi : i < 256) :
    (samplePolyCBD 3 b).get ⟨i, hi⟩ =
      ((streamBit b (6 * i) + streamBit b (6 * i + 1) + streamBit b (6 * i + 2) : ℕ) : Coeff) -
        ((streamBit b (6 * i + 3) + streamBit b (6 * i + 4) + streamBit b (6 * i + 5) : ℕ) :
          Coeff) := by
  unfold samplePolyCBD
  rw [Vector.get_ofFn]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure]
  have hb := bits_eq b
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, bind_pure] at hb
  rw [hb]
  have h3 : [:3].size = 3 := rfl
  simp only [h3, List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, bits_getD]
  simp only [show 2 * i * 3 = 6 * i by ring, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  rfl

end Bridge.MlKem
