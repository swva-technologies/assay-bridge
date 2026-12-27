module

public import LatticeCrypto.MLKEM.Concrete.Encoding
import all LatticeCrypto.MLKEM.Concrete.Encoding

/-!
# The model's byte encoding, bit by bit

FIPS 203's `ByteEncode_d` and `ByteDecode_d` (Algorithms 5 and 6), as VCVio defines them, stated
bit by bit: bit `j` of byte `i` of `ByteEncode_d f` is bit `(8i + j) mod d` of coefficient
`⌊(8i + j) / d⌋`, and coefficient `n` of `ByteDecode_d b` is the number whose bits are bits
`dn`, …, `dn + d - 1` of `b`. The translated code is proved to compute bits in the same form.
-/

@[expose] public section

open MLKEM MLKEM.Concrete

namespace Bridge.MlKem

/-- Digit `k` of the `d` binary digits of `n < 2^d` is bit `k` of `n`. -/
theorem digitsAppend_getD (d n k : ℕ) (hn : n < 2 ^ d) :
    (Nat.digitsAppend 2 d n).getD k 0 = if n.testBit k then 1 else 0 := by
  have hlen : (Nat.digits 2 n).length ≤ d := (Nat.digits_length_le_iff one_lt_two n).2 hn
  have hbit : (n / 2 ^ k % 2) = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]
  rw [← hbit, Nat.digitsAppend]
  by_cases hk : k < (Nat.digits 2 n).length
  · rw [List.getD_append _ _ _ _ hk, Nat.getD_digits _ _ (le_refl 2)]
  · have hr : (List.replicate (d - (Nat.digits 2 n).length) 0).getD
        (k - (Nat.digits 2 n).length) 0 = 0 := by
      by_cases h : k - (Nat.digits 2 n).length < d - (Nat.digits 2 n).length
      · exact List.getD_replicate (x := 0) h
      · exact List.getD_eq_default _ _ (by simp; omega)
    rw [List.getD_append_right _ _ _ _ (by omega), hr]
    have : n < 2 ^ k := (Nat.digits_length_le_iff one_lt_two n).1 (by omega)
    rw [Nat.div_eq_of_lt this]

/-- `bitOf b j` is bit `j` of `b`. -/
private theorem bitOf_eq (b : UInt8) (j : ℕ) (hj : j < 8) :
    bitOf b j = if b.toNat.testBit j then 1 else 0 := by
  have hj' : j.toUInt8.toNat % 8 = j := by
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  simp only [bitOf, UInt8.toNat_and, UInt8.toNat_shiftRight, UInt8.toNat_one]
  rw [hj']
  rw [Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (b.toNat >>> j) with h | h <;>
    simp [Nat.one_and_eq_mod_two, h]

private theorem ite_bit_inj {p q : Bool} (h : (if p then 1 else 0 : ℕ) = if q then 1 else 0) :
    p = q := by
  cases p <;> cases q <;> simp_all

/-- The bit of the encoding's array of bits. -/
private theorem byteEncode_bits_getD (d : ℕ) (f : Rq) (m : ℕ) (hm : m < 256 * d) :
    (Array.ofFn fun idx : Fin (ringDegree * d) =>
      (Nat.digitsAppend 2 d (((f[idx.val / d]'(by
        have : idx.val < d * 256 := by simpa [ringDegree, Nat.mul_comm] using idx.isLt
        exact Nat.div_lt_of_lt_mul this) : Coeff).val) % 2 ^ d)).getD (idx.val % d) 0).getD m 0 =
      if ((f[m / d]!).val % 2 ^ d).testBit (m % d) then 1 else 0 := by
  have hm' : m < ringDegree * d := by simpa [ringDegree] using hm
  have hmd : m / d < 256 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hm', ↓reduceDIte, Option.getD_some]
  rw [digitsAppend_getD _ _ _ (Nat.mod_lt _ (by positivity))]
  rw [getElem!_pos f (m / d) hmd]; rfl

private theorem byteEncode_testBit' (d : ℕ) (f : Rq) (i : ℕ) (hi : i < 32 * d)
    (j : ℕ) (hj : j < 8) :
    ((byteEncode d f)[i]!).toNat.testBit j = ((f[(8 * i + j) / d]!).val % 2 ^ d).testBit ((8 * i + j) % d) := by
  have hsz : i < (byteEncode d f).size := by rw [byteEncode_size]; exact hi
  rw [getElem!_pos (byteEncode d f) i hsz]
  apply ite_bit_inj
  rw [← bitOf_eq _ _ hj]
  simp only [byteEncode]
  rw [bitsToBytes_getElem]
  set bits := (Array.ofFn fun idx : Fin (ringDegree * d) =>
      (Nat.digitsAppend 2 d (((f[idx.val / d]'(by
        have : idx.val < d * 256 := by simpa [ringDegree, Nat.mul_comm] using idx.isLt
        exact Nat.div_lt_of_lt_mul this) : Coeff).val) % 2 ^ d)).getD (idx.val % d) 0) with hbits
  have hval : ∀ m < 256 * d, bits.getD m 0 =
      if ((f[m / d]!).val % 2 ^ d).testBit (m % d) then 1 else 0 :=
    fun m hm => byteEncode_bits_getD d f m hm
  have hlt : ∀ k : Fin 8, bits.getD (8 * i + k.val) 0 < 2 := by
    intro k
    rw [hval _ (by omega)]
    split <;> omega
  have := bitOf_packByte_fin (fun k => ⟨bits.getD (8 * i + k.val) 0, hlt k⟩) ⟨j, hj⟩
  simp only at this
  rw [this, hval _ (by omega)]

private theorem byteDecode_getElem' (d : ℕ) (b : ByteArray) (hb : 32 * d ≤ b.size) (n : ℕ)
    (hn : n < 256) (N : ℕ) (hN : N < 2 ^ d)
    (hbits : ∀ k < d, N.testBit k = (b[(d * n + k) / 8]!).toNat.testBit ((d * n + k) % 8)) :
    (byteDecode d b).get ⟨n, hn⟩ = (N : Coeff) := by
  unfold byteDecode
  rw [Vector.get_ofFn]
  dsimp only
  congr 1
  conv_rhs => rw [← ofDigits_digitsAppend_two hN]
  congr 1
  apply List.ext_getElem (by simp [Nat.length_digitsAppend (by decide) d hN])
  intro k h1 h2
  have hk : k < d := by simpa using h1
  have hnd : n * d ≤ 255 * d := Nat.mul_le_mul_right _ (by omega)
  have hidx : n * d + k < (bytesToBits b).size := by
    rw [bytesToBits_size]
    omega
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 h2, digitsAppend_getD _ _ _ hN,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some,
    bytesToBits_getElem, bitOf_eq _ _ (Nat.mod_lt _ (by decide)), hbits k hk, Nat.mul_comm d n,
    getElem!_pos b _ (by have : n * d + k < 8 * b.size := by omega
                         omega)]

/-- **Bit `j` of byte `i` of `ByteEncode_d f`** is bit `(8i + j) mod d` of coefficient
`⌊(8i + j) / d⌋`, reduced mod `2^d`. -/
theorem byteEncode_testBit (d : ℕ) (f : Rq) (i : ℕ) (hi : i < 32 * d) (j : ℕ) (hj : j < 8) :
    ((byteEncode d f)[i]!).toNat.testBit j =
      ((f[(8 * i + j) / d]!).val % 2 ^ d).testBit ((8 * i + j) % d) :=
  byteEncode_testBit' d f i hi j hj

/-- **Coefficient `n` of `ByteDecode_d b`** is the number `N < 2^d` whose bit `k` is bit `dn + k` of
`b`. -/
theorem byteDecode_get (d : ℕ) (b : ByteArray) (hb : 32 * d ≤ b.size) (n : ℕ) (hn : n < 256)
    (N : ℕ) (hN : N < 2 ^ d)
    (hbits : ∀ k < d, N.testBit k = (b[(d * n + k) / 8]!).toNat.testBit ((d * n + k) % 8)) :
    (byteDecode d b).get ⟨n, hn⟩ = (N : Coeff) :=
  byteDecode_getElem' d b hb n hn N hN hbits

/-- Byte arrays with the same bits are equal. -/
theorem byteArray_ext_testBit (a b : ByteArray) (hs : a.size = b.size)
    (h : ∀ i < a.size, ∀ j < 8, (a[i]!).toNat.testBit j = (b[i]!).toNat.testBit j) : a = b := by
  apply ByteArray.ext
  apply Array.ext (by simpa using hs)
  intro i h1 h2
  have hi : i < a.size := h1
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · have := h i hi j hj
    rwa [getElem!_pos a i hi, getElem!_pos b i (by omega)] at this
  · have ha := a.data[i].toNat_lt
    have hb := b.data[i].toNat_lt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

end Bridge.MlKem
