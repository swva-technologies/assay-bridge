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

private theorem testBit_toUInt8 (x j : ℕ) (hj : j < 8) : x.toUInt8.toNat.testBit j = x.testBit j := by
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hj]

private theorem testBit_div_256 (x j : ℕ) : (x / 256).testBit j = x.testBit (j + 8) :=
  Nat.testBit_div_two_pow (n := 8) x j

private theorem testBit_div_16 (x j : ℕ) : (x / 16).testBit j = x.testBit (j + 4) :=
  Nat.testBit_div_two_pow (n := 4) x j

private theorem testBit_mod_16 (x j : ℕ) : (x % 16).testBit j = (decide (j < 4) && x.testBit j) :=
  Nat.testBit_mod_two_pow x 4 j

private theorem byteEncode12Vec_testBit' {k : ℕ} (v : TqVec k) (p : ℕ) (hp : p < k) (i : ℕ)
    (hi : i < 384) (j : ℕ) (hj : j < 8) :
    ((byteEncode12Vec v)[384 * p + i]!).toNat.testBit j =
      ((v[p]'hp).coeffs[(8 * i + j) / 12]!).val.testBit ((8 * i + j) % 12) := by
  have hsz : 384 * p + i < (byteEncode12Vec v).size := by
    rw [byteEncode12Vec_size]; nlinarith
  rw [getElem!_pos (byteEncode12Vec v) _ hsz, ByteArray.getElem_eq_getElem_data]
  simp only [byteEncode12Vec, Array.getElem_ofFn, byteEncode12VecByte]
  have e1 : (384 * p + i) / 384 = p := by omega
  have e2 : (384 * p + i) % 384 = i := by omega
  simp only [e1, e2, byteEncode12PolyByte]
  have ha := ((v[p]'hp).coeffs[2 * (i / 3)]'(by exact (show 2 * (i / 3) < 256 by omega))).val_lt
  have hq : modulus = 3329 := rfl
  have hb := ((v[p]'hp).coeffs[2 * (i / 3) + 1]'(by exact (show 2 * (i / 3) + 1 < 256 by omega))).val_lt
  have g0 : ∀ n (h : n < 256), (v[p]'hp).coeffs[n]! = (v[p]'hp).coeffs[n]'(by exact h) :=
    fun n h => getElem!_pos (v[p]'hp).coeffs n _
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
  · simp only [h, testBit_toUInt8 _ _ hj]
    rw [show (8 * i + j) / 12 = 2 * (i / 3) by omega, show (8 * i + j) % 12 = j by omega,
      g0 _ (by omega)]
    rfl
  · simp only [h, testBit_toUInt8 _ _ hj]
    rw [Nat.add_comm, show 16 = 2 ^ 4 by rfl, Nat.testBit_two_pow_mul_add _ (by omega)]
    by_cases hj4 : j < 4
    · simp only [hj4, ↓reduceIte]
      rw [ show (8 * i + j) / 12 = 2 * (i / 3) by omega,
        show (8 * i + j) % 12 = j + 8 by omega, g0 _ (by omega), testBit_div_256]
      rfl
    · simp only [hj4, ↓reduceIte]
      rw [ show (8 * i + j) / 12 = 2 * (i / 3) + 1 by omega,
        show (8 * i + j) % 12 = j - 4 by omega, g0 _ (by omega), Nat.testBit_mod_two_pow]
      simp only [show j - 4 < 4 by omega, decide_true, Bool.true_and]
      rfl
  · simp only [h, testBit_toUInt8 _ _ hj]
    rw [show (8 * i + j) / 12 = 2 * (i / 3) + 1 by omega, show (8 * i + j) % 12 = j + 4 by omega,
      g0 _ (by omega), testBit_div_16]
    rfl

private theorem getByteD_eq (b : ByteArray) (i : ℕ) : getByteD b i = b[i]! := by
  unfold getByteD
  by_cases h : i < b.size
  · rw [getElem!_pos b i h]; simp [h]
  · rw [getElem!_neg b i h]; simp [h]; rfl

private theorem testBit_byte_ge (b : UInt8) (t : ℕ) (ht : 8 ≤ t) : b.toNat.testBit t = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (n := 2) (by decide) ht))

private theorem byteDecode12Vec_get' (k : ℕ) (bytes : ByteArray) (p : ℕ) (hp : p < k) (n : ℕ)
    (hn : n < 256) (N : ℕ) (hN : N < 4096)
    (hbits : ∀ t < 12, N.testBit t =
      (bytes[384 * p + (12 * n + t) / 8]!).toNat.testBit ((12 * n + t) % 8)) :
    ((byteDecode12Vec k bytes)[p]'hp).coeffs.get ⟨n, hn⟩ = (N : Coeff) := by
  unfold byteDecode12Vec
  rw [Vector.getElem_ofFn]
  simp only [byteDecode12VecPoly, getByteD_eq]
  rw [Vector.get_ofFn]
  dsimp only
  have hNt : ∀ t, 12 ≤ t → N.testBit t = false := fun t ht =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (n := 2) (by decide) ht))
  split
  · rename_i h
    congr 1
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.add_comm, show 256 = 2 ^ 8 by rfl, Nat.testBit_two_pow_mul_add _ (UInt8.toNat_lt _),
      testBit_mod_16]
    by_cases ht : t < 12
    · rw [hbits t ht]
      by_cases h8 : t < 8
      · simp only [h8, ↓reduceIte]
        rw [show 384 * p + (12 * n + t) / 8 = p * 384 + 3 * (n / 2) by omega,
          show (12 * n + t) % 8 = t by omega]
      · simp only [h8, ↓reduceIte, show t - 8 < 4 by omega, decide_true, Bool.true_and]
        rw [show 384 * p + (12 * n + t) / 8 = p * 384 + (3 * (n / 2) + 1) by omega,
          show (12 * n + t) % 8 = t - 8 by omega]
    · rw [hNt t (by omega)]
      simp [show ¬ t < 8 by omega, show ¬ t - 8 < 4 by omega]
  · rename_i h
    congr 1
    apply Nat.eq_of_testBit_eq
    intro t
    have hb1 := UInt8.toNat_lt (bytes[p * 384 + (3 * (n / 2) + 1)]!)
    rw [Nat.add_comm, show 16 = 2 ^ 4 by rfl, Nat.testBit_two_pow_mul_add _ (by omega),
      ← show 16 = 2 ^ 4 by rfl, testBit_div_16]
    by_cases ht : t < 12
    · rw [hbits t ht]
      by_cases h4 : t < 4
      · simp only [h4, ↓reduceIte]
        rw [show 384 * p + (12 * n + t) / 8 = p * 384 + (3 * (n / 2) + 1) by omega,
          show (12 * n + t) % 8 = t + 4 by omega]
      · simp only [h4, ↓reduceIte]
        rw [show 384 * p + (12 * n + t) / 8 = p * 384 + (3 * (n / 2) + 2) by omega,
          show (12 * n + t) % 8 = t - 4 by omega]
    · rw [hNt t (by omega)]
      simp only [show ¬ t < 4 by omega, ↓reduceIte]
      exact testBit_byte_ge _ _ (by omega)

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

/-- **Bit `j` of byte `384p + i` of the 12-bit encoding of a vector** is bit `(8i + j) mod 12`
of coefficient `⌊(8i + j) / 12⌋` of polynomial `p`. -/
theorem byteEncode12Vec_testBit {k : ℕ} (v : TqVec k) (p : ℕ) (hp : p < k) (i : ℕ)
    (hi : i < 384) (j : ℕ) (hj : j < 8) :
    ((byteEncode12Vec v)[384 * p + i]!).toNat.testBit j =
      ((v[p]'hp).coeffs[(8 * i + j) / 12]!).val.testBit ((8 * i + j) % 12) :=
  byteEncode12Vec_testBit' v p hp i hi j hj

/-- **Coefficient `n` of polynomial `p` of the 12-bit decoding of a vector** is the number
`N < 2^12` whose bit `t` is bit `12n + t` of the bytes from `384p` on. -/
theorem byteDecode12Vec_get (k : ℕ) (bytes : ByteArray) (p : ℕ) (hp : p < k) (n : ℕ)
    (hn : n < 256) (N : ℕ) (hN : N < 4096)
    (hbits : ∀ t < 12, N.testBit t =
      (bytes[384 * p + (12 * n + t) / 8]!).toNat.testBit ((12 * n + t) % 8)) :
    ((byteDecode12Vec k bytes)[p]'hp).coeffs.get ⟨n, hn⟩ = (N : Coeff) :=
  byteDecode12Vec_get' k bytes p hp n hn N hN hbits

/-- Byte `32dp + j` of the `d`-bit encoding of a vector is byte `j` of the encoding of polynomial
`p`. -/
theorem byteEncodeVec_getElem! {d k : ℕ} (hd : 0 < d) (v : RqVec k) {p j : ℕ} (hp : p < k)
    (hj : j < 32 * d) :
    (byteEncodeVec d v)[p * (32 * d) + j]! = (byteEncode d (v[p]'hp))[j]! := by
  have := getByteD_byteEncodeVec hd v hp hj
  rwa [getByteD_eq, getByteD_eq] at this

/-- Polynomial `p` of the `d`-bit decoding of a vector is the decoding of the `32d` bytes from
`32dp` on. -/
theorem byteDecodeVec_getElem (d k : ℕ) (bytes : ByteArray) (p : ℕ) (hp : p < k) :
    (byteDecodeVec d k bytes)[p]'hp = byteDecode d (ByteArray.mk (Array.ofFn fun j : Fin (32 * d) =>
      bytes[p * (32 * d) + j.val]!)) := by
  simp only [byteDecodeVec, Vector.getElem_ofFn, getByteD_eq]

/-- The message encoding is `ByteEncode_1`. -/
theorem byteEncode1Msg_eq (f : Rq) : ByteArray.mk (byteEncode1Msg f).toArray = byteEncode 1 f :=
  byteArray_byteEncode1Msg f

/-- The message decoding is `ByteDecode_1`. -/
theorem byteDecode1Msg_eq (msg : Message) :
    byteDecode1Msg msg = byteDecode 1 (ByteArray.mk msg.toArray) :=
  byteDecode1Msg_eq_byteDecode1 msg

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
