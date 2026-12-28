module

public import LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# The model's bit packing, bit by bit

FIPS 204's `SimpleBitPack` and `BitPack` (Algorithms 16 and 17), and their inverses (Algorithms
18 and 19), as VCVio defines them, stated bit by bit: bit `j` of byte `i` of the packing of the
numbers `v₀, v₁, …` at width `w` is bit `(8i + j) mod w` of `v_{⌊(8i + j) / w⌋}`
(`PackedBits`), and number `n` of an unpacking is the number whose bits are bits
`wn`, …, `wn + w - 1` of the bytes. The translated code is proved to compute bits in the same form.
-/

@[expose] public section

open MLDSA MLDSA.Concrete

namespace Bridge.MlDsa

/-- The bytes `bytes` hold the numbers `vals`, `w` bits each, least significant bit first. -/
def PackedBits (w : ℕ) (vals : ℕ → ℕ) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, ∀ j < 8,
    (bytes.getD i 0).toNat.testBit j = (vals ((8 * i + j) / w)).testBit ((8 * i + j) % w)

/-- Bytes hold numbers that agree with `vals` on the first `N` indices when `N` numbers of `w`
bits cover them. -/
theorem PackedBits.congr {w N : ℕ} {vals vals' : ℕ → ℕ} {l : List UInt8} (hw : 0 < w)
    (hN : 8 * l.length ≤ N * w) (hv : ∀ n < N, vals n = vals' n) (h : PackedBits w vals l) :
    PackedBits w vals' l := by
  intro i hi j hj
  rw [h i hi j hj, hv]
  rw [Nat.div_lt_iff_lt_mul hw]
  omega

/-- Two byte strings of one length that hold the same numbers are equal. -/
theorem PackedBits.eq {w : ℕ} {vals : ℕ → ℕ} {l l' : List UInt8} (hl : l.length = l'.length)
    (h : PackedBits w vals l) (h' : PackedBits w vals l') : l = l' := by
  apply List.ext_getElem hl
  intro i h1 h2
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · have e := h i h1 j hj
    have e' := h' i h2 j hj
    rw [List.getD_eq_getElem _ _ h1] at e
    rw [List.getD_eq_getElem _ _ h2] at e'
    rw [e, e']
  · have ha := l[i].toNat_lt
    have hb := l'[i].toNat_lt
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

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

theorem div_two_pow_mod_two (v k : ℕ) : v / 2 ^ k % 2 = if v.testBit k then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

/-- The size of a packing. -/
private theorem packNatArray_size (vals : Array ℕ) (w : ℕ) :
    (packNatArray vals w).size = (vals.size * w + 7) / 8 := by
  rw [packNatArray_eq]
  simp only [bitsToBytes, ByteArray.size, Array.size_ofFn]
  rw [show (Array.mk (packBitsList vals w)).size = (packBitsList vals w).length from rfl,
    packBitsList_length]

/-- A packing holds its numbers bit by bit. -/
private theorem packNatArray_bits (vals : Array ℕ) (w : ℕ) (hw : 0 < w) :
    PackedBits w (fun n => vals.getD n 0) (packNatArray vals w).data.toList := by
  intro i hi j hj
  have hsz : i < (packNatArray vals w).size := by rw [ByteArray.size, ← Array.length_toList]; exact hi
  have hbl : (packBitsList vals w).length = vals.size * w := packBitsList_length _ _
  have hbit : ∀ m, (Array.mk (packBitsList vals w)).getD m 0 =
      if (vals.getD (m / w) 0).testBit (m % w) then 1 else 0 := by
    intro m
    by_cases hm : m < vals.size * w
    · have h1 : m / w < vals.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
      have e := packBitsList_getD vals w (m / w) (m % w) h1 (Nat.mod_lt _ hw)
      rw [Nat.div_add_mod'] at e
      rw [← div_two_pow_mod_two, ← e, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      simp
    · have h1 : vals.size ≤ m / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
      have h2 : vals.getD (m / w) 0 = 0 := by simp [Array.getD, show ¬ m / w < vals.size by omega]
      rw [h2, Array.getD_eq_getD_getElem?]
      simp [hbl, show ¬ m < vals.size * w by omega]
  have hlt : ∀ k : Fin 8, (Array.mk (packBitsList vals w)).getD (8 * i + k.val) 0 < 2 := by
    intro k; rw [hbit]; split <;> omega
  apply ite_bit_inj
  rw [← bitOf_eq _ _ hj, ← hbit]
  rw [List.getD_eq_getElem _ _ hi, Array.getElem_toList]
  have e := getByteD_bitsToBytes (Array.mk (packBitsList vals w)) i
    (by rw [packNatArray_size] at hsz; simpa [hbl] using hsz)
  rw [← packNatArray_eq] at e
  have hg : getByteD (packNatArray vals w) i = (packNatArray vals w)[i] := by
    simp [getByteD, hsz]
  rw [← ByteArray.getElem_eq_getElem_data, ← hg, e]
  have := bitOf_packByte_fin (fun k => ⟨_, hlt k⟩) ⟨j, hj⟩
  simpa using this

/-! ## Polynomials -/

/-- Coefficient `n` of `f` as a natural number in `[0, q)`, and zero past the last coefficient. -/
def coeffNat (f : Rq) (n : ℕ) : ℕ := if h : n < 256 then (f.get ⟨n, h⟩).val else 0

/-- `b` minus the centred coefficient `n` of `f`, the number `BitPack` writes, and zero past the
last coefficient. -/
def shiftedNat (b : ℤ) (f : Rq) (n : ℕ) : ℕ :=
  if h : n < 256 then (b - LatticeCrypto.centeredRepr (f.get ⟨n, h⟩)).toNat else 0

private theorem getD_ofFn_coeff (g : Fin ringDegree → ℕ) (n : ℕ) :
    (Array.ofFn g).getD n 0 = if h : n < 256 then g ⟨n, h⟩ else 0 := by
  have hr : ringDegree = 256 := rfl
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : n < 256
  · simp only [hr, h, ↓reduceDIte, Option.getD_some]
  · simp only [hr, h, ↓reduceDIte, Option.getD_none]

/-- The size of `SimpleBitPack`. -/
theorem simpleBitPackPoly_size_eq (f : Rq) (b : ℕ) :
    (simpleBitPackPoly f b).size = 32 * simpleWidth b := by
  rw [simpleBitPackPoly, packNatArray_size]
  simp only [Array.size_ofFn, ringDegree]
  omega

/-- **`SimpleBitPack` holds the coefficients bit by bit.** -/
theorem simpleBitPackPoly_bits (f : Rq) (b : ℕ) :
    PackedBits (simpleWidth b) (coeffNat f) (simpleBitPackPoly f b).data.toList := by
  have e := packNatArray_bits (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth b)
    (by simp [simpleWidth])
  intro i hi j hj
  have := e i hi j hj
  dsimp only at this
  rw [getD_ofFn_coeff] at this
  exact this

/-- The size of `BitPack`. -/
theorem bitPackPoly_size_eq (f : Rq) (a b : ℤ) :
    (bitPackPoly f a b).size = 32 * rangeWidth a b := by
  rw [bitPackPoly, packNatArray_size]
  simp only [Array.size_ofFn, ringDegree]
  omega

/-- **`BitPack` holds `b` minus the centred coefficients bit by bit.** -/
theorem bitPackPoly_bits (f : Rq) (a b : ℤ) :
    PackedBits (rangeWidth a b) (shiftedNat b f) (bitPackPoly f a b).data.toList := by
  have e := packNatArray_bits (Array.ofFn fun i : Fin ringDegree =>
    Int.toNat (b - LatticeCrypto.centeredRepr (f.get i))) (rangeWidth a b) (by simp [rangeWidth])
  intro i hi j hj
  have := e i hi j hj
  dsimp only at this
  rw [getD_ofFn_coeff] at this
  exact this

/-! ## Unpacking -/

private theorem getByteD_testBit_eq_bitOf (bytes : ByteArray) (m : ℕ) :
    (bytesToBits bytes).getD m 0 = if (getByteD bytes (m / 8)).toNat.testBit (m % 8) then 1 else 0 := by
  by_cases h : m < (bytesToBits bytes).size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some,
      bytesToBits_getElem, bitOf_eq _ _ (Nat.mod_lt _ (by decide))]
  · have hs := bytesToBits_size bytes
    have hm : bytes.size ≤ m / 8 := by omega
    have hg : getByteD bytes (m / 8) = 0 := by simp [getByteD, show ¬ m / 8 < bytes.size by omega]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), hg]
    simp

private theorem ofDigits_testBit (w N : ℕ) (hN : N < 2 ^ w) (B : ℕ → ℕ)
    (hB : ∀ t < w, B t = if N.testBit t then 1 else 0) :
    Nat.ofDigits 2 (List.ofFn fun j : Fin w => B j.val) = N := by
  have e : (List.ofFn fun j : Fin w => B j.val) = List.ofFn fun j : Fin w => (N / 2 ^ j.val) % 2 := by
    congr 1; funext j; rw [hB j.val j.isLt, div_two_pow_mod_two]
  rw [e, ofDigits_bits N w hN]

/-- **Coefficient `n` of `SimpleBitUnpack`** is the number `N < 2^w` whose bit `t` is bit
`wn + t` of the bytes. -/
theorem simpleBitUnpackPoly_get (bytes : ByteArray) (b : ℕ) (n : ℕ) (hn : n < 256) (N : ℕ)
    (hN : N < 2 ^ simpleWidth b)
    (hbits : ∀ t < simpleWidth b, N.testBit t =
      (getByteD bytes ((simpleWidth b * n + t) / 8)).toNat.testBit ((simpleWidth b * n + t) % 8)) :
    (simpleBitUnpackPoly bytes b).get ⟨n, hn⟩ = (N : Coeff) := by
  simp only [simpleBitUnpackPoly, Vector.get_ofFn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [unpackNatArray_size, ringDegree, hn]),
    Option.getD_some, unpackNatArray_getElem]
  congr 1
  refine ofDigits_testBit _ N hN (fun t => (bytesToBits bytes).getD (n * _ + t) 0) fun t ht => ?_
  rw [getByteD_testBit_eq_bitOf, Nat.mul_comm, ← hbits t ht]

/-- **Coefficient `n` of `BitUnpack`** is `b - N` for the number `N < 2^w` whose bit `t` is bit
`wn + t` of the bytes. -/
theorem bitUnpackPoly_get_eq (bytes : ByteArray) (a b : ℤ) (n : ℕ) (hn : n < 256) (N : ℕ)
    (hN : N < 2 ^ rangeWidth a b)
    (hbits : ∀ t < rangeWidth a b, N.testBit t =
      (getByteD bytes ((rangeWidth a b * n + t) / 8)).toNat.testBit ((rangeWidth a b * n + t) % 8)) :
    (bitUnpackPoly bytes a b).get ⟨n, hn⟩ = ((b - (N : ℤ) : ℤ) : Coeff) := by
  simp only [bitUnpackPoly, Vector.get_ofFn]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [unpackNatArray_size, ringDegree, hn]),
    Option.getD_some, unpackNatArray_getElem]
  congr 3
  refine ofDigits_testBit _ N hN (fun t => (bytesToBits bytes).getD (n * _ + t) 0) fun t ht => ?_
  rw [getByteD_testBit_eq_bitOf, Nat.mul_comm, ← hbits t ht]

/-! ## Vectors and keys -/

/-- The bytes of `pkEncode`. -/
theorem pkEncode_toList (p : Params) (rho : Bytes 32) (t1 : Vector Power2High p.k) :
    (pkEncode p rho t1).data.toList =
      rho.toList ++ (t1.toList.map fun f => (polyT1Pack f).data.toList).flatten := by
  simp only [pkEncode, ByteArray.data_append, Array.toList_append, vectorToByteArray]
  rw [packPolyVector_data_toList]
  rfl

/-- The bytes of `skEncode`. -/
theorem skEncode_toList (p : Params) (rho key : Bytes 32) (tr : Bytes 64) (s1 : RqVec p.l)
    (s2 t0 : RqVec p.k) :
    (skEncode p rho key tr s1 s2 t0).data.toList =
      rho.toList ++ key.toList ++ tr.toList ++
      (s1.toList.map fun f => (polyEtaPack p f).data.toList).flatten ++
      (s2.toList.map fun f => (polyEtaPack p f).data.toList).flatten ++
      (t0.toList.map fun f => (polyT0Pack f).data.toList).flatten := by
  simp only [skEncode, ByteArray.data_append, Array.toList_append, vectorToByteArray]
  rw [packPolyVector_data_toList, packPolyVector_data_toList, packPolyVector_data_toList]
  rfl

/-- The bytes of `sigEncode`. -/
theorem sigEncode_toList (p : Params) (cTilde : CommitHashBytes p) (z : RqVec p.l)
    (h : Vector Hint p.k) :
    (sigEncode p cTilde z h).data.toList =
      cTilde.toList ++ (z.toList.map fun f => (polyZPack p f).data.toList).flatten ++
      (hintBitPack p h).data.toList := by
  simp only [sigEncode, ByteArray.data_append, Array.toList_append, vectorToByteArray]
  rw [packPolyVector_data_toList]
  rfl

/-- The bytes of `w1Encode`. -/
theorem w1Encode_eq (p : Params) (w1 : Vector High p.k) :
    w1Encode p w1 = (w1.toList.map fun f => (polyW1Pack p f).data.toList).flatten := by
  simp only [w1Encode, byteArrayToList, w1EncodeBytes]
  exact packPolyVector_data_toList w1 _

end Bridge.MlDsa
