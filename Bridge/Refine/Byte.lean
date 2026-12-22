module

public import Bridge.Refine.Word
import Mathlib.Tactic.IntervalCases

/-!
# Bytes and byte order

Aeneas's `u8` as Lean's `UInt8`, slices of `u8` as `ByteArray`, and the little-endian conversions
between eight bytes and a `u64`. The models build a word from its bytes by shifts and XOR and read
a byte back by a shift and a mask; `from_le_bytes_eq` and `to_le_bytes_val` say that Rust's
`from_le_bytes` and `to_le_bytes` do the same.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Bridge.Refine

/-- A `UInt8` as Aeneas's `u8`. -/
def ofUInt8 (x : UInt8) : Std.U8 := ⟨x.toBitVec⟩

/-- Aeneas's `u8` as a `UInt8`. -/
def toUInt8 (x : Std.U8) : UInt8 := ⟨x.bv⟩

/-- `ofUInt8` inverts `toUInt8`. -/
@[simp] theorem ofUInt8_toUInt8 (x : Std.U8) : ofUInt8 (toUInt8 x) = x := rfl

/-- `toUInt8` inverts `ofUInt8`. -/
@[simp] theorem toUInt8_ofUInt8 (x : UInt8) : toUInt8 (ofUInt8 x) = x := rfl

/-- A list of `u8` as a `ByteArray`. -/
def toByteArray (l : List Std.U8) : ByteArray := ⟨(l.map toUInt8).toArray⟩

/-- The size of a `ByteArray` is the length of its list. -/
@[simp] theorem size_toByteArray (l : List Std.U8) : (toByteArray l).size = l.length := by
  simp [toByteArray, ByteArray.size]

/-- The little-endian word of the bytes `b 0` to `b 7`, by shifts and XOR. -/
def leWord (b : ℕ → UInt8) : UInt64 :=
  (List.range 8).foldl (fun w i => w ^^^ ((b i).toNat.toUInt64 <<< (i * 8).toUInt64)) 0

/-- Byte `i` of a word, by a shift and a mask. -/
def leByte (x : UInt64) (i : ℕ) : UInt8 := ((x >>> (i * 8).toUInt64) &&& 0xFF).toUInt8

/-- The word depends only on the bytes `b 0` to `b 7`. -/
theorem leWord_congr {b c : ℕ → UInt8} (h : ∀ i < 8, b i = c i) : leWord b = leWord c := by
  simp only [leWord]
  refine List.foldl_ext _ _ _ fun w i hi => ?_
  rw [h i (List.mem_range.mp hi)]

/-- Bit `j` of the little-endian word is bit `j % 8` of byte `j / 8`. -/
theorem getLsbD_leWord (b : ℕ → UInt8) (j : ℕ) (hj : j < 64) :
    (leWord b).toBitVec.getLsbD j = (b (j / 8)).toBitVec.getLsbD (j % 8) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ j = 8 * q + r :=
    ⟨j / 8, j % 8, Nat.mod_lt _ (by omega), by omega⟩
  have hq : q < 8 := by omega
  have h1 : (8 * q + r) / 8 = q := by omega
  have h2 : (8 * q + r) % 8 = r := by omega
  rw [h1, h2]
  interval_cases q <;> interval_cases r <;>
    simp [leWord, List.range_succ]

/-- Rust's `u64::from_le_bytes`. -/
theorem from_le_bytes_eq (l : List Std.U8) (h : l.length = (8#usize).val) :
    core.num.U64.from_le_bytes (Array.from l h) =
      ofUInt64 (leWord fun i => toUInt8 (l.getD i 0#u8)) := by
  have h8 : l.length = 8 := h
  refine congrArg UScalar.mk ?_
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 64 := hj
  have hq : j / 8 < l.length := by omega
  have hbytes : j < 8 * (l.map U8.bv).length := by simp; omega
  have hbit : (BitVec.fromLEBytes (l.map U8.bv)).getLsbD j =
      Byte.testBit ((l.map U8.bv)[j / 8]'(by simpa using hq)) (j % 8) := by
    rw [BitVec.getLsbD_eq_getElem hbytes]
    exact BitVec.fromLEBytes_getElem _ j hbytes
  have hval : (Array.from l h).val = l := Array.from_val l h
  change (BitVec.fromLEBytes (List.map U8.bv (Array.from l h).val)).getLsbD j =
    (leWord fun i => toUInt8 (l.getD i 0#u8)).toBitVec.getLsbD j
  rw [getLsbD_leWord _ j hj', hval, hbit]
  simp [toUInt8, hq, BitVec.getLsbD]
  rfl

/-- Rust's `u64::to_le_bytes`. -/
theorem to_le_bytes_val (x : UInt64) :
    (core.num.U64.to_le_bytes (ofUInt64 x)).val =
      (List.range 8).map fun i => ofUInt8 (leByte x i) := by
  have hlen : (x.toBitVec.toLEBytes).length = 8 := by simp [BitVec.toLEBytes_length]
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  have hi : i < 8 := by simpa using h₂
  simp only [core.num.U64.to_le_bytes, Array.from_val, List.getElem_map, List.getElem_range]
  refine congrArg UScalar.mk ?_
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj' : j < 8 := hj
  have hb := BitVec.toLEBytes_getElem_testBit x.toBitVec i j (by omega) (by omega)
  have hx : (leByte x i).toBitVec.getLsbD j = x.toBitVec.getLsbD (8 * i + j) := by
    interval_cases i <;> interval_cases j <;> simp [leByte]
  exact hb.trans (by rw [← BitVec.getLsbD_eq_getElem]; exact hx.symm)

end Bridge.Refine
