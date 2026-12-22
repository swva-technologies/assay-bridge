module

public import Bridge.Refine.Byte
public import Bridge.Refine.Nat
public import Translated.Fips205.FunsExternal
public import HashSig.SLHDSA.EncodingLemmas

/-!
# Byte strings and big-endian integers

`ofBytes` turns a list of `UInt8`, which the SLH-DSA model uses, into a list of Aeneas's `u8`.
Rust's `to_be_bytes` is then the model's `toByte`, FIPS 205's Algorithm 3.
-/

@[expose] public section

open Aeneas Aeneas.Std SLHDSA Bridge.Refine

namespace Bridge.SlhDsa

/-- A byte string of the model as a list of Aeneas's `u8`. -/
def ofBytes (l : List UInt8) : List Std.U8 := l.map ofUInt8

/-- A list of Aeneas's `u8` as a byte string of the model. -/
def toBytes (l : List Std.U8) : List UInt8 := l.map toUInt8

/-- `ofBytes` keeps the length. -/
@[simp] theorem length_ofBytes (l : List UInt8) : (ofBytes l).length = l.length := by
  simp [ofBytes]

/-- `toBytes` keeps the length. -/
@[simp] theorem length_toBytes (l : List Std.U8) : (toBytes l).length = l.length := by
  simp [toBytes]

/-- `toBytes` inverts `ofBytes`. -/
@[simp] theorem toBytes_ofBytes (l : List UInt8) : toBytes (ofBytes l) = l := by
  simp [toBytes, ofBytes, Function.comp_def]

/-- `ofBytes` inverts `toBytes`. -/
@[simp] theorem ofBytes_toBytes (l : List Std.U8) : ofBytes (toBytes l) = l := by
  simp [toBytes, ofBytes, Function.comp_def]

/-- `ofBytes` of a concatenation. -/
@[simp] theorem ofBytes_append (l l' : List UInt8) :
    ofBytes (l ++ l') = ofBytes l ++ ofBytes l' := List.map_append

/-- `toBytes` of a concatenation. -/
@[simp] theorem toBytes_append (l l' : List Std.U8) :
    toBytes (l ++ l') = toBytes l ++ toBytes l' := List.map_append

/-- The `ByteArray` of a list of `u8`, from its bytes. -/
theorem toByteArray_eq (l : List Std.U8) : toByteArray l = ⟨(toBytes l).toArray⟩ := rfl

/-- Aeneas's little-endian bytes of a word are the model's big-endian ones, reversed. -/
theorem toLEBytes_ofNat (len : ℕ) : ∀ (w n : ℕ), w = 8 * len →
    (BitVec.ofNat w n).toLEBytes = (toByte n len).reverse.map UInt8.toBitVec := by
  induction len with
  | zero =>
    intro w n hw
    subst hw
    rw [BitVec.toLEBytes]
    simp [toByte, VCVio.Algorithms.Encoding.natToBytesBE]
  | succ len ih =>
    intro w n hw
    have hw0 : w > 0 := by omega
    have hhead : (BitVec.ofNat w n).setWidth 8 = (UInt8.ofNat (n % 256)).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      have hdvd : 2 ^ 8 ∣ 2 ^ w := pow_dvd_pow 2 (by omega)
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hdvd]
      simp
    have htail : ((BitVec.ofNat w n) >>> 8).setWidth (w - 8) = BitVec.ofNat (w - 8) (n / 256) := by
      apply BitVec.eq_of_toNat_eq
      have hpow : 2 ^ w = 256 * 2 ^ (w - 8) := by
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
        congr 1
        omega
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [BitVec.toLEBytes, ite_eq_left hw0, hhead, htail, ih _ _ (by omega), toByte_succ]
    simp

/-- Big-endian bytes of a word, as Aeneas's `u8`. -/
theorem toBEBytes_ofNat (len n : ℕ) :
    ((BitVec.ofNat (8 * len) n).toBEBytes.map UScalar.mk : List Std.U8) =
      ofBytes (toByte n len) := by
  rw [BitVec.toBEBytes, toLEBytes_ofNat len _ n rfl]
  simp only [ofBytes, List.map_reverse, List.reverse_reverse, List.map_map]
  rfl

/-- Rust's `u32::to_be_bytes`. -/
theorem to_be_bytes_u32 (n : ℕ) :
    (core.num.U32.to_be_bytes (u32 n)).val = ofBytes (toByte n 4) := by
  rw [core.num.U32.to_be_bytes, Array.from_val]
  exact toBEBytes_ofNat 4 n

/-- Rust's `u64::to_be_bytes`. -/
theorem to_be_bytes_u64 (n : ℕ) :
    (core.num.U64.to_be_bytes (u64 n)).val = ofBytes (toByte n 8) := by
  rw [core.num.U64.to_be_bytes, Array.from_val]
  exact toBEBytes_ofNat 8 n

/-- Rust's `u32::from_be_bytes` inverts `to_be_bytes`. -/
theorem from_be_bytes_to_be_bytes (x : Std.U32) :
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  have h : ∀ l : List (BitVec 8), l = x.bv.toBEBytes → (hl : 8 * l.length = 32) →
      (BitVec.fromBEBytes l).cast hl = x.bv := by
    rintro _ rfl hl
    have := BitVec.fromLEBytes_toLEBytes (by decide) x.bv
    apply BitVec.eq_of_toNat_eq
    have h2 := congrArg BitVec.toNat this
    simp only [BitVec.toNat_cast] at h2 ⊢
    rw [← h2, BitVec.fromBEBytes, BitVec.toNat_cast]
    exact congrArg (fun l => (BitVec.fromLEBytes l).toNat) (List.reverse_reverse _)
  refine congrArg UScalar.mk (h _ ?_ _)
  rw [core.num.U32.to_be_bytes, Array.from_val, List.map_map]
  exact List.map_id _

/-- The first little-endian byte of a `u32`. -/
theorem to_le_bytes_head_u32 (n : ℕ) :
    ∃ l, (core.num.U32.to_le_bytes (u32 n)).val = ofUInt8 (UInt8.ofNat (n % 256)) :: l := by
  rw [core.num.U32.to_le_bytes, Array.from_val]
  change ∃ l, List.map _ (BitVec.ofNat 32 n).toLEBytes = _
  rw [toLEBytes_ofNat 4 32 n rfl, toByte_succ]
  simp [ofUInt8]

/-- The first little-endian byte of a `usize`. -/
theorem to_le_bytes_head_usz {n : ℕ} (h : n < 2 ^ 32) :
    ∃ l, (core.num.Usize.to_le_bytes (usz n)).val = ofUInt8 (UInt8.ofNat (n % 256)) :: l := by
  have hc : UScalar.cast .U64 (usz n) = u64 n := by
    rw [← u64_of_val (UScalar.cast .U64 (usz n))]
    congr 1
    change (BitVec.setWidth 64 (usz n).bv).toNat = n
    rw [BitVec.toNat_setWidth]
    change (usz n).val % _ = n
    rw [usz_val h, Nat.mod_eq_of_lt (by omega)]
  rw [core.num.Usize.to_le_bytes, hc, core.num.U64.to_le_bytes, Array.from_val]
  change ∃ l, List.map _ (BitVec.ofNat 64 n).toLEBytes = _
  rw [toLEBytes_ofNat 8 64 n rfl, toByte_succ]
  simp [ofUInt8]

end Bridge.SlhDsa
