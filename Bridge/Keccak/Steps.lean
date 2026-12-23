module

public import Bridge.Keccak.Round
public import Bridge.Refine.Loop
import Mathlib.Tactic.IntervalCases

/-!
# The step mappings in the translated code

Each step mapping of the translated code, applied to an encoded state, succeeds and returns the
encoding of the same step on named lanes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-- The code's XOR of two lanes. -/
theorem xor_ofUInt64 (x y : UInt64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor (ofUInt64 x) (ofUInt64 y) =
      ok (ofUInt64 (x ^^^ y)) := rfl

/-- The code's XOR of five lanes. -/
theorem xor5_ofUInt64 (a b c d e : UInt64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor5 (ofUInt64 a) (ofUInt64 b) (ofUInt64 c)
      (ofUInt64 d) (ofUInt64 e) =
      ok (ofUInt64 (a ^^^ b ^^^ c ^^^ d ^^^ e)) := by
  simp [U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor5, simd.portable._veor5q_u64, lift,
    ofUInt64_xor]

/-- The code's `a ^ (b & !c)`. -/
theorem and_not_xor_ofUInt64 (a b c : UInt64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.and_not_xor (ofUInt64 a) (ofUInt64 b) (ofUInt64 c) =
      ok (ofUInt64 (a ^^^ (~~~c &&& b))) := by
  simp [U64.Insts.Libcrux_sha3TraitsKeccakItem1.and_not_xor, simd.portable._vbcaxq_u64,
    lift, ofUInt64_xor, ofUInt64_and, ofUInt64_not, UInt64.and_comm]

/-- The code's rotation by a constant `l`, given as an `i32`, is the model's rotation. The code
asserts that the constants for the two shifts add up to 64. -/
theorem rotate_left_i32 (l r : I32) (hl : (IScalar.hcast .U32 l).val < 64)
    (hr : l.val + r.val = 64) (x : UInt64) :
    simd.portable.rotate_left l r (ofUInt64 x) =
      ok (ofUInt64 (Keccak.rotl64 x (IScalar.hcast .U32 l).val)) := by
  have h : 64 - UInt64.ofNat (IScalar.hcast .U32 l).val =
      UInt64.ofNat (64 - (IScalar.hcast .U32 l).val) := by
    rw [UInt64.ofNat_sub (by omega)]
    rfl
  simp only [simd.portable.rotate_left, i32_add_ok (c := 64#i32) hr, massert_of, lift, bind_ok]
  rw [rotate_left_ofUInt64 _ _ hl, h]
  rfl

/-- The code's XOR followed by a rotation. -/
theorem xor_and_rotate_ofUInt64 (l r : I32) (hl : (IScalar.hcast .U32 l).val < 64)
    (hr : l.val + r.val = 64) (x y : UInt64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_and_rotate l r (ofUInt64 x) (ofUInt64 y) =
      ok (ofUInt64 (Keccak.rotl64 (x ^^^ y) (IScalar.hcast .U32 l).val)) := by
  simp [U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_and_rotate,
    simd.portable._vxarq_u64, lift, ofUInt64_xor, rotate_left_i32 l r hl hr]

/-- The code's `a ^ rotl(b, 1)`. -/
theorem rotate_left1_and_xor_ofUInt64 (a b : UInt64) :
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.rotate_left1_and_xor (ofUInt64 a) (ofUInt64 b) =
      ok (ofUInt64 (a ^^^ Keccak.rotl64 b 1)) := by
  simp [U64.Insts.Libcrux_sha3TraitsKeccakItem1.rotate_left1_and_xor,
    simd.portable._vrax1q_u64, rotate_left_i32, ofUInt64_xor]

/-- θ of the code returns the five words to add, and leaves the state unchanged. -/
theorem theta_encode (A : Keccak.State) :
    KeccakState.theta laneInst (encode A) =
      ok (Array.make 5#usize [ofUInt64 (mix0 A), ofUInt64 (mix1 A), ofUInt64 (mix2 A),
        ofUInt64 (mix3 A), ofUInt64 (mix4 A)], encode A) := by
  simp [KeccakState.theta, encode, index_mk, index_make, xor5_ofUInt64,
    rotate_left1_and_xor_ofUInt64, usize_add_of_lt, wrapping_add_mod, mix0, mix1, mix2, mix3, mix4,
    parity0, parity1, parity2, parity3, parity4]

/-- ρ of the code adds the five words and rotates. -/
theorem rho_encode (A : Keccak.State) (d0 d1 d2 d3 d4 : UInt64) :
    KeccakState.rho laneInst (encode A)
      (Array.make 5#usize [ofUInt64 d0, ofUInt64 d1, ofUInt64 d2, ofUInt64 d3, ofUInt64 d4]) =
      ok (encode (rhoLanes A d0 d1 d2 d3 d4)) := by
  simp [KeccakState.rho, KeccakState.rho_0, KeccakState.rho_1, KeccakState.rho_2,
    KeccakState.rho_3, KeccakState.rho_4, encode, index_mk, set_mk, index_make, xor_ofUInt64,
    xor_and_rotate_ofUInt64, rhoLanes]

/-- π of the code moves the lanes. -/
theorem pi_encode (A : Keccak.State) :
    KeccakState.pi laneInst (encode A) = ok (encode (piLanes A)) := by
  simp [KeccakState.pi, KeccakState.pi_0, KeccakState.pi_1, KeccakState.pi_2, KeccakState.pi_3,
    KeccakState.pi_4, encode, index_mk, set_mk, piLanes]

/-- What one iteration of χ's inner loop does: lane `(i, j)` of the state is combined with lanes
`(i, j + 2)` and `(i, j + 1)` of the state before χ. -/
def chiWrite (A : Keccak.State) (i : ℕ) (s : RustState) (j : ℕ) : RustState :=
  let old := (encode A).st.val
  let l := s.st.val
  ⟨Array.make 25#usize (l.set (5 * i + j) (l.getD (5 * i + j) 0#u64 ^^^
    (old.getD (5 * i + (j + 2) % 5) 0#u64 &&& ~~~old.getD (5 * i + (j + 1) % 5) 0#u64)))
    (by simp [l])⟩

/-- The inner loop of χ, over one row. -/
theorem chi_row (A : Keccak.State) (s : RustState) (i : Usize) (hi : i.val < 5) :
    KeccakState.chi_loop0_loop0 laneInst ⟨0#usize, 5#usize⟩ s (encode A) i =
      ok ((List.range' 0 5).foldl (chiWrite A i.val) s) := by
  refine loop_range_eq_foldl _ id (chiWrite A i.val) 5#usize ?_ ?_ 0#usize s
  · intro j t hj
    obtain ⟨j', hj', hnext⟩ := next_of_lt j 5#usize hj
    refine ⟨j', hj', ?_⟩
    have hj5 : j.val < 5 := hj
    have h1 : (j.val + 1) % 5 < 5 := Nat.mod_lt _ (by omega)
    have h2 : (j.val + 2) % 5 < 5 := Nat.mod_lt _ (by omega)
    obtain ⟨l, hl, rfl⟩ := exists_mk t
    obtain ⟨o, ho, hA⟩ := exists_mk (encode A)
    have hl' : l.length = 25 := hl
    have ho' : o.length = 25 := ho
    have r1 : 5 * i.val + j.val < 25 := by omega
    have r2 : 5 * i.val + (j.val + 1) % 5 < 25 := by omega
    have r3 : 5 * i.val + (j.val + 2) % 5 < 25 := by omega
    have r4 : j.val + 1 < 4294967296 := by omega
    have r5 : j.val + 2 < 4294967296 := by omega
    simp [KeccakState.chi_loop0_loop0.body, hnext, hA, lift, index_mk, set_mk, usize_add_of_lt,
      wrapping_add_mod,
      U64.Insts.Libcrux_sha3TraitsKeccakItem1.and_not_xor, simd.portable._vbcaxq_u64, chiWrite,
      hl', ho', r1, r2, r3, r4, r5]
  · intro j t hj
    simp [KeccakState.chi_loop0_loop0.body, next_of_not_lt j _ hj]

/-- χ of the code. -/
theorem chi_encode (A : Keccak.State) :
    KeccakState.chi laneInst (encode A) = ok (encode (chiLanes A)) := by
  have h : KeccakState.chi laneInst (encode A) = ok ((List.range' 0 5).foldl
      (fun s i => (List.range' 0 5).foldl (chiWrite A i) s) (encode A)) := by
    refine loop_range_eq_foldl _ id
      (fun s i => (List.range' 0 5).foldl (chiWrite A i) s) 5#usize ?_ ?_ 0#usize _
    · intro i t hi
      obtain ⟨i', hi', hnext⟩ := next_of_lt i 5#usize hi
      refine ⟨i', hi', ?_⟩
      simp [KeccakState.chi_loop0.body, hnext, chi_row A t i hi]
    · intro i t hi
      simp [KeccakState.chi_loop0.body, next_of_not_lt i _ hi]
  rw [h]
  simp [chiWrite, encode, chiLanes, List.range'_succ, UInt64.and_comm]
  rfl

/-- The round constants of the code are the model's. -/
theorem roundConstants_eq (i : Usize) (hi : i.val < 24) :
    Array.index_usize constants.ROUNDCONSTANTS i =
      ok (ofUInt64 Keccak.roundConstants[i.val]!) := by
  rw [constants.ROUNDCONSTANTS, index_make _ _ _ hi]
  generalize i.val = k at hi
  interval_cases k <;> rfl

/-- ι of the code. -/
theorem iota_encode (A : Keccak.State) (i : Usize) (hi : i.val < 24) :
    KeccakState.iota laneInst (encode A) i =
      ok (encode (iotaLanes A Keccak.roundConstants[i.val]!)) := by
  simp [KeccakState.iota, roundConstants_eq i hi, encode, index_mk, set_mk, iotaLanes,
    U64.Insts.Libcrux_sha3TraitsKeccakItem1.xor_constant, simd.portable._veorq_n_u64,
    ofUInt64_xor]

end Bridge.Keccak
