module

public import Bridge.Keccak.Hash
public import Bridge.Keccak.Shake256
public import Translated.LibcruxMlDsa.Funs

/-!
# The hash functions of `libcrux-ml-dsa`

The crate reaches SHAKE through five traits, which its portable build implements on
`libcrux-sha3`: SHAKE128 four lanes at a time for the matrix (`Shake128X4`), one-shot SHAKE128,
SHAKE256 one lane or four lanes at a time, block by block, for the secret vectors, the mask and the
challenge (`Shake256`, `Shake256X4`), one-shot SHAKE256, and the incremental SHAKE256 hasher for
`tr`, `μ`, `ρ''` and the commitment hash (`Shake256Xof`). Each wrapper writes VCVio's SHAKE of its
input:

* a lane that has absorbed `data` and squeezed `m` blocks holds `permState A m`, where `A` is the
  model's absorbed state (`shake128State`, `shake256State`);
* a block squeezed from it is the slice of `xofOut A rate` at the block's offset;
* the hasher's output is `Keccak.shake256` of everything absorbed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.MlDsa
open libcrux_ml_dsa Bridge.Keccak Bridge.Refine

/-- A lane of the sponge with the lanes `A` permuted `m` more times. -/
abbrev permState (A : _root_.Array UInt64) (m : ℕ) : libcrux_sha3.portable.KeccakState :=
  ⟨ofLanes (Keccak.f1600^[m] A)⟩

/-- The four SHAKE128 lanes hold `A 0`, …, `A 3`, each permuted `m` more times. -/
def X4At128 (st : hash_functions.portable.Shake128X4) (A : ℕ → _root_.Array UInt64) (m : ℕ) : Prop :=
  st = ⟨permState (A 0) m, permState (A 1) m, permState (A 2) m, permState (A 3) m⟩

/-- The four SHAKE256 lanes hold `A 0`, …, `A 3`, each permuted `m` more times. -/
def X4At256 (st : hash_functions.portable.Shake256X4) (A : ℕ → _root_.Array UInt64) (m : ℕ) : Prop :=
  st = ⟨permState (A 0) m, permState (A 1) m, permState (A 2) m, permState (A 3) m⟩

/-- The bytes `k`, …, `k + n - 1` of the unbounded output from the lanes `A` at rate `r`. -/
def xofBlock (A : _root_.Array UInt64) (r k n : ℕ) : List U8 :=
  (List.range n).map fun j => xofOut A r (k + j)

/-- An array written whole through its slice holds the slice's bytes. -/
theorem from_slice_overwrite {N : Usize} (out : Std.Array U8 N) (s : Slice U8) (g : ℕ → U8) (n : ℕ)
    (hn : N.val = n) (hs : s.val = overwrite out.to_slice.val 0 n g) :
    (out.from_slice s).val = (List.range n).map g := by
  have hl : out.to_slice.val.length = n := by simp [hn]
  have hsl : s.val.length = N.val := by rw [hs, length_overwrite, hl, hn]
  rw [Std.Array.from_slice_val _ _ hsl, hs, ← hl, overwrite_all]

/-! ## SHAKE128, four lanes -/

/-- **`init_absorb`** absorbs one message shorter than a block into each lane. -/
theorem init_absorb_eq (in0 in1 in2 in3 : Slice U8) (h0 : in0.val.length < 168)
    (h1 : in1.val.length < 168) (h2 : in2.val.length < 168) (h3 : in3.val.length < 168) :
    hash_functions.portable.init_absorb in0 in1 in2 in3 =
      ok ⟨permState (shake128State in0.val) 0, permState (shake128State in1.val) 0,
        permState (shake128State in2.val) 0, permState (shake128State in3.val) 0⟩ := by
  simp only [hash_functions.portable.init_absorb, shake128_init_eq, bind_ok,
    shake128_absorb_final_eq _ h0, shake128_absorb_final_eq _ h1, shake128_absorb_final_eq _ h2,
    shake128_absorb_final_eq _ h3]
  rfl

/-- **`squeeze_first_five_blocks`** writes the first 840 bytes of each lane's output. -/
theorem squeeze_first_five_blocks_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (st : hash_functions.portable.Shake128X4) (hst : X4At128 st A 0)
    (out0 out1 out2 out3 : Std.Array U8 840#usize) :
    hash_functions.portable.squeeze_first_five_blocks st out0 out1 out2 out3 ⦃ r =>
      X4At128 r.1 A 4 ∧ r.2.1.val = xofBlock (A 0) 168 0 840 ∧
      r.2.2.1.val = xofBlock (A 1) 168 0 840 ∧ r.2.2.2.1.val = xofBlock (A 2) 168 0 840 ∧
      r.2.2.2.2.val = xofBlock (A 3) 168 0 840 ⦄ := by
  have hl : ∀ o : Std.Array U8 840#usize, 840 ≤ o.to_slice.val.length := fun o => by simp
  obtain ⟨s0, e0, v0⟩ := shake128_squeeze_first_five_blocks_eq (A 0) (hA 0) _ (hl out0)
  obtain ⟨s1, e1, v1⟩ := shake128_squeeze_first_five_blocks_eq (A 1) (hA 1) _ (hl out1)
  obtain ⟨s2, e2, v2⟩ := shake128_squeeze_first_five_blocks_eq (A 2) (hA 2) _ (hl out2)
  obtain ⟨s3, e3, v3⟩ := shake128_squeeze_first_five_blocks_eq (A 3) (hA 3) _ (hl out3)
  rw [X4At128] at hst
  subst hst
  simp only [hash_functions.portable.squeeze_first_five_blocks, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState, Function.iterate_zero_apply]
  rw [e0]; simp only [bind_ok]; rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok]
  rw [e3]; simp only [bind_ok]
  show WP.spec (ok ((⟨permState (A 0) 4, permState (A 1) 4, permState (A 2) 4, permState (A 3) 4⟩ :
    hash_functions.portable.Shake128X4), out0.from_slice s0, out1.from_slice s1, out2.from_slice s2,
    out3.from_slice s3)) _
  rw [WP.spec_ok]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [from_slice_overwrite _ _ (xofOut (A 0) 168) 840 rfl v0]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 1) 168) 840 rfl v1]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 2) 168) 840 rfl v2]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 3) 168) 840 rfl v3]; simp [xofBlock]
/-- **`squeeze_next_block`** writes the next 168 bytes of each lane's output. -/
theorem squeeze_next_block_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25) (m : ℕ)
    (st : hash_functions.portable.Shake128X4) (hst : X4At128 st A m) :
    hash_functions.portable.squeeze_next_block st ⦃ r =>
      r.1.1.val = xofBlock (A 0) 168 ((m + 1) * 168) 168 ∧
      r.1.2.1.val = xofBlock (A 1) 168 ((m + 1) * 168) 168 ∧
      r.1.2.2.1.val = xofBlock (A 2) 168 ((m + 1) * 168) 168 ∧
      r.1.2.2.2.val = xofBlock (A 3) 168 ((m + 1) * 168) 168 ∧ X4At128 r.2 A (m + 1) ⦄ := by
  have hl' : ∀ a : Std.Array U8 168#usize, 168 ≤ a.to_slice.val.length := fun a => by simp
  have hl := hl' (Std.Array.repeat 168#usize 0#u8)
  obtain ⟨s0, e0, v0⟩ := shake128_squeeze_next_block_eq (A 0) (hA 0) m _ hl
  obtain ⟨s1, e1, v1⟩ := shake128_squeeze_next_block_eq (A 1) (hA 1) m _ hl
  obtain ⟨s2, e2, v2⟩ := shake128_squeeze_next_block_eq (A 2) (hA 2) m _ hl
  obtain ⟨s3, e3, v3⟩ := shake128_squeeze_next_block_eq (A 3) (hA 3) m _ hl
  rw [X4At128] at hst
  subst hst
  simp only [hash_functions.portable.squeeze_next_block, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState]
  rw [e0]; simp only [bind_ok]; rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok]
  rw [e3]; simp only [bind_ok]
  show WP.spec (ok (((Std.Array.repeat 168#usize 0#u8).from_slice s0,
    (Std.Array.repeat 168#usize 0#u8).from_slice s1, (Std.Array.repeat 168#usize 0#u8).from_slice s2,
    (Std.Array.repeat 168#usize 0#u8).from_slice s3),
    (⟨permState (A 0) (m + 1), permState (A 1) (m + 1), permState (A 2) (m + 1),
      permState (A 3) (m + 1)⟩ : hash_functions.portable.Shake128X4))) _
  rw [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [from_slice_overwrite _ _ _ 168 rfl v0]; rfl
  · rw [from_slice_overwrite _ _ _ 168 rfl v1]; rfl
  · rw [from_slice_overwrite _ _ _ 168 rfl v2]; rfl
  · rw [from_slice_overwrite _ _ _ 168 rfl v3]; rfl

/-! ## One-shot SHAKE -/

/-- **`shake128`** writes SHAKE128 of the input, as long as the output. -/
theorem shake128_spec (input out : Slice U8) :
    hash_functions.portable.shake128 input out ⦃ r =>
      toByteArray r.val = Keccak.shake128 (toByteArray input.val) out.val.length ⦄ := by
  obtain ⟨o, ho, hov⟩ := Bridge.Keccak.shake128_eq out input
  simp only [hash_functions.portable.shake128, ho, WP.spec_ok]
  exact hov

/-- **`shake256`** writes SHAKE256 of the input, as long as the output array. -/
theorem shake256_spec {N : Usize} (input : Slice U8) (out : Std.Array U8 N) :
    hash_functions.portable.shake256 input out ⦃ r =>
      toByteArray r.val = Keccak.shake256 (toByteArray input.val) N.val ⦄ := by
  obtain ⟨o, ho, hov⟩ := Bridge.Keccak.shake256_eq out.to_slice input
  have hl : out.to_slice.val.length = N.val := by simp
  simp only [hash_functions.portable.shake256, lift, Std.Array.to_slice_mut, bind_ok,
    uncurry_apply_pair, ho, WP.spec_ok]
  have hol : o.val.length = N.val := by
    have := congrArg (fun b : ByteArray => b.data.toList.length) hov
    simp only [Keccak.shake256] at this
    rw [toList_squeezeXof _ _ _ (by decide)] at this
    simpa [toByteArray, hl] using this
  rw [Std.Array.from_slice_val _ _ hol, hov, hl]

/-! ## SHAKE256, block by block -/

/-- **`init_absorb_final_shake256`** absorbs a message shorter than a block. -/
theorem init_absorb_final_shake256_eq (input : Slice U8) (h : input.val.length < 136) :
    hash_functions.portable.init_absorb_final_shake256 input =
      ok ⟨permState (shake256State input.val) 0⟩ := by
  simp only [hash_functions.portable.init_absorb_final_shake256, shake256_init_eq, bind_ok,
    shake256_absorb_final_eq _ h]
  rfl

/-- **`squeeze_first_block_shake256`** writes the first 136 bytes of the output. -/
theorem squeeze_first_block_shake256_spec (A : _root_.Array UInt64) (hA : A.size = 25)
    (st : hash_functions.portable.Shake256) (hst : st = ⟨permState A 0⟩) :
    hash_functions.portable.squeeze_first_block_shake256 st ⦃ r =>
      r.1.val = xofBlock A 136 0 136 ∧ r.2 = ⟨permState A 0⟩ ⦄ := by
  have hl' : ∀ a : Std.Array U8 136#usize, 136 ≤ a.to_slice.val.length := fun a => by simp
  obtain ⟨s0, e0, v0⟩ := shake256_squeeze_first_block_eq A hA _ (hl' (Std.Array.repeat 136#usize 0#u8))
  subst hst
  simp only [hash_functions.portable.squeeze_first_block_shake256, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState, Function.iterate_zero_apply]
  rw [e0]; simp only [bind_ok]
  show WP.spec (ok ((Std.Array.repeat 136#usize 0#u8).from_slice s0,
    (⟨permState A 0⟩ : hash_functions.portable.Shake256))) _
  rw [WP.spec_ok]
  refine ⟨?_, rfl⟩
  rw [from_slice_overwrite _ _ _ 136 rfl v0]; simp [xofBlock]

/-- **`squeeze_next_block_shake256`** writes the next 136 bytes of the output. -/
theorem squeeze_next_block_shake256_spec (A : _root_.Array UInt64) (hA : A.size = 25) (m : ℕ)
    (st : hash_functions.portable.Shake256) (hst : st = ⟨permState A m⟩) :
    hash_functions.portable.squeeze_next_block_shake256 st ⦃ r =>
      r.1.val = xofBlock A 136 ((m + 1) * 136) 136 ∧ r.2 = ⟨permState A (m + 1)⟩ ⦄ := by
  have hl' : ∀ a : Std.Array U8 136#usize, 136 ≤ a.to_slice.val.length := fun a => by simp
  obtain ⟨s0, e0, v0⟩ :=
    shake256_squeeze_next_block_eq A hA m _ (hl' (Std.Array.repeat 136#usize 0#u8))
  subst hst
  simp only [hash_functions.portable.squeeze_next_block_shake256, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState]
  rw [e0]; simp only [bind_ok]
  show WP.spec (ok ((Std.Array.repeat 136#usize 0#u8).from_slice s0,
    (⟨permState A (m + 1)⟩ : hash_functions.portable.Shake256))) _
  rw [WP.spec_ok]
  refine ⟨?_, rfl⟩
  rw [from_slice_overwrite _ _ _ 136 rfl v0]; rfl

/-! ## SHAKE256, four lanes -/

/-- **`init_absorb_x4`** absorbs one message shorter than a block into each lane. -/
theorem init_absorb_x4_eq (in0 in1 in2 in3 : Slice U8) (h0 : in0.val.length < 136)
    (h1 : in1.val.length < 136) (h2 : in2.val.length < 136) (h3 : in3.val.length < 136) :
    hash_functions.portable.init_absorb_x4 in0 in1 in2 in3 =
      ok ⟨permState (shake256State in0.val) 0, permState (shake256State in1.val) 0,
        permState (shake256State in2.val) 0, permState (shake256State in3.val) 0⟩ := by
  simp only [hash_functions.portable.init_absorb_x4, shake256_init_eq, bind_ok,
    shake256_absorb_final_eq _ h0, shake256_absorb_final_eq _ h1, shake256_absorb_final_eq _ h2,
    shake256_absorb_final_eq _ h3]
  rfl

/-- **`squeeze_first_block_x4`** writes the first 136 bytes of each lane's output. -/
theorem squeeze_first_block_x4_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (st : hash_functions.portable.Shake256X4) (hst : X4At256 st A 0) :
    hash_functions.portable.squeeze_first_block_x4 st ⦃ r =>
      r.1.1.val = xofBlock (A 0) 136 0 136 ∧ r.1.2.1.val = xofBlock (A 1) 136 0 136 ∧
      r.1.2.2.1.val = xofBlock (A 2) 136 0 136 ∧ r.1.2.2.2.val = xofBlock (A 3) 136 0 136 ∧
      X4At256 r.2 A 0 ⦄ := by
  have hl' : ∀ a : Std.Array U8 136#usize, 136 ≤ a.to_slice.val.length := fun a => by simp
  have hl := hl' (Std.Array.repeat 136#usize 0#u8)
  obtain ⟨s0, e0, v0⟩ := shake256_squeeze_first_block_eq (A 0) (hA 0) _ hl
  obtain ⟨s1, e1, v1⟩ := shake256_squeeze_first_block_eq (A 1) (hA 1) _ hl
  obtain ⟨s2, e2, v2⟩ := shake256_squeeze_first_block_eq (A 2) (hA 2) _ hl
  obtain ⟨s3, e3, v3⟩ := shake256_squeeze_first_block_eq (A 3) (hA 3) _ hl
  rw [X4At256] at hst
  subst hst
  simp only [hash_functions.portable.squeeze_first_block_x4, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState, Function.iterate_zero_apply]
  rw [e0]; simp only [bind_ok]; rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok]
  rw [e3]; simp only [bind_ok]
  show WP.spec (ok (((Std.Array.repeat 136#usize 0#u8).from_slice s0,
    (Std.Array.repeat 136#usize 0#u8).from_slice s1, (Std.Array.repeat 136#usize 0#u8).from_slice s2,
    (Std.Array.repeat 136#usize 0#u8).from_slice s3),
    (⟨permState (A 0) 0, permState (A 1) 0, permState (A 2) 0, permState (A 3) 0⟩ :
      hash_functions.portable.Shake256X4))) _
  rw [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [from_slice_overwrite _ _ (xofOut (A 0) 136) 136 rfl v0]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 1) 136) 136 rfl v1]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 2) 136) 136 rfl v2]; simp [xofBlock]
  · rw [from_slice_overwrite _ _ (xofOut (A 3) 136) 136 rfl v3]; simp [xofBlock]

/-- **`squeeze_next_block_x4`** writes the next 136 bytes of each lane's output. -/
theorem squeeze_next_block_x4_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (m : ℕ) (st : hash_functions.portable.Shake256X4) (hst : X4At256 st A m) :
    hash_functions.portable.squeeze_next_block_x4 st ⦃ r =>
      r.1.1.val = xofBlock (A 0) 136 ((m + 1) * 136) 136 ∧
      r.1.2.1.val = xofBlock (A 1) 136 ((m + 1) * 136) 136 ∧
      r.1.2.2.1.val = xofBlock (A 2) 136 ((m + 1) * 136) 136 ∧
      r.1.2.2.2.val = xofBlock (A 3) 136 ((m + 1) * 136) 136 ∧ X4At256 r.2 A (m + 1) ⦄ := by
  have hl' : ∀ a : Std.Array U8 136#usize, 136 ≤ a.to_slice.val.length := fun a => by simp
  have hl := hl' (Std.Array.repeat 136#usize 0#u8)
  obtain ⟨s0, e0, v0⟩ := shake256_squeeze_next_block_eq (A 0) (hA 0) m _ hl
  obtain ⟨s1, e1, v1⟩ := shake256_squeeze_next_block_eq (A 1) (hA 1) m _ hl
  obtain ⟨s2, e2, v2⟩ := shake256_squeeze_next_block_eq (A 2) (hA 2) m _ hl
  obtain ⟨s3, e3, v3⟩ := shake256_squeeze_next_block_eq (A 3) (hA 3) m _ hl
  rw [X4At256] at hst
  subst hst
  simp only [hash_functions.portable.squeeze_next_block_x4, lift, Std.Array.to_slice_mut,
    bind_ok, uncurry_apply_pair, permState]
  rw [e0]; simp only [bind_ok]; rw [e1]; simp only [bind_ok]; rw [e2]; simp only [bind_ok]
  rw [e3]; simp only [bind_ok]
  show WP.spec (ok (((Std.Array.repeat 136#usize 0#u8).from_slice s0,
    (Std.Array.repeat 136#usize 0#u8).from_slice s1, (Std.Array.repeat 136#usize 0#u8).from_slice s2,
    (Std.Array.repeat 136#usize 0#u8).from_slice s3),
    (⟨permState (A 0) (m + 1), permState (A 1) (m + 1), permState (A 2) (m + 1),
      permState (A 3) (m + 1)⟩ : hash_functions.portable.Shake256X4))) _
  rw [WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [from_slice_overwrite _ _ _ 136 rfl v0]; rfl
  · rw [from_slice_overwrite _ _ _ 136 rfl v1]; rfl
  · rw [from_slice_overwrite _ _ _ 136 rfl v2]; rfl
  · rw [from_slice_overwrite _ _ _ 136 rfl v3]; rfl

/-- **`shake256_x4`** writes SHAKE256 of each input. -/
theorem shake256_x4_spec {N : Usize} (in0 in1 in2 in3 : Slice U8)
    (out0 out1 out2 out3 : Std.Array U8 N) :
    hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.shake256_x4
      in0 in1 in2 in3 out0 out1 out2 out3 ⦃ r =>
      toByteArray r.1.val = Keccak.shake256 (toByteArray in0.val) N.val ∧
      toByteArray r.2.1.val = Keccak.shake256 (toByteArray in1.val) N.val ∧
      toByteArray r.2.2.1.val = Keccak.shake256 (toByteArray in2.val) N.val ∧
      toByteArray r.2.2.2.val = Keccak.shake256 (toByteArray in3.val) N.val ⦄ := by
  unfold hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.shake256_x4
  step with shake256_spec in0 out0 as ⟨o0, h0⟩
  step with shake256_spec in1 out1 as ⟨o1, h1⟩
  step with shake256_spec in2 out2 as ⟨o2, h2⟩
  step with shake256_spec in3 out3 as ⟨o3, h3⟩
  exact ⟨h0, h1, h2, h3⟩

/-! ## The incremental SHAKE256 hasher -/

/-- The hasher has absorbed `l` and has been finished: its lanes are the model's absorbed state,
ready to squeeze. -/
structure ShakeFinal (x : hash_functions.portable.Shake256Xof) (l : List UInt8) : Prop where
  inner : x.state.state.inner = ofLanes (Keccak.absorb ⟨l.toArray⟩ 136 (toUInt8 31#u8))
  pos : x.state.state.squeeze_pos = 136#usize
  sponge : x.state.state.sponge = false

/-- **`init`** has absorbed nothing. -/
theorem xof_init_spec :
    hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.init ⦃ x =>
      ShakeAbsorbed x.state [] ⦄ := by
  obtain ⟨x, h, hx⟩ := shake256Xof_new_eq
  simp only [hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.init,
    h, bind_ok, WP.spec_ok]
  exact hx

/-- **`absorb`** appends the bytes of the slice. -/
theorem xof_absorb_spec (x : hash_functions.portable.Shake256Xof) (l : List UInt8)
    (h : ShakeAbsorbed x.state l) (s : Slice U8) :
    hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.absorb x s
      ⦃ x' => ShakeAbsorbed x'.state (l ++ s.val.map toUInt8) ⦄ := by
  obtain ⟨x', h1, hx⟩ := shake256Xof_absorb_eq x.state l h s
  simp only [hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.absorb,
    h1, bind_ok, WP.spec_ok]
  exact hx

/-- **`absorb_final`** appends the last bytes and finishes the hasher. -/
theorem xof_absorb_final_spec (x : hash_functions.portable.Shake256Xof) (l : List UInt8)
    (h : ShakeAbsorbed x.state l) (s : Slice U8) :
    hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.absorb_final
      x s ⦃ x' => ShakeFinal x' (l ++ s.val.map toUInt8) ⦄ := by
  obtain ⟨st, h1, hin, hpos, hsp⟩ :=
    xof_absorb_final_eq 136#usize 17 rfl (by decide) (by decide) 31#u8 x.state.state l h s
  simp only [hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.absorb_final,
    libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.absorb_final,
    h1, bind_ok, WP.spec_ok]
  exact ⟨hin, hpos, hsp⟩

/-- **`squeeze`** after `absorb_final` writes SHAKE256 of the absorbed bytes, as long as the
output. -/
theorem xof_squeeze_spec (x : hash_functions.portable.Shake256Xof) (l : List UInt8)
    (h : ShakeFinal x l) (out : Slice U8) :
    hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.squeeze x out
      ⦃ p => toByteArray p.2.val = Keccak.shake256 ⟨l.toArray⟩ out.val.length ⦄ := by
  set A := Keccak.absorb ⟨l.toArray⟩ (136#usize).val (toUInt8 31#u8) with hA
  have hsize : A.size = 25 := by
    rw [hA, show (136#usize).val = 8 * 17 from rfl, absorb_eq _ 17 _ (by decide) (by decide)]
    exact size_f1600 _
  obtain ⟨st', o, h2, hov⟩ := xof_squeeze_eq 136#usize (by decide) (by decide) x.state.state A
    hsize h.inner h.pos h.sponge out
  simp only [hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof.squeeze,
    libcrux_sha3.portable.incremental.Shake256Xof.Insts.Libcrux_sha3PortableIncrementalXof136.squeeze,
    h2, bind_ok, uncurry_apply_pair, WP.spec_ok]
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [Keccak.shake256, toList_squeezeXof _ _ _ (by omega), toByteArray, hov]
  simp [xofOut, Function.comp_def, hA]
  intro _ _
  rfl

end Bridge.MlDsa
