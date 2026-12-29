module

public import Translated.LibcruxMlDsa.Funs
public import Bridge.Unchecked.Sha3
public import Translated.LibcruxMlDsa.Unchecked
import all Aeneas.Std.Array.Core

/-!
# `libcrux-ml-dsa` without overflow checks

For every function `f` of the crate, `f.agrees` says that whenever `f` returns on the build with
overflow checks and debug assertions, which `Bridge.MlDsa` is about, the release build returns the
same. The crate is generic in its vector operations, its hash functions and its sampler; the
relations between the two versions of those traits come first.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open libcrux_ml_dsa Bridge.Refine

universe u v w

namespace Bridge.Unchecked

/-! ## Traits -/

/-- The two versions of cloning agree. -/
@[agrees_relation]
structure DsaCloneAgrees {T : Type u} (I I' : core.clone.Clone T) : Prop where
  clone : ∀ a, Agrees (I.clone a) (I'.clone a)
  clone_from : ∀ a b, Agrees (I.clone_from a b) (I'.clone_from a b)

/-- Every instance agrees with itself. -/
theorem DsaCloneAgrees.refl {T : Type u} (I : core.clone.Clone T) : DsaCloneAgrees I I :=
  ⟨fun _ => Agrees.refl _, fun _ _ => Agrees.refl _⟩

attribute [agrees] DsaCloneAgrees.clone DsaCloneAgrees.clone_from

/-- The two versions of copying agree. -/
@[agrees_relation]
structure DsaCopyAgrees {T : Type u} (I I' : core.marker.Copy T) : Prop where
  cloneInst : DsaCloneAgrees I.cloneInst I'.cloneInst

/-- Every instance agrees with itself. -/
theorem DsaCopyAgrees.refl {T : Type u} (I : core.marker.Copy T) : DsaCopyAgrees I I :=
  ⟨DsaCloneAgrees.refl _⟩

attribute [agrees] DsaCopyAgrees.cloneInst

/-- Mapping two functions that agree pointwise over a list agrees. -/
theorem mapM_with_length_agrees {T : Type u} {f g : T → Result T} (h : ∀ a, Agrees (f a) (g a))
    (l : List T) : Agrees (List.mapM_with_length f l) (List.mapM_with_length g l) := by
  induction l with
  | nil => exact Agrees.refl _
  | cons a l ih =>
    simp only [List.mapM_with_length]
    exact Agrees.bind ih (fun _ => Agrees.bind (h a) fun _ => Agrees.refl _)

/-- Cloning an array with agreeing element clones agrees. -/
@[agrees]
theorem cloneArray_agrees {T : Type u} {N : Usize} {I I' : core.clone.Clone T} (h : DsaCloneAgrees I I')
    (a : Std.Array T N) : Agrees (core.array.CloneArray.clone I a) (core.array.CloneArray.clone I' a) := by
  unfold core.array.CloneArray.clone Std.Array.clone List.clone
  exact Agrees.bind (mapM_with_length_agrees h.clone _) fun _ => Agrees.refl _

/-- Cloning a polynomial agrees when cloning its vectors does. -/
@[agrees]
theorem poly_clone_agrees {V : Type u} {c c' : core.clone.Clone V} (hc : DsaCloneAgrees c c')
    (o o' : simd.traits.Operations V) :
    DsaCloneAgrees (polynomial.PolynomialRingElement.Insts.CoreCloneClone c o)
      (unchecked.polynomial.PolynomialRingElement.Insts.CoreCloneClone c' o') := by
  have hcl : ∀ a, Agrees (polynomial.PolynomialRingElement.Insts.CoreCloneClone.clone c o a)
      (unchecked.polynomial.PolynomialRingElement.Insts.CoreCloneClone.clone c' o' a) := fun a => by
    unfold polynomial.PolynomialRingElement.Insts.CoreCloneClone.clone
      unchecked.polynomial.PolynomialRingElement.Insts.CoreCloneClone.clone
    exact Agrees.bind (cloneArray_agrees hc _) fun _ => Agrees.refl _
  exact ⟨hcl, fun _ b => hcl b⟩

/-- The vector operations of the two versions agree. -/
@[agrees_relation]
structure DsaOperationsAgrees {V : Type u} (I I' : simd.traits.Operations V) : Prop where
  coremarkerCopyInst : DsaCopyAgrees I.coremarkerCopyInst I'.coremarkerCopyInst
  corecloneCloneInst : DsaCloneAgrees I.corecloneCloneInst I'.corecloneCloneInst
  zero : Agrees I.zero I'.zero
  from_coefficient_array : ∀ a b, Agrees (I.from_coefficient_array a b) (I'.from_coefficient_array a b)
  to_coefficient_array : ∀ a b, Agrees (I.to_coefficient_array a b) (I'.to_coefficient_array a b)
  add : ∀ a b, Agrees (I.add a b) (I'.add a b)
  subtract : ∀ a b, Agrees (I.subtract a b) (I'.subtract a b)
  infinity_norm_exceeds : ∀ a b, Agrees (I.infinity_norm_exceeds a b) (I'.infinity_norm_exceeds a b)
  decompose : ∀ a b c d, Agrees (I.decompose a b c d) (I'.decompose a b c d)
  compute_hint : ∀ a b c d, Agrees (I.compute_hint a b c d) (I'.compute_hint a b c d)
  use_hint : ∀ a b c, Agrees (I.use_hint a b c) (I'.use_hint a b c)
  montgomery_multiply : ∀ a b, Agrees (I.montgomery_multiply a b) (I'.montgomery_multiply a b)
  shift_left_then_reduce : ∀ s a, Agrees (I.shift_left_then_reduce s a) (I'.shift_left_then_reduce s a)
  power2round : ∀ a b, Agrees (I.power2round a b) (I'.power2round a b)
  rejection_sample_less_than_field_modulus : ∀ a b,
    Agrees (I.rejection_sample_less_than_field_modulus a b) (I'.rejection_sample_less_than_field_modulus a b)
  rejection_sample_less_than_eta_equals_2 : ∀ a b,
    Agrees (I.rejection_sample_less_than_eta_equals_2 a b) (I'.rejection_sample_less_than_eta_equals_2 a b)
  rejection_sample_less_than_eta_equals_4 : ∀ a b,
    Agrees (I.rejection_sample_less_than_eta_equals_4 a b) (I'.rejection_sample_less_than_eta_equals_4 a b)
  gamma1_serialize : ∀ a b c, Agrees (I.gamma1_serialize a b c) (I'.gamma1_serialize a b c)
  gamma1_deserialize : ∀ a b c, Agrees (I.gamma1_deserialize a b c) (I'.gamma1_deserialize a b c)
  commitment_serialize : ∀ a b, Agrees (I.commitment_serialize a b) (I'.commitment_serialize a b)
  error_serialize : ∀ a b c, Agrees (I.error_serialize a b c) (I'.error_serialize a b c)
  error_deserialize : ∀ a b c, Agrees (I.error_deserialize a b c) (I'.error_deserialize a b c)
  t0_serialize : ∀ a b, Agrees (I.t0_serialize a b) (I'.t0_serialize a b)
  t0_deserialize : ∀ a b, Agrees (I.t0_deserialize a b) (I'.t0_deserialize a b)
  t1_serialize : ∀ a b, Agrees (I.t1_serialize a b) (I'.t1_serialize a b)
  t1_deserialize : ∀ a b, Agrees (I.t1_deserialize a b) (I'.t1_deserialize a b)
  ntt : ∀ a, Agrees (I.ntt a) (I'.ntt a)
  invert_ntt_montgomery : ∀ a, Agrees (I.invert_ntt_montgomery a) (I'.invert_ntt_montgomery a)
  barrett_reduce_simd_unit : ∀ a, Agrees (I.barrett_reduce_simd_unit a) (I'.barrett_reduce_simd_unit a)

/-- Every instance agrees with itself. -/
theorem DsaOperationsAgrees.refl {V : Type u} (I : simd.traits.Operations V) : DsaOperationsAgrees I I
    := by
  constructor <;> intros <;>
    first | exact Agrees.refl _ | exact DsaCopyAgrees.refl _ | exact DsaCloneAgrees.refl _

attribute [agrees] DsaOperationsAgrees.coremarkerCopyInst DsaOperationsAgrees.corecloneCloneInst
  DsaOperationsAgrees.zero DsaOperationsAgrees.from_coefficient_array
  DsaOperationsAgrees.to_coefficient_array DsaOperationsAgrees.add DsaOperationsAgrees.subtract
  DsaOperationsAgrees.infinity_norm_exceeds DsaOperationsAgrees.decompose
  DsaOperationsAgrees.compute_hint DsaOperationsAgrees.use_hint DsaOperationsAgrees.montgomery_multiply
  DsaOperationsAgrees.shift_left_then_reduce DsaOperationsAgrees.power2round
  DsaOperationsAgrees.rejection_sample_less_than_field_modulus
  DsaOperationsAgrees.rejection_sample_less_than_eta_equals_2
  DsaOperationsAgrees.rejection_sample_less_than_eta_equals_4 DsaOperationsAgrees.gamma1_serialize
  DsaOperationsAgrees.gamma1_deserialize DsaOperationsAgrees.commitment_serialize
  DsaOperationsAgrees.error_serialize DsaOperationsAgrees.error_deserialize
  DsaOperationsAgrees.t0_serialize DsaOperationsAgrees.t0_deserialize DsaOperationsAgrees.t1_serialize
  DsaOperationsAgrees.t1_deserialize DsaOperationsAgrees.ntt DsaOperationsAgrees.invert_ntt_montgomery
  DsaOperationsAgrees.barrett_reduce_simd_unit

/-- The two versions of SHAKE256 for whole messages agree. -/
@[agrees_relation]
structure DsaXofAgrees {S : Type u} (I I' : hash_functions.shake256.DsaXof S) : Prop where
  shake256 : ∀ {N : Usize} s (o : Std.Array Std.U8 N), Agrees (I.shake256 s o) (I'.shake256 s o)
  init_absorb_final : ∀ s, Agrees (I.init_absorb_final s) (I'.init_absorb_final s)
  squeeze_first_block : ∀ s, Agrees (I.squeeze_first_block s) (I'.squeeze_first_block s)
  squeeze_next_block : ∀ s, Agrees (I.squeeze_next_block s) (I'.squeeze_next_block s)

/-- Every instance agrees with itself. -/
theorem DsaXofAgrees.refl {S : Type u} (I : hash_functions.shake256.DsaXof S) : DsaXofAgrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] DsaXofAgrees.shake256 DsaXofAgrees.init_absorb_final DsaXofAgrees.squeeze_first_block
  DsaXofAgrees.squeeze_next_block

/-- The two versions of four parallel SHAKE256 agree. -/
@[agrees_relation]
structure Shake256X4Agrees {S : Type u} (I I' : hash_functions.shake256.XofX4 S) : Prop where
  init_absorb_x4 : ∀ a b c d, Agrees (I.init_absorb_x4 a b c d) (I'.init_absorb_x4 a b c d)
  squeeze_first_block_x4 : ∀ s, Agrees (I.squeeze_first_block_x4 s) (I'.squeeze_first_block_x4 s)
  squeeze_next_block_x4 : ∀ s, Agrees (I.squeeze_next_block_x4 s) (I'.squeeze_next_block_x4 s)
  shake256_x4 : ∀ {N : Usize} a b c d (o0 o1 o2 o3 : Std.Array Std.U8 N),
    Agrees (I.shake256_x4 a b c d o0 o1 o2 o3) (I'.shake256_x4 a b c d o0 o1 o2 o3)

/-- Every instance agrees with itself. -/
theorem Shake256X4Agrees.refl {S : Type u} (I : hash_functions.shake256.XofX4 S) :
    Shake256X4Agrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] Shake256X4Agrees.init_absorb_x4 Shake256X4Agrees.squeeze_first_block_x4
  Shake256X4Agrees.squeeze_next_block_x4 Shake256X4Agrees.shake256_x4

/-- The two versions of incremental SHAKE256 agree. -/
@[agrees_relation]
structure Shake256XofAgrees {S : Type u} (I I' : hash_functions.shake256.Xof S) : Prop where
  init : Agrees I.init I'.init
  absorb : ∀ s a, Agrees (I.absorb s a) (I'.absorb s a)
  absorb_final : ∀ s a, Agrees (I.absorb_final s a) (I'.absorb_final s a)
  squeeze : ∀ s a, Agrees (I.squeeze s a) (I'.squeeze s a)

/-- Every instance agrees with itself. -/
theorem Shake256XofAgrees.refl {S : Type u} (I : hash_functions.shake256.Xof S) :
    Shake256XofAgrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] Shake256XofAgrees.init Shake256XofAgrees.absorb Shake256XofAgrees.absorb_final
  Shake256XofAgrees.squeeze

/-- The two versions of SHAKE128 agree. -/
@[agrees_relation]
structure Shake128XofAgrees {S : Type u} (I I' : hash_functions.shake128.Xof S) : Prop where
  shake128 : ∀ a b, Agrees (I.shake128 a b) (I'.shake128 a b)

/-- Every instance agrees with itself. -/
theorem Shake128XofAgrees.refl {S : Type u} (I : hash_functions.shake128.Xof S) :
    Shake128XofAgrees I I := ⟨fun _ _ => Agrees.refl _⟩

attribute [agrees] Shake128XofAgrees.shake128

/-- The two versions of four parallel SHAKE128 agree. -/
@[agrees_relation]
structure Shake128X4Agrees {S : Type u} (I I' : hash_functions.shake128.XofX4 S) : Prop where
  init_absorb : ∀ a b c d, Agrees (I.init_absorb a b c d) (I'.init_absorb a b c d)
  squeeze_first_five_blocks : ∀ s a b c d,
    Agrees (I.squeeze_first_five_blocks s a b c d) (I'.squeeze_first_five_blocks s a b c d)
  squeeze_next_block : ∀ s, Agrees (I.squeeze_next_block s) (I'.squeeze_next_block s)

/-- Every instance agrees with itself. -/
theorem Shake128X4Agrees.refl {S : Type u} (I : hash_functions.shake128.XofX4 S) :
    Shake128X4Agrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] Shake128X4Agrees.init_absorb Shake128X4Agrees.squeeze_first_five_blocks
  Shake128X4Agrees.squeeze_next_block

/-- The two versions of the matrix sampler agree whenever the vector operations they are given
do. -/
@[agrees_relation]
structure X4SamplerAgrees {S : Type u} (I I' : samplex4.X4Sampler S) : Prop where
  matrix_flat : ∀ {SIMDUnit : Type} {O O' : simd.traits.Operations SIMDUnit}, DsaOperationsAgrees O O' →
    ∀ c s m, Agrees (I.matrix_flat O c s m) (I'.matrix_flat O' c s m)

attribute [agrees] X4SamplerAgrees.matrix_flat

/-- The two versions of a pre-hash agree whenever the SHAKE128 they are given do. -/
@[agrees_relation]
structure PreHashAgrees {S : Type u} (I I' : pre_hash.PreHash S) : Prop where
  oid : Agrees I.oid I'.oid
  hash : ∀ {Shake128 : Type} {H H' : hash_functions.shake128.Xof Shake128}, Shake128XofAgrees H H' →
    ∀ a b, Agrees (I.hash H a b) (I'.hash H' a b)

attribute [agrees] PreHashAgrees.oid PreHashAgrees.hash

end Bridge.Unchecked

derive_agrees libcrux_ml_dsa.simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_17
  libcrux_ml_dsa.simd.portable.encoding.gamma1.deserialize_when_gamma1_is_2_pow_19
  libcrux_ml_dsa.simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_17
  libcrux_ml_dsa.simd.portable.encoding.gamma1.serialize_when_gamma1_is_2_pow_19
  libcrux_ml_dsa.encoding.gamma1.deserialize libcrux_ml_dsa.sample.add_error_domain_separator
  libcrux_ml_dsa.simd.portable.encoding.commitment.serialize_4
  libcrux_ml_dsa.simd.portable.encoding.commitment.serialize_6

namespace Bridge.Unchecked

/-! ## Library functions -/

/-- `copy_from_slice` does not use the dictionary of `Copy`. -/
@[agrees]
theorem copy_from_slice_agrees {T : Type u} (I I' : core.marker.Copy T) (s src : Slice T) :
    Agrees (core.slice.Slice.copy_from_slice I s src) (core.slice.Slice.copy_from_slice I' s src) := by
  unfold core.slice.Slice.copy_from_slice
  exact Agrees.refl _

/-- `<&u8 as Shr<i32>>::shr`: with overflow checks it panics on an amount the release build takes
modulo 8. -/
@[agrees]
theorem shr_u8_i32_agrees (x : U8) (s : I32) :
    Agrees (Shared0U8.Insts.CoreOpsBitShrI32U8.shr x s) (unchecked.Shared0U8.Insts.CoreOpsBitShrI32U8.shr x s) := by
  unfold Shared0U8.Insts.CoreOpsBitShrI32U8.shr unchecked.Shared0U8.Insts.CoreOpsBitShrI32U8.shr
  exact Agrees.of_bind_left (Agrees.u8_shr_i (Agrees.refl _))

/-! ## Matches on a literal parameter -/

/-- `decompose_element`, a `match` on `γ₂` with literal patterns. -/
@[agrees]
theorem decompose_element_agrees (g r : I32) :
    Agrees (simd.portable.arithmetic.decompose_element g r)
      (unchecked.simd.portable.arithmetic.decompose_element g r) := by
  unfold simd.portable.arithmetic.decompose_element unchecked.simd.portable.arithmetic.decompose_element
  agree
  split <;> split <;> simp_all <;> agree

/-- `use_one_hint`, a `match` on `γ₂` with literal patterns. -/
@[agrees]
theorem use_one_hint_agrees (g r h : I32) :
    Agrees (simd.portable.arithmetic.use_one_hint g r h)
      (unchecked.simd.portable.arithmetic.use_one_hint g r h) := by
  unfold simd.portable.arithmetic.use_one_hint unchecked.simd.portable.arithmetic.use_one_hint
  agree
  split <;> split <;> simp_all <;> agree

/-- `commitment::serialize`, a `match` on the length of the output with literal patterns. -/
@[agrees]
theorem commitment_serialize_agrees (u : simd.portable.vector_type.Coefficients) (out : Slice U8) :
    Agrees (simd.portable.encoding.commitment.serialize u out)
      (unchecked.simd.portable.encoding.commitment.serialize u out) := by
  unfold simd.portable.encoding.commitment.serialize unchecked.simd.portable.encoding.commitment.serialize
  simp only [lift, bind_ok]
  generalize UScalar.cast .U8 (Slice.len out) = n
  split
  · exact libcrux_ml_dsa.simd.portable.encoding.commitment.serialize_4.agrees _ _
  · exact libcrux_ml_dsa.simd.portable.encoding.commitment.serialize_6.agrees _ _
  · intro v hv; simp at hv

/-- `gamma1::deserialize`, a `match` on the exponent of `γ₁` with literal patterns. -/
@[agrees]
theorem gamma1_deserialize_agrees (serialized : Slice U8) (out : simd.portable.vector_type.Coefficients)
    (g : Usize) :
    Agrees (simd.portable.encoding.gamma1.deserialize serialized out g)
      (unchecked.simd.portable.encoding.gamma1.deserialize serialized out g) := by
  unfold simd.portable.encoding.gamma1.deserialize unchecked.simd.portable.encoding.gamma1.deserialize
  split <;> split <;> simp_all <;> first | exact Agrees.refl _ | agree

/-- `gamma1::serialize`, a `match` on the exponent of `γ₁` with literal patterns. -/
@[agrees]
theorem gamma1_serialize_agrees (u : simd.portable.vector_type.Coefficients) (serialized : Slice U8)
    (g : Usize) :
    Agrees (simd.portable.encoding.gamma1.serialize u serialized g)
      (unchecked.simd.portable.encoding.gamma1.serialize u serialized g) := by
  unfold simd.portable.encoding.gamma1.serialize unchecked.simd.portable.encoding.gamma1.serialize
  split <;> split <;> simp_all <;> first | exact Agrees.refl _ | agree

/-- `sample_mask_ring_element`, a `match` on the exponent of `γ₁` with literal patterns. -/
@[agrees]
theorem sample_mask_ring_element_agrees {SIMDUnit : Type u} {Shake256 : Type v}
    {O O' : simd.traits.Operations SIMDUnit} (hO : DsaOperationsAgrees O O')
    {X X' : hash_functions.shake256.DsaXof Shake256} (hX : DsaXofAgrees X X')
    (seed : Std.Array U8 66#usize) (result : polynomial.PolynomialRingElement SIMDUnit) (g : Usize) :
    Agrees (sample.sample_mask_ring_element O X seed result g)
      (unchecked.sample.sample_mask_ring_element O' X' seed result g) := by
  unfold sample.sample_mask_ring_element unchecked.sample.sample_mask_ring_element
  split <;> split <;> simp_all <;> first | exact Agrees.refl _ | agree

end Bridge.Unchecked

derive_agrees libcrux_ml_dsa.sample.sample_mask_vector_loop

namespace Bridge.Unchecked

/-- `sample_mask_vector`, a `match` on the exponent of `γ₁` with literal patterns. -/
@[agrees]
theorem sample_mask_vector_agrees {SIMDUnit : Type u} {Shake256 : Type v} {Shake256X4 : Type w}
    {O O' : simd.traits.Operations SIMDUnit} (hO : DsaOperationsAgrees O O')
    {X X' : hash_functions.shake256.DsaXof Shake256} (hX : DsaXofAgrees X X')
    {Y Y' : hash_functions.shake256.XofX4 Shake256X4} (hY : Shake256X4Agrees Y Y')
    (dimension g : Usize) (seed : Std.Array U8 64#usize) (ds : U16)
    (mask : Slice (polynomial.PolynomialRingElement SIMDUnit)) :
    Agrees (sample.sample_mask_vector O X Y dimension g seed ds mask)
      (unchecked.sample.sample_mask_vector O' X' Y' dimension g seed ds mask) := by
  unfold sample.sample_mask_vector unchecked.sample.sample_mask_vector
  split <;> split <;> simp_all <;> agree

end Bridge.Unchecked

derive_agrees_all libcrux_ml_dsa
