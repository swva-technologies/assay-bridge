module

public import Translated.LibcruxMlKem.Funs
public import Bridge.Unchecked.Sha3
public import Translated.LibcruxMlKem.Unchecked
import all Aeneas.Std.Array.Core

/-!
# `libcrux-ml-kem` without overflow checks

For every function `f` of the crate, `f.agrees` says that whenever `f` returns on the build with
overflow checks and debug assertions, which `Bridge.MlKem` is about, the release build returns the
same. The crate is generic in its vector operations, its hash functions and its variant; the
relations between the two versions of those traits come first.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open libcrux_ml_kem Bridge.Refine

universe u v w

namespace Bridge.Unchecked

/-! ## Traits -/

/-- The two versions of overwriting a value with zeros agree. -/
@[agrees_relation]
structure MlKemZeroizeAgrees {T : Type u} (I I' : libcrux_secrets.zeroization.Zeroize T) : Prop
    where
  zeroize : ∀ a, Agrees (I.zeroize a) (I'.zeroize a)

/-- Every instance agrees with itself. -/
theorem MlKemZeroizeAgrees.refl {T : Type u} (I : libcrux_secrets.zeroization.Zeroize T) :
    MlKemZeroizeAgrees I I := ⟨fun _ => Agrees.refl _⟩

attribute [agrees] MlKemZeroizeAgrees.zeroize

/-- Mapping a list with two functions that agree. -/
theorem mapM_with_length_agrees {T : Type u} {U : Type v} {f f' : T → Result U}
    (h : ∀ a, Agrees (f a) (f' a)) :
    ∀ l : List T, Agrees (List.mapM_with_length f l) (List.mapM_with_length f' l)
  | [] => Agrees.refl _
  | a :: l => by
    simp only [List.mapM_with_length]
    exact Agrees.bind (mapM_with_length_agrees h l) fun _ => Agrees.bind (h a) fun _ =>
      Agrees.refl _

/-- Overwriting an array with zeros. -/
@[agrees]
theorem mlkem_zeroize_array_agrees {T : Type u} {N : Usize}
    {I I' : libcrux_secrets.zeroization.Zeroize T} (h : MlKemZeroizeAgrees I I')
    (a : Std.Array T N) :
    Agrees (libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize I a)
      (libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize I' a) :=
  Agrees.bind (mapM_with_length_agrees h.zeroize a.val) fun _ => Agrees.refl _

/-- Overwriting an array with zeros agrees in both builds when overwriting an element does. -/
@[agrees]
theorem mlkem_zeroize_array_instance_agrees {T : Type u} (N : Usize)
    {I I' : libcrux_secrets.zeroization.Zeroize T} (h : MlKemZeroizeAgrees I I') :
    MlKemZeroizeAgrees (libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize N I)
      (unchecked.Array.Insts.Libcrux_secretsZeroizationZeroize N I') :=
  ⟨mlkem_zeroize_array_agrees h⟩

/-- The two versions of the vector operations agree. -/
@[agrees_relation]
structure OperationsAgrees {V : Type u} (I I' : vector.traits.Operations V) : Prop where
  libcrux_secretszeroizationZeroizeInst : MlKemZeroizeAgrees I.libcrux_secretszeroizationZeroizeInst
    I'.libcrux_secretszeroizationZeroizeInst
  ZERO : Agrees I.ZERO I'.ZERO
  from_i16_array : ∀ a, Agrees (I.from_i16_array a) (I'.from_i16_array a)
  to_i16_array : ∀ a, Agrees (I.to_i16_array a) (I'.to_i16_array a)
  from_bytes : ∀ a, Agrees (I.from_bytes a) (I'.from_bytes a)
  to_bytes : ∀ a b, Agrees (I.to_bytes a b) (I'.to_bytes a b)
  add : ∀ a b, Agrees (I.add a b) (I'.add a b)
  sub : ∀ a b, Agrees (I.sub a b) (I'.sub a b)
  multiply_by_constant : ∀ a b, Agrees (I.multiply_by_constant a b) (I'.multiply_by_constant a b)
  cond_subtract_3329 : ∀ a, Agrees (I.cond_subtract_3329 a) (I'.cond_subtract_3329 a)
  barrett_reduce : ∀ a, Agrees (I.barrett_reduce a) (I'.barrett_reduce a)
  montgomery_multiply_by_constant : ∀ a b, Agrees (I.montgomery_multiply_by_constant a b)
      (I'.montgomery_multiply_by_constant a b)
  to_unsigned_representative : ∀ a, Agrees (I.to_unsigned_representative a)
      (I'.to_unsigned_representative a)
  compress_1 : ∀ a, Agrees (I.compress_1 a) (I'.compress_1 a)
  compress : ∀ a b, Agrees (I.compress a b) (I'.compress a b)
  decompress_1 : ∀ a, Agrees (I.decompress_1 a) (I'.decompress_1 a)
  decompress_ciphertext_coefficient : ∀ a b, Agrees (I.decompress_ciphertext_coefficient a b)
      (I'.decompress_ciphertext_coefficient a b)
  ntt_layer_1_step : ∀ a b c d e, Agrees (I.ntt_layer_1_step a b c d e) (I'.ntt_layer_1_step a b c
      d e)
  ntt_layer_2_step : ∀ a b c, Agrees (I.ntt_layer_2_step a b c) (I'.ntt_layer_2_step a b c)
  ntt_layer_3_step : ∀ a b, Agrees (I.ntt_layer_3_step a b) (I'.ntt_layer_3_step a b)
  inv_ntt_layer_1_step : ∀ a b c d e, Agrees (I.inv_ntt_layer_1_step a b c d e)
      (I'.inv_ntt_layer_1_step a b c d e)
  inv_ntt_layer_2_step : ∀ a b c, Agrees (I.inv_ntt_layer_2_step a b c) (I'.inv_ntt_layer_2_step a
      b c)
  inv_ntt_layer_3_step : ∀ a b, Agrees (I.inv_ntt_layer_3_step a b) (I'.inv_ntt_layer_3_step a b)
  ntt_multiply : ∀ a b c d e f, Agrees (I.ntt_multiply a b c d e f) (I'.ntt_multiply a b c d e f)
  serialize_1 : ∀ a, Agrees (I.serialize_1 a) (I'.serialize_1 a)
  deserialize_1 : ∀ a, Agrees (I.deserialize_1 a) (I'.deserialize_1 a)
  serialize_4 : ∀ a, Agrees (I.serialize_4 a) (I'.serialize_4 a)
  deserialize_4 : ∀ a, Agrees (I.deserialize_4 a) (I'.deserialize_4 a)
  serialize_5 : ∀ a, Agrees (I.serialize_5 a) (I'.serialize_5 a)
  deserialize_5 : ∀ a, Agrees (I.deserialize_5 a) (I'.deserialize_5 a)
  serialize_10 : ∀ a, Agrees (I.serialize_10 a) (I'.serialize_10 a)
  deserialize_10 : ∀ a, Agrees (I.deserialize_10 a) (I'.deserialize_10 a)
  serialize_11 : ∀ a, Agrees (I.serialize_11 a) (I'.serialize_11 a)
  deserialize_11 : ∀ a, Agrees (I.deserialize_11 a) (I'.deserialize_11 a)
  serialize_12 : ∀ a, Agrees (I.serialize_12 a) (I'.serialize_12 a)
  deserialize_12 : ∀ a, Agrees (I.deserialize_12 a) (I'.deserialize_12 a)
  rej_sample : ∀ a b, Agrees (I.rej_sample a b) (I'.rej_sample a b)

/-- Every instance agrees with itself. -/
theorem OperationsAgrees.refl {V : Type u} (I : vector.traits.Operations V) : OperationsAgrees I I
    := by
  constructor <;> intros <;> first | exact Agrees.refl _ | exact MlKemZeroizeAgrees.refl _

attribute [agrees] OperationsAgrees.libcrux_secretszeroizationZeroizeInst OperationsAgrees.ZERO
  OperationsAgrees.from_i16_array OperationsAgrees.to_i16_array OperationsAgrees.from_bytes
  OperationsAgrees.to_bytes OperationsAgrees.add OperationsAgrees.sub
  OperationsAgrees.multiply_by_constant OperationsAgrees.cond_subtract_3329
  OperationsAgrees.barrett_reduce OperationsAgrees.montgomery_multiply_by_constant
  OperationsAgrees.to_unsigned_representative OperationsAgrees.compress_1 OperationsAgrees.compress
  OperationsAgrees.decompress_1 OperationsAgrees.decompress_ciphertext_coefficient
  OperationsAgrees.ntt_layer_1_step OperationsAgrees.ntt_layer_2_step
  OperationsAgrees.ntt_layer_3_step OperationsAgrees.inv_ntt_layer_1_step
  OperationsAgrees.inv_ntt_layer_2_step OperationsAgrees.inv_ntt_layer_3_step
  OperationsAgrees.ntt_multiply OperationsAgrees.serialize_1 OperationsAgrees.deserialize_1
  OperationsAgrees.serialize_4 OperationsAgrees.deserialize_4 OperationsAgrees.serialize_5
  OperationsAgrees.deserialize_5 OperationsAgrees.serialize_10 OperationsAgrees.deserialize_10
  OperationsAgrees.serialize_11 OperationsAgrees.deserialize_11 OperationsAgrees.serialize_12
  OperationsAgrees.deserialize_12 OperationsAgrees.rej_sample

/-- The two versions of the hash functions agree. -/
@[agrees_relation]
structure HashAgrees {S : Type u} {K : Usize} (I I' : hash_functions.Hash S K) : Prop where
  G : ∀ s, Agrees (I.G s) (I'.G s)
  H : ∀ s, Agrees (I.H s) (I'.H s)
  PRF : ∀ LEN s, Agrees (I.PRF LEN s) (I'.PRF LEN s)
  PRFxN : ∀ LEN s, Agrees (I.PRFxN LEN s) (I'.PRFxN LEN s)
  shake128_init_absorb_final : ∀ s, Agrees (I.shake128_init_absorb_final s)
      (I'.shake128_init_absorb_final s)
  shake128_squeeze_first_three_blocks : ∀ s,
    Agrees (I.shake128_squeeze_first_three_blocks s) (I'.shake128_squeeze_first_three_blocks s)
  shake128_squeeze_next_block : ∀ s,
    Agrees (I.shake128_squeeze_next_block s) (I'.shake128_squeeze_next_block s)

/-- Every instance agrees with itself. -/
theorem HashAgrees.refl {S : Type u} {K : Usize} (I : hash_functions.Hash S K) : HashAgrees I I :=
    by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] HashAgrees.G HashAgrees.H HashAgrees.PRF HashAgrees.PRFxN
  HashAgrees.shake128_init_absorb_final HashAgrees.shake128_squeeze_first_three_blocks
  HashAgrees.shake128_squeeze_next_block

/-- The two versions of the variant agree whenever the hash functions they are given do. -/
@[agrees_relation]
structure VariantAgrees {S : Type u} (I I' : variant.Variant S) : Prop where
  kdf : ∀ {Hasher : Type} {K C : Usize} {H H' : hash_functions.Hash Hasher K}, HashAgrees H H' →
    ∀ s (c : Std.Array U8 C), Agrees (I.kdf H s c) (I'.kdf H' s c)
  entropy_preprocess : ∀ {Hasher : Type} {K : Usize} {H H' : hash_functions.Hash Hasher K},
    HashAgrees H H' → ∀ s, Agrees (I.entropy_preprocess H s) (I'.entropy_preprocess H' s)
  cpa_keygen_seed : ∀ {Hasher : Type} {K : Usize} {H H' : hash_functions.Hash Hasher K},
    HashAgrees H H' → ∀ s, Agrees (I.cpa_keygen_seed H s) (I'.cpa_keygen_seed H' s)

attribute [agrees] VariantAgrees.kdf VariantAgrees.entropy_preprocess VariantAgrees.cpa_keygen_seed

/-! ## Mapping over arrays -/

/-- Mapping a list with two closures that agree. -/
theorem mapState_with_length_agrees {T : Type u} {F : Type v} {U : Type w} {f f' : F → T → Result
    (U × F)}
    (h : ∀ s x, Agrees (f s x) (f' s x)) :
    ∀ (l : List T) (s : F), Agrees (List.mapState_with_length f l s) (List.mapState_with_length f'
      l s)
  | [], _ => Agrees.refl _
  | x :: l, s => by
    simp only [List.mapState_with_length]
    exact Agrees.bind (h s x) fun _ => Agrees.bind (mapState_with_length_agrees h l _) fun _ =>
      Agrees.refl _

/-- Mapping an array with two closures that agree. -/
@[agrees]
theorem array_map_agrees {T : Type u} {F : Type v} {U : Type w} {N : Usize} {I I' :
    core.ops.function.FnMut F T U}
    (h : ∀ s x, Agrees (I.call_mut s x) (I'.call_mut s x)) (a : Std.Array T N) (f : F) :
    Agrees (core.array.Array.map I a f) (core.array.Array.map I' a f) :=
  Agrees.bind (mapState_with_length_agrees h a.val f) fun _ => Agrees.refl _

/-! ## Matches on a literal parameter -/

end Bridge.Unchecked

derive_agrees libcrux_ml_kem.sampling.sample_from_binomial_distribution_2
  libcrux_ml_kem.sampling.sample_from_binomial_distribution_3
derive_agrees libcrux_ml_kem.serialize.compress_then_serialize_10
  libcrux_ml_kem.serialize.compress_then_serialize_11
  libcrux_ml_kem.serialize.compress_then_serialize_4
  libcrux_ml_kem.serialize.compress_then_serialize_5
  libcrux_ml_kem.serialize.deserialize_then_decompress_10
  libcrux_ml_kem.serialize.deserialize_then_decompress_11
  libcrux_ml_kem.serialize.deserialize_then_decompress_4
  libcrux_ml_kem.serialize.deserialize_then_decompress_5

namespace Bridge.Unchecked

/-- `sample_from_binomial_distribution`, a `match` on `η` with literal patterns. -/
@[agrees]
theorem sample_from_binomial_distribution_agrees {Vector : Type u} (ETA : Usize)
    {I I' : vector.traits.Operations Vector} (h : OperationsAgrees I I') (randomness : Slice U8) :
    Agrees (sampling.sample_from_binomial_distribution ETA I randomness)
      (unchecked.sampling.sample_from_binomial_distribution ETA I' randomness) := by
  simp only [sampling.sample_from_binomial_distribution,
    unchecked.sampling.sample_from_binomial_distribution, lift, bind_ok]
  split <;> split <;> simp_all <;>
    first
    | exact sampling.sample_from_binomial_distribution_2.agrees _ ‹_› _
    | exact sampling.sample_from_binomial_distribution_3.agrees _ ‹_› _
    | exact Agrees.refl _

/-- `compress_then_serialize_ring_element_u`, a `match` on the compression factor with literal
patterns. -/
@[agrees]
theorem compress_then_serialize_ring_element_u_agrees {Vector : Type u} (COMPRESSION_FACTOR OUT_LEN
    : Usize)
    {I I' : vector.traits.Operations Vector} (h : OperationsAgrees I I') (re :
      polynomial.PolynomialRingElement Vector) :
    Agrees (serialize.compress_then_serialize_ring_element_u COMPRESSION_FACTOR OUT_LEN I re)
      (unchecked.serialize.compress_then_serialize_ring_element_u COMPRESSION_FACTOR OUT_LEN I' re)
        := by
  simp only [serialize.compress_then_serialize_ring_element_u,
      unchecked.serialize.compress_then_serialize_ring_element_u, lift, bind_ok]
  split <;> split <;> simp_all <;>
    first
    | exact serialize.compress_then_serialize_10.agrees _ _ ‹_› _
    | exact serialize.compress_then_serialize_11.agrees _ _ ‹_› _
    | exact Agrees.refl _

/-- `compress_then_serialize_ring_element_v`, a `match` on the compression factor with literal
patterns. -/
@[agrees]
theorem compress_then_serialize_ring_element_v_agrees {Vector : Type u} (K COMPRESSION_FACTOR
    OUT_LEN : Usize)
    {I I' : vector.traits.Operations Vector} (h : OperationsAgrees I I') (re :
      polynomial.PolynomialRingElement Vector) (out : Slice U8) :
    Agrees (serialize.compress_then_serialize_ring_element_v K COMPRESSION_FACTOR OUT_LEN I re out)
      (unchecked.serialize.compress_then_serialize_ring_element_v K COMPRESSION_FACTOR OUT_LEN I'
        re out) := by
  simp only [serialize.compress_then_serialize_ring_element_v,
      unchecked.serialize.compress_then_serialize_ring_element_v, lift, bind_ok]
  split <;> split <;> simp_all <;>
    first
    | exact serialize.compress_then_serialize_4.agrees _ ‹_› _ _
    | exact serialize.compress_then_serialize_5.agrees _ ‹_› _ _
    | exact Agrees.refl _

/-- `deserialize_then_decompress_ring_element_u`, a `match` on the compression factor with literal
patterns. -/
@[agrees]
theorem deserialize_then_decompress_ring_element_u_agrees {Vector : Type u} (COMPRESSION_FACTOR :
    Usize)
    {I I' : vector.traits.Operations Vector} (h : OperationsAgrees I I') (serialized : Slice U8) :
    Agrees (serialize.deserialize_then_decompress_ring_element_u COMPRESSION_FACTOR I serialized)
      (unchecked.serialize.deserialize_then_decompress_ring_element_u COMPRESSION_FACTOR I'
        serialized) := by
  simp only [serialize.deserialize_then_decompress_ring_element_u,
      unchecked.serialize.deserialize_then_decompress_ring_element_u, lift, bind_ok]
  split <;> split <;> simp_all <;>
    first
    | exact serialize.deserialize_then_decompress_10.agrees _ ‹_› _
    | exact serialize.deserialize_then_decompress_11.agrees _ ‹_› _
    | exact Agrees.refl _

/-- `deserialize_then_decompress_ring_element_v`, a `match` on the compression factor with literal
patterns. -/
@[agrees]
theorem deserialize_then_decompress_ring_element_v_agrees {Vector : Type u} (K COMPRESSION_FACTOR :
    Usize)
    {I I' : vector.traits.Operations Vector} (h : OperationsAgrees I I') (serialized : Slice U8) :
    Agrees (serialize.deserialize_then_decompress_ring_element_v K COMPRESSION_FACTOR I serialized)
      (unchecked.serialize.deserialize_then_decompress_ring_element_v K COMPRESSION_FACTOR I'
        serialized) := by
  simp only [serialize.deserialize_then_decompress_ring_element_v,
      unchecked.serialize.deserialize_then_decompress_ring_element_v, lift, bind_ok]
  split <;> split <;> simp_all <;>
    first
    | exact serialize.deserialize_then_decompress_4.agrees _ ‹_› _
    | exact serialize.deserialize_then_decompress_5.agrees _ ‹_› _
    | exact Agrees.refl _

end Bridge.Unchecked

derive_agrees libcrux_ml_kem.variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
  libcrux_ml_kem.variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess
  libcrux_ml_kem.variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed

namespace Bridge.Unchecked

/-- The variant of FIPS 203 agrees in the two builds. -/
@[agrees]
theorem mlkem_variant_agrees :
    VariantAgrees variant.MlKem.Insts.Libcrux_ml_kemVariantVariant
      unchecked.variant.MlKem.Insts.Libcrux_ml_kemVariantVariant where
  kdf h s c := variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf.agrees _ h s c
  entropy_preprocess h s :=
    variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess.agrees _ h s
  cpa_keygen_seed h s :=
    variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed.agrees _ h s

end Bridge.Unchecked

derive_agrees_all libcrux_ml_kem
