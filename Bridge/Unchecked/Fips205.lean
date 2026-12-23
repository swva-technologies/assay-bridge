module

public import Bridge.Unchecked.Sha2
public import Bridge.Unchecked.Sha3
public import Translated.Fips205.Funs
public import Translated.Fips205.Unchecked

/-!
# `fips205` without overflow checks

For every function `f` of the crate, `f.agrees` says that whenever `f` returns on the build with
overflow checks and debug assertions, which `Bridge.SlhDsa` is about, the release build returns the
same. For a function that takes a random generator, the generator may differ too, as long as it
agrees; `CryptoRngCoreAgrees.refl` is the case of the same generator.

The last command covers the whole crate. By hand are only the relations between the two versions of
a trait, the recursive functions, and the two functions whose loops return different types in the
two builds.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open fips205 Bridge.Refine

universe u

namespace Bridge.Unchecked

/-! ## Traits -/

/-- The two versions of the hash functions agree. -/
@[agrees_relation]
structure HashersAgrees {S : Type u} {K LEN M N : Usize} (I I' : hashers.Hashers S K LEN M N) :
    Prop where
  h_msg : ∀ s a b c m, Agrees (I.h_msg s a b c m) (I'.h_msg s a b c m)
  prf : ∀ s a b c, Agrees (I.prf s a b c) (I'.prf s a b c)
  prf_msg : ∀ s a b m, Agrees (I.prf_msg s a b m) (I'.prf_msg s a b m)
  f : ∀ s a b c, Agrees (I.f s a b c) (I'.f s a b c)
  h : ∀ s a b c d, Agrees (I.h s a b c d) (I'.h s a b c d)
  t_l : ∀ s a b c, Agrees (I.t_l s a b c) (I'.t_l s a b c)
  t_len : ∀ s a b c, Agrees (I.t_len s a b c) (I'.t_len s a b c)

/-- Every instance agrees with itself. -/
theorem HashersAgrees.refl {S : Type u} {K LEN M N : Usize} (I : hashers.Hashers S K LEN M N) :
    HashersAgrees I I := by constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] HashersAgrees.h_msg HashersAgrees.prf HashersAgrees.prf_msg HashersAgrees.f
  HashersAgrees.h HashersAgrees.t_l HashersAgrees.t_len

/-- The two versions of a random generator agree. -/
@[agrees_relation]
structure RngCoreAgrees {S : Type u} (I I' : rand_core_1.RngCore S) : Prop where
  next_u32 : ∀ s, Agrees (I.next_u32 s) (I'.next_u32 s)
  next_u64 : ∀ s, Agrees (I.next_u64 s) (I'.next_u64 s)
  fill_bytes : ∀ s b, Agrees (I.fill_bytes s b) (I'.fill_bytes s b)
  try_fill_bytes : ∀ s b, Agrees (I.try_fill_bytes s b) (I'.try_fill_bytes s b)

/-- Every generator agrees with itself. -/
theorem RngCoreAgrees.refl {S : Type u} (I : rand_core_1.RngCore S) : RngCoreAgrees I I := by
  constructor <;> intros <;> exact Agrees.refl _

attribute [agrees] RngCoreAgrees.next_u32 RngCoreAgrees.next_u64 RngCoreAgrees.fill_bytes
  RngCoreAgrees.try_fill_bytes

/-- The two versions of a random generator for cryptographic use agree. -/
@[agrees_relation]
structure CryptoRngCoreAgrees {S : Type u} (I I' : rand_core_1.CryptoRngCore S) : Prop where
  RngCoreInst : RngCoreAgrees I.RngCoreInst I'.RngCoreInst

/-- Every generator agrees with itself. -/
theorem CryptoRngCoreAgrees.refl {S : Type u} (I : rand_core_1.CryptoRngCore S) :
    CryptoRngCoreAgrees I I := ⟨RngCoreAgrees.refl _⟩

attribute [agrees] CryptoRngCoreAgrees.RngCoreInst

/-! ## Functions that `fips205` calls -/

/-- `&a - b` on `u32`, which `fips205` takes from the standard library. -/
@[agrees]
theorem sub_agrees (a b : Std.U32) :
    Agrees (U32.Insts.CoreOpsArithSubShared0U32U32.sub a b)
      (unchecked.U32.Insts.CoreOpsArithSubShared0U32U32.sub a b) :=
  fun _ h => congrArg ok (sub_eq_ok h).1.symm

end Bridge.Unchecked

/-! ## Recursive functions -/

derive_agrees fips205.fors.fors_sk_gen fips205.helpers.Adrs.set_tree_height
  fips205.helpers.Adrs.set_tree_index fips205.wots.wots_pkgen
  fips205.hashers.sha2_cat_1.update_256 fips205.hashers.sha2_cat_3_5.update_256
  fips205.hashers.sha2_cat_3_5.update_512

namespace Bridge.Unchecked

/-- `fors_node`, recursive in the height. -/
@[agrees]
theorem fors_node_agrees {T : Type u} (A : Usize) {K LEN M N : Usize}
    {I I' : hashers.Hashers T K LEN M N} (h : HashersAgrees I I') (hs : T) (sk : Slice U8)
    (i z : Std.U32) (pk : Slice U8) (adrs : types.Adrs) :
    Agrees (fors.fors_node A I hs sk i z pk adrs)
      (unchecked.fors.fors_node A I' hs sk i z pk adrs) := by
  revert i z adrs
  refine fors.fors_node.fixpoint_induct A I hs sk pk
    (fun f => ∀ i z adrs, Agrees (f i z adrs) (unchecked.fors.fors_node A I' hs sk i z pk adrs))
    (admissible_agrees_fun₃ _) ?_
  intro f ih i z adrs
  rw [unchecked.fors.fors_node.eq_1]
  agree

/-- `xmss_node`, recursive in the height. -/
@[agrees]
theorem xmss_node_agrees {T : Type u} (H HP : Usize) {K LEN M N : Usize}
    {I I' : hashers.Hashers T K LEN M N} (h : HashersAgrees I I') (hs : T) (sk : Slice U8)
    (i z : Std.U32) (pk : Slice U8) (adrs : types.Adrs) :
    Agrees (xmss.xmss_node H HP I hs sk i z pk adrs)
      (unchecked.xmss.xmss_node H HP I' hs sk i z pk adrs) := by
  revert i z adrs
  refine xmss.xmss_node.fixpoint_induct H HP I hs sk pk
    (fun f => ∀ i z adrs, Agrees (f i z adrs)
      (unchecked.xmss.xmss_node H HP I' hs sk i z pk adrs)) (admissible_agrees_fun₃ _) ?_
  intro f ih i z adrs
  rw [unchecked.xmss.xmss_node.eq_1]
  agree

/-- `absorb` of the SHAKE hash functions, recursive in the number of parts. -/
@[agrees]
theorem shake_absorb_agrees {T : Type u} (I : core.convert.AsRef T (Slice U8))
    (x : libcrux_sha3.portable.incremental.Shake256Xof) (parts : Slice T) :
    Agrees (hashers.shake.absorb I x parts)
      (unchecked.hashers.shake.absorb I x parts) := by
  revert x parts
  refine hashers.shake.absorb.fixpoint_induct I
    (fun f => ∀ x parts, Agrees (f x parts)
      (unchecked.hashers.shake.absorb I x parts)) (admissible_agrees_fun₂ _) ?_
  intro f ih x parts
  rw [unchecked.hashers.shake.absorb.eq_1]
  agree

/-- `update_parts_256` of security category 1, recursive in the number of parts. -/
@[agrees]
theorem sha2_cat_1_update_parts_256_agrees {T : Type u} (I : core.convert.AsRef T (Slice U8))
    (x : libcrux_sha2.impl_hacl.Sha256) (parts : Slice T) :
    Agrees (hashers.sha2_cat_1.update_parts_256 I x parts)
      (unchecked.hashers.sha2_cat_1.update_parts_256 I x parts) := by
  revert x parts
  refine hashers.sha2_cat_1.update_parts_256.fixpoint_induct I
    (fun f => ∀ x parts, Agrees (f x parts)
      (unchecked.hashers.sha2_cat_1.update_parts_256 I x parts)) (admissible_agrees_fun₂ _) ?_
  intro f ih x parts
  rw [unchecked.hashers.sha2_cat_1.update_parts_256.eq_1]
  agree

/-- `update_parts_256` of categories 3 and 5, recursive in the number of parts. -/
@[agrees]
theorem sha2_cat_3_5_update_parts_256_agrees {T : Type u} (I : core.convert.AsRef T (Slice U8))
    (x : libcrux_sha2.impl_hacl.Sha256) (parts : Slice T) :
    Agrees (hashers.sha2_cat_3_5.update_parts_256 I x parts)
      (unchecked.hashers.sha2_cat_3_5.update_parts_256 I x parts) := by
  revert x parts
  refine hashers.sha2_cat_3_5.update_parts_256.fixpoint_induct I
    (fun f => ∀ x parts, Agrees (f x parts)
      (unchecked.hashers.sha2_cat_3_5.update_parts_256 I x parts)) (admissible_agrees_fun₂ _) ?_
  intro f ih x parts
  rw [unchecked.hashers.sha2_cat_3_5.update_parts_256.eq_1]
  agree

/-- `update_parts_512` of categories 3 and 5, recursive in the number of parts. -/
@[agrees]
theorem sha2_cat_3_5_update_parts_512_agrees {T : Type u} (I : core.convert.AsRef T (Slice U8))
    (x : libcrux_sha2.impl_hacl.Sha512) (parts : Slice T) :
    Agrees (hashers.sha2_cat_3_5.update_parts_512 I x parts)
      (unchecked.hashers.sha2_cat_3_5.update_parts_512 I x parts) := by
  revert x parts
  refine hashers.sha2_cat_3_5.update_parts_512.fixpoint_induct I
    (fun f => ∀ x parts, Agrees (f x parts)
      (unchecked.hashers.sha2_cat_3_5.update_parts_512 I x parts)) (admissible_agrees_fun₂ _) ?_
  intro f ih x parts
  rw [unchecked.hashers.sha2_cat_3_5.update_parts_512.eq_1]
  agree

/-! ## Signatures as bytes

The assertion at the end of `serialize` and `deserialize` compares the position reached with the
length of the signature. The unchecked build has no such assertion, so there the last loop does not
return the position: its result is the first component of the one of the checked loop. -/

end Bridge.Unchecked

derive_agrees fips205.helpers.SlhDsaSig.serialize_loop1_loop0
  fips205.helpers.SlhDsaSig.serialize_loop1_loop1
  fips205.helpers.SlhDsaSig.deserialize_loop1_loop0
  fips205.helpers.SlhDsaSig.deserialize_loop1_loop1 fips205.helpers.SlhDsaSig.serialize_loop0
  fips205.helpers.SlhDsaSig.deserialize_loop0

namespace Bridge.Unchecked

/-- A step of a loop, without the position in the result. -/
@[reducible]
def dropPosition {σ : Type} {α : Type} : ControlFlow σ (α × Usize) → ControlFlow σ α
  | .cont s => .cont s
  | .done r => .done r.1

/-- A loop whose steps agree but for the position in the result, followed by code that agrees
whatever the position. -/
theorem loop_dropPosition {σ α : Type} {β : Type u} {body : σ → Result (ControlFlow σ (α × Usize))}
    {body' : σ → Result (ControlFlow σ α)}
    (h : ∀ s, Agrees (Std.bind (body s) fun r => ok (dropPosition r)) (body' s)) (s : σ)
    {f : α × Usize → Result β} {g : α → Result β} (hf : ∀ r, Agrees (f r) (g r.1)) :
    Agrees (Std.bind (Std.loop body s) f) (Std.bind (Std.loop body' s) g) := by
  intro v e
  obtain ⟨r, hr, hv⟩ := Agrees.of_bind_eq_ok e
  rw [loop_map (body' := body') Prod.fst (fun s r e => (h s _ (by rw [e, Std.bind_ok])).trans
    (by cases r <;> rfl)) s r hr, Std.bind_ok]
  exact hf r v hv

/-- The body of the last loop of `serialize`. -/
theorem serialize_loop1_body_agrees {D HP LEN N SIG_LEN : Usize} (hs : types.HtSig D HP LEN N)
    (iter : core.ops.range.Range Usize) (out : Array U8 SIG_LEN) (start : Usize) :
    Agrees (Std.bind (helpers.SlhDsaSig.serialize_loop1.body hs iter out start)
        fun r => ok (dropPosition r))
      (unchecked.helpers.SlhDsaSig.serialize_loop1.body hs iter out start) := by
  rw [helpers.SlhDsaSig.serialize_loop1.body, unchecked.helpers.SlhDsaSig.serialize_loop1.body,
    Std.bind_assoc]
  refine Agrees.bind (Agrees.refl _) fun p => ?_
  obtain ⟨_ | d, it⟩ := p
  · agree
  · agree

/-- The body of the last loop of `deserialize`. -/
theorem deserialize_loop1_body_agrees {D HP LEN N : Usize} (bytes : Slice U8)
    (iter : core.ops.range.Range Usize) (a : Array (types.XmssSig HP LEN N) D) (start : Usize) :
    Agrees (Std.bind (helpers.SlhDsaSig.deserialize_loop1.body bytes iter a start)
        fun r => ok (dropPosition r))
      (unchecked.helpers.SlhDsaSig.deserialize_loop1.body bytes iter a start) := by
  rw [helpers.SlhDsaSig.deserialize_loop1.body,
    unchecked.helpers.SlhDsaSig.deserialize_loop1.body, Std.bind_assoc]
  refine Agrees.bind (Agrees.refl _) fun p => ?_
  obtain ⟨_ | d, it⟩ := p
  · agree
  · agree

/-- Writing a signature. -/
@[agrees]
theorem serialize_agrees {A D HP K LEN N : Usize} (SIG_LEN : Usize)
    (sig : types.SlhDsaSig A D HP K LEN N) :
    Agrees (helpers.SlhDsaSig.serialize SIG_LEN sig)
      (unchecked.helpers.SlhDsaSig.serialize SIG_LEN sig) := by
  rw [helpers.SlhDsaSig.serialize, unchecked.helpers.SlhDsaSig.serialize]
  agree
  rw [helpers.SlhDsaSig.serialize_loop1, unchecked.helpers.SlhDsaSig.serialize_loop1]
  refine loop_dropPosition (fun s => ?_) _ fun r => ?_
  · obtain ⟨it, o, p⟩ := s
    exact serialize_loop1_body_agrees _ _ _ _
  · agree

/-- Reading a signature. -/
@[agrees]
theorem deserialize_agrees (A D HP K LEN N : Usize) (bytes : Slice U8) :
    Agrees (helpers.SlhDsaSig.deserialize A D HP K LEN N bytes)
      (unchecked.helpers.SlhDsaSig.deserialize A D HP K LEN N bytes) := by
  rw [helpers.SlhDsaSig.deserialize, unchecked.helpers.SlhDsaSig.deserialize]
  agree
  rw [helpers.SlhDsaSig.deserialize_loop1, unchecked.helpers.SlhDsaSig.deserialize_loop1]
  refine loop_dropPosition (fun s => ?_) _ fun r => ?_
  · obtain ⟨it, o, p⟩ := s
    exact deserialize_loop1_body_agrees _ _ _ _
  · agree

end Bridge.Unchecked

derive_agrees_all fips205 except
  fips205.helpers.SlhDsaSig.serialize_loop1.body fips205.helpers.SlhDsaSig.serialize_loop1
  fips205.helpers.SlhDsaSig.deserialize_loop1.body fips205.helpers.SlhDsaSig.deserialize_loop1
