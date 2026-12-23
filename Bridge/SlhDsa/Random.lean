module

public import Bridge.SlhDsa.Keys

/-!
# The random generator

The crate draws its seeds and its randomizer from a generator that the caller passes in, through
`try_fill_bytes`. `Fills` and `FillFails` say what one such call does, for any generator. With the
bytes that it returns, `slh_keygen_with_rng` and `slh_sign_with_rng` are the internal algorithms;
if a call fails, they return an error and nothing else. `streamRng` is the generator that reads a
given sequence of bytes, and `Fills` holds for each of its calls.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {G : Type} (rngInst : rand_core_1.CryptoRngCore G)

/-- `rng.try_fill_bytes` fills every buffer of `bytes.length` bytes with `bytes`, and leaves the
generator in the state `rng'`. -/
def Fills (rng : G) (bytes : List UInt8) (rng' : G) : Prop :=
  ∀ s : Slice Std.U8, s.val.length = bytes.length → ∃ out : Slice Std.U8,
    out.val = ofBytes bytes ∧ rngInst.RngCoreInst.try_fill_bytes rng s = ok (.Ok (), rng', out)

/-- `rng.try_fill_bytes` reports an error for every buffer of `n` bytes, and leaves the generator in
the state `rng'`. -/
def FillFails (rng : G) (n : ℕ) (rng' : G) : Prop :=
  ∀ s : Slice Std.U8, s.val.length = n → ∃ e out,
    rngInst.RngCoreInst.try_fill_bytes rng s = ok (.Err e, rng', out)

/-! ## A generator that reads a sequence of bytes -/

/-- `try_fill_bytes` of `streamRng`. -/
def streamFill (stream : ℕ → UInt8) (s : Slice Std.U8) : Slice Std.U8 :=
  Slice.from (ofBytes ((List.range s.val.length).map stream)) (by simp)

/-- The generator that returns the bytes of an infinite sequence, in order. Its state is the
sequence that is left. -/
def streamRng : rand_core_1.CryptoRngCore (ℕ → UInt8) where
  CryptoRngInst := {}
  RngCoreInst := {
    next_u32 := fun _ => fail .panic
    next_u64 := fun _ => fail .panic
    fill_bytes := fun f s => ok (fun i => f (s.val.length + i), streamFill f s)
    try_fill_bytes := fun f s => ok (.Ok (), fun i => f (s.val.length + i), streamFill f s) }

/-- A call to `streamRng` returns the next bytes of the sequence. -/
theorem streamRng_fills (stream : ℕ → UInt8) (n : ℕ) :
    Fills streamRng stream ((List.range n).map stream) fun i => stream (n + i) := by
  intro s hs
  rw [List.length_map, List.length_range] at hs
  subst hs
  exact ⟨_, Slice.from_val _ _, rfl⟩

/-! ## The generator that `keygen_from_seed` makes from three seeds -/

/-- The generator of `keygen_from_seed` returns its next seed. -/
theorem dummyRng_fills {N : Std.Usize} (seeds : Array (Array Std.U8 N) 3#usize) (k : ℕ)
    (hk : k < 3) :
    Fills (rand_core_1.CryptoRngCore.Blanket (traits.DummyRng.Insts.Rand_core_1CryptoRng N)
      (traits.DummyRng.Insts.Rand_core_1RngCore N)) ⟨seeds, usz k⟩
      (toBytes (seeds.val[k]'(by simpa using hk)).val) ⟨seeds, usz (k + 1)⟩ := by
  intro s hs
  have hv : (usz k).val = k := usz_val (by omega)
  have hidx : Array.index_usize seeds (usz k) = ok (seeds.val[k]'(by simpa using hk)) := by
    simp [Array.index_usize, hv, hk]
  rw [length_toBytes] at hs
  refine ⟨(seeds.val[k]'(by simpa using hk)).to_slice, by simp, ?_⟩
  simp only [traits.DummyRng.Insts.Rand_core_1RngCore.try_fill_bytes, hidx, bind_ok, lift]
  rw [copy_from_slice_eq _ _ _ (by simp [hs])]
  simp only [bind_ok, show (1#usize : Std.Usize) = usz 1 from eq_usz rfl,
    usz_add_ok (show k + 1 < 2 ^ 32 by omega)]

/-! ## Drawing into arrays -/

variable {rngInst}

/-- `&mut a[..]` for an array. -/
theorem array_index_mut_full {α : Type} {n : Std.Usize} (a : Array α n) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice α)) a () = ok (a.to_slice, a.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut]

/-- A call that fills an array. -/
theorem Fills.array {rng rng' : G} {n : Std.Usize} {b : Array Std.U8 n}
    (h : Fills rngInst rng (toBytes b.val) rng') (a : Array Std.U8 n) :
    ∃ out, rngInst.RngCoreInst.try_fill_bytes rng a.to_slice = ok (.Ok (), rng', out) ∧
      ∀ a' : Array Std.U8 n, a'.from_slice out = b := by
  obtain ⟨out, hout, hr⟩ := h a.to_slice (by simp)
  refine ⟨out, hr, fun a' => ?_⟩
  rw [ofBytes_toBytes] at hout
  apply Aeneas.Std.Array.ext
  rw [Array.from_slice_val _ _ (by rw [hout]; simp), hout]

variable {T : Type} {A D H HP K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}

/-- **`slh_keygen_with_rng` draws `SK.seed`, `SK.prf` and `PK.seed`, in this order, and runs
`slh_keygen_internal` on them.** -/
theorem slh_keygen_with_rng_eq {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf pkSeed : Array Std.U8 N)
    (h₁ : Fills rngInst rng (toBytes skSeed.val) rng₁)
    (h₂ : Fills rngInst rng₁ (toBytes skPrf.val) rng₂)
    (h₃ : Fills rngInst rng₂ (toBytes pkSeed.val) rng₃) :
    slh.slh_keygen_with_rng D H HP rngInst inst rng hs = (do
      let keys ← slh.slh_keygen_internal D H HP inst hs skSeed skPrf pkSeed
      ok (.Ok keys, rng₃)) := by
  obtain ⟨o₁, e₁, f₁⟩ := h₁.array (Array.repeat N 0#u8)
  obtain ⟨o₂, e₂, f₂⟩ := h₂.array (Array.repeat N 0#u8)
  obtain ⟨o₃, e₃, f₃⟩ := h₃.array (Array.repeat N 0#u8)
  simp only [slh.slh_keygen_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
    array_index_mut_full, e₁, e₂, e₃, lift, Array.to_slice_mut, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, f₁, f₂, f₃,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]

/-- `map_err` on a value. -/
theorem map_err_ok {α E E' F : Type} (f : core.ops.function.FnOnce F E E') (c : F) (x : α) :
    core.result.Result.map_err f (.Ok x) c = ok (.Ok x) := by
  simp only [core.result.Result.map_err]

/-- `map_err` on an error. -/
theorem map_err_err {α E E' F : Type} (f : core.ops.function.FnOnce F E E') (c : F) (e : E)
    (e' : E') (h : f.call_once c e = ok e') :
    core.result.Result.map_err (T := α) f (.Err e) c = ok (.Err e') := by
  simp [core.result.Result.map_err, h]

/-- `map` on a value. -/
theorem map_ok {α β E F : Type} (f : core.ops.function.FnOnce F α β) (c : F) (x : α) (y : β)
    (h : f.call_once c x = ok y) :
    core.result.Result.map (E := E) f (.Ok x) c = ok (.Ok y) := by
  simp [core.result.Result.map, h]

/-- `?` on a value continues with it. -/
theorem branch_ok {α E : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α E) =
      ok (.Continue x) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch]

/-- `?` on an error leaves the function. -/
theorem branch_err {α E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α E) =
      ok (.Break (.Err e)) := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch]

/-- The error that `?` returns. -/
theorem from_residual_err {α E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- **A failed draw is an error of `slh_keygen_with_rng`**, whichever of the three it is. -/
theorem slh_keygen_with_rng_fails {rng rng₁ rng₂ rng₃ : G} (skSeed skPrf : Array Std.U8 N)
    (h : FillFails rngInst rng N.val rng₃ ∨
      (Fills rngInst rng (toBytes skSeed.val) rng₁ ∧ FillFails rngInst rng₁ N.val rng₃) ∨
      (Fills rngInst rng (toBytes skSeed.val) rng₁ ∧ Fills rngInst rng₁ (toBytes skPrf.val) rng₂ ∧
        FillFails rngInst rng₂ N.val rng₃)) :
    ∃ msg, slh.slh_keygen_with_rng D H HP rngInst inst rng hs = ok (.Err msg, rng₃) := by
  rcases h with h | ⟨h₁, h⟩ | ⟨h₁, h₂, h⟩
  · obtain ⟨e, out, h⟩ := h (Array.repeat N 0#u8).to_slice (by simp)
    have hm := fun α => map_err_err (α := α)
      (slh.slh_keygen_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleErrorShared2Str
        D H HP rngInst inst) () e (toStr "Alg 21: rng failed1") rfl
    refine ⟨toStr "Alg 21: rng failed1", ?_⟩
    simp only [slh.slh_keygen_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
      array_index_mut_full, h, hm, branch_err, from_residual_err]
  · obtain ⟨o₁, e₁, f₁⟩ := h₁.array (Array.repeat N 0#u8)
    obtain ⟨e, out, h⟩ := h (Array.repeat N 0#u8).to_slice (by simp)
    have hm := fun α => map_err_err (α := α)
      (slh.slh_keygen_with_rng.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorShared2Str
        D H HP rngInst inst) () e (toStr "Alg 21: rng failed2") rfl
    refine ⟨toStr "Alg 21: rng failed2", ?_⟩
    simp only [slh.slh_keygen_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
      array_index_mut_full, e₁, map_err_ok, branch_ok, h, hm, branch_err, from_residual_err]
  · obtain ⟨o₁, e₁, f₁⟩ := h₁.array (Array.repeat N 0#u8)
    obtain ⟨o₂, e₂, f₂⟩ := h₂.array (Array.repeat N 0#u8)
    obtain ⟨e, out, h⟩ := h (Array.repeat N 0#u8).to_slice (by simp)
    have hm := fun α => map_err_err (α := α)
      (slh.slh_keygen_with_rng.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorShared2Str
        D H HP rngInst inst) () e (toStr "Alg 21: rng failed3") rfl
    refine ⟨toStr "Alg 21: rng failed3", ?_⟩
    simp only [slh.slh_keygen_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
      array_index_mut_full, e₁, e₂, map_err_ok, branch_ok, lift,
      Array.to_slice_mut, h, hm, branch_err, from_residual_err]

/-- Deterministic signing uses `PK.seed` as the randomizer and does not call the generator. -/
theorem slh_sign_with_rng_false (rng : G) (m : Slice (Slice Std.U8)) (sk : types.SlhPrivateKey N) :
    slh.slh_sign_with_rng A D H HP rngInst inst rng hs m sk false = (do
      let r ← slh.slh_sign_internal A D H HP inst hs m sk sk.pk_seed
      ok (r, rng)) := by
  simp only [slh.slh_sign_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new, bind_ok,
    Bool.false_eq_true, ↓reduceIte, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]

/-- **Hedged signing draws the randomizer** and runs `slh_sign_internal` with it. -/
theorem slh_sign_with_rng_true {rng rng' : G} (m : Slice (Slice Std.U8))
    (sk : types.SlhPrivateKey N) (rnd : Array Std.U8 N)
    (h : Fills rngInst rng (toBytes rnd.val) rng') :
    slh.slh_sign_with_rng A D H HP rngInst inst rng hs m sk true = (do
      let r ← slh.slh_sign_internal A D H HP inst hs m sk rnd
      ok (r, rng')) := by
  obtain ⟨o, e, f⟩ := h.array sk.pk_seed
  simp only [slh.slh_sign_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
    array_index_mut_full, ↓reduceIte, e, f, map_err_ok, branch_ok,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]

/-- **A failed draw is an error of `slh_sign_with_rng`.** -/
theorem slh_sign_with_rng_fails {rng rng' : G} (m : Slice (Slice Std.U8))
    (sk : types.SlhPrivateKey N) (h : FillFails rngInst rng N.val rng') :
    slh.slh_sign_with_rng A D H HP rngInst inst rng hs m sk true =
      ok (.Err (toStr "Alg 22: rng failed"), rng') := by
  obtain ⟨e, out, h⟩ := h sk.pk_seed.to_slice (by simp)
  have hm := fun α => map_err_err (α := α)
    (slh.slh_sign_with_rng.closure.Insts.CoreOpsFunctionFnOnceTupleErrorShared5Str A D H HP rngInst
      inst) () e (toStr "Alg 22: rng failed") rfl
  simp only [slh.slh_sign_with_rng, zeroize.Zeroizing, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_ok, uncurry_apply_pair,
    array_index_mut_full, ↓reduceIte, h, hm, branch_err, from_residual_err]

end Bridge.SlhDsa
