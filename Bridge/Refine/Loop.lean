module

public import Aeneas

/-!
# Loops over a range

Aeneas translates `for i in a..b` into `loop` over a pair of the remaining range and the state.
`loop_range_eq_foldl` turns such a loop into a `List.foldl` over the indices, once its body is
known on one index.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

universe u v

namespace Bridge.Refine

/-- The iterator of a range that is not finished yields its start and moves on by one. -/
theorem next_of_lt (i e : Usize) (h : i.val < e.val) :
    ∃ i' : Usize, i'.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ =
        ok (some i, ⟨i', e⟩) := by
  have hmax : i.val < UScalar.max .Usize := by scalar_tac
  refine ⟨UScalar.ofNatCore (i.val + 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h, hmax]

/-- The iterator of a finished range yields nothing. -/
theorem next_of_not_lt (i e : Usize) (h : ¬ i.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ =
      ok (none, ⟨i, e⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, h]

/-- **Loop rule for ranges.** `enc` encodes the states `τ` of the model into the states `σ` of
the translated code. If the body maps the encoding of `t` at index `i` to the encoding of
`f t i`, and leaves the loop with the state unchanged when the range is finished, the loop
succeeds and computes the fold of `f` over the indices. -/
theorem loop_range_eq_foldl {σ : Type u} {τ : Type v}
    (body : core.ops.range.Range Usize × σ →
      Result (ControlFlow (core.ops.range.Range Usize × σ) σ))
    (enc : τ → σ) (f : τ → ℕ → τ) (e : Usize)
    (hcont : ∀ (i : Usize) (t : τ), i.val < e.val → ∃ i' : Usize, i'.val = i.val + 1 ∧
      body (⟨i, e⟩, enc t) = ok (cont (⟨i', e⟩, enc (f t i.val))))
    (hdone : ∀ (i : Usize) (t : τ), ¬ i.val < e.val → body (⟨i, e⟩, enc t) = ok (done (enc t)))
    (a : Usize) (t : τ) :
    loop body (⟨a, e⟩, enc t) =
      ok (enc ((List.range' a.val (e.val - a.val)).foldl f t)) := by
  induction hk : e.val - a.val generalizing a t with
  | zero =>
    rw [loop, hdone a t (by omega)]
    simp
  | succ k ih =>
    obtain ⟨i', hi', hb⟩ := hcont a t (by omega)
    rw [loop, hb]
    simp [ih i' (f t a.val) (by omega), hi', List.range'_succ]

end Bridge.Refine
