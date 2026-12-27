module

public import Bridge.MlKem.Encode
public import Bridge.MlKem.CbdModel

/-!
# The centred binomial samplers of `libcrux-ml-kem`

`sample_from_binomial_distribution_2` and `_3` compute FIPS 203's `SamplePolyCBD_η`: the bit
tricks (pairwise and three-way sums of bits in one word) are proved on bit vectors, through the
carries of the additions.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

/-- `next` on a range of `i32` that is not empty. -/
theorem i32_range_next (s e : Std.I32) (h : s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨s, e⟩ ⦃ o r =>
      o = some s ∧ r.start.val = s.val + 1 ∧ r.end = e ⦄ := by
  have hmax : s.val + 1 ≤ I32.max := by have := e.hmax; simp [I32.max_eq] at *; omega
  have hmax' : s.val < I32.max := by omega
  simp [hmax', core.iter.range.IteratorRange.next, core.iter.range.IScalarStep,
    core.iter.range.IScalarStep.forward_checked, core.cmp.PartialOrdI32, core.clone.CloneI32,
    core.cmp.impls.PartialOrdI32.lt, h]

/-- `next` on an empty range of `i32`. -/
theorem i32_range_next_none (s e : Std.I32) (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨s, e⟩ = ok (none, ⟨s, e⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.cmp.impls.PartialOrdI32.lt, show ¬ s.val < e.val by omega]

/-- Skipping `n` entries of a range of `i32`. -/
theorem i32_skipN (n : ℕ) (r : core.ops.range.Range Std.I32) (h : r.start.val ≤ r.end.val) :
    core.iter.adapters.step_by.skipN (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      r n ⦃ r' => r'.start.val = min (r.start.val + n) r.end.val ∧ r'.end = r.end ⦄ := by
  induction n generalizing r with
  | zero => simp [core.iter.adapters.step_by.skipN]; omega
  | succ n ih =>
    obtain ⟨s, e⟩ := r
    simp only [core.iter.adapters.step_by.skipN, core.iter.traits.iterator.IteratorRange]
    by_cases hlt : s.val < e.val
    · step with i32_range_next s e hlt as ⟨o, r1, ho, hs1, he1⟩
      subst ho
      simp only
      apply WP.spec_mono (ih r1 (by rw [hs1, he1]; omega))
      rintro r' ⟨h1, h2⟩
      refine ⟨by rw [h1, hs1, he1]; simp; omega, by rw [h2, he1]⟩
    · rw [i32_range_next_none s e (by omega)]
      simp only at h
      simp; omega

/-- `next` on a range of `i32` by steps of `k`, with a full step left. -/
theorem i32_stepby_next (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.I32))
    (hk : 0 < it.step_by.val) (hin : it.iter.start.val + it.step_by.val ≤ it.iter.end.val) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32) it ⦃ o it' =>
      o = some it.iter.start ∧ it'.iter.start.val = it.iter.start.val + it.step_by.val ∧
        it'.iter.end = it.iter.end ∧ it'.step_by = it.step_by ⦄ := by
  obtain ⟨⟨s, e⟩, k⟩ := it
  simp only at hk hin ⊢
  simp only [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.traits.iterator.IteratorRange]
  step with i32_range_next s e (by omega) as ⟨o, r1, ho, hs1, he1⟩
  subst ho
  simp only
  step with i32_skipN (k.val - 1) r1 (by rw [hs1, he1]; omega) as ⟨r2, h1, h2⟩
  refine ⟨?_, by rw [h2, he1]⟩
  rw [h1, hs1, he1]; omega

/-- `next` on an exhausted range of `i32` by steps. -/
theorem i32_stepby_next_none (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.I32))
    (h : it.iter.end.val ≤ it.iter.start.val) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32) it = ok (none, it) := by
  obtain ⟨⟨s, e⟩, k⟩ := it
  simp only at h
  simp [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.traits.iterator.IteratorRange,
    i32_range_next_none s e h]

/-- **Loop rule for a loop counted by `q`**, whatever its iterator: `Good q it` says the iterator
is at step `q`, and `pos` reads `q` back. -/
theorem counted_loop_spec {ι σ β : Type} (body : ι × σ → Result (ControlFlow (ι × σ) β))
    (n : ℕ) (Good : ℕ → ι → Prop) (pos : ι → ℕ) (hpos : ∀ q it, Good q it → pos it = q)
    (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ q it s, q < n → Good q it → Inv q s → body (it, s) ⦃ r =>
      ∃ it' s', Good (q + 1) it' ∧ Inv (q + 1) s' ∧ r = ControlFlow.cont (it', s') ⦄)
    (hdone : ∀ it s, Good n it → Inv n s → body (it, s) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (it0 : ι) (s0 : σ) (hg : Good 0 it0) (h0 : Inv 0 s0) :
    loop body (it0, s0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => n - pos x.1)
    (fun x => ∃ q ≤ n, Good q x.1 ∧ Inv q x.2)
  · rintro ⟨it, s⟩ ⟨q, hq, hg, hinv⟩
    dsimp only at hg hinv ⊢
    by_cases h : q < n
    · apply WP.spec_mono (hstep q it s h hg hinv)
      rintro r ⟨it', s', hg', hs', rfl⟩
      refine ⟨⟨q + 1, by omega, hg', hs'⟩, ?_⟩
      rw [hpos _ _ hg', hpos _ _ hg]; omega
    · have he : q = n := by omega
      subst he
      apply WP.spec_mono (hdone it s hg hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨0, by omega, hg, h0⟩

/-- Adding two words with no bits at odd positions: no carry reaches an even position. -/
theorem carry_even_false {w : ℕ} (x y : BitVec w)
    (hx : ∀ i, x.getLsbD (2 * i + 1) = false) (hy : ∀ i, y.getLsbD (2 * i + 1) = false) (m : ℕ) :
    BitVec.carry (2 * m) x y false = false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, BitVec.carry_succ, hx, hy]
    simp [Bool.atLeastTwo]

/-- The bits of a sum of two words with no bits at odd positions. -/
theorem add_pairs_even {w : ℕ} (x y : BitVec w)
    (hx : ∀ i, x.getLsbD (2 * i + 1) = false) (hy : ∀ i, y.getLsbD (2 * i + 1) = false) (m : ℕ)
    (hm : 2 * m + 1 < w) :
    (x + y).getLsbD (2 * m) = (x.getLsbD (2 * m) ^^ y.getLsbD (2 * m)) ∧
    (x + y).getLsbD (2 * m + 1) = (x.getLsbD (2 * m) && y.getLsbD (2 * m)) := by
  constructor
  · rw [BitVec.getLsbD_add (by omega), carry_even_false x y hx hy m]; simp
  · rw [BitVec.getLsbD_add hm, BitVec.carry_succ, carry_even_false x y hx hy m, hx, hy]
    simp [Bool.atLeastTwo]

end Bridge.MlKem
