module

public import Bridge.Refine.Nat

/-!
# Loops

Aeneas translates `for i in a..b` into `loop` over a pair of the remaining range and the state.
`loop_range_eq_foldl` turns such a loop into a `List.foldl` over the indices, once its body is
known on one index. `loop_of_states` covers every other shape: given the state before each
iteration, it is enough to check one iteration and the exit. The iterators that occur as part of
the state are evaluated by the lemmas at the end.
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
the translated code, and `inv` is an invariant of the states that occur, such as the length of a
buffer. If the body maps the encoding of `t` at index `i` to the encoding of `f t i`, and leaves
the loop with the state unchanged when the range is finished, the loop succeeds and computes the
fold of `f` over the indices. -/
theorem loop_range_eq_foldl_of_inv {σ : Type u} {τ : Type v}
    (body : core.ops.range.Range Usize × σ →
      Result (ControlFlow (core.ops.range.Range Usize × σ) σ))
    (enc : τ → σ) (f : τ → ℕ → τ) (inv : τ → Prop) (a e : Usize)
    (hcont : ∀ (i : Usize) (t : τ), a.val ≤ i.val → i.val < e.val → inv t →
      inv (f t i.val) ∧ ∃ i' : Usize, i'.val = i.val + 1 ∧
        body (⟨i, e⟩, enc t) = ok (cont (⟨i', e⟩, enc (f t i.val))))
    (hdone : ∀ (i : Usize) (t : τ), ¬ i.val < e.val → body (⟨i, e⟩, enc t) = ok (done (enc t)))
    (t : τ) (ht : inv t) :
    loop body (⟨a, e⟩, enc t) =
      ok (enc ((List.range' a.val (e.val - a.val)).foldl f t)) := by
  suffices h : ∀ (k : ℕ) (b : Usize) (t : τ), a.val ≤ b.val → inv t → e.val - b.val = k →
      loop body (⟨b, e⟩, enc t) = ok (enc ((List.range' b.val k).foldl f t)) from
    h _ a t le_rfl ht rfl
  intro k
  induction k with
  | zero =>
    intro b t _ _ hk
    rw [loop, hdone b t (by omega)]
    simp
  | succ k ih =>
    intro b t hab ht hk
    obtain ⟨hinv, i', hi', hb⟩ := hcont b t hab (by omega) ht
    rw [loop, hb]
    simp [ih i' (f t b.val) (by omega) hinv (by omega), hi', List.range'_succ]

/-- The loop rule without an invariant. -/
theorem loop_range_eq_foldl {σ : Type u} {τ : Type v}
    (body : core.ops.range.Range Usize × σ →
      Result (ControlFlow (core.ops.range.Range Usize × σ) σ))
    (enc : τ → σ) (f : τ → ℕ → τ) (e : Usize)
    (hcont : ∀ (i : Usize) (t : τ), i.val < e.val → ∃ i' : Usize, i'.val = i.val + 1 ∧
      body (⟨i, e⟩, enc t) = ok (cont (⟨i', e⟩, enc (f t i.val))))
    (hdone : ∀ (i : Usize) (t : τ), ¬ i.val < e.val → body (⟨i, e⟩, enc t) = ok (done (enc t)))
    (a : Usize) (t : τ) :
    loop body (⟨a, e⟩, enc t) =
      ok (enc ((List.range' a.val (e.val - a.val)).foldl f t)) :=
  loop_range_eq_foldl_of_inv body enc f (fun _ => True) a e
    (fun i t _ hi _ => ⟨trivial, hcont i t hi⟩) hdone t trivial

/-- **Loop rule for a known sequence of states.** If the body goes from state `s i` to state
`s (i + 1)` for each `i < n`, and leaves the loop from state `s n` with result `r`, the loop started
in `s 0` succeeds with `r`. -/
theorem loop_of_states {σ : Type u} {β : Type v} (body : σ → Result (ControlFlow σ β))
    (s : ℕ → σ) (n : ℕ) (r : β) (hcont : ∀ i < n, body (s i) = ok (cont (s (i + 1))))
    (hdone : body (s n) = ok (done r)) : loop body (s 0) = ok r := by
  suffices h : ∀ k ≤ n, loop body (s (n - k)) = ok r by simpa using h n le_rfl
  intro k
  induction k with
  | zero => intro _; rw [loop, Nat.sub_zero, hdone]; simp
  | succ k ih =>
    intro hk
    rw [loop, hcont _ (by omega), show n - (k + 1) + 1 = n - k by omega]
    simpa using ih (by omega)

/-! ## Iterators -/

/-- `next` on a `u32` range that is not finished. -/
theorem next_u32 {i e : ℕ} (h : i < e) (he : e < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨u32 i, u32 e⟩ =
      ok (some (u32 i), ⟨u32 (i + 1), u32 e⟩) := by
  have hi : (u32 i).val = i := u32_val (h.trans he)
  have he' : (u32 e).val = e := u32_val he
  have hmax : i < U32.max := by scalar_tac
  have hs : UScalar.ofNatCore (ty := .U32) (i + 1) (by scalar_tac) = u32 (i + 1) :=
    eq_u32 (by simp)
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdU32.lt, h, hi, he', hmax, hs]

/-- `next` on a finished `u32` range. -/
theorem next_u32_done (e : ℕ) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨u32 e, u32 e⟩ =
      ok (none, ⟨u32 e, u32 e⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepU32,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdU32.lt]

/-- `next` on a `usize` range that is not finished. -/
theorem next_usz {i e : ℕ} (h : i < e) (he : e < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨usz i, usz e⟩ =
      ok (some (usz i), ⟨usz (i + 1), usz e⟩) := by
  have hi : (usz i).val = i := usz_val (h.trans he)
  have he' : (usz e).val = e := usz_val he
  obtain ⟨i', hi', hn⟩ := next_of_lt (usz i) (usz e) (by omega)
  rw [hn, eq_usz hi', hi]

/-- `next` on a finished `usize` range. -/
theorem next_usz_done (e : ℕ) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨usz e, usz e⟩ =
      ok (none, ⟨usz e, usz e⟩) :=
  next_of_not_lt _ _ (lt_irrefl _)

/-- `next` on a range up to a const generic parameter, not finished. -/
theorem next_usz_param {E : Usize} {i e : ℕ} (hE : E.val = e) (h : i < e) (he : e < 2 ^ 32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨usz i, E⟩ =
      ok (some (usz i), ⟨usz (i + 1), E⟩) := by
  rw [eq_usz hE]
  exact next_usz h he

/-- `next` on a finished range up to a const generic parameter. -/
theorem next_usz_param_done {E : Usize} {e : ℕ} (hE : E.val = e) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨usz e, E⟩ =
      ok (none, ⟨usz e, E⟩) := by
  rw [eq_usz hE]
  exact next_usz_done e

/-- `s.iter().take(n).next()` before the end: the entry at the position of the iterator. -/
theorem take_next {α : Type u} (s : Slice α) (i n : ℕ) (d : α) (hi : i < s.val.length)
    (hn : n + 1 < 2 ^ 32) :
    core.iter.adapters.take.IteratorTake.next (core.iter.traits.iterator.IteratorSliceIter α)
      ⟨⟨s, i⟩, usz (n + 1)⟩ = ok (some (s.val.getD i d), ⟨⟨s, i + 1⟩, usz n⟩) := by
  have h1 : (usz (n + 1)).val = n + 1 := usz_val hn
  have h2 : (usz (n + 1) - 1#usize : Result Std.Usize) = ok (usz n) := by
    change UScalar.sub _ _ = _
    have h0 : ¬ (usz (n + 1)).val < (1#usize).val := by rw [h1]; simp
    rw [UScalar.sub, ite_eq_right h0, h1]
    rfl
  simp only [core.iter.adapters.take.IteratorTake.next, h1, h2,
    core.slice.iter.IteratorSliceIter.next]
  simp [List.getD_eq_getElem?_getD, hi]
  rfl

/-- `s.iter().take(n).next()` after `n` entries. -/
theorem take_next_done {α : Type u} (s : Slice α) (i : ℕ) :
    core.iter.adapters.take.IteratorTake.next (core.iter.traits.iterator.IteratorSliceIter α)
      ⟨⟨s, i⟩, usz 0⟩ = ok (none, ⟨⟨s, i⟩, usz 0⟩) := by
  have h1 : (usz 0).val = 0 := usz_val (by norm_num)
  simp only [core.iter.adapters.take.IteratorTake.next, h1, ite_true]

/-- How `next` on an `IterMut` at position `i` puts a new entry back. -/
def putBack {α : Type u} (i : ℕ) (it : core.slice.iter.IterMut α) :
    Option α → core.slice.iter.IterMut α
  | none => it
  | some x => { it with slice := it.slice.setAtNat i x }

/-- `next` on an `IterMut` before the end: the entry, and the function that puts a new one. -/
theorem iterMut_next {α : Type u} (s : Slice α) (i : ℕ) (d : α) (hi : i < s.val.length) :
    core.slice.iter.IteratorIterMut.next ⟨s, i⟩ =
      ok (some (s.val.getD i d), ⟨s, i + 1⟩, putBack i) := by
  have h3 : i < s.len := by simpa using hi
  have hx : s.val.getD i d = s.val[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  simp only [core.slice.iter.IteratorIterMut.next, h3, ↓reduceDIte, hx]
  refine congrArg ok (Prod.ext rfl (Prod.ext rfl ?_))
  funext it x
  cases x <;> rfl

/-- `next` on an `IterMut` at the end. -/
theorem iterMut_next_done {α : Type u} (s : Slice α) :
    core.slice.iter.IteratorIterMut.next ⟨s, s.val.length⟩ =
      ok (none, ⟨s, s.val.length⟩, fun it _ => it) := by
  simp [core.slice.iter.IteratorIterMut.next]

/-- The function by which a loop over an `IterMut` puts back its first `i` new entries. -/
def putAll {α : Type u} (g : ℕ → α) : ℕ → core.slice.iter.IterMut α →
    core.slice.iter.IterMut α
  | 0 => fun it => it
  | i + 1 => fun it => putAll g i (putBack i it (some (g i)))

/-- What `putAll` writes. -/
theorem putAll_val {α : Type u} (g : ℕ → α) (i : ℕ) (it : core.slice.iter.IterMut α)
    (h : i ≤ it.slice.val.length) :
    (putAll g i it).slice.val = (List.range i).map g ++ it.slice.val.drop i := by
  induction i generalizing it with
  | zero => simp [putAll]
  | succ i ih =>
    have hv : (putBack i it (some (g i))).slice.val = it.slice.val.set i (g i) := by
      simp [putBack, Slice.setAtNat]
    rw [putAll, ih _ (by rw [hv]; simp; omega), hv, List.range_succ, List.map_append,
      List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [List.drop_set]

/-- **Loop rule for a range, with an invariant.** `Inv i s` holds before iteration `i`; each
iteration keeps it, and the exit establishes `Post`. -/
theorem range_loop_spec {σ β : Type} (body : core.ops.range.Range Usize × σ →
      Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (i : Usize) (s : σ), i.val < e.val → Inv i.val s →
      body (⟨i, e⟩, s) ⦃ r => ∃ (i' : Usize) (s' : σ), i'.val = i.val + 1 ∧ Inv (i.val + 1) s' ∧
        r = cont (⟨i', e⟩, s') ⦄)
    (hdone : ∀ (i : Usize) (s : σ), i.val = e.val → Inv e.val s →
      body (⟨i, e⟩, s) ⦃ r => ∃ b, r = done b ∧ Post b ⦄)
    (a : Usize) (s0 : σ) (ha : a.val ≤ e.val) (h0 : Inv a.val s0) :
    loop body (⟨a, e⟩, s0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => x.1.«end» = e ∧ x.1.start.val ≤ e.val ∧ Inv x.1.start.val x.2)
  · rintro ⟨⟨i, e'⟩, s⟩ ⟨rfl, hi, hinv⟩
    dsimp only at hi hinv ⊢
    by_cases h : i.val < e'.val
    · apply WP.spec_mono (hstep i s h hinv)
      rintro r ⟨i', s', hi', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hi'] <;> omega
    · have he : i.val = e'.val := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone i s he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨rfl, ha, h0⟩

/-- A loop whose invariant counts rounds, with a bound on the rounds that continue. -/
theorem loop_spec_counted {α β : Type} (body : α → Result (ControlFlow α β)) (inv : ℕ → α → Prop)
    (post : β → Prop) (bound : ℕ)
    (hBody : ∀ n x, inv n x → body x ⦃ r => match r with
      | .done y => post y
      | .cont x' => inv (n + 1) x' ∧ n + 1 ≤ bound ⦄)
    (n : ℕ) (x : α) (h0 : inv n x) : loop body x ⦃ post ⦄ := by
  suffices ∀ d n x, bound - n = d → inv n x → loop body x ⦃ post ⦄ from this _ n x rfl h0
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n x hd hx
    unfold loop
    apply WP.spec_bind (hBody n x hx)
    intro r hr
    cases r with
    | done z => simpa using hr
    | cont x' => exact ih (bound - (n + 1)) (by omega) (n + 1) x' rfl hr.1

end Bridge.Refine
