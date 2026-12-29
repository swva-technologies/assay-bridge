module

public import Bridge.Refine.Loop

/-!
# Chunks of a slice

`chunks_exact` splits a slice into chunks of one size, and the crates walk them with
`enumerate`: `chunks_exact_spec` names the chunks, and `chunk_loop_spec` is the loop rule over
their enumeration, with an invariant.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.Refine

/-- The chunks of `List.toChunksExact`. -/
theorem toChunksExact_fst {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1 = (List.range (l.length / n)).map fun j => (l.drop (n * j)).take n := by
  induction l using List.toChunksExact.induct n hn with
  | case1 l h =>
    rw [List.toChunksExact]; simp [h, Nat.div_eq_of_lt h]
  | case2 l h _ _ _ ih =>
    rw [List.toChunksExact]
    simp only [h, ↓reduceDIte]
    rw [ih]
    have hlen : l.length / n = (l.drop n).length / n + 1 := by
      rw [List.length_drop]
      have : l.length - n + n = l.length := by omega
      conv_lhs => rw [← this]
      rw [Nat.add_div_right _ hn]
    rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    simp only [List.drop_drop, List.map_inj_left, List.mem_range, Function.comp]
    intro a _
    rw [show n * (a + 1) = n + n * a by ring]

/-- The empty slice, as the default slice. -/
instance instInhabitedSlice {T : Type} : Inhabited (Slice T) := ⟨Slice.from [] (by simp)⟩

/-- `chunks_exact`: chunk `j` is the `B` entries from `Bj` on. -/
theorem chunks_exact_spec {T : Type} [Inhabited T] (s : Slice T) (B : Usize) (hB : 0 < B.val) :
    core.slice.Slice.chunks_exact s B ⦃ ce => ce.chunks.length = s.length / B.val ∧
      ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (s.val.drop (B.val * j)).take B.val ⦄ := by
  simp only [core.slice.Slice.chunks_exact, hB, ↓reduceDIte, WP.spec_ok]
  have e := toChunksExact_fst B.val hB s.val
  refine ⟨by simp [e, Slice.length], fun j hj => ?_⟩
  have hj' : j < s.length / B.val := by simpa [e, Slice.length] using hj
  rw [getElem!_pos _ j hj]
  simp [e]

/-- The enumeration of the chunks `cs` at position `j`. -/
abbrev chunkAt {T : Type} (cs : List (Slice T)) (rem : Slice T) (j : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact T) := ⟨⟨cs.drop j.val, rem⟩, j⟩

theorem chunk_next_lt {T : Type} [Inhabited T] (cs : List (Slice T)) (rem : Slice T) (j : Usize)
    (hj : j.val < cs.length) (hcs : cs.length ≤ Usize.max) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact T) (chunkAt cs rem j) ⦃ o it =>
      ∃ j' : Usize, j'.val = j.val + 1 ∧ o = some (j, cs[j.val]!) ∧ it = chunkAt cs rem j' ⦄ := by
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorChunksExact.next, chunkAt, List.drop_eq_getElem_cons hj, bind_ok]
  step*
  refine ⟨count', count'_post, ?_, ?_⟩
  · rw [getElem!_pos cs j.val hj]
  · simp [count'_post]

theorem chunk_next_ge {T : Type} (cs : List (Slice T)) (rem : Slice T) (j : Usize)
    (hj : cs.length ≤ j.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact T) (chunkAt cs rem j) = ok (none, chunkAt cs rem j) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorChunksExact.next, chunkAt, List.drop_eq_nil_of_le hj]

/-- **Loop rule for the enumeration of chunks, with an invariant.** -/
theorem chunk_loop_spec {T σ β : Type} [Inhabited T] (body : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.ChunksExact T) × σ →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact T) × σ) β))
    (cs : List (Slice T)) (rem : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : Usize) (st : σ), j.val < cs.length → Inv j.val st →
      body (chunkAt cs rem j, st) ⦃ r => ∃ (j' : Usize) (st' : σ), j'.val = j.val + 1 ∧
        Inv (j.val + 1) st' ∧ r = ControlFlow.cont (chunkAt cs rem j', st') ⦄)
    (hdone : ∀ (j : Usize) (st : σ), j.val = cs.length → Inv cs.length st →
      body (chunkAt cs rem j, st) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (⟨⟨cs, rem⟩, 0#usize⟩, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => cs.length - x.1.count.val)
    (fun x => x.1 = chunkAt cs rem x.1.count ∧ x.1.count.val ≤ cs.length ∧ Inv x.1.count.val x.2)
  · rintro ⟨it, st⟩ ⟨hit, hj, hinv⟩
    dsimp only at hit hj hinv ⊢
    rw [hit]
    by_cases h : it.count.val < cs.length
    · apply WP.spec_mono (hstep it.count st h hinv)
      rintro r ⟨j', st', hj', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hj'] <;> omega
    · have he : it.count.val = cs.length := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone it.count st he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨by simp [chunkAt], by simp, by simpa using h0⟩

end Bridge.Refine
