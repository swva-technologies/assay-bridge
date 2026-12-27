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

/-- Field `p` (two bits) of a word. -/
def pairAt (x : Std.U32) (p : ℕ) : ℤ := (x.val / 2 ^ p % 4 : ℕ)

theorem pairAt_bound (x : Std.U32) (p : ℕ) : 0 ≤ pairAt x p ∧ pairAt x p ≤ 3 := by
  unfold pairAt; omega

/-- `(x >>> p) & 3`, as an `i16`, is field `p` of `x`. -/
theorem pair_out (x i i1 : Std.U32) (p : ℕ) (hi : i.val = x.val >>> p)
    (hi1 : i1.val = (i &&& 3#u32).val) : (UScalar.hcast .I16 i1).val = pairAt x p := by
  have h3 : i1.val = x.val / 2 ^ p % 4 := by
    rw [hi1, UScalar.val_and, hi, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have hb : i1.val ≤ 3 := by rw [h3]; omega
  have := UScalar.hcast_inBounds_spec .I16 i1 (by simp [I16.max_eq]; omega)
  simp only [lift, WP.spec_ok] at this
  rw [this, h3]; rfl

theorem cbd2_inner_spec (c : Usize) (hc : c.val < 32) (coin : Std.U32) (sampled : Std.Array Std.I16 256#usize) :
    sampling.sample_from_binomial_distribution_2_loop0_loop0 ⟨⟨0#u32, 32#u32⟩, 4#usize⟩ sampled c coin
      ⦃ r => (∀ q < 8, (r[8 * c.val + q]!).val = pairAt coin (4 * q) - pairAt coin (4 * q + 2)) ∧
        (∀ k, (k < 8 * c.val ∨ 8 * c.val + 8 ≤ k) → r[k]! = sampled[k]!) ⦄ := by
  unfold sampling.sample_from_binomial_distribution_2_loop0_loop0
  apply counted_loop_spec _ 8 (fun q it => it.iter.start.val = 4 * q ∧ it.iter.end = 32#u32 ∧
      it.step_by = 4#usize) (fun it => it.iter.start.val / 4) (fun q it h => by rw [h.1]; omega)
    (fun q s => (∀ q' < q, (s[8 * c.val + q']!).val = pairAt coin (4 * q') - pairAt coin (4 * q' + 2)) ∧
      (∀ k, (k < 8 * c.val ∨ 8 * c.val + q ≤ k) → s[k]! = sampled[k]!))
  · rintro q it s hq ⟨h1, h2, h3⟩ ⟨hs1, hs2⟩
    simp only [sampling.sample_from_binomial_distribution_2_loop0_loop0.body]
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_U32_some_spec it
      (by rw [h1, h2]; simp; omega) (by rw [h3]; simp) (by rw [h1, h2, h3]; simp; omega)
      as ⟨o, it', ho, hs', he', hk'⟩
    subst ho
    step*
    all_goals have e1 := pair_out _ _ _ _ i_post i1_post
    all_goals have e2 := pair_out _ _ _ _ i3_post i4_post
    all_goals have b1 := pairAt_bound coin it.iter.start.val
    all_goals have b2 := pairAt_bound coin i2.val
    all_goals try (rw [outcome_1_post, outcome_2_post, e1, e2]; simp [I16.max_eq, I16.min_eq]; omega)
    have hoff : offset.val = q := by
      rw [offset_post, UScalar.cast_val_eq, i5_post, Nat.shiftRight_eq_div_pow, h1]
      have : 4 * q / 2 ^ 2 = q := by omega
      rw [this]; apply Nat.mod_eq_of_lt
      have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
        rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> simp [*])
      omega
    have hi8 : i8.val = 8 * c.val + q := by rw [i8_post, i7_post, hoff]
    have hst : it.iter.start.val = 4 * q := h1
    have hi2 : i2.val = 4 * q + 2 := by rw [i2_post, h1]
    refine ⟨it', a, by rw [hs', h1, h3]; simp; omega, by rw [he', h2], by rw [hk', h3], ?_, ?_, rfl⟩
    · intro q' hq'
      by_cases hqq : q' = q
      · subst hqq
        rw [a_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨hi8, by simp; omega⟩, i6_post,
          outcome_1_post, outcome_2_post, e1, e2, hst, hi2]
      · rw [a_post, Array.getElem!_Nat_set_ne _ _ _ _ (by rw [hi8]; omega)]
        exact hs1 q' (by omega)
    · intro k hk
      rw [a_post, Array.getElem!_Nat_set_ne _ _ _ _ (by rw [hi8]; omega)]
      exact hs2 k (by omega)
  · rintro it s ⟨h1, h2, h3⟩ ⟨hs1, hs2⟩
    simp only [sampling.sample_from_binomial_distribution_2_loop0_loop0.body]
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_U32_none_spec it
      (by rw [h1, h2]; simp) as ⟨o, it', ho⟩
    subst ho
    simp only [WP.spec_ok]
    exact ⟨_, rfl, hs1, fun k hk => hs2 k (by omega)⟩
  · simp
  · simp

/-- Bit `k` of a word, as `0` or `1`. -/
def bitZ (w : Std.U32) (k : ℕ) : ℤ := if w.bv.getLsbD k then 1 else 0

/-- Bit `k` of a byte string, as `0` or `1`. -/
def rbit (b : List Std.U8) (k : ℕ) : ℤ := if b[k / 8]!.bv.getLsbD (k % 8) then 1 else 0

theorem div_pow_mod_four (n p : ℕ) :
    ((n / 2 ^ p % 4 : ℕ) : ℤ) = (if n.testBit p then 1 else 0) + 2 * (if n.testBit (p + 1) then 1 else 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  have h1 := Nat.mod_two_eq_zero_or_one (n / 2 ^ p)
  have h2 := Nat.mod_two_eq_zero_or_one (n / 2 ^ p / 2)
  have : n / 2 ^ p % 4 = n / 2 ^ p % 2 + 2 * (n / 2 ^ p / 2 % 2) := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2, this]

theorem coin_pair (w even odd coin : Std.U32) (he : even.bv = w.bv &&& 1431655765#32)
    (ho : odd.bv = (w.bv >>> 1) &&& 1431655765#32) (hc : coin.val = even.val + odd.val)
    (m : ℕ) (hm : m < 16) :
    pairAt coin (2 * m) = bitZ w (2 * m) + bitZ w (2 * m + 1) := by
  have hmask : ∀ i, (1431655765#32).getLsbD (2 * i + 1) = false := by
    intro i
    by_cases hi : 2 * i + 1 < 32
    · have : i < 16 := by omega
      interval_cases i <;> decide
    · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 2 * i + 1)]
  have hx : ∀ i, even.bv.getLsbD (2 * i + 1) = false := by intro i; simp [he, hmask]
  have hy : ∀ i, odd.bv.getLsbD (2 * i + 1) = false := by intro i; simp [ho, hmask]
  have hcb : coin.bv = even.bv + odd.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    have : coin.bv.toNat = coin.val := rfl
    have h1 : even.bv.toNat = even.val := rfl
    have h2 : odd.bv.toNat = odd.val := rfl
    rw [this, h1, h2, ← hc, Nat.mod_eq_of_lt]; simpa using coin.hBounds
  obtain ⟨b0, b1⟩ := add_pairs_even even.bv odd.bv hx hy m (by omega)
  unfold pairAt bitZ
  have t0 : coin.val.testBit (2 * m) = coin.bv.getLsbD (2 * m) := (BitVec.testBit_toNat _).symm.trans rfl
  have t1 : coin.val.testBit (2 * m + 1) = coin.bv.getLsbD (2 * m + 1) :=
    (BitVec.testBit_toNat _).symm.trans rfl
  rw [div_pow_mod_four, t0, t1, hcb, b0, b1, he, ho]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have m0 : (1431655765#32).getLsbD (2 * m) = true := by interval_cases m <;> decide
  rw [m0, show 1 + 2 * m = 2 * m + 1 by ring]
  cases w.bv.getLsbD (2 * m) <;> cases w.bv.getLsbD (2 * m + 1) <;> simp

theorem vec_from_i16_array_spec (s : Slice Std.I16) (hs : s.length = 16) :
    vector.portable.vector_type.from_i16_array s ⦃ v => ∀ l < 16, v.elements[l]! = s.val[l]! ⦄ := by
  unfold vector.portable.vector_type.from_i16_array
  step as ⟨t, ht, htl⟩
  step as ⟨r, hr⟩
  rcases r with a | ⟨⟩
  · obtain ⟨ha, -⟩ := hr
    simp only [core.result.Result.unwrap, bind_ok, WP.spec_ok]
    intro l hl
    have : s.val.length = 16 := hs
    rw [Array.getElem!_Nat_eq, ha, ht, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
    simp
  · exact absurd htl hr

theorem from_i16_array_spec (a : Slice Std.I16) (ha : a.length = 256) :
    polynomial.from_i16_array portableOps a ⦃ re => ∀ n < 256, coeffZ re n = (a.val[n]!).val ⦄ := by
  unfold polynomial.from_i16_array polynomial.from_i16_array_loop
  rw [show polynomial.ZERO portableOps = polynomial.PolynomialRingElement.ZERO portableOps from rfl]
  step with poly_zero_spec as ⟨re0, hre0⟩
  simp only [polynomial.VECTORS_IN_RING_ELEMENT]
  have hal : a.val.length = 256 := ha
  refine range_loop_spec _ 16#usize (fun i re => ∀ r < i, ∀ l < 16, vecZ re r l = (a.val[16 * r + l]!).val)
    _ ?_ ?_ _ re0 (by scalar_tac) (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro i re hi hinv
    have hi16 : i.val < 16 := by simpa using hi
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt _ 16#usize (by simpa using hi)
    simp only [polynomial.from_i16_array_loop.body, hn, bind_ok,
      vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.from_i16_array,
      SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref]
    step*
    step with vec_from_i16_array_spec s (by rw [s_post1, i3_post, i2_post, i1_post]; omega) as ⟨v, hv⟩
    step as ⟨c, hc⟩
    refine ⟨i', ⟨c⟩, hi', ?_, rfl⟩
    intro r hr l hl
    by_cases hri : r = i.val
    · subst hri
      simp only [vecZ, laneZ, hc]
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hi16⟩, hv l hl, s_post,
        List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, i1_post]
      ring_nf
    · simp only [vecZ, hc]
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri)]
      exact hinv r (by omega) l hl
  · intro i re hi hinv
    have hb : polynomial.from_i16_array_loop.body portableOps a ⟨i, 16#usize⟩ re = ok (done re) := by
      simp [polynomial.from_i16_array_loop.body,
        Bridge.Refine.next_of_not_lt i 16#usize (by simp at hi ⊢; omega)]
    rw [hb, WP.spec_ok]
    refine ⟨re, rfl, fun n hn => ?_⟩
    have := hinv (n / 16) (by have : (16#usize).val = 16 := rfl; omega) (n % 16) (Nat.mod_lt _ (by decide))
    rwa [show 16 * (n / 16) + n % 16 = n by omega] at this


/-- The word assembled from four bytes, little-endian, has their bits in order. -/
theorem word_bit (b : List Std.U8) (base : ℕ) (x0 x1 x2 x3 : Std.U8) (h0 : x0 = b[base]!)
    (h1 : x1 = b[base + 1]!) (h2 : x2 = b[base + 2]!) (h3 : x3 = b[base + 3]!) (w : Std.U32)
    (hw : w.bv = (((UScalar.cast .U32 x0).bv ||| (UScalar.cast .U32 x1).bv <<< 8) |||
      (UScalar.cast .U32 x2).bv <<< 16) ||| (UScalar.cast .U32 x3).bv <<< 24)
    (k : ℕ) (hk : k < 32) : w.bv.getLsbD k = (b[base + k / 8]!).bv.getLsbD (k % 8) := by
  rw [hw]
  simp only [UScalar.cast_bv_eq, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  subst h0 h1 h2 h3
  interval_cases k <;> simp

theorem cbd2_loop_spec (b : Slice Std.U8) (hb : b.length = 128) (ce : core.slice.iter.ChunksExact Std.U8)
    (hlen : ce.chunks.length = 32)
    (hce : ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (b.val.drop (4 * j)).take 4)
    (s0 : Std.Array Std.I16 256#usize) :
    sampling.sample_from_binomial_distribution_2_loop0 ⟨ce, 0#usize⟩ s0 ⦃ r => ∀ i < 256,
      (r[i]!).val = (rbit b.val (4 * i) + rbit b.val (4 * i + 1)) -
        (rbit b.val (4 * i + 2) + rbit b.val (4 * i + 3)) ⦄ := by
  unfold sampling.sample_from_binomial_distribution_2_loop0
  refine chunk_loop_spec _ ce.chunks ce.remainder
    (fun j s => ∀ i < 8 * j, (s[i]!).val = (rbit b.val (4 * i) + rbit b.val (4 * i + 1)) -
        (rbit b.val (4 * i + 2) + rbit b.val (4 * i + 3))) _ ?_ ?_ s0
    (fun _ h => absurd h (Nat.not_lt_zero _))
  · intro j s hj hinv
    rw [hlen] at hj
    simp only [sampling.sample_from_binomial_distribution_2_loop0.body]
    step with chunk_next_lt as ⟨o, it, j', hj', ho, hit⟩
    subst ho hit
    have hbl : b.val.length = 128 := hb
    have hc := hce j.val (by omega)
    have hcl : (ce.chunks[j.val]!).length = 4 := by
      simp only [Slice.length, hc, List.length_take, List.length_drop]; omega
    have hM : ∀ x : Std.U32, (x &&& 1431655765#u32).val ≤ 1431655765 := fun x => by
      rw [UScalar.val_and]; exact Nat.and_le_right
    step*
    have e2 : iter2 = ⟨⟨0#u32, 32#u32⟩, 4#usize⟩ := by
      cases iter2; simp_all
    rw [e2]
    step with cbd2_inner_spec j (by omega) coin_toss_outcomes s as ⟨r, hr1, hr2⟩
    refine ⟨j', r, hj', ?_, rfl⟩
    have byte : ∀ t < 4, (ce.chunks[j.val]!).val[t]! = b.val[4 * j.val + t]! := by
      intro t ht
      rw [hc, List.getElem!_take_of_lt _ _ _ ht, List.getElem!_drop]
    have hbyte : ∀ t (ht : t < 4), (ce.chunks[j.val]!).val[t]'(by
        have : (ce.chunks[j.val]!).val.length = 4 := hcl
        omega) = b.val[4 * j.val + t]! := by
      intro t ht
      have := byte t ht
      rwa [getElem!_pos (ce.chunks[j.val]!).val t] at this
    have hw := word_bit b.val (4 * j.val) i i2 i6 i10
      (by rw [i_post]; simpa using hbyte 0 (by omega)) (by rw [i2_post]; exact hbyte 1 (by omega))
      (by rw [i6_post]; exact hbyte 2 (by omega)) (by rw [i10_post]; exact hbyte 3 (by omega))
      random_bits_as_u32 (by simp only [random_bits_as_u32_post1, i9_post1, i12_post1, i5_post1, i8_post1,
        i4_post1, i1_post, i3_post, i7_post, i11_post])
    have hcp := coin_pair random_bits_as_u32 even_bits odd_bits coin_toss_outcomes even_bits_post1
      (by simp only [odd_bits_post1, i13_post1]; rfl) coin_toss_outcomes_post
    have hbit : ∀ k < 32, bitZ random_bits_as_u32 k = rbit b.val (32 * j.val + k) := by
      intro k hk
      simp only [bitZ, rbit, hw k hk]
      rw [show (32 * j.val + k) / 8 = 4 * j.val + k / 8 by omega, show (32 * j.val + k) % 8 = k % 8 by omega]
    intro i hi
    by_cases hij : i < 8 * j.val
    · rw [hr2 i (Or.inl hij)]; exact hinv i hij
    · have hq : i - 8 * j.val < 8 := by omega
      have := hr1 (i - 8 * j.val) hq
      rw [show 8 * j.val + (i - 8 * j.val) = i by omega] at this
      rw [this]
      obtain ⟨q, rfl⟩ : ∃ q, i = 8 * j.val + q := ⟨i - 8 * j.val, by omega⟩
      rw [show 8 * j.val + q - 8 * j.val = q by omega] at hq ⊢
      rw [show 4 * q = 2 * (2 * q) by ring, show 2 * (2 * q) + 2 = 2 * (2 * q + 1) by ring,
        hcp _ (by omega), hcp _ (by omega), hbit _ (by omega), hbit _ (by omega), hbit _ (by omega),
        hbit _ (by omega)]
      rw [show 32 * j.val + 2 * (2 * q) = 4 * (8 * j.val + q) by ring,
        show 32 * j.val + (2 * (2 * q) + 1) = 4 * (8 * j.val + q) + 1 by ring,
        show 32 * j.val + 2 * (2 * q + 1) = 4 * (8 * j.val + q) + 2 by ring,
        show 32 * j.val + (2 * (2 * q + 1) + 1) = 4 * (8 * j.val + q) + 3 by ring]
  · intro j s hj hinv
    have hb : sampling.sample_from_binomial_distribution_2_loop0.body
        (chunkAt ce.chunks ce.remainder j) s = ok (done s) := by
      simp only [sampling.sample_from_binomial_distribution_2_loop0.body]
      rw [chunk_next_ge _ _ _ (by omega)]
      simp
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨s, rfl, fun i hi => hinv i (by rw [hlen]; omega)⟩

/-- Zeroizing an array of `i16` succeeds, and the value it leaves behind is not used. -/
theorem bind_i16_zeroize {β : Type} {N : Usize} (a : Std.Array Std.I16 N) (b : Result β) :
    (do
      let _ ← libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        I16.Insts.Libcrux_secretsZeroizationZeroize a
      b) = b := by
  have hm := List.mapM_with_length_spec (post := fun _ _ => True)
    (f := I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize) (l := a.val)
    (fun i hi => by simp [I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize])
  simp only [libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hr : List.mapM_with_length I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize a.val <;>
    simp_all

/-- **`sample_from_binomial_distribution_2`**: coefficient `i` is the sum of bits `4i`, `4i + 1`
of the randomness minus the sum of bits `4i + 2`, `4i + 3`. -/
theorem sample_from_binomial_distribution_2_spec (b : Slice Std.U8) (hb : b.length = 128) :
    sampling.sample_from_binomial_distribution_2 portableOps b ⦃ re => ∀ i < 256,
      coeffZ re i = (rbit b.val (4 * i) + rbit b.val (4 * i + 1)) -
        (rbit b.val (4 * i + 2) + rbit b.val (4 * i + 3)) ⦄ := by
  unfold sampling.sample_from_binomial_distribution_2
  step with chunks_exact_spec b 4#usize (by decide) as ⟨ce, hlen, hce⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  step with cbd2_loop_spec b hb ce (by rw [hlen, hb]) hce as ⟨r, hr⟩
  simp only [lift, Array.to_slice, bind_ok, polynomial.PolynomialRingElement.from_i16_array]
  step with from_i16_array_spec (Slice.from r.val (by simp; scalar_tac)) (by simp [Slice.length]) as ⟨re, hre⟩
  rw [bind_i16_zeroize, WP.spec_ok]
  intro i hi
  rw [hre i hi, ← hr i hi, Array.getElem!_Nat_eq]
  simp

end Bridge.MlKem
