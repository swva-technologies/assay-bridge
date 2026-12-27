module

public import Bridge.MlKem.Cbd
public import Bridge.Keccak.Shake128

/-!
# Rejection sampling of the matrix in `libcrux-ml-kem`

`rej_sample` reads 24 bytes as 8 triples and keeps the numbers below `q`, as FIPS 203's
`SampleNTT` (Algorithm 7) does; `sample_from_uniform_distribution_next` runs it on each lane's
block, and `sample_from_xof` squeezes blocks until every lane has 256 numbers.

* `candN b t`, `accN b n`: the numbers below `q` that triple `t`, and the first `n` triples, of the
  bytes `b` give;
* `rej_sample_spec`: `rej_sample` writes `accN a 8`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem

/-- A byte cast to `i16` keeps its value. -/
theorem hcast_u8_toNat (b : Std.U8) : (UScalar.hcast .I16 b).bv.toNat = b.val := by
  rw [UScalar.hcast_bv_eq, BitVec.toNat_setWidth]
  have := b.hBounds
  exact Nat.mod_eq_of_lt (by simp at this ⊢; omega)

/-- An `i16` whose bits are a small number is that number. -/
theorem i16_val_of_toNat (x : Std.I16) (n : ℕ) (h : x.bv.toNat = n) (hn : n < 2 ^ 15) : x.val = n := by
  show x.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega), h]

/-- The first number that a triple of bytes gives. -/
theorem rej_d1 (b1 b2 : Std.U8) (x1 x2 i8 i9 d1 : Std.I16) (hx1 : x1 = UScalar.hcast .I16 b1)
    (hx2 : x2 = UScalar.hcast .I16 b2) (h8 : i8.bv = x2.bv &&& 15#16) (h9 : i9.bv = i8.bv <<< 8)
    (hd : d1.bv = i9.bv ||| x1.bv) : d1.val = (b1.val + 256 * (b2.val % 16) : ℕ) := by
  have e8 : i8.bv.toNat = b2.val % 16 := by
    rw [h8, BitVec.toNat_and, hx2, hcast_u8_toNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have e9 : i9.bv.toNat = 2 ^ 8 * (b2.val % 16) := by
    rw [h9, BitVec.toNat_shiftLeft, e8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have hb1 : b1.val < 2 ^ 8 := by have := b1.hBounds; simpa using this
  apply i16_val_of_toNat _ _ _ (by omega)
  rw [hd, BitVec.toNat_or, e9, hx1, hcast_u8_toNat, ← Nat.two_pow_add_eq_or_of_lt hb1]
  ring

/-- The second number that a triple of bytes gives. -/
theorem rej_d2 (b2 b3 : Std.U8) (x2 x3 i10 i11 d2 : Std.I16) (hx2 : x2 = UScalar.hcast .I16 b2)
    (hx3 : x3 = UScalar.hcast .I16 b3) (h10 : i10.bv = x3.bv <<< 4) (h11 : i11.bv = x2.bv.sshiftRight 4)
    (hd : d2.bv = i10.bv ||| i11.bv) : d2.val = (b2.val / 16 + 16 * b3.val : ℕ) := by
  have hb2 : b2.val < 2 ^ 8 := by have := b2.hBounds; simpa using this
  have hb3 : b3.val < 2 ^ 8 := by have := b3.hBounds; simpa using this
  have e10 : i10.bv.toNat = 2 ^ 4 * b3.val := by
    rw [h10, BitVec.toNat_shiftLeft, hx3, hcast_u8_toNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    ring
  have e11 : i11.bv.toNat = b2.val / 16 := by
    have hmsb : x2.bv.msb = false := by
      rw [BitVec.msb_eq_decide, hx2, hcast_u8_toNat]; simp; omega
    rw [h11, BitVec.sshiftRight_eq_of_msb_false hmsb, BitVec.toNat_ushiftRight, hx2, hcast_u8_toNat,
      Nat.shiftRight_eq_div_pow]
  apply i16_val_of_toNat _ _ _ (by omega)
  rw [hd, BitVec.toNat_or, e10, e11, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  ring

/-- The numbers below `q` that triple `t` of the bytes `b` gives (FIPS 203, Algorithm 7). -/
def candN (b : List Std.U8) (t : ℕ) : List ℕ :=
  [b[3 * t]!.val + 256 * (b[3 * t + 1]!.val % 16), b[3 * t + 1]!.val / 16 + 16 * b[3 * t + 2]!.val].filter
    (· < 3329)

/-- The numbers below `q` that the first `n` triples of `b` give. -/
def accN (b : List Std.U8) (n : ℕ) : List ℕ := (List.range n).flatMap (candN b)

/-- One more triple. -/
theorem accN_succ (b : List Std.U8) (n : ℕ) : accN b (n + 1) = accN b n ++ candN b n := by
  simp [accN, List.range_succ, List.flatMap_append]

/-- A triple gives at most two numbers. -/
theorem length_candN (b : List Std.U8) (t : ℕ) : (candN b t).length ≤ 2 := by
  unfold candN; exact (List.length_filter_le _ _).trans (by simp)

/-- `n` triples give at most `2n` numbers. -/
theorem length_accN (b : List Std.U8) (n : ℕ) : (accN b n).length ≤ 2 * n := by
  induction n with
  | zero => simp [accN]
  | succ n ih => rw [accN_succ, List.length_append]; have := length_candN b n; omega

/-- An entry of the left part of an append. -/
theorem getElem!_append_left' (l c : List ℕ) (n : ℕ) (h : n < l.length) : (l ++ c)[n]! = l[n]! := by
  rw [getElem!_pos (l ++ c) n (by simp; omega), getElem!_pos l n h, List.getElem_append_left]

/-- An entry of the right part of an append. -/
theorem getElem!_append_right' (l c : List ℕ) (n : ℕ) (h : l.length ≤ n) :
    (l ++ c)[n]! = c[n - l.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- The entries after appending a triple's numbers. -/
theorem rej_fin (result result' : Slice Std.I16) (s s' : ℕ) (L c : List ℕ) (hs : s = L.length)
    (hv : ∀ n < s, (result.val[n]!).val = ((L[n]! : ℕ) : ℤ)) (hs' : s' = s + c.length)
    (hnew : ∀ n < c.length, (result'.val[s + n]!).val = ((c[n]! : ℕ) : ℤ))
    (hold : ∀ n < s, result'.val[n]! = result.val[n]!) :
    ∀ n < s', (result'.val[n]!).val = (((L ++ c)[n]! : ℕ) : ℤ) := by
  intro n hn
  by_cases h : n < s
  · rw [hold n h, hv n h, getElem!_append_left' _ _ _ (by omega)]
  · have := hnew (n - s) (by omega)
    rw [show s + (n - s) = n by omega] at this
    rw [this, getElem!_append_right' _ _ _ (by omega), ← hs]

/-- One triple of `rej_sample`. -/
theorem rej_body_spec (a : Slice Std.U8) (ha : a.length = 24) (i : Usize) (hi : i.val < 8) (e : Usize)
    (he : e.val = 8) (result : Slice Std.I16) (hr : result.length = 16) (s : Usize)
    (hs : s.val = (accN a.val i.val).length)
    (hv : ∀ n < s.val, (result.val[n]!).val = (((accN a.val i.val)[n]! : ℕ) : ℤ)) :
    vector.portable.sampling.rej_sample_loop.body a ⟨i, e⟩ result s ⦃ r => ∃ i' result' s',
      i'.val = i.val + 1 ∧ result'.length = 16 ∧ s'.val = (accN a.val (i.val + 1)).length ∧
      (∀ n < s'.val, (result'.val[n]!).val = (((accN a.val (i.val + 1))[n]! : ℕ) : ℤ)) ∧
      r = cont (⟨i', e⟩, result', s') ⦄ := by
  obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i e (by omega)
  have hsl : s.val ≤ 14 := by have := length_accN a.val i.val; omega
  simp only [vector.portable.sampling.rej_sample_loop.body, hn, bind_ok]
  rw [vector.traits.FIELD_MODULUS]
  step*
  have hal : a.val.length = 24 := ha
  have g : ∀ t (ht : t < 24), a.val[t]'(by omega) = a.val[t]! := fun t ht => (getElem!_pos a.val t (by omega)).symm
  have hd1 := rej_d1 i3 i5 b1 b2 i8 i9 d1 b1_post b2_post i8_post1 i9_post1 d1_post1
  have hd2 := rej_d2 i5 i7 b2 b3 i10 i11 d2 b2_post b3_post i10_post1 i11_post1 d2_post1
  rw [i3_post, g _ (by omega), i5_post, g _ (by omega)] at hd1
  rw [i5_post, g _ (by omega), i7_post, g _ (by omega)] at hd2
  rw [i2_post, i1_post] at hd1
  rw [i4_post, i6_post, i1_post] at hd2
  rw [i4_post, i1_post] at hd1
  rw [Nat.mul_comm i.val 3, Nat.add_zero] at hd1
  rw [Nat.mul_comm i.val 3] at hd2
  have hc : candN a.val i.val = (if d1.val < 3329 then [d1.val.toNat] else []) ++
      (if d2.val < 3329 then [d2.val.toNat] else []) := by
    rw [candN, hd1, hd2]
    generalize (a.val[3 * i.val]!).val = x0
    generalize (a.val[3 * i.val + 1]!).val = x1
    generalize (a.val[3 * i.val + 2]!).val = x2
    have c1' : ((x0 : ℤ) + 256 * ((x1 : ℤ) % 16) < 3329) ↔ (x0 + 256 * (x1 % 16) < 3329) := by omega
    have c2' : ((x1 : ℤ) / 16 + 16 * (x2 : ℤ) < 3329) ↔ (x1 / 16 + 16 * x2 < 3329) := by omega
    have t1 : ((x0 : ℤ) + 256 * ((x1 : ℤ) % 16)).toNat = x0 + 256 * (x1 % 16) := by omega
    have t2 : ((x1 : ℤ) / 16 + 16 * (x2 : ℤ)).toNat = x1 / 16 + 16 * x2 := by omega
    by_cases c1 : x0 + 256 * (x1 % 16) < 3329 <;> by_cases c2 : x1 / 16 + 16 * x2 < 3329 <;>
    simp [c1, c2, c1', c2', t1, t2]
  have lt1 : (d1 < 3329#i16) ↔ d1.val < 3329 := by scalar_tac
  have lt2 : (d2 < 3329#i16) ↔ d2.val < 3329 := by scalar_tac
  have hs16 : s < 16#usize := by scalar_tac
  have hres : result.val.length = 16 := hr
  by_cases c1 : d1.val < 3329 <;> by_cases c2 : d2.val < 3329
  · simp only [lt1, c1, lt2, c2, ↓reduceIte, hs16]
    step as ⟨r1, hr1⟩
    step as ⟨s1, hs1⟩
    have hs1' : s1 < 16#usize := by scalar_tac
    simp only [hs1', ↓reduceIte]
    step as ⟨r2, hr2⟩
    step as ⟨s2, hs2⟩
    refine ⟨i', r2, s2, hi', by rw [hr2, hr1]; simp [hr], ?_, ?_, rfl⟩
    · rw [hs2, hs1, hs, accN_succ, List.length_append, hc]; simp [c1, c2]
    · rw [accN_succ, hc]
      refine rej_fin result r2 s.val s2.val _ _ hs hv (by rw [hs2, hs1]; simp [c1, c2]) ?_ ?_
      · intro n hn
        simp only [c1, c2, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
          List.length_nil] at hn ⊢
        have p1 : 0 ≤ d1.val := by rw [hd1]; omega
        have p2 : 0 ≤ d2.val := by rw [hd2]; omega
        interval_cases n
        · rw [hr2, hr1]
          simp [Slice.set_val_eq, hs1, hres,
            show s.val < 16 by omega, p1]
        · rw [hr2, hr1]
          simp [Slice.set_val_eq, hs1, hres,
            show s.val + 1 < 16 by omega, p2]
      · intro n hn
        rw [hr2, hr1]
        simp [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, hs1,
          show s.val ≠ n by omega, show s.val + 1 ≠ n by omega]
  · simp only [lt1, c1, lt2, c2, ↓reduceIte, hs16]
    step as ⟨r1, hr1⟩
    step as ⟨s1, hs1⟩
    refine ⟨i', r1, s1, hi', by rw [hr1]; simp [hr], ?_, ?_, rfl⟩
    · rw [hs1, hs, accN_succ, List.length_append, hc]; simp [c1, c2]
    · rw [accN_succ, hc]
      refine rej_fin result r1 s.val s1.val _ _ hs hv (by rw [hs1]; simp [c1, c2]) ?_ ?_
      · intro n hn
        simp only [c1, c2, ↓reduceIte, List.append_nil,
          List.length_cons, List.length_nil] at hn ⊢
        have p1 : 0 ≤ d1.val := by rw [hd1]; omega
        interval_cases n
        rw [hr1]
        simp [Slice.set_val_eq, hres,
          show s.val < 16 by omega, p1]
      · intro n hn
        rw [hr1]
        simp [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, show s.val ≠ n by omega]
  · simp only [lt1, c1, lt2, c2, ↓reduceIte, bind_ok]
    show WP.spec (if s < 16#usize then _ else _) _
    simp only [hs16, ↓reduceIte]
    step as ⟨r2, hr2⟩
    step as ⟨s2, hs2⟩
    refine ⟨i', r2, s2, hi', by rw [hr2]; simp [hr], ?_, ?_, rfl⟩
    · rw [hs2, hs, accN_succ, List.length_append, hc]; simp [c1, c2]
    · rw [accN_succ, hc]
      refine rej_fin result r2 s.val s2.val _ _ hs hv (by rw [hs2]; simp [c1, c2]) ?_ ?_
      · intro n hn
        simp only [c1, c2, ↓reduceIte, List.nil_append,
          List.length_cons, List.length_nil] at hn ⊢
        have p2 : 0 ≤ d2.val := by rw [hd2]; omega
        interval_cases n
        rw [hr2]
        simp [Slice.set_val_eq, hres,
          show s.val < 16 by omega, p2]
      · intro n hn
        rw [hr2]
        simp [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, show s.val ≠ n by omega]
  · simp only [lt1, c1, lt2, c2, ↓reduceIte, bind_ok]
    show WP.spec (ok (cont ((⟨i', e⟩ : core.ops.range.Range Usize), result, s))) _
    rw [WP.spec_ok]
    refine ⟨i', result, s, hi', hr, ?_, ?_, rfl⟩
    · rw [hs, accN_succ, List.length_append, hc]; simp [c1, c2]
    · rw [accN_succ, hc]
      simpa [c1, c2] using hv
/-- **`rej_sample`** on 24 bytes writes, in order, the numbers below `q` that their 8 triples give,
and returns how many. -/
theorem rej_sample_spec (a : Slice Std.U8) (ha : a.length = 24) (result : Slice Std.I16)
    (hr : result.length = 16) :
    vector.portable.sampling.rej_sample a result ⦃ p => p.1.val = (accN a.val 8).length ∧
      p.2.length = 16 ∧ ∀ n < p.1.val, (p.2.val[n]!).val = (((accN a.val 8)[n]! : ℕ) : ℤ) ⦄ := by
  unfold vector.portable.sampling.rej_sample vector.portable.sampling.rej_sample_loop
  step as ⟨e, he⟩
  have he8 : e.val = 8 := by rw [he]; simp [ha]
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.«end» = e ∧ x.1.start.val ≤ 8 ∧ x.2.1.length = 16 ∧
      x.2.2.val = (accN a.val x.1.start.val).length ∧
      ∀ n < x.2.2.val, (x.2.1.val[n]!).val = (((accN a.val x.1.start.val)[n]! : ℕ) : ℤ))
  · rintro ⟨⟨i, e'⟩, res, s⟩ ⟨hee, hi, hres, hs, hv⟩
    dsimp only at hee hi hres hs hv ⊢
    have he8' : e'.val = 8 := by rw [hee]; exact he8
    by_cases h : i.val < 8
    · apply WP.spec_mono (rej_body_spec a ha i h e' he8' res hres s hs hv)
      rintro r ⟨i', r', s', hi', hr', hs', hv', rfl⟩
      refine ⟨⟨hee, by simp only; omega, hr', by rw [hi']; exact hs', by rw [hi']; exact hv'⟩, ?_⟩
      simp only; omega
    · have hb : vector.portable.sampling.rej_sample_loop.body a ⟨i, e'⟩ res s = ok (done (s, res)) := by
        simp [vector.portable.sampling.rej_sample_loop.body,
          Bridge.Refine.next_of_not_lt i e' (by omega)]
      rw [hb, WP.spec_ok]
      have : i.val = 8 := by omega
      rw [this] at hs hv
      exact ⟨hs, hres, hv⟩
  · refine ⟨rfl, by simp, hr, by simp [accN], fun n hn => by simp at hn⟩

end Bridge.MlKem
