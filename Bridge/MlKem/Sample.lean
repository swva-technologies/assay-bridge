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

/-- Lane `o` with `c` numbers holds the numbers below `q` of the first `T` triples of `str`, or 256
or more of them once there are that many. -/
def LaneInv (str : List Std.U8) (T c : ℕ) (o : Std.Array Std.I16 272#usize) : Prop :=
  c ≤ (accN str T).length ∧ (c < 256 → c = (accN str T).length) ∧ c ≤ 271 ∧
    ∀ n < c, (o.val[n]!).val = (((accN str T)[n]! : ℕ) : ℤ)

/-- The triples from `T` on. -/
theorem accN_add (b : List Std.U8) (T m : ℕ) :
    accN b (T + m) = accN b T ++ (List.range' T m).flatMap (candN b) := by
  simp [accN, List.range_add, List.flatMap_append, List.range'_eq_map_range]

/-- More triples keep the numbers found so far. -/
theorem accN_prefix (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') (n : ℕ) (hn : n < (accN b T).length) :
    (accN b T')[n]! = (accN b T)[n]! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [accN_add, getElem!_append_left' _ _ _ hn]

/-- More triples give at least as many numbers. -/
theorem length_accN_mono (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') :
    (accN b T).length ≤ (accN b T').length := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [accN_add, List.length_append]; omega

/-- The triples of a chunk of 24 bytes at triple `T` of `str`. -/
theorem accN_chunk (str ch : List Std.U8) (T : ℕ)
    (hch : ∀ j < 24, ch[j]! = str[3 * T + j]!) :
    accN str (T + 8) = accN str T ++ accN ch 8 := by
  rw [accN_add, accN, List.range'_eq_map_range, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun t ht => ?_
  have ht : t < 8 := List.mem_range.mp ht
  have g : ∀ j < 3, ch[3 * t + j]! = str[3 * (T + t) + j]! := by
    intro j hj
    rw [hch _ (by omega)]
    congr 1; ring
  simp only [candN]
  rw [show 3 * t = 3 * t + 0 by rfl, g 0 (by omega), g 1 (by omega), g 2 (by omega)]
  rfl

/-- A lane with fewer than 256 numbers takes all the numbers of the next chunk. -/
theorem laneInv_take (str ch : List Std.U8) (T c : ℕ) (o : Std.Array Std.I16 272#usize)
    (hch : ∀ j < 24, ch[j]! = str[3 * T + j]!)
    (hinv : LaneInv str T c o) (hc : c < 256) (cnt : ℕ) (hcnt : cnt = (accN ch 8).length)
    (s2 : List Std.I16) (hs2 : s2.length = 16)
    (hv : ∀ n < cnt, (s2[n]!).val = (((accN ch 8)[n]! : ℕ) : ℤ)) (o' : Std.Array Std.I16 272#usize)
    (ho' : o'.val = o.val.setSlice! c s2) :
    LaneInv str (T + 8) (c + cnt) o' := by
  obtain ⟨h1, h2, -, h4⟩ := hinv
  have hc' := h2 hc
  have hl8 := length_accN ch 8
  unfold LaneInv
  rw [accN_chunk str ch T hch]
  refine ⟨by simp; omega, fun _ => by simp; omega, by omega, fun n hn => ?_⟩
  have hol : o.val.length = 272 := by simp
  rw [ho', setSlice!_getElem! _ _ _ _ (by omega)]
  by_cases hnc : n < c
  · rw [ite_eq_right (by omega), h4 n hnc, getElem!_append_left' _ _ _ (by omega)]
  · rw [ite_eq_left ⟨by omega, by omega⟩, hv _ (by omega), getElem!_append_right' _ _ _ (by omega), ← hc']

/-- A lane with 256 numbers or more keeps them. -/
theorem laneInv_keep (str : List Std.U8) (T T' c : ℕ) (o : Std.Array Std.I16 272#usize) (h : T ≤ T')
    (hinv : LaneInv str T c o) (hc : 256 ≤ c) : LaneInv str T' c o := by
  obtain ⟨h1, -, h3, h4⟩ := hinv
  have := length_accN_mono str h
  exact ⟨by omega, fun h => absurd h (by omega), h3, fun n hn => by rw [h4 n hn, accN_prefix str h n (by omega)]⟩

/-- One chunk of 24 bytes for lane `i`. -/
theorem uni_chunk_spec {K N : Usize} (randomness : Std.Array (Std.Array Std.U8 N) K) (i : Usize)
    (hi : i.val < K.val) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < N.val, (randomness[i.val]!)[j]! = str[3 * T0 + j]!)
    (r e : Usize) (hr : r.val < e.val) (he : e.val * 24 ≤ N.val)
    (sc : Std.Array Usize K) (out : Std.Array (Std.Array Std.I16 272#usize) K)
    (hinv : LaneInv str (T0 + 8 * r.val) (sc[i.val]!).val (out[i.val]!)) :
    sampling.sample_from_uniform_distribution_next_loop0_loop0.body portableOps randomness i ⟨r, e⟩ sc out
      ⦃ x => ∃ (r' : Usize) (sc' : Std.Array Usize K) (out' : Std.Array (Std.Array Std.I16 272#usize) K),
        r'.val = r.val + 1 ∧ (∀ k, k ≠ i.val → sc'[k]! = sc[k]! ∧ out'[k]! = out[k]!) ∧
        LaneInv str (T0 + 8 * (r.val + 1)) (sc'[i.val]!).val (out'[i.val]!) ∧
        x = cont (⟨r', e⟩, sc', out') ⦄ := by
  obtain ⟨r', hr', hn⟩ := Bridge.Refine.next_of_lt r e hr
  simp only [sampling.sample_from_uniform_distribution_next_loop0_loop0.body, hn, bind_ok,
    vector.portable.vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.rej_sample]
  have hiK : i.val < sc.val.length := by simpa using hi
  have hiO : i.val < out.val.length := by simpa using hi
  step as ⟨c, hcv⟩
  have hc' : sc[i.val]! = c := by rw [Array.getElem!_Nat_eq, hcv, getElem!_pos sc.val i.val hiK]
  rw [hc'] at hinv
  by_cases hc : c.val < 256
  · have hlt : c < constants.COEFFICIENTS_IN_RING_ELEMENT := by
      simp [constants.COEFFICIENTS_IN_RING_ELEMENT]; scalar_tac
    simp only [hlt, ↓reduceIte]
    step*
    have hsl : s.length = 24 := by rw [s_post1, i3_post]; omega
    have hs1l : s1.length = 16 := by rw [s1_post1, i4_post]; omega
    step with rej_sample_spec s hsl s1 hs1l as ⟨cnt, s2, hcnt, hs2l, hs2v⟩
    have hcnt16 : cnt.val ≤ 16 := by rw [hcnt]; exact length_accN _ _
    step as ⟨i5, hi5⟩
    step as ⟨a2, ha2⟩
    refine ⟨r', a2, index_mut_back (index_mut_back1 s2), hr', fun k hk => ⟨?_, ?_⟩, ?_, rfl⟩
    · rw [ha2, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hk)]
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hk)]
    · have e1 : (a2[i.val]!).val = c.val + cnt.val := by
        rw [ha2, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiK⟩]; exact hi5
      have e2 : (index_mut_back (index_mut_back1 s2))[i.val]! = index_mut_back1 s2 := by
        rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiO⟩]
      rw [e1, e2, show T0 + 8 * (r.val + 1) = (T0 + 8 * r.val) + 8 by ring]
      refine laneInv_take str s.val _ c.val _ ?_ hinv hc cnt.val hcnt s2.val hs2l hs2v _ ?_
      · intro j hj
        have hal : a.to_slice.val.length = N.val := by simp
        have hi3 : i3.val ≤ N.val := by
          have : r.val + 1 ≤ e.val := hr
          rw [i3_post, i2_post]; nlinarith
        rw [s_post, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, a_post, i2_post, Array.val_to_slice,
          ← getElem!_pos randomness.val i.val (by simpa using hi), ← Array.getElem!_Nat_eq,
          ← Array.getElem!_Nat_eq, hrand _ (by omega)]
        congr 1; ring
      · rw [s1_post2, a1_post, ← getElem!_pos out.val i.val hiO, ← Array.getElem!_Nat_eq]
  · have hlt : ¬ c < constants.COEFFICIENTS_IN_RING_ELEMENT := by
      simp [constants.COEFFICIENTS_IN_RING_ELEMENT]; scalar_tac
    simp only [hlt, ↓reduceIte, WP.spec_ok]
    refine ⟨r', sc, out, hr', fun k _ => ⟨rfl, rfl⟩, ?_, rfl⟩
    rw [hc']
    exact laneInv_keep str _ _ _ _ (by omega) hinv (by omega)

/-- The chunks of one block for lane `i`. -/
theorem uni_lane_spec {K N : Usize} (randomness : Std.Array (Std.Array Std.U8 N) K) (i : Usize)
    (hi : i.val < K.val) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < N.val, (randomness[i.val]!)[j]! = str[3 * T0 + j]!)
    (e : Usize) (he : e.val * 24 ≤ N.val)
    (sc : Std.Array Usize K) (out : Std.Array (Std.Array Std.I16 272#usize) K)
    (hinv : LaneInv str T0 (sc[i.val]!).val (out[i.val]!)) :
    sampling.sample_from_uniform_distribution_next_loop0_loop0 portableOps ⟨0#usize, e⟩ randomness sc out i
      ⦃ p => (∀ k, k ≠ i.val → p.1[k]! = sc[k]! ∧ p.2[k]! = out[k]!) ∧
        LaneInv str (T0 + 8 * e.val) (p.1[i.val]!).val (p.2[i.val]!) ⦄ := by
  unfold sampling.sample_from_uniform_distribution_next_loop0_loop0
  refine range_loop_spec _ e (fun r st => (∀ k, k ≠ i.val → st.1[k]! = sc[k]! ∧ st.2[k]! = out[k]!) ∧
    LaneInv str (T0 + 8 * r) (st.1[i.val]!).val (st.2[i.val]!)) _ ?_ ?_ 0#usize (sc, out) (by simp)
    ⟨fun k _ => ⟨rfl, rfl⟩, by simpa using hinv⟩
  · rintro r ⟨sc1, out1⟩ hr ⟨hk, hl⟩
    apply WP.spec_mono (uni_chunk_spec randomness i hi str T0 hrand r e hr he sc1 out1 hl)
    rintro x ⟨r', sc', out', hr', hk', hl', rfl⟩
    exact ⟨r', (sc', out'), hr', ⟨fun k hki => ⟨(hk' k hki).1.trans (hk k hki).1,
      (hk' k hki).2.trans (hk k hki).2⟩, hl'⟩, rfl⟩
  · rintro r ⟨sc1, out1⟩ hr ⟨hk, hl⟩
    have hb : sampling.sample_from_uniform_distribution_next_loop0_loop0.body portableOps randomness i
        ⟨r, e⟩ sc1 out1 = ok (done (sc1, out1)) := by
      simp [sampling.sample_from_uniform_distribution_next_loop0_loop0.body,
        Bridge.Refine.next_of_not_lt r e (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hk, hl⟩

/-- A lane with 256 numbers or more may say 256. -/
theorem laneInv_cap (str : List Std.U8) (T c : ℕ) (o : Std.Array Std.I16 272#usize)
    (hinv : LaneInv str T c o) (hc : 256 ≤ c) : LaneInv str T 256 o := by
  obtain ⟨h1, -, -, h4⟩ := hinv
  exact ⟨by omega, fun h => absurd h (by omega), by omega, fun n hn => h4 n (by omega)⟩

/-- The block of every lane. -/
theorem uni_lanes_spec {K N : Usize} (randomness : Std.Array (Std.Array Std.U8 N) K)
    (strs : ℕ → List Std.U8) (T0 : ℕ)
    (hrand : ∀ k < K.val, ∀ j < N.val, (randomness[k]!)[j]! = (strs k)[3 * T0 + j]!)
    (sc : Std.Array Usize K) (out : Std.Array (Std.Array Std.I16 272#usize) K)
    (hinv : ∀ k < K.val, LaneInv (strs k) T0 (sc[k]!).val (out[k]!)) :
    sampling.sample_from_uniform_distribution_next_loop0 portableOps ⟨0#usize, K⟩ randomness sc out
      ⦃ p => ∀ k < K.val, LaneInv (strs k) (T0 + 8 * (N.val / 24)) (p.1[k]!).val (p.2[k]!) ⦄ := by
  unfold sampling.sample_from_uniform_distribution_next_loop0
  refine range_loop_spec _ K (fun i st => (∀ k < i, LaneInv (strs k) (T0 + 8 * (N.val / 24)) (st.1[k]!).val (st.2[k]!)) ∧
    ∀ k, i ≤ k → k < K.val → st.1[k]! = sc[k]! ∧ st.2[k]! = out[k]!) _ ?_ ?_ 0#usize (sc, out) (by simp)
    ⟨fun k hk => absurd hk (by simp), fun k _ _ => ⟨rfl, rfl⟩⟩
  · rintro i ⟨sc1, out1⟩ hi ⟨hdone, hrest⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    simp only [sampling.sample_from_uniform_distribution_next_loop0.body, hn, bind_ok]
    step as ⟨e, he⟩
    have he' : e.val = N.val / 24 := by rw [he]
    obtain ⟨hs, ho⟩ := hrest i.val le_rfl hi
    have hl := hinv i.val hi
    rw [← hs, ← ho] at hl
    step with uni_lane_spec randomness i hi (strs i.val) T0 (hrand i.val hi) e (by rw [he']; omega)
      sc1 out1 hl as ⟨sc2, out2, hk, hlane⟩
    refine ⟨i', (sc2, out2), hi', fun k hk' => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · by_cases hki : k = i.val
      · subst hki; rw [← he']; exact hlane
      · rw [(hk k hki).1, (hk k hki).2]; exact hdone k (by omega)
    · rw [(hk k (by omega)).1, (hk k (by omega)).2]; exact hrest k (by omega) hk2
  · rintro i ⟨sc1, out1⟩ hi ⟨hdone, -⟩
    have hb : sampling.sample_from_uniform_distribution_next_loop0.body portableOps randomness
        ⟨i, K⟩ sc1 out1 = ok (done (sc1, out1)) := by
      simp [sampling.sample_from_uniform_distribution_next_loop0.body,
        Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hdone⟩

/-- The second loop caps the counts at 256 and says whether every lane has 256. -/
theorem uni_done_spec {K : Usize} (sc : Std.Array Usize K) :
    sampling.sample_from_uniform_distribution_next_loop1 ⟨0#usize, K⟩ sc true ⦃ p =>
      (∀ k < K.val, (256 ≤ (sc[k]!).val → (p.1[k]!).val = 256) ∧
        ((sc[k]!).val < 256 → p.1[k]! = sc[k]!)) ∧
      (p.2 = true ↔ ∀ k < K.val, 256 ≤ (sc[k]!).val) ⦄ := by
  unfold sampling.sample_from_uniform_distribution_next_loop1
  refine range_loop_spec _ K (fun i st =>
    (∀ k < i, (256 ≤ (sc[k]!).val → (st.1[k]!).val = 256) ∧ ((sc[k]!).val < 256 → st.1[k]! = sc[k]!)) ∧
    (∀ k, i ≤ k → st.1[k]! = sc[k]!) ∧ (st.2 = true ↔ ∀ k < i, 256 ≤ (sc[k]!).val)) _ ?_ ?_ 0#usize (sc, true)
    (by simp) ⟨fun k hk => absurd hk (by simp), fun k _ => rfl, by simp⟩
  · rintro i ⟨sc1, d⟩ hi ⟨h1, h2, h3⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    have hiK : i.val < sc1.val.length := by simpa using hi
    simp only [sampling.sample_from_uniform_distribution_next_loop1.body, hn, bind_ok]
    step as ⟨c, hcv⟩
    have hc : sc1[i.val]! = c := by rw [Array.getElem!_Nat_eq, hcv, getElem!_pos sc1.val i.val hiK]
    have hci : sc[i.val]! = c := by rw [← h2 i.val le_rfl, hc]
    by_cases hge : 256 ≤ c.val
    · have hlt : c >= constants.COEFFICIENTS_IN_RING_ELEMENT := by
        simp [constants.COEFFICIENTS_IN_RING_ELEMENT]; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨a, ha⟩
      refine ⟨i', (a, d), hi', fun k hk => ?_, fun k hk => ?_, ?_, rfl⟩
      · by_cases hki : k = i.val
        · subst hki
          rw [ha, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiK⟩, hci]
          exact ⟨fun _ => by simp [constants.COEFFICIENTS_IN_RING_ELEMENT], fun h => absurd h (by omega)⟩
        · rw [ha, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki)]; exact h1 k (by omega)
      · rw [ha, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact h2 k (by omega)
      · rw [h3]
        constructor
        · intro h k hk
          by_cases hki : k = i.val
          · rw [hki, hci]; exact hge
          · exact h k (by omega)
        · intro h k hk; exact h k (by omega)
    · have hlt : ¬ c >= constants.COEFFICIENTS_IN_RING_ELEMENT := by
        simp [constants.COEFFICIENTS_IN_RING_ELEMENT]; scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨i', (sc1, false), hi', fun k hk => ?_, fun k hk => h2 k (by omega), ?_, rfl⟩
      · by_cases hki : k = i.val
        · subst hki; rw [hc, hci]; exact ⟨fun h => absurd h hge, fun _ => rfl⟩
        · exact h1 k (by omega)
      · simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨i.val, by omega, by rw [hci]; exact hge⟩
  · rintro i ⟨sc1, d⟩ hi ⟨h1, h2, h3⟩
    have hb : sampling.sample_from_uniform_distribution_next_loop1.body ⟨i, K⟩ sc1 d = ok (done (sc1, d)) := by
      simp [sampling.sample_from_uniform_distribution_next_loop1.body,
        Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, h1, h3⟩

/-- **`sample_from_uniform_distribution_next`** takes the numbers of the next `N / 3` triples into
every lane that has fewer than 256, and says whether every lane has 256. -/
theorem sample_from_uniform_distribution_next_spec {K N : Usize}
    (randomness : Std.Array (Std.Array Std.U8 N) K) (strs : ℕ → List Std.U8) (T0 : ℕ)
    (hrand : ∀ k < K.val, ∀ j < N.val, (randomness[k]!)[j]! = (strs k)[3 * T0 + j]!)
    (sc : Std.Array Usize K) (out : Std.Array (Std.Array Std.I16 272#usize) K)
    (hinv : ∀ k < K.val, LaneInv (strs k) T0 (sc[k]!).val (out[k]!)) :
    sampling.sample_from_uniform_distribution_next portableOps randomness sc out ⦃ p =>
      (∀ k < K.val, LaneInv (strs k) (T0 + 8 * (N.val / 24)) (p.2.1[k]!).val (p.2.2[k]!)) ∧
      (p.1 = true ↔ ∀ k < K.val, 256 ≤ (p.2.1[k]!).val) ⦄ := by
  unfold sampling.sample_from_uniform_distribution_next
  step with uni_lanes_spec randomness strs T0 hrand sc out hinv as ⟨sc1, out1, h1⟩
  step with uni_done_spec sc1 as ⟨sc2, d, h2, h3⟩
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases hc : 256 ≤ (sc1[k]!).val
    · have e := (h2 k hk).1 hc
      have := laneInv_cap _ _ _ _ (h1 k hk) hc
      rwa [← e] at this
    · rw [(h2 k hk).2 (by omega)]; exact h1 k hk
  · rw [h3]
    constructor
    · intro h k hk; rw [(h2 k hk).1 (h k hk)]
    · intro h k hk
      by_contra hc
      have := h k hk
      rw [(h2 k hk).2 (by omega)] at this
      omega

end Bridge.MlKem
