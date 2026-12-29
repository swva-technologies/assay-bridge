module

public import Bridge.MlDsa.SigEncoding
public import Bridge.Refine.Chunks

/-!
# Rejection sampling in `libcrux-ml-dsa`

The crate samples the matrix `Â` by rejection: it reads SHAKE128 output three bytes at a time,
keeps the 23-bit numbers below `q`, and stops once a polynomial has 256 of them. It works on chunks
of 24 bytes and keeps whatever a chunk gives, so a lane may hold up to 263 numbers; the first 256
are the model's. The specifications here describe the numbers that the first `n` groups of three
bytes give (`accD`), and a lane's state after each chunk and block (`LaneD`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine Bridge.Keccak


/-- A byte cast to `i32` keeps its bits. -/
theorem hcast_u8_i32_toNat (b : Std.U8) : (UScalar.hcast .I32 b).bv.toNat = b.val := by
  rw [UScalar.hcast_bv_eq, BitVec.toNat_setWidth]
  have := b.hBounds
  exact Nat.mod_eq_of_lt (by simp at this ⊢; omega)

/-- An `i32` whose bits are a small number is that number. -/
theorem i32_val_of_toNat (x : Std.I32) (n : ℕ) (h : x.bv.toNat = n) (hn : n < 2 ^ 31) : x.val = n
    := by
  show x.bv.toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega), h]

/-- The candidate that three bytes give: 23 bits, little-endian (`CoeffFromThreeBytes`). -/
theorem rej_coeff (b0 b1 b2 : Std.U8) (x0 x1 x2 i7 i8 i9 i10 c : Std.I32)
    (hx0 : x0 = UScalar.hcast .I32 b0) (hx1 : x1 = UScalar.hcast .I32 b1)
    (hx2 : x2 = UScalar.hcast .I32 b2) (h7 : i7.bv = x2.bv <<< 16) (h8 : i8.bv = x1.bv <<< 8)
    (h9 : i9.bv = i7.bv ||| i8.bv) (h10 : i10.bv = i9.bv ||| x0.bv)
    (hc : c.bv = i10.bv &&& 8388607#32) :
    c.val = (b0.val + 256 * b1.val + 65536 * (b2.val % 128) : ℕ) := by
  have hb0 : b0.val < 2 ^ 8 := by have := b0.hBounds; simpa using this
  have hb1 : b1.val < 2 ^ 8 := by have := b1.hBounds; simpa using this
  have hb2 : b2.val < 2 ^ 8 := by have := b2.hBounds; simpa using this
  have e7 : i7.bv.toNat = 2 ^ 16 * b2.val := by
    rw [h7, BitVec.toNat_shiftLeft, hx2, hcast_u8_i32_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; ring
  have e8 : i8.bv.toNat = 2 ^ 8 * b1.val := by
    rw [h8, BitVec.toNat_shiftLeft, hx1, hcast_u8_i32_toNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]; ring
  have e9 : i9.bv.toNat = 2 ^ 8 * (b1.val + 2 ^ 8 * b2.val) := by
    rw [h9, BitVec.toNat_or, e7, e8,
      show 2 ^ 16 * b2.val = (2 ^ 8 * b2.val) <<< 8 by rw [Nat.shiftLeft_eq]; ring,
      show 2 ^ 8 * b1.val = b1.val <<< 8 by rw [Nat.shiftLeft_eq]; ring,
      ← Nat.shiftLeft_or_distrib, ← Nat.two_pow_add_eq_or_of_lt hb1, Nat.shiftLeft_eq]
    ring
  have e10 : i10.bv.toNat = b0.val + 2 ^ 8 * (b1.val + 2 ^ 8 * b2.val) := by
    rw [h10, BitVec.toNat_or, e9, hx0, hcast_u8_i32_toNat, ← Nat.two_pow_add_eq_or_of_lt hb0]
    ring
  apply i32_val_of_toNat _ _ _ (by omega)
  rw [hc, BitVec.toNat_and, e10, show (8388607#32).toNat = 2 ^ 23 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The number that group `t` of three bytes gives: 23 bits, little-endian. -/
def coeff3 (b : List Std.U8) (t : ℕ) : ℕ :=
  b[3 * t]!.val + 256 * b[3 * t + 1]!.val + 65536 * (b[3 * t + 2]!.val % 128)

/-- The coefficient group `t` gives, if it is below `q` (FIPS 204, Algorithm 14). -/
def candD (b : List Std.U8) (t : ℕ) : List ℕ := if coeff3 b t < 8380417 then [coeff3 b t] else []

/-- The coefficients that the first `n` groups give. -/
def accD (b : List Std.U8) (n : ℕ) : List ℕ := (List.range n).flatMap (candD b)

theorem accD_succ (b : List Std.U8) (n : ℕ) : accD b (n + 1) = accD b n ++ candD b n := by
  simp [accD, List.range_succ, List.flatMap_append]

theorem length_accD_le (b : List Std.U8) (n : ℕ) : (accD b n).length ≤ n := by
  induction n with
  | zero => simp [accD]
  | succ n ih => rw [accD_succ, List.length_append]; unfold candD; split <;> simp <;> omega

theorem getElem!_append_left_nat (l c : List ℕ) (n : ℕ) (h : n < l.length) :
    (l ++ c)[n]! = l[n]! := by
  rw [getElem!_pos (l ++ c) n (by simp; omega), getElem!_pos l n h, List.getElem_append_left]

theorem getElem!_append_length (l : List ℕ) (x : ℕ) : (l ++ [x])[l.length]! = x := by
  rw [getElem!_pos (l ++ [x]) l.length (by simp)]; simp

/-- **Rejection sampling on one run of bytes**: the coefficients below `q`, in order. -/
theorem portable_rej_spec (rnd : Slice Std.U8) (out : Slice Std.I32)
    (hout : rnd.length / 3 ≤ out.length) :
    simd.portable.sample.rejection_sample_less_than_field_modulus rnd out ⦃ r =>
      r.1.val = (accD rnd.val (rnd.length / 3)).length ∧ r.2.length = out.length ∧
      (∀ n < r.1.val, (r.2.val[n]!).val = ((accD rnd.val (rnd.length / 3))[n]! : ℕ)) ∧
      ∀ n, r.1.val ≤ n → r.2.val[n]! = out.val[n]! ⦄ := by
  unfold simd.portable.sample.rejection_sample_less_than_field_modulus
    simd.portable.sample.rejection_sample_less_than_field_modulus_loop
  step as ⟨G, hG⟩
  have hGv : G.val = rnd.length / 3 := by rw [hG]; simp [Slice.length]
  refine Bridge.Refine.range_loop_spec _ G (fun i (st : Slice Std.I32 × Usize) =>
    st.2.val = (accD rnd.val i).length ∧ st.1.length = out.length ∧
    (∀ n < st.2.val, (st.1.val[n]!).val = ((accD rnd.val i)[n]! : ℕ)) ∧
    ∀ n, st.2.val ≤ n → st.1.val[n]! = out.val[n]!) _ ?_ ?_ 0#usize (out, 0#usize) (by simp)
    ⟨by simp [accD], rfl, fun n hn => absurd hn (by simp), fun _ _ => rfl⟩
  · rintro i ⟨o, c⟩ hi ⟨hc, hol, hpre, hrest⟩
    dsimp only at hc hol hpre hrest
    simp only [simd.portable.sample.rejection_sample_less_than_field_modulus_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i G hi
    simp only [hn, bind_ok]
    have hiG : i.val < rnd.length / 3 := by rw [← hGv]; exact hi
    have h3 : 3 * i.val + 2 < rnd.val.length := by simp only [Slice.length] at hiG; omega
    have hcl : c.val ≤ i.val := by rw [hc]; exact length_accD_le _ _
    step as ⟨i1, hi1⟩
    step as ⟨y0, hy0⟩
    step as ⟨x0, hx0⟩
    step as ⟨i3, hi3⟩
    step as ⟨y1, hy1⟩
    step as ⟨x1, hx1⟩
    step as ⟨i5, hi5⟩
    step as ⟨y2, hy2⟩
    step as ⟨x2, hx2⟩
    step as ⟨i7, _, hi7⟩
    step as ⟨i8, _, hi8⟩
    step as ⟨i9, _, hi9⟩
    step as ⟨i10, _, hi10⟩
    step as ⟨cf, _, hcf⟩
    have hcv : cf.val = coeff3 rnd.val i.val := by
      rw [rej_coeff y0 y1 y2 x0 x1 x2 i7 i8 i9 i10 cf hx0 hx1 hx2 hi7 hi8 hi9 hi10 hcf, coeff3]
      have e0 : rnd.val[3 * i.val]! = y0 := by
        rw [hy0, getElem!_pos rnd.val _ (by omega)]; congr 1; rw [hi1]; ring
      have e1 : rnd.val[3 * i.val + 1]! = y1 := by
        rw [hy1, getElem!_pos rnd.val _ (by omega)]; congr 1; rw [hi3, hi1]; ring
      have e2 : rnd.val[3 * i.val + 2]! = y2 := by
        rw [hy2, getElem!_pos rnd.val _ (by omega)]; congr 1; rw [hi5, hi1]; ring
      rw [e0, e1, e2]
    by_cases hlt : cf < constants.FIELD_MODULUS
    · have hlt' : coeff3 rnd.val i.val < 8380417 := by
        have : cf.val < 8380417 := by
          have := hlt; simp only [constants.FIELD_MODULUS] at this; scalar_tac
        rw [hcv] at this; exact_mod_cast this
      simp only [hlt, ↓reduceIte]
      step as ⟨o2, ho2⟩
      step as ⟨c2, hc2⟩
      have hacc : accD rnd.val (i.val + 1) = accD rnd.val i.val ++ [coeff3 rnd.val i.val] := by
        rw [accD_succ, candD, ite_eq_left hlt']
      refine ⟨i', _, hi', ?_, ?_, fun n hn => ?_, fun n hn => ?_, rfl⟩
      · rw [hc2, hacc, List.length_append, hc]; rfl
      · simp [ho2, hol]
      · rw [hc2] at hn
        rw [ho2, hacc, ← Slice.getElem!_Nat_eq]
        have hcG : c.val < o.length := by rw [hol]; omega
        by_cases hnc : n = c.val
        · rw [hnc, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hcG⟩, hcv, hc, getElem!_append_length]
        · rw [Slice.getElem!_Nat_set_ne _ _ _ _
              (by omega), Slice.getElem!_Nat_eq, hpre n (by omega),
            getElem!_append_left_nat _ _ _ (by rw [← hc]; omega)]
      · rw [hc2] at hn
        rw [ho2, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Slice.getElem!_Nat_eq]
        exact hrest n (by omega)
    · have hge : ¬ coeff3 rnd.val i.val < 8380417 := by
        intro h; apply hlt; simp only [constants.FIELD_MODULUS]
        have : cf.val < 8380417 := by rw [hcv]; exact_mod_cast h
        scalar_tac
      simp only [hlt, ↓reduceIte]
      rw [WP.spec_ok]
      have hacc : accD rnd.val (i.val + 1) = accD rnd.val i.val := by
        rw [accD_succ, candD, ite_eq_right hge, List.append_nil]
      refine ⟨i', _, hi', ?_, hol, fun n hn => ?_, hrest, rfl⟩
      · rw [hacc]; exact hc
      · rw [hacc]; exact hpre n hn
  · rintro i ⟨o, c⟩ hi hinv
    simp only [simd.portable.sample.rejection_sample_less_than_field_modulus_loop.body]
    rw [Bridge.Refine.next_of_not_lt i G (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (c, o))) _
    rw [WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [← hGv]
    exact hinv

/-- A loop over the chunks of `chunks_exact`, without enumeration. -/
theorem chunksExact_loop_spec {T σ β : Type}
    (body : core.slice.iter.ChunksExact T × σ →
      Result (ControlFlow (core.slice.iter.ChunksExact T × σ) β))
    (cs : List (Slice T)) (rem : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : ℕ) (st : σ), j < cs.length → Inv j st →
      body (⟨cs.drop j, rem⟩, st) ⦃ r => ∃ st', Inv (j + 1) st' ∧
        r = ControlFlow.cont (⟨cs.drop (j + 1), rem⟩, st') ⦄)
    (hdone : ∀ st : σ, Inv cs.length st →
      body (⟨[], rem⟩, st) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (⟨cs, rem⟩, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => x.1.chunks.length)
    (fun x => ∃ j ≤ cs.length, x.1 = ⟨cs.drop j, rem⟩ ∧ Inv j x.2)
  · rintro ⟨it, st⟩ ⟨j, hj, hit, hinv⟩
    dsimp only at hit hinv ⊢
    subst hit
    by_cases h : j < cs.length
    · apply WP.spec_mono (hstep j st h hinv)
      rintro r ⟨st', hs', rfl⟩
      exact ⟨⟨j + 1, by omega, rfl, hs'⟩, by simp; omega⟩
    · have he : j = cs.length := by omega
      subst he
      rw [List.drop_length]
      apply WP.spec_mono (hdone st hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨0, by omega, by simp, h0⟩

/-- The next chunk of `chunks_exact`. -/
theorem chunksExact_next_spec {T : Type} (cs : List (Slice T)) (rem : Slice T) (j : ℕ)
    (hj : j < cs.length) :
    core.slice.iter.IteratorChunksExact.next ⟨cs.drop j, rem⟩ ⦃ o it =>
      o = some cs[j] ∧ it = ⟨cs.drop (j + 1), rem⟩ ⦄ := by
  rw [List.drop_eq_getElem_cons hj]
  simp only [core.slice.iter.IteratorChunksExact.next]
  rw [WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- Indexing an array from `c` on, mutably. -/
theorem array_index_mut_from_spec {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (c :
    Usize)
    (hc : c.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a { start := c } ⦃ p =>
      p.1.val = a.val.drop c.val ∧ ∀ s : Slice T, (p.2 s).val = a.val.setSlice! c.val s.val ⦄ := by
  have hN : N.val ≤ Usize.max := by scalar_tac
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
  rw [ite_eq_left (show c ≤ a.to_slice.length by simp [Slice.length] at *; scalar_tac)]
  rw [bind_tc_ok]
  rw [WP.spec_ok]
  refine ⟨by simp, fun s => ?_⟩
  rw [Array.from_slice_val _ _ (by simp)]
  simp

/-- A lane with `c` numbers holds the numbers below `q` of the first `T` groups of `str`, or 256
or more of them once there are that many. -/
def LaneD (str : List Std.U8) (T c : ℕ) (o : Std.Array Std.I32 263#usize) : Prop :=
  c ≤ (accD str T).length ∧ (c < 256 → c = (accD str T).length) ∧ c ≤ 263 ∧
    ∀ n < c, (o.val[n]!).val = (((accD str T)[n]! : ℕ) : ℤ)

/-- The groups from `T` on. -/
theorem accD_add (b : List Std.U8) (T m : ℕ) :
    accD b (T + m) = accD b T ++ (List.range' T m).flatMap (candD b) := by
  simp [accD, List.range_add, List.flatMap_append, List.range'_eq_map_range]

/-- More groups keep the numbers found so far. -/
theorem accD_prefix (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') (n : ℕ)
    (hn : n < (accD b T).length) : (accD b T')[n]! = (accD b T)[n]! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [accD_add, getElem!_append_left_nat _ _ _ hn]

/-- More groups give at least as many numbers. -/
theorem length_accD_mono (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') :
    (accD b T).length ≤ (accD b T').length := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [accD_add, List.length_append]; omega

/-- The groups of a chunk of 24 bytes at group `T` of `str`. -/
theorem accD_chunk (str ch : List Std.U8) (T : ℕ)
    (hch : ∀ j < 24, ch[j]! = str[3 * T + j]!) :
    accD str (T + 8) = accD str T ++ accD ch 8 := by
  rw [accD_add, accD, List.range'_eq_map_range, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun t ht => ?_
  have ht : t < 8 := List.mem_range.mp ht
  have g : ∀ j < 3, ch[3 * t + j]! = str[3 * (T + t) + j]! := by
    intro j hj
    rw [hch _ (by omega)]
    congr 1; ring
  have e : coeff3 ch t = coeff3 str (T + t) := by
    unfold coeff3
    rw [show 3 * t = 3 * t + 0 by rfl, g 0 (by omega), g 1 (by omega), g 2 (by omega)]
    rfl
  simp only [candD, e]

/-- A lane with 256 numbers or more keeps them. -/
theorem laneD_keep (str : List Std.U8) (T T' c : ℕ) (o : Std.Array Std.I32 263#usize) (h : T ≤ T')
    (hinv : LaneD str T c o) (hc : 256 ≤ c) : LaneD str T' c o := by
  obtain ⟨h1, -, h3, h4⟩ := hinv
  have := length_accD_mono str h
  exact ⟨by omega, fun h => absurd h (by omega), h3,
    fun n hn => by rw [h4 n hn, accD_prefix str h n (by omega)]⟩

theorem getElem!_append_right_nat (l c : List ℕ) (n : ℕ) (h : l.length ≤ n) :
    (l ++ c)[n]! = c[n - l.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- A lane with fewer than 256 numbers takes all the numbers of the next chunk. -/
theorem laneD_take (str ch : List Std.U8) (T c : ℕ) (o : Std.Array Std.I32 263#usize)
    (hch : ∀ j < 24, ch[j]! = str[3 * T + j]!)
    (hinv : LaneD str T c o) (hc : c < 256) (cnt : ℕ) (hcnt : cnt = (accD ch 8).length)
    (s2 : List Std.I32)
    (hv : ∀ n < cnt, (s2[n]!).val = (((accD ch 8)[n]! : ℕ) : ℤ)) (o' : Std.Array Std.I32 263#usize)
    (ho' : o'.val = o.val.setSlice! c s2) (hs2 : c + s2.length ≤ 263) (hcs : cnt ≤ s2.length) :
    LaneD str (T + 8) (c + cnt) o' := by
  obtain ⟨h1, h2, -, h4⟩ := hinv
  have hc' := h2 hc
  have hl8 := length_accD_le ch 8
  unfold LaneD
  rw [accD_chunk str ch T hch]
  refine ⟨by simp; omega, fun _ => by simp; omega, by omega, fun n hn => ?_⟩
  have hol : o.val.length = 263 := by simp
  rw [ho', setSlice!_getElem! _ _ _ _ (by omega)]
  by_cases hnc : n < c
  · rw [ite_eq_right (by omega), h4 n hnc, getElem!_append_left_nat _ _ _ (by omega)]
  · rw [ite_eq_left
        ⟨by omega, by omega⟩, hv _ (by omega), getElem!_append_right_nat _ _ _ (by omega),
      ← hc']

/-- **Rejection sampling on one block** for a lane with fewer than 256 numbers: the lane takes the
numbers of each chunk of 24 bytes until it has 256, and says whether it has. -/
theorem rej_block_spec (randomness : Slice Std.U8) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < randomness.length, randomness.val[j]! = str[3 * T0 + j]!) (c : Usize)
    (out : Std.Array Std.I32 263#usize) (hinv : LaneD str T0 c.val out) (hc : c.val < 256) :
    sample.rejection_sample_less_than_field_modulus portableOps randomness c out ⦃ r =>
      (r.1 = true ↔ 256 ≤ r.2.1.val) ∧ LaneD str (T0 + 8 * (randomness.length / 24)) r.2.1.val
          r.2.2 ⦄ := by
  unfold sample.rejection_sample_less_than_field_modulus
    sample.rejection_sample_less_than_field_modulus_loop
  step with chunks_exact_spec randomness 24#usize (by simp) as ⟨ce, hcel, hcev⟩
  obtain ⟨cs, rem⟩ := ce
  dsimp only at hcel hcev
  refine chunksExact_loop_spec _ cs rem (fun j (st : Usize × Std.Array Std.I32 263#usize × Bool) =>
    (st.2.2 = true ↔ 256 ≤ st.1.val) ∧ LaneD str (T0 + 8 * j) st.1.val st.2.1) _ ?_ ?_ _
    ⟨by simp; omega, by simpa using hinv⟩
  · rintro j ⟨c1, o1, d1⟩ hj ⟨hd, hl⟩
    dsimp only at hd hl ⊢
    show WP.spec (sample.rejection_sample_less_than_field_modulus_loop.body portableOps
      ⟨cs.drop j, rem⟩ c1 o1 d1) _
    unfold sample.rejection_sample_less_than_field_modulus_loop.body
    step with chunksExact_next_spec cs rem j hj as ⟨o, it, ho, hit⟩
    subst ho hit
    simp only
    have hjl : 24 * j + 24 ≤ randomness.val.length := by
      have := hj; rw [hcel] at this; simp only [Slice.length] at this; omega
    have hchl : cs[j].length = 24 := by
      rw [← getElem!_pos cs j hj]; simp only [Slice.length]; rw [hcev j hj]; simp; omega
    have hch : ∀ k < 24, cs[j].val[k]! = str[3 * (T0 + 8 * j) + k]! := by
      intro k hk
      rw [← getElem!_pos cs j hj, hcev j hj, List.getElem!_take_of_lt _ _ _ hk, List.getElem!_drop,
        hrand _ (by simp only [Slice.length]; omega)]
      congr 1; ring
    by_cases hd1 : d1 = true
    · simp only [hd1, ↓reduceIte]
      rw [WP.spec_ok]
      refine ⟨(c1, o1, true), ?_, ?_, rfl⟩
      · simp only [true_iff]; exact hd.mp hd1
      · exact laneD_keep _ _ _ _ _ (by omega) hl (hd.mp hd1)
    · have hc1 : c1.val < 256 := by
        by_contra h; exact hd1 (hd.mpr (by omega))
      simp only [hd1, Bool.false_eq_true, ↓reduceIte]
      step with array_index_mut_from_spec o1 c1 (by simp; omega) as ⟨s, back, hs, hback⟩
      simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.rejection_sample_less_than_field_modulus]
      have hsl : cs[j].length / 3 ≤ s.length := by
        simp only [Slice.length] at hchl ⊢; rw [hs]; simp; omega
      step with portable_rej_spec cs[j] s hsl as ⟨cnt, s1, hcnt, hs1l, hs1v, _⟩
      have hcnt8 : cnt.val ≤ 8 := by
        rw [hcnt]; refine le_trans (length_accD_le _ _) ?_; rw [hchl]
      step as ⟨c2, hc2⟩
      have hcnt' : cnt.val = (accD cs[j].val 8).length := by rw [hcnt, hchl]
      have hl' : LaneD str (T0 + 8 * (j + 1)) c2.val (back s1) := by
        rw [hc2, show T0 + 8 * (j + 1) = T0 + 8 * j + 8 by ring]
        refine laneD_take str cs[j].val _ c1.val o1 hch hl hc1 cnt.val hcnt' s1.val
          (fun n hn => ?_) (back s1) (hback s1) ?_ ?_
        · rw [hs1v n hn, hchl]
        · simp only [Slice.length] at hs1l; rw [hs1l, hs]; simp; omega
        · simp only [Slice.length] at hs1l; rw [hs1l, hs]; simp; omega
      by_cases h256 : c2 ≥ constants.COEFFICIENTS_IN_RING_ELEMENT
      · simp only [h256, ↓reduceIte]
        rw [WP.spec_ok]
        refine ⟨(c2, back s1, true), ?_, hl', rfl⟩
        simp only [constants.COEFFICIENTS_IN_RING_ELEMENT] at h256
        simp; scalar_tac
      · simp only [h256, ↓reduceIte]
        rw [WP.spec_ok]
        refine ⟨(c2, back s1, false), ?_, hl', rfl⟩
        simp only [constants.COEFFICIENTS_IN_RING_ELEMENT] at h256
        simp only [Bool.false_eq_true, false_iff]; scalar_tac
  · rintro ⟨c1, o1, d1⟩ ⟨hd, hl⟩
    show WP.spec (sample.rejection_sample_less_than_field_modulus_loop.body portableOps
      ⟨[], rem⟩ c1 o1 d1) _
    have hb : sample.rejection_sample_less_than_field_modulus_loop.body portableOps
        ⟨[], rem⟩ c1 o1 d1 = ok (done (d1, c1, o1)) := by
      simp [sample.rejection_sample_less_than_field_modulus_loop.body,
        core.slice.iter.IteratorChunksExact.next]
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, hd, ?_⟩
    rw [hcel] at hl
    simpa [Slice.length] using hl

/-- A lane's count and flag: the flag says whether it has 256 numbers. -/
def LaneSt (str : List Std.U8) (T : ℕ) (s : Usize) (d : Bool) (o : Std.Array Std.I32 263#usize) :
    Prop :=
  (d = true ↔ 256 ≤ s.val) ∧ LaneD str T s.val o

/-- One block of 168 bytes for lane `l` of the scratch rows. -/
theorem lane_block_spec {β : Type} (buf : Slice (Std.Array Std.I32 263#usize)) (l : Usize)
    (hl : l.val < buf.length) (blk : Std.Array Std.U8 168#usize) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 168, blk.val[j]! = str[3 * T0 + j]!) (s : Usize)
    (hinv : LaneD str T0 s.val (buf.val[l.val]!)) (hs : s.val < 256) (R : β) :
    (do
      let sl ← lift (Std.Array.to_slice blk)
      let (a1, index_mut_back) ← Slice.index_mut_usize buf l
      let (d2, s2, a2) ← sample.rejection_sample_less_than_field_modulus portableOps sl s a1
      let s1 := index_mut_back a2
      ok (s1, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ x.1.length = buf.length ∧ (∀ k, k ≠ l.val → x.1.val[k]! = buf.val[k]!) ∧
        LaneSt str (T0 + 56) x.2.1 x.2.2.1 (x.1.val[l.val]!) ⦄ := by
  step as ⟨sl, hsl⟩
  step as ⟨a1, back, ha1, hback⟩
  have ha1' : a1 = buf.val[l.val]! := by rw [ha1, getElem!_pos buf.val l.val (by simpa using hl)]
  rw [← ha1'] at hinv
  step with rej_block_spec sl str T0 (fun j hj => by
      rw [hsl]; simp only [Slice.length, hsl] at hj; simp only [Std.Array.val_to_slice]
      exact hrand j (by simpa using hj)) s a1 hinv hs
    as ⟨d2, s2, a2, hd2, hl2⟩
  have : sl.length / 24 = 7 := by simp [Slice.length, hsl]
  rw [this] at hl2
  have e : (back a2).val[l.val]! = a2 := by
    rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hl⟩]
  have hfin : LaneSt str (T0 + 56) s2 d2 ((back a2).val[l.val]!) := by rw [e]; exact ⟨hd2, hl2⟩
  have hne : ∀ k, k ≠ l.val → (back a2).val[k]! = buf.val[k]! := fun k hk => by
    rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hk),
      Slice.getElem!_Nat_eq]
  have hlen : (back a2).length = buf.length := by rw [hback]; simp
  exact ⟨hlen, hne, hfin⟩

/-- Four blocks of 168 bytes. -/
abbrev Blocks4 := Std.Array Std.U8 168#usize × Std.Array Std.U8 168#usize ×
  Std.Array Std.U8 168#usize × Std.Array Std.U8 168#usize

/-- Block `l` of four. -/
def blockAt (R : Blocks4) : ℕ → Std.Array Std.U8 168#usize
  | 0 => R.1
  | 1 => R.2.1
  | 2 => R.2.2.1
  | _ => R.2.2.2

/-- A lane that is done keeps its state for one more block. -/
theorem laneSt_keep (str : List Std.U8) (T T' : ℕ) (h : T ≤ T') (s : Usize)
    (o : Std.Array Std.I32 263#usize) (hst : LaneSt str T s true o) : LaneSt str T' s true o :=
  ⟨hst.1, laneD_keep str T T' s.val o h hst.2 (hst.1.mp rfl)⟩

/-- Lane 0 of one round of the four-lane sampler. -/
theorem lane0_round_spec (buf : Slice (Std.Array Std.I32 263#usize)) (h4 : buf.length = 4)
    (R : Blocks4) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 168, (blockAt R 0).val[j]! = str[3 * T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSt str T0 s d (buf.val[0]!)) :
    (if d then ok (buf, s, d, R) else do
      let (a, _, _, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize buf 0#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_field_modulus portableOps sl s a1
      let s1 := index_mut_back a2
      ok (s1, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ x.1.length = 4 ∧ (∀ k, k ≠ 0 → x.1.val[k]! = buf.val[k]!) ∧
        LaneSt str (T0 + 56) x.2.1 x.2.2.1 (x.1.val[0]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, h4, fun _ _ => rfl, laneSt_keep str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    apply WP.spec_mono (lane_block_spec buf 0#usize
        (by simp only [h4]; simp) _ str T0 hrand s hst.2 hs
      (b0, b1, b2, b3))
    rintro x ⟨hx, hl, hk, hx'⟩
    exact ⟨hx, by rw [hl, h4], hk, hx'⟩

/-- Lane 1 of one round of the four-lane sampler. -/
theorem lane1_round_spec (buf : Slice (Std.Array Std.I32 263#usize)) (h4 : buf.length = 4)
    (R : Blocks4) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 168, (blockAt R 1).val[j]! = str[3 * T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSt str T0 s d (buf.val[1]!)) :
    (if d then ok (buf, s, d, R) else do
      let (_, a, _, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize buf 1#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_field_modulus portableOps sl s a1
      let s1 := index_mut_back a2
      ok (s1, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ x.1.length = 4 ∧ (∀ k, k ≠ 1 → x.1.val[k]! = buf.val[k]!) ∧
        LaneSt str (T0 + 56) x.2.1 x.2.2.1 (x.1.val[1]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, h4, fun _ _ => rfl, laneSt_keep str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    apply WP.spec_mono (lane_block_spec buf 1#usize
        (by simp only [h4]; simp) _ str T0 hrand s hst.2 hs
      (b0, b1, b2, b3))
    rintro x ⟨hx, hl, hk, hx'⟩
    exact ⟨hx, by rw [hl, h4], hk, hx'⟩

/-- Lane 2 of one round of the four-lane sampler. -/
theorem lane2_round_spec (buf : Slice (Std.Array Std.I32 263#usize)) (h4 : buf.length = 4)
    (R : Blocks4) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 168, (blockAt R 2).val[j]! = str[3 * T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSt str T0 s d (buf.val[2]!)) :
    (if d then ok (buf, s, d, R) else do
      let (_, _, a, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize buf 2#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_field_modulus portableOps sl s a1
      let s1 := index_mut_back a2
      ok (s1, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ x.1.length = 4 ∧ (∀ k, k ≠ 2 → x.1.val[k]! = buf.val[k]!) ∧
        LaneSt str (T0 + 56) x.2.1 x.2.2.1 (x.1.val[2]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, h4, fun _ _ => rfl, laneSt_keep str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    apply WP.spec_mono (lane_block_spec buf 2#usize
        (by simp only [h4]; simp) _ str T0 hrand s hst.2 hs
      (b0, b1, b2, b3))
    rintro x ⟨hx, hl, hk, hx'⟩
    exact ⟨hx, by rw [hl, h4], hk, hx'⟩

/-- Lane 3 of one round of the four-lane sampler. -/
theorem lane3_round_spec (buf : Slice (Std.Array Std.I32 263#usize)) (h4 : buf.length = 4)
    (R : Blocks4) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 168, (blockAt R 3).val[j]! = str[3 * T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSt str T0 s d (buf.val[3]!)) :
    (if d then ok (buf, s, d, R) else do
      let (_, _, _, a) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize buf 3#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_field_modulus portableOps sl s a1
      let s1 := index_mut_back a2
      ok (s1, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ x.1.length = 4 ∧ (∀ k, k ≠ 3 → x.1.val[k]! = buf.val[k]!) ∧
        LaneSt str (T0 + 56) x.2.1 x.2.2.1 (x.1.val[3]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, h4, fun _ _ => rfl, laneSt_keep str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    apply WP.spec_mono (lane_block_spec buf 3#usize
        (by simp only [h4]; simp) _ str T0 hrand s hst.2 hs
      (b0, b1, b2, b3))
    rintro x ⟨hx, hl, hk, hx'⟩
    exact ⟨hx, by rw [hl, h4], hk, hx'⟩

/-- One round of the four-lane sampler once some lane needs more: the next block of each lane, and
the lanes that are not done sample it. -/
def fourRound (tmp_stack : Slice (Std.Array Std.I32 263#usize))
    (state : hash_functions.portable.Shake128X4) (sampled0 sampled1 sampled2 sampled3 : Usize)
    (done0 done1 done2 done3 : Bool) :
    Result (ControlFlow (Slice (Std.Array Std.I32 263#usize) × hash_functions.portable.Shake128X4 ×
      Usize × Usize × Usize × Usize × Bool × Bool × Bool × Bool)
      (Slice (Std.Array Std.I32 263#usize))) := do
  let (randomnesses, state1) ←
    hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4.squeeze_next_block
        state
  let (tmp_stack1, sampled01, done01, randomnesses1) ←
    if done0
    then ok (tmp_stack, sampled0, done0, randomnesses)
    else
      do
      let (a, _, _, _) := randomnesses
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize tmp_stack 0#usize
      let (done02, sampled02, a2) ←
        sample.rejection_sample_less_than_field_modulus
          portableOps s sampled0 a1
      let s1 := index_mut_back a2
      ok (s1, sampled02, done02, randomnesses)
  let (tmp_stack2, sampled11, done11, randomnesses2) ←
    if done1
    then ok (tmp_stack1, sampled1, done1, randomnesses1)
    else
      do
      let (_, a, _, _) := randomnesses1
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize tmp_stack1 1#usize
      let (done12, sampled12, a2) ←
        sample.rejection_sample_less_than_field_modulus
          portableOps s sampled1 a1
      let s1 := index_mut_back a2
      ok (s1, sampled12, done12, randomnesses1)
  let (tmp_stack3, sampled21, done21, randomnesses3) ←
    if done2
    then ok (tmp_stack2, sampled2, done2, randomnesses2)
    else
      do
      let (_, _, a, _) := randomnesses2
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Slice.index_mut_usize tmp_stack2 2#usize
      let (done22, sampled22, a2) ←
        sample.rejection_sample_less_than_field_modulus
          portableOps s sampled2 a1
      let s1 := index_mut_back a2
      ok (s1, sampled22, done22, randomnesses2)
  if done3
  then
    ok (cont (tmp_stack3, state1, sampled01, sampled11, sampled21, sampled3,
      done01, done11, done21, done3))
  else
    let (_, _, _, a) := randomnesses3
    let s ← lift (Array.to_slice a)
    let (a1, index_mut_back) ← Slice.index_mut_usize tmp_stack3 3#usize
    let (done31, sampled31, a2) ←
      sample.rejection_sample_less_than_field_modulus
        portableOps s sampled3 a1
    let s1 := index_mut_back a2
    ok (cont (s1, state1, sampled01, sampled11, sampled21, sampled31, done01,
      done11, done21, done31))


/-- The four-lane loop's body: done once every lane is done, else one round. -/
theorem flat_loop0_body_eq (tmp_stack : Slice (Std.Array Std.I32 263#usize))
    (state : hash_functions.portable.Shake128X4) (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool) :
    sample.sample_up_to_four_ring_elements_flat_loop0.body portableOps
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 tmp_stack
          state
      s0 s1 s2 s3 d0 d1 d2 d3 =
      if d0 && d1 && d2 && d3 then ok (done tmp_stack)
      else fourRound tmp_stack state s0 s1 s2 s3 d0 d1 d2 d3 := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> rfl

/-- An entry of a run of output bytes. -/
theorem getElem!_xofBlock (A : _root_.Array UInt64) (r k n j : ℕ) (hj : j < n) :
    (xofBlock A r k n)[j]! = xofOut A r (k + j) := by
  rw [getElem!_pos _ j (by simp [xofBlock]; omega)]; simp [xofBlock]

/-- What the four-lane loop keeps after `n` rounds past the first five blocks. -/
def X4Inv (A : ℕ → _root_.Array UInt64) (strs : ℕ → List Std.U8) (n : ℕ)
    (buf : Slice (Std.Array Std.I32 263#usize)) (st : hash_functions.portable.Shake128X4)
    (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool) : Prop :=
  buf.length = 4 ∧ X4At128 st A (4 + n) ∧ LaneSt (strs 0) (280 + 56 * n) s0 d0 (buf.val[0]!) ∧
    LaneSt (strs 1) (280 + 56 * n) s1 d1 (buf.val[1]!) ∧
    LaneSt (strs 2) (280 + 56 * n) s2 d2 (buf.val[2]!) ∧
    LaneSt (strs 3) (280 + 56 * n) s3 d3 (buf.val[3]!)

/-- One round of the four-lane loop keeps the invariant one round further. -/
theorem fourRound_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < 3 * limit + 168, (strs l)[i]! = xofOut (A l) 168 i) (n : ℕ)
    (hn : 280 + 56 * n < limit) (buf : Slice (Std.Array Std.I32 263#usize))
    (st : hash_functions.portable.Shake128X4) (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool)
    (hinv : X4Inv A strs n buf st s0 s1 s2 s3 d0 d1 d2 d3) :
    fourRound buf st s0 s1 s2 s3 d0 d1 d2 d3 ⦃ r => ∃ x : Slice (Std.Array Std.I32 263#usize) ×
      hash_functions.portable.Shake128X4 × Usize × Usize × Usize × Usize × Bool × Bool × Bool ×
          Bool,
      r = cont x ∧ X4Inv A strs (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 ⦄ := by
  obtain ⟨h4, hst, hl0, hl1, hl2, hl3⟩ := hinv
  unfold fourRound
  simp only [hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4.squeeze_next_block]
  step with squeeze_next_block_spec A hA (4 + n) st hst as ⟨R, st2, hR0, hR1, hR2, hR3, hst2⟩
  have hb : ∀ l < 4, ∀ j < 168, (blockAt R l).val[j]! = (strs l)[3 * (280 + 56 * n) + j]! := by
    intro l hl j hj
    rw [hstr l hl _ (by omega)]
    interval_cases l
    · rw [show (blockAt R 0) = R.1 from rfl, hR0, getElem!_xofBlock _ _ _ _ _ hj]; congr 1; omega
    · rw [show (blockAt R 1) = R.2.1 from rfl, hR1, getElem!_xofBlock _ _ _ _ _ hj]; congr 1; omega
    · rw [show (blockAt R 2) = R.2.2.1 from rfl, hR2, getElem!_xofBlock _ _ _ _ _
          hj]; congr 1; omega
    · rw [show (blockAt R 3) = R.2.2.2 from rfl, hR3, getElem!_xofBlock _ _ _ _ _
          hj]; congr 1; omega
  step with lane0_round_spec buf h4 R (strs 0) _ (hb 0 (by omega)) s0 d0 hl0
    as ⟨t1, s01, d01, R1, hR1e, ht1, hk1, hl01⟩
  subst hR1e
  rw [← hk1 1 (by omega)] at hl1
  rw [← hk1 2 (by omega)] at hl2
  rw [← hk1 3 (by omega)] at hl3
  step with lane1_round_spec t1 ht1 R1 (strs 1) _ (hb 1 (by omega)) s1 d1 hl1
    as ⟨t2, s11, d11, R2, hR2e, ht2, hk2, hl11⟩
  subst hR2e
  rw [← hk2 0 (by omega)] at hl01
  rw [← hk2 2 (by omega)] at hl2
  rw [← hk2 3 (by omega)] at hl3
  step with lane2_round_spec t2 ht2 R2 (strs 2) _ (hb 2 (by omega)) s2 d2 hl2
    as ⟨t3, s21, d21, R3, hR3e, ht3, hk3, hl21⟩
  subst hR3e
  rw [← hk3 0 (by omega)] at hl01
  rw [← hk3 1 (by omega)] at hl11
  rw [← hk3 3 (by omega)] at hl3
  have e56 : 280 + 56 * n + 56 = 280 + 56 * (n + 1) := by ring
  rw [e56] at hl01 hl11 hl21
  cases d3 with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    refine ⟨_, rfl, ht3, hst2, hl01, hl11, hl21, ?_⟩
    rw [← e56]; exact laneSt_keep _ _ _ (by omega) _ _ hl3
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hb3 := hb 3 (by omega)
    obtain ⟨b0, b1, b2, b3⟩ := R3
    have hs : s3.val < 256 := by
      by_contra h; have := hl3.1.mpr (by omega); simp at this
    step as ⟨sl, hsl⟩
    step as ⟨a1, back, ha1, hback⟩
    have ha1' : a1 = t3.val[3]! := by rw [ha1, getElem!_pos t3.val 3
        (by simp [Slice.length] at ht3; omega)]
    have hl3' := hl3.2
    rw [← ha1'] at hl3'
    step with rej_block_spec sl (strs 3) _ (fun j hj => by
        rw [hsl]; simp only [Slice.length, hsl] at hj; simp only [Std.Array.val_to_slice]
        exact hb3 j (by simpa using hj)) s3 a1 hl3' hs
      as ⟨d31, s31, a2, hd2, hl32⟩
    have : sl.length / 24 = 7 := by simp [Slice.length, hsl]
    rw [this, show 280 + 56 * n + 8 * 7 = 280 + 56 * (n + 1) by ring] at hl32
    have hne : ∀ k, k ≠ 3 → (back a2).val[k]! = t3.val[k]! := fun k hk => by
      rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by simp; omega),
        Slice.getElem!_Nat_eq]
    have e3 : (back a2).val[3]! = a2 := by
      rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨by simp,
        by simp [Slice.length] at ht3 ⊢; omega⟩]
    refine ⟨_, rfl, by rw [hback]; simpa using ht3, hst2, ?_, ?_, ?_, ?_⟩
    · rw [hne 0 (by omega)]; exact hl01
    · rw [hne 1 (by omega)]; exact hl11
    · rw [hne 2 (by omega)]; exact hl21
    · rw [e3]; exact ⟨hd2, hl32⟩

/-- A lane that is done holds the first 256 numbers of its stream. -/
theorem laneSt_final (str : List Std.U8) (T limit : ℕ) (s : Usize) (o : Std.Array Std.I32 263#usize)
    (hst : LaneSt str T s true o) (hlim : 256 ≤ (accD str limit).length) :
    ∀ k < 256, (o.val[k]!).val = (((accD str limit)[k]! : ℕ) : ℤ) := by
  intro k hk
  obtain ⟨hd, hc1, -, -, hc4⟩ := hst
  have hge := hd.mp rfl
  rw [hc4 k (by omega)]
  rcases le_total T limit with hT | hT
  · rw [accD_prefix _ hT k (by omega)]
  · rw [accD_prefix _ hT k (by omega)]

/-- A lane that is not done has had fewer groups than the limit. -/
theorem laneSt_lt (str : List Std.U8) (T limit : ℕ) (s : Usize) (o : Std.Array Std.I32 263#usize)
    (hst : LaneSt str T s false o) (hlim : 256 ≤ (accD str limit).length) : T < limit := by
  obtain ⟨hd, -, hc2, -, -⟩ := hst
  have hs : s.val < 256 := by by_contra h; have := hd.mpr (by omega); simp at this
  have := hc2 hs
  by_contra hc
  have := length_accD_mono str (show limit ≤ T by omega)
  omega

/-- **The four-lane loop**: once every lane is done, each holds the first 256 numbers below `q` of
its stream, if each stream has 256 of them within `limit` groups. -/
theorem flat_loop0_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < 3 * limit + 168, (strs l)[i]! = xofOut (A l) 168 i)
    (hlim : ∀ l < 4, 256 ≤ (accD (strs l) limit).length) (n : ℕ)
    (buf : Slice (Std.Array Std.I32 263#usize)) (st : hash_functions.portable.Shake128X4)
    (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool)
    (h0 : X4Inv A strs n buf st s0 s1 s2 s3 d0 d1 d2 d3) :
    sample.sample_up_to_four_ring_elements_flat_loop0 portableOps
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 buf st
      s0 s1 s2 s3 d0 d1 d2 d3 ⦃ o => o.length = 4 ∧
        ∀ l < 4, ∀ k < 256, ((o.val[l]!).val[k]!).val = (((accD (strs l) limit)[k]! : ℕ) : ℤ) ⦄ :=
            by
  unfold sample.sample_up_to_four_ring_elements_flat_loop0
  refine loop_spec_counted _ (fun n x => X4Inv A strs n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2) _ limit
    ?_ n _ h0
  rintro m ⟨t, st1, c0, c1, c2, c3, e0, e1, e2, e3⟩ hinv
  dsimp only at hinv
  show WP.spec (sample.sample_up_to_four_ring_elements_flat_loop0.body portableOps
    hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 t st1
    c0 c1 c2 c3 e0 e1 e2 e3) _
  rw [flat_loop0_body_eq]
  obtain ⟨h4, hstx, hl0, hl1, hl2, hl3⟩ := hinv
  by_cases hall : (e0 && e1 && e2 && e3) = true
  · rw [ite_eq_left hall, WP.spec_ok]
    simp only [Bool.and_eq_true] at hall
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hall
    refine ⟨h4, fun l hl k hk => ?_⟩
    interval_cases l
    · exact laneSt_final _ _ _ _ _ hl0 (hlim 0 (by omega)) k hk
    · exact laneSt_final _ _ _ _ _ hl1 (hlim 1 (by omega)) k hk
    · exact laneSt_final _ _ _ _ _ hl2 (hlim 2 (by omega)) k hk
    · exact laneSt_final _ _ _ _ _ hl3 (hlim 3 (by omega)) k hk
  · rw [ite_eq_right hall]
    have hT : 280 + 56 * m < limit := by
      simp only [Bool.and_eq_true, not_and_or, Bool.not_eq_true] at hall
      rcases hall with ((h | h) | h) | h <;> subst h
      · exact laneSt_lt _ _ _ _ _ hl0 (hlim 0 (by omega))
      · exact laneSt_lt _ _ _ _ _ hl1 (hlim 1 (by omega))
      · exact laneSt_lt _ _ _ _ _ hl2 (hlim 2 (by omega))
      · exact laneSt_lt _ _ _ _ _ hl3 (hlim 3 (by omega))
    apply WP.spec_mono (fourRound_spec A hA strs limit hstr m hT t st1 c0 c1 c2 c3 e0 e1 e2 e3
      ⟨h4, hstx, hl0, hl1, hl2, hl3⟩)
    rintro r ⟨x, rfl, hx⟩
    exact ⟨hx, by omega⟩

/-- **`add_domain_separator`**: the seed, then the column and the row. -/
theorem add_domain_separator_spec (seed : Slice Std.U8) (hs : seed.length = 32) (p : Std.U8 ×
    Std.U8) :
    sample.add_domain_separator seed p ⦃ out => out.val = seed.val ++ [p.2, p.1] ⦄ := by
  obtain ⟨r, c⟩ := p
  unfold sample.add_domain_separator sample.generate_domain_separator
  step as ⟨s, back, hs0, hs1, hs2⟩
  step as ⟨s1, hs1e⟩
  step as ⟨xc, hxc⟩
  step as ⟨xr, hxr⟩
  step as ⟨xs, hxs, hxs1⟩
  step as ⟨i1, hi1e⟩
  step as ⟨out2, out2_post⟩
  step as ⟨i2, hi2, hi2b⟩
  step as ⟨i3, hi3e⟩
  step as ⟨out, out_post⟩
  have hi1 : i1 = c := by
    rw [UScalar.eq_equiv_bv_eq, hi1e, UScalar.cast_bv_eq, UScalar.bv_or, hxs1]
    simp only [hxc, hxr, UScalar.cast_bv_eq, UScalarTy.U8_numBits_eq, UScalarTy.U16_numBits_eq]
    ext i hi
    simp
  have hi3 : i3 = r := by
    rw [UScalar.eq_equiv_bv_eq, hi3e, UScalar.cast_bv_eq, hi2b]
    simp only [UScalar.bv_or, hxs1, hxc, hxr, UScalar.cast_bv_eq, UScalarTy.U8_numBits_eq,
      UScalarTy.U16_numBits_eq]
    ext i hi
    simp
    have h1 : 8 + i < 16 := by omega
    have h2 : i < 16 := by omega
    simp [h1, h2, BitVec.getLsbD_eq_getElem hi]
  rw [out_post, out2_post, hi1, hi3, Std.Array.set_val_eq, Std.Array.set_val_eq, hs2 s1, hs1e]
  have hsl : seed.val.length = 32 := hs
  apply List.ext_getElem (by simp [hsl])
  intro n h1 h2
  simp only [List.length_set, List.length_setSlice!, Std.Array.repeat] at h1
  rcases (show n < 32 ∨ n = 32 ∨ n = 33 by simp at h1; omega) with h | rfl | rfl
  · simp only [List.getElem_set, List.getElem_append_left (show n < seed.val.length by omega)]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
    simp
  · simp [List.getElem_append_right, hsl]
  · simp [List.getElem_append_right, hsl]

/-- The seed of matrix entry `idx` (row `idx / cols`, column `idx % cols`): `ρ`, then the column
and the row. -/
def dsaSeed (rho : List Std.U8) (idx cols : ℕ) : List Std.U8 :=
  rho ++ [byteOf (idx % cols), byteOf (idx / cols)]

/-- A byte cast of a `usize` is the byte of its value. -/
theorem cast_u8_byteOf (x : Usize) : UScalar.cast .U8 x = byteOf x.val := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq]
  show _ = BitVec.ofNat 8 x.val
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

/-- **`xy`**: the row and the column of an index. -/
theorem xy_spec (index width : Usize) (hw : 0 < width.val) :
    sample.sample_up_to_four_ring_elements_flat.xy index width ⦃ p =>
      p.1 = byteOf (index.val / width.val) ∧ p.2 = byteOf (index.val % width.val) ⦄ := by
  unfold sample.sample_up_to_four_ring_elements_flat.xy
  -- The two divisions need a nonzero width.
  have hw0 : width.val ≠ 0 := Nat.pos_iff_ne_zero.mp hw
  step as ⟨q, hq⟩
  step as ⟨b1, hb1⟩
  step as ⟨m, hm⟩
  step as ⟨b2, hb2⟩
  rw [hb1, hb2, cast_u8_byteOf, cast_u8_byteOf, hq, hm]
  exact ⟨rfl, rfl⟩

/-- Every lane holds the numbers of no group. -/
theorem laneD_zero (str : List Std.U8) (o : Std.Array Std.I32 263#usize) : LaneD str 0 0 o :=
  ⟨by simp, fun _ => by simp [accD], by omega, fun n hn => absurd hn (by omega)⟩

/-- **Writing the sampled rows**: entry `start + k` of the matrix takes row `k` of the scratch
rows, for `k < er`. -/
theorem flat_loop1_spec (buf : Slice (Std.Array Std.I32 263#usize)) (htmp : buf.length = 4)
    (V : ℕ → ℕ → ℤ) (hv : ∀ l < 4, ∀ n < 256, ((buf.val[l]!).val[n]!).val = V l n)
    (start er : Usize) (her : er.val ≤ 4) (matrix : Slice Poly)
    (hfit : start.val + er.val ≤ matrix.length) :
    sample.sample_up_to_four_ring_elements_flat_loop1 portableOps ⟨0#usize, er⟩ matrix buf start
      ⦃ m => m.length = matrix.length ∧
        (∀ k < er.val, ∀ n < 256, coeffZ (m.val[start.val + k]!).simd_units n = V k n) ∧
        ∀ j, (j < start.val ∨ start.val + er.val ≤ j) → m.val[j]! = matrix.val[j]! ⦄ := by
  unfold sample.sample_up_to_four_ring_elements_flat_loop1
  refine range_loop_spec _ er (fun k (m : Slice Poly) => m.length = matrix.length ∧
    (∀ k' < k, ∀ n < 256, coeffZ (m.val[start.val + k']!).simd_units n = V k' n) ∧
    ∀ j, (j < start.val ∨ start.val + k ≤ j) → m.val[j]! = matrix.val[j]!) _ ?_ ?_ 0#usize matrix
    (by simp) ⟨rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  · rintro k m hk ⟨hml, hvals, hrest⟩
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt k er hk
    simp only [sample.sample_up_to_four_ring_elements_flat_loop1.body, hn, bind_ok]
    have hk4 : k.val < buf.length := by rw [htmp]; omega
    step as ⟨a, ha⟩
    step as ⟨sl, hsl⟩
    step as ⟨i, hi⟩
    have hil : i.val < m.length := by rw [hml]; omega
    step as ⟨pre, back, hpre, hback⟩
    step with from_i32_array_spec sl pre (by rw [hsl]; simp) as ⟨p1, hp1⟩
    refine ⟨k', _, hk', by rw [hback]; simpa using hml, fun k2 hk2 n hn2 => ?_, fun j hj => ?_, rfl⟩
    · by_cases hkk : k2 = k.val
      · subst hkk
        rw [hback, ← hi, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hil⟩, hp1
            n hn2,
          hsl, Std.Array.val_to_slice, ha, ← getElem!_pos buf.val k.val (by simpa using hk4),
          hv _ (by omega) _ hn2]
      · rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Slice.getElem!_Nat_eq]
        exact hvals k2 (by omega) n hn2
    · rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
        Slice.getElem!_Nat_eq]
      exact hrest j (by omega)
  · rintro k m hk ⟨hml, hvals, hrest⟩
    have hb : sample.sample_up_to_four_ring_elements_flat_loop1.body portableOps buf start ⟨k, er⟩
        m =
        ok (done m) := by
      simp [sample.sample_up_to_four_ring_elements_flat_loop1.body,
        Bridge.Refine.next_of_not_lt k er (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    have : k.val = er.val := by omega
    exact ⟨_, rfl, hml, fun k2 hk2 => hvals k2 (by omega), fun j hj => hrest j (by omega)⟩

/-- An entry of a slice just written. -/
theorem slice_set_self {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (x : α) (n : ℕ)
    (hn : n = i.val) (h : n < s.length) : (s.set i x).val[n]! = x := by
  subst hn; rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, h⟩]

/-- Another entry of a slice just written. -/
theorem slice_set_ne {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (x : α) (n : ℕ)
    (hn : n ≠ i.val) : (s.set i x).val[n]! = s.val[n]! := by
  rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hn),
      Slice.getElem!_Nat_eq]

set_option maxRecDepth 4000 in
/-- **Up to four matrix entries**: entries `start`, …, `start + er - 1` of `matrix` take the first
256 numbers below `q` of the SHAKE128 streams of their seeds. The crate always runs four lanes, so
the streams of all four seeds, also those past the requested entries, must have 256 such numbers
within `limit` groups. -/
theorem flat_spec (cols : Usize) (hcols : 0 < cols.val) (seed : Slice Std.U8)
    (hseed : seed.length = 32) (matrix : Slice Poly) (r0 r1 r2 r3 : Std.Array Std.U8 840#usize)
    (buf : Slice (Std.Array Std.I32 263#usize)) (htmp : buf.length = 4) (start er : Usize)
    (her : er.val ≤ 4) (hfit : start.val + er.val ≤ matrix.length) (hst : start.val + 4 ≤ Usize.max)
    (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < 3 * limit + 840,
      (strs l)[i]! = xofOut (shake128State (dsaSeed seed.val (start.val + l) cols.val)) 168 i)
    (hlim : ∀ l < 4, 256 ≤ (accD (strs l) limit).length) :
    sample.sample_up_to_four_ring_elements_flat portableOps
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 cols seed
      matrix r0 r1 r2 r3 buf start er ⦃ r =>
      r.1.length = matrix.length ∧ r.2.2.2.2.2.length = 4 ∧
      (∀ k < er.val, ∀ n < 256,
        coeffZ (r.1.val[start.val + k]!).simd_units n = (((accD (strs k) limit)[n]! : ℕ) : ℤ)) ∧
      ∀ j, (j < start.val ∨ start.val + er.val ≤ j) → r.1.val[j]! = matrix.val[j]! ⦄ := by
  unfold sample.sample_up_to_four_ring_elements_flat
  step
  step with xy_spec start cols hcols as ⟨p0, hp0r, hp0c⟩
  step with add_domain_separator_spec seed hseed p0 as ⟨sd0, hsd0⟩
  step as ⟨i1, hi1⟩
  step with xy_spec i1 cols hcols as ⟨p1, hp1r, hp1c⟩
  step with add_domain_separator_spec seed hseed p1 as ⟨sd1, hsd1⟩
  step as ⟨i2, hi2⟩
  step with xy_spec i2 cols hcols as ⟨p2, hp2r, hp2c⟩
  step with add_domain_separator_spec seed hseed p2 as ⟨sd2, hsd2⟩
  step as ⟨i3, hi3⟩
  step with xy_spec i3 cols hcols as ⟨p3, hp3r, hp3c⟩
  step with add_domain_separator_spec seed hseed p3 as ⟨sd3, hsd3⟩
  have hsd : ∀ (sd : Std.Array Std.U8 34#usize) (p : Std.U8 × Std.U8) (i : Usize) (l : ℕ),
      sd.val = seed.val ++ [p.2, p.1] → p.1 = byteOf (i.val / cols.val) →
      p.2 = byteOf (i.val % cols.val) → i.val = start.val + l →
      sd.val = dsaSeed seed.val (start.val + l) cols.val := by
    intro sd p i l h1 h2 h3 h4
    rw [h1, h2, h3, h4, dsaSeed]
  have e0 := hsd sd0 p0 start 0 hsd0 hp0r hp0c rfl
  have e1 := hsd sd1 p1 i1 1 hsd1 hp1r hp1c hi1
  have e2 := hsd sd2 p2 i2 2 hsd2 hp2r hp2c hi2
  have e3 := hsd sd3 p3 i3 3 hsd3 hp3r hp3c hi3
  step as ⟨t0, ht0⟩
  step as ⟨t1, ht1⟩
  step as ⟨t2, ht2⟩
  step as ⟨t3, ht3⟩
  simp only [hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4.init_absorb,
    hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4.squeeze_first_five_blocks]
  rw [init_absorb_eq _ _ _ _ (by simp [ht0]) (by simp [ht1]) (by simp [ht2]) (by simp [ht3])]
  erw [bind_ok]
  generalize hst0 : (⟨permState (shake128State t0.val) 0, permState (shake128State t1.val) 0,
    permState (shake128State t2.val) 0, permState (shake128State t3.val) 0⟩ :
      hash_functions.portable.Shake128X4) = st0
  let A : ℕ → _root_.Array UInt64 := fun l => shake128State (dsaSeed seed.val (start.val + l)
      cols.val)
  have hA : ∀ k, (A k).size = 25 := fun k => size_shake128State _
  have hX : X4At128 st0 A 0 := by
    rw [← hst0, X4At128, ht0, ht1, ht2, ht3]
    simp only [Std.Array.val_to_slice, e0, e1, e2, e3, A, Nat.add_zero]
  step with squeeze_first_five_blocks_spec A hA st0 hX r0 r1 r2 r3
    as ⟨st1, q0, q1, q2, q3, hst1, hq0, hq1, hq2, hq3⟩
  have hqr : ∀ (q : Std.Array Std.U8 840#usize) (l : ℕ), l < 4 → q.val = xofBlock (A l) 168 0 840 →
      ∀ j < q.to_slice.length, q.to_slice.val[j]! = (strs l)[3 * 0 + j]! := by
    intro q l hl hq j hj
    have hj' : j < 840 := by simpa [Slice.length] using hj
    rw [Std.Array.val_to_slice, hq, getElem!_xofBlock _ _ _ _ _ hj', hstr l hl _ (by omega)]
  have h35 : ∀ q : Std.Array Std.U8 840#usize, q.to_slice.length / 24 = 35 := fun q => by
    simp [Slice.length]
  step as ⟨sl0, hsl0⟩
  step as ⟨a0, back0, ha0, hback0⟩
  step with rej_block_spec sl0 (strs 0) 0 (by rw [hsl0]; exact hqr q0 0 (by omega) hq0) 0#usize a0
    (laneD_zero _ _) (by simp) as ⟨d0, c0, b0, hd0, hl0⟩
  step as ⟨sl1, hsl1⟩
  have hL1 : (back0 b0).length = 4 := by rw [hback0]; simpa using htmp
  step as ⟨a1, back1, ha1, hback1⟩
  step with rej_block_spec sl1 (strs 1) 0 (by rw [hsl1]; exact hqr q1 1 (by omega) hq1) 0#usize a1
    (laneD_zero _ _) (by simp) as ⟨d1, c1, b1, hd1, hl1⟩
  step as ⟨sl2, hsl2⟩
  have hL2 : (back1 b1).length = 4 := by rw [hback1]; simpa using hL1
  step as ⟨a2, back2, ha2, hback2⟩
  step with rej_block_spec sl2 (strs 2) 0 (by rw [hsl2]; exact hqr q2 2 (by omega) hq2) 0#usize a2
    (laneD_zero _ _) (by simp) as ⟨d2, c2, b2, hd2, hl2⟩
  step as ⟨sl3, hsl3⟩
  have hL3 : (back2 b2).length = 4 := by rw [hback2]; simpa using hL2
  step as ⟨a3, back3, ha3, hback3⟩
  step with rej_block_spec sl3 (strs 3) 0 (by rw [hsl3]; exact hqr q3 3 (by omega) hq3) 0#usize a3
    (laneD_zero _ _) (by simp) as ⟨d3, c3, b3, hd3, hl3⟩
  rw [hsl0, h35] at hl0
  rw [hsl1, h35] at hl1
  rw [hsl2, h35] at hl2
  rw [hsl3, h35] at hl3
  have hL4 : (back3 b3).length = 4 := by rw [hback3]; simpa using hL3
  have g3 : (back3 b3).val[3]! = b3 := by
    rw [hback3, slice_set_self _ _ _ _ (by simp) (by rw [hL3]; omega)]
  have gne3 : ∀ k, k ≠ 3 → (back3 b3).val[k]! = (back2 b2).val[k]! := fun k hk => by
    rw [hback3, slice_set_ne _ _ _ _ (by simp; omega)]
  have g2 : (back2 b2).val[2]! = b2 := by
    rw [hback2, slice_set_self _ _ _ _ (by simp) (by rw [hL2]; omega)]
  have gne2 : ∀ k, k ≠ 2 → (back2 b2).val[k]! = (back1 b1).val[k]! := fun k hk => by
    rw [hback2, slice_set_ne _ _ _ _ (by simp; omega)]
  have g1 : (back1 b1).val[1]! = b1 := by
    rw [hback1, slice_set_self _ _ _ _ (by simp) (by rw [hL1]; omega)]
  have gne1 : ∀ k, k ≠ 1 → (back1 b1).val[k]! = (back0 b0).val[k]! := fun k hk => by
    rw [hback1, slice_set_ne _ _ _ _ (by simp; omega)]
  have g0 : (back0 b0).val[0]! = b0 := by
    rw [hback0, slice_set_self _ _ _ _ (by simp) (by rw [htmp]; omega)]
  have hinv : X4Inv A strs 0 (back3 b3) st1 c0 c1 c2 c3 d0 d1 d2 d3 := by
    refine ⟨hL4, hst1, ?_, ?_, ?_, ?_⟩
    · rw [gne3 0 (by omega), gne2 0 (by omega), gne1 0 (by omega), g0]; exact ⟨hd0, hl0⟩
    · rw [gne3 1 (by omega), gne2 1 (by omega), g1]; exact ⟨hd1, hl1⟩
    · rw [gne3 2 (by omega), g2]; exact ⟨hd2, hl2⟩
    · rw [g3]; exact ⟨hd3, hl3⟩
  step with flat_loop0_spec A hA strs limit (fun l hl i hi => hstr l hl i (by omega)) hlim 0
    (back3 b3) st1 c0 c1 c2 c3 d0 d1 d2 d3 hinv as ⟨t4, ht4, hv4⟩
  step with flat_loop1_spec t4 ht4 (fun l n => (((accD (strs l) limit)[n]! : ℕ) : ℤ)) hv4 start er
      her
    matrix hfit as ⟨m1, hm1, hm2, hm3⟩
  exact ⟨hm1, ht4, hm2, hm3⟩

/-- `next` on a range of `usize` that is not finished. -/
theorem usize_range_next (s e : Usize) (h : s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨s, e⟩ ⦃ o r =>
      o = some s ∧ r.start.val = s.val + 1 ∧ r.end = e ⦄ := by
  obtain ⟨s', hs', hn⟩ := Bridge.Refine.next_of_lt s e h
  rw [hn, WP.spec_ok]
  exact ⟨rfl, hs', rfl⟩

/-- Skipping `n` entries of a range of `usize`. -/
theorem usize_skipN (n : ℕ) (r : core.ops.range.Range Usize) (h : r.start.val ≤ r.end.val) :
    core.iter.adapters.step_by.skipN (core.iter.traits.iterator.IteratorRange
        core.iter.range.StepUsize)
      r n ⦃ r' => r'.start.val = min (r.start.val + n) r.end.val ∧ r'.end = r.end ⦄ := by
  induction n generalizing r with
  | zero => simp [core.iter.adapters.step_by.skipN]; omega
  | succ n ih =>
    obtain ⟨s, e⟩ := r
    simp only [core.iter.adapters.step_by.skipN, core.iter.traits.iterator.IteratorRange]
    by_cases hlt : s.val < e.val
    · step with usize_range_next s e hlt as ⟨o, r1, ho, hs1, he1⟩
      subst ho
      simp only
      apply WP.spec_mono (ih r1 (by rw [hs1, he1]; omega))
      rintro r' ⟨h1, h2⟩
      refine ⟨by rw [h1, hs1, he1]; omega, by rw [h2, he1]⟩
    · rw [Bridge.Refine.next_of_not_lt s e hlt]
      simp only at h
      simp; omega

/-- `next` on a range of `usize` by steps of `k`, not yet exhausted. -/
theorem usize_stepby_next (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (hk : 0 < it.step_by.val) (hin : it.iter.start.val < it.iter.end.val) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) it ⦃ o it' =>
      o = some it.iter.start ∧
        it'.iter.start.val = min (it.iter.start.val + it.step_by.val) it.iter.end.val ∧
        it'.iter.end = it.iter.end ∧ it'.step_by = it.step_by ⦄ := by
  obtain ⟨⟨s, e⟩, k⟩ := it
  simp only at hk hin ⊢
  simp only [core.iter.adapters.step_by.IteratorStepBy.next,
      core.iter.traits.iterator.IteratorRange]
  step with usize_range_next s e hin as ⟨o, r1, ho, hs1, he1⟩
  subst ho
  simp only
  step with usize_skipN (k.val - 1) r1 (by rw [hs1, he1]; omega) as ⟨r2, h1, h2⟩
  refine ⟨?_, by rw [h2, he1]⟩
  rw [h1, hs1, he1]; omega

/-- `next` on an exhausted range of `usize` by steps. -/
theorem usize_stepby_next_none (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (h : it.iter.end.val ≤ it.iter.start.val) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) it = ok (none, it) := by
  obtain ⟨⟨s, e⟩, k⟩ := it
  simp only at h
  simp [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.traits.iterator.IteratorRange,
    Bridge.Refine.next_of_not_lt s e (by omega)]

/-- The first `3 · limit + 840` bytes of the SHAKE128 stream of matrix entry `idx`. -/
def dsaStream (rho : List Std.U8) (cols limit idx : ℕ) : List Std.U8 :=
  (List.range (3 * limit + 840)).map (xofOut (shake128State (dsaSeed rho idx cols)) 168)

theorem getElem!_dsaStream (rho : List Std.U8) (cols limit idx i : ℕ) (hi : i < 3 * limit + 840) :
    (dsaStream rho cols limit idx)[i]! = xofOut (shake128State (dsaSeed rho idx cols)) 168 i := by
  rw [getElem!_pos _ i (by simp [dsaStream]; omega)]; simp [dsaStream]

/-- One round of `matrix_flat`: the next four entries, or fewer at the end. -/
theorem matrix_flat_body_spec (cols : Usize) (hcols : 0 < cols.val) (seed : Slice Std.U8)
    (hseed : seed.length = 32) (limit : ℕ) (len : ℕ) (hlen : len ≤ 64)
    (hlim : ∀ idx < 4 * ((len + 3) / 4),
      256 ≤ (accD (dsaStream seed.val cols.val limit idx) limit).length)
    (it : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize))
    (hit : it.iter.end.val = len ∧ it.step_by.val = 4 ∧ it.iter.start.val < len ∧
      it.iter.start.val % 4 = 0)
    (matrix : Slice Poly) (hml : matrix.length = len)
    (hdone : ∀ idx < it.iter.start.val, ∀ n < 256, coeffZ (matrix.val[idx]!).simd_units n =
      (((accD (dsaStream seed.val cols.val limit idx) limit)[n]! : ℕ) : ℤ))
    (r0 r1 r2 r3 : Std.Array Std.U8 840#usize) (buf : Std.Array (Std.Array Std.I32 263#usize)
        4#usize) :
    samplex4.matrix_flat_loop.body portableOps
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 cols seed
          it
      matrix r0 r1 r2 r3 buf ⦃ r => ∃ it' m' q0 q1 q2 q3 t',
        r = cont (it', m', q0, q1, q2, q3, t') ∧ it'.iter.end = it.iter.end ∧
        it'.step_by = it.step_by ∧ it'.iter.start.val = min (it.iter.start.val + 4) len ∧
        m'.length = len ∧ ∀ idx < it'.iter.start.val, ∀ n < 256, coeffZ (m'.val[idx]!).simd_units n
            =
          (((accD (dsaStream seed.val cols.val limit idx) limit)[n]! : ℕ) : ℤ) ⦄ := by
  obtain ⟨hend, hstep, hlt, hmod⟩ := hit
  unfold samplex4.matrix_flat_loop.body
  step with usize_stepby_next it (by omega) (by omega) as ⟨o, it1, ho, hs1, he1, hk1⟩
  subst ho
  simp only
  step as ⟨i, hi⟩
  have hlen' : matrix.len.val = len := hml
  apply WP.spec_bind (Pₘ := fun er : Usize => er.val = min 4 (len - it.iter.start.val))
  · by_cases hc : i ≤ matrix.len
    · rw [ite_eq_left hc, WP.spec_ok]
      have : i.val ≤ len := by rw [← hlen']; exact hc
      simp; omega
    · rw [ite_eq_right hc]
      have : ¬ i.val ≤ len := by rw [← hlen']; exact hc
      apply WP.spec_mono (UScalar.sub_spec (show it.iter.start.val ≤ matrix.len.val by omega))
      rintro z ⟨hz, -⟩
      omega
  intro er her
  step with Std.Array.to_slice_mut_spec buf as ⟨ts, tback, hts, htback⟩
  have htl : ts.length = 4 := by simp [Slice.length, hts]
  step with flat_spec cols hcols seed hseed matrix r0 r1 r2 r3 ts htl it.iter.start er (by omega)
    (by omega) (by scalar_tac) (fun l => dsaStream seed.val cols.val limit (it.iter.start.val +
        l)) limit
    (fun l _ i hi => getElem!_dsaStream _ _ _ _ _ hi)
    (fun l hl => hlim _ (by omega))
    as ⟨m1, q0, q1, q2, q3, s1, hm1, hs1l, hm2, hm3⟩
  refine ⟨it1, m1, q0, q1, q2, q3, tback s1, rfl, he1, hk1, by rw [hs1, hstep, hend], by omega,
    fun idx hidx n hn => ?_⟩
  rw [hs1, hstep, hend] at hidx
  by_cases hlo : idx < it.iter.start.val
  · rw [hm3 idx (Or.inl hlo)]; exact hdone idx hlo n hn
  · obtain ⟨k, rfl⟩ : ∃ k, idx = it.iter.start.val + k := ⟨idx - it.iter.start.val, by omega⟩
    exact hm2 k (by omega) n hn

/-- **The matrix, four entries at a time**: entry `idx` of the flat matrix takes the first 256
numbers below `q` of the SHAKE128 stream of `ρ ‖ idx % cols ‖ idx / cols`, if every stream the
crate reads, padding lanes included, has 256 of them within `limit` groups. -/
theorem matrix_flat_spec (cols : Usize) (hcols : 0 < cols.val) (seed : Slice Std.U8)
    (hseed : seed.length = 32) (matrix : Slice Poly) (hlen : matrix.length ≤ 64) (limit : ℕ)
    (hlim : ∀ idx < 4 * ((matrix.length + 3) / 4),
      256 ≤ (accD (dsaStream seed.val cols.val limit idx) limit).length) :
    samplex4.matrix_flat portableOps
      hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 cols seed
          matrix
      ⦃ m => m.length = matrix.length ∧ ∀ idx < matrix.length, ∀ n < 256,
        coeffZ (m.val[idx]!).simd_units n =
          (((accD (dsaStream seed.val cols.val limit idx) limit)[n]! : ℕ) : ℤ) ⦄ := by
  unfold samplex4.matrix_flat samplex4.matrix_flat_loop
  simp only [core.iter.traits.iterator.Iterator.step_by.trait_default,
    core.iter.traits.iterator.Iterator.step_by.default]
  rw [ite_eq_right (show ¬ (4#usize).val = 0 by simp)]
  erw [bind_ok]
  set len := matrix.length with hlen_def
  apply loop.spec_decr_nat (fun (x : core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
      ×
      Slice Poly × Std.Array Std.U8 840#usize × Std.Array Std.U8 840#usize × Std.Array Std.U8
          840#usize ×
      Std.Array Std.U8 840#usize × Std.Array (Std.Array Std.I32 263#usize) 4#usize) =>
      len - x.1.iter.start.val)
    (fun x => x.1.iter.end.val = len ∧ x.1.step_by.val = 4 ∧ x.1.iter.start.val ≤ len ∧
      (x.1.iter.start.val % 4 = 0 ∨ x.1.iter.start.val = len) ∧ x.2.1.length = len ∧
      ∀ idx < x.1.iter.start.val, ∀ n < 256, coeffZ (x.2.1.val[idx]!).simd_units n =
        (((accD (dsaStream seed.val cols.val limit idx) limit)[n]! : ℕ) : ℤ))
  · rintro ⟨it, m, q0, q1, q2, q3, t⟩ ⟨hend, hstep, hle, hmod, hml, hdone⟩
    dsimp only at hend hstep hle hmod hml hdone ⊢
    by_cases hlt : it.iter.start.val < len
    · have hmod' : it.iter.start.val % 4 = 0 := by omega
      apply WP.spec_mono (matrix_flat_body_spec cols hcols seed hseed limit len hlen hlim it
        ⟨hend, hstep, hlt, hmod'⟩ m hml hdone q0 q1 q2 q3 t)
      rintro r ⟨it', m', p0, p1, p2, p3, t', rfl, he', hk', hs', hml', hd'⟩
      dsimp only
      refine ⟨⟨by rw [he', hend], by rw [hk', hstep], by omega, by omega, hml', hd'⟩, by omega⟩
    · have hb : samplex4.matrix_flat_loop.body portableOps
          hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 cols
              seed
          it m q0 q1 q2 q3 t = ok (done m) := by
        simp [samplex4.matrix_flat_loop.body, usize_stepby_next_none it (by omega)]
      show WP.spec (samplex4.matrix_flat_loop.body portableOps
          hash_functions.portable.Shake128X4.Insts.Libcrux_ml_dsaHash_functionsShake128XofX4 cols
              seed
          it m q0 q1 q2 q3 t) _
      rw [hb, WP.spec_ok]
      refine ⟨hml, fun idx hidx n hn => hdone idx (by omega) n hn⟩
  · refine ⟨by simp [len, Slice.length], by simp, by simp, by simp, rfl, fun idx h => by simp at h⟩

end Bridge.MlDsa
