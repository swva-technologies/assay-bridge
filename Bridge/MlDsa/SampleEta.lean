module

public import Bridge.MlDsa.Sample

/-!
# Sampling `s1` and `s2` in `libcrux-ml-dsa`

The crate samples the secret vectors by rejection on half bytes of SHAKE256 output: for `η = 2` it
keeps the half bytes below 15 as `2 - z mod 5`, for `η = 4` those below 9 as `4 - z` (FIPS 204,
Algorithm 15), low half byte first. `etaAcc` lists the coefficients the first `n` bytes give, and
the specifications describe the crate's loops by it.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine Bridge.Keccak

/-- The coefficient a half byte `z` gives for `η`, if it is accepted (FIPS 204, Algorithm 15). -/
def etaCand (eta z : ℕ) : List ℤ :=
  if eta = 2 then (if z < 15 then [2 - ((z % 5 : ℕ) : ℤ)] else [])
  else (if z < 9 then [4 - (z : ℤ)] else [])

/-- The coefficients the first `n` bytes give: the low half byte first, then the high one. -/
def etaAcc (eta : ℕ) (b : List Std.U8) (n : ℕ) : List ℤ :=
  (List.range n).flatMap fun t => etaCand eta (b[t]!.val % 16) ++ etaCand eta (b[t]!.val / 16)

theorem etaAcc_succ (eta : ℕ) (b : List Std.U8) (n : ℕ) :
    etaAcc eta b (n + 1) = etaAcc eta b n ++ etaCand eta (b[n]!.val % 16) ++
      etaCand eta (b[n]!.val / 16) := by
  simp [etaAcc, List.range_succ, List.flatMap_append, List.append_assoc]

theorem length_etaCand_le (eta z : ℕ) : (etaCand eta z).length ≤ 1 := by
  unfold etaCand; split_ifs <;> simp

theorem length_etaAcc_le (eta : ℕ) (b : List Std.U8) (n : ℕ) : (etaAcc eta b n).length ≤ 2 * n := by
  induction n with
  | zero => simp [etaAcc]
  | succ n ih =>
    rw [etaAcc_succ, List.length_append, List.length_append]
    have := length_etaCand_le eta (b[n]!.val % 16)
    have := length_etaCand_le eta (b[n]!.val / 16)
    omega

theorem getElem!_append_left_int (l c : List ℤ) (n : ℕ) (h : n < l.length) :
    (l ++ c)[n]! = l[n]! := by
  rw [getElem!_pos (l ++ c) n (by simp; omega), getElem!_pos l n h, List.getElem_append_left]

theorem getElem!_append_length_int (l : List ℤ) (x : ℤ) : (l ++ [x])[l.length]! = x := by
  rw [getElem!_pos (l ++ [x]) l.length (by simp)]; simp

/-- What a run of the η loop keeps: `c` coefficients, those of `L`, written from 0 on. -/
def EtaRun (L : List ℤ) (out o : Slice Std.I32) (c : Usize) : Prop :=
  c.val = L.length ∧ o.length = out.length ∧ (∀ n < c.val, (o.val[n]!).val = L[n]!) ∧
    ∀ n, c.val ≤ n → o.val[n]! = out.val[n]!

/-- Writing one more coefficient, or not. -/
theorem etaRun_step (L : List ℤ) (out o : Slice Std.I32) (c : Usize) (h : EtaRun L out o c)
    (z : ℕ) (eta : ℕ) (hc : c.val < o.length) (x : Std.I32) (c2 : Usize) (hc2 : c2.val = c.val + 1)
    (o2 : Slice Std.I32) (ho2 : o2 = o.set c x) (hx : etaCand eta z = [x.val]) :
    EtaRun (L ++ etaCand eta z) out o2 c2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [hc2, hx, List.length_append, h1]; rfl, by rw [ho2]; simpa using h2,
    fun n hn => ?_, fun n hn => ?_⟩
  · rw [ho2, ← Slice.getElem!_Nat_eq, hx]
    by_cases hnc : n = c.val
    · rw [hnc, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hc⟩, h1, getElem!_append_length_int]
    · rw [Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_eq, h3 n (by omega),
        getElem!_append_left_int _ _ _ (by omega)]
  · rw [ho2, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
      Slice.getElem!_Nat_eq]
    exact h4 n (by omega)

theorem etaRun_skip (L : List ℤ) (out o : Slice Std.I32) (c : Usize) (h : EtaRun L out o c)
    (z eta : ℕ) (hx : etaCand eta z = []) : EtaRun (L ++ etaCand eta z) out o c := by
  rw [hx, List.append_nil]; exact h

theorem u8_and15 (b x : Std.U8) (h : x.bv = b.bv &&& 15#8) : x.val = b.val % 16 := by
  have : x.bv.toNat = b.bv.toNat % 16 := by
    rw [h, BitVec.toNat_and, show (15#8).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using this

/-- **η = 4 on a run of bytes**: the accepted half bytes, low then high, as `4 - z`. -/
theorem portable_eta4_spec (rnd : Slice Std.U8) (out : Slice Std.I32)
    (hout : 2 * rnd.length ≤ out.length) :
    simd.portable.sample.rejection_sample_less_than_eta_equals_4 rnd out ⦃ r =>
      EtaRun (etaAcc 4 rnd.val rnd.length) out r.2 r.1 ⦄ := by
  unfold simd.portable.sample.rejection_sample_less_than_eta_equals_4
    simd.portable.sample.rejection_sample_less_than_eta_equals_4_loop
  refine Bridge.Refine.range_loop_spec _ rnd.len (fun i (st : Slice Std.I32 × Usize) =>
    EtaRun (etaAcc 4 rnd.val i) out st.1 st.2) _ ?_ ?_ 0#usize (out, 0#usize) (by simp)
    ⟨by simp [etaAcc], rfl, fun n hn => absurd hn (by simp), fun _ _ => rfl⟩
  · rintro i ⟨o, c⟩ hi hrun
    dsimp only at hrun
    simp only [simd.portable.sample.rejection_sample_less_than_eta_equals_4_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i rnd.len hi
    simp only [hn, bind_ok, libcrux_secrets.mem_requests.ct_declassify]
    have hil : i.val < rnd.length := by simpa [Slice.length] using hi
    have hcl : c.val ≤ 2 * i.val := by rw [hrun.1]; exact length_etaAcc_le _ _ _
    have hol : o.length = out.length := hrun.2.1
    step as ⟨byte, hbyte⟩
    step as ⟨t0, ht0⟩
    step as ⟨t1, ht1, ht1b⟩
    have hbv : byte = rnd.val[i.val]! := by rw [hbyte, getElem!_pos rnd.val i.val (by simpa using hil)]
    have ht0v : t0.val = rnd.val[i.val]!.val % 16 := by
      rw [ht0, ← hbv, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have ht1v : t1.val = rnd.val[i.val]!.val / 16 := by rw [← hbv, ht1]; simp [Nat.shiftRight_eq_div_pow]
    have hcap : c.val + 2 ≤ o.length := by
      have h1 := hout; have h2 := hol; simp only [Slice.length] at h1 h2 hil ⊢; omega
    apply WP.spec_bind (Pₘ := fun p : Slice Std.I32 × Usize =>
      EtaRun (etaAcc 4 rnd.val i.val ++ etaCand 4 (rnd.val[i.val]!.val % 16)) out p.1 p.2 ∧
        p.2.val ≤ c.val + 1)
    · by_cases h0 : t0 < 9#u8
      · rw [ite_eq_left h0]
        have h0' : t0.val < 9 := by scalar_tac
        step with UScalar.hcast_inBounds_spec .I32 t0 (by scalar_tac) as ⟨x1, hx1v⟩
        step as ⟨x2, hx2⟩
        step with Slice.update_spec o c x2 (by omega) as ⟨o2, ho2⟩
        step as ⟨c2, hc2⟩
        refine ⟨etaRun_step _ out o c hrun _ 4 (by omega) x2 c2 hc2 o2 ho2 ?_, by omega⟩
        rw [etaCand, ← ht0v, ite_eq_right (by norm_num), ite_eq_left h0', hx2, hx1v]
      · rw [ite_eq_right h0, WP.spec_ok]
        have h0' : ¬ t0.val < 9 := by scalar_tac
        exact ⟨etaRun_skip _ out o c hrun _ 4 (by rw [etaCand, ← ht0v, ite_eq_right (by norm_num),
          ite_eq_right h0']), Nat.le_succ _⟩
    rintro ⟨o1, c1⟩ ⟨hrun1, hc1⟩
    dsimp only at hrun1 hc1
    have hol1 : o1.length = out.length := hrun1.2.1
    by_cases h1 : t1 < 9#u8
    · simp only [ite_eq_left h1]
      have h1' : t1.val < 9 := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I32 t1 (by scalar_tac) as ⟨x1, hx1v⟩
      step as ⟨x2, hx2⟩
      step with Slice.update_spec o1 c1 x2 (by omega) as ⟨o2, ho2⟩
      step as ⟨c2, hc2⟩
      refine ⟨i', (o2, c2), hi', ?_, rfl⟩
      rw [etaAcc_succ]
      refine etaRun_step _ out o1 c1 hrun1 _ 4 (by omega) x2 c2 hc2 o2 ho2 ?_
      rw [etaCand, ← ht1v, ite_eq_right (by norm_num), ite_eq_left h1', hx2, hx1v]
    · simp only [ite_eq_right h1]
      show WP.spec (ok (cont (({ start := i', «end» := rnd.len } : core.ops.range.Range Usize), o1, c1))) _
      rw [WP.spec_ok]
      have h1' : ¬ t1.val < 9 := by scalar_tac
      refine ⟨i', (o1, c1), hi', ?_, rfl⟩
      rw [etaAcc_succ]
      exact etaRun_skip _ out o1 c1 hrun1 _ 4 (by rw [etaCand, ← ht1v, ite_eq_right (by norm_num),
        ite_eq_right h1'])
  · rintro i ⟨o, c⟩ hi hrun
    have hb : simd.portable.sample.rejection_sample_less_than_eta_equals_4_loop.body rnd ⟨i, rnd.len⟩ o c =
        ok (done (c, o)) := by
      simp [simd.portable.sample.rejection_sample_less_than_eta_equals_4_loop.body,
        Bridge.Refine.next_of_not_lt i rnd.len (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    have : i.val = rnd.length := by simp [Slice.length] at hi ⊢; omega
    dsimp only at hrun ⊢
    simpa [Slice.length] using hrun

/-- **η = 2 on a run of bytes**: the accepted half bytes, low then high, as `2 - z mod 5`. -/
theorem portable_eta2_spec (rnd : Slice Std.U8) (out : Slice Std.I32)
    (hout : 2 * rnd.length ≤ out.length) :
    simd.portable.sample.rejection_sample_less_than_eta_equals_2 rnd out ⦃ r =>
      EtaRun (etaAcc 2 rnd.val rnd.length) out r.2 r.1 ⦄ := by
  unfold simd.portable.sample.rejection_sample_less_than_eta_equals_2
    simd.portable.sample.rejection_sample_less_than_eta_equals_2_loop
  refine Bridge.Refine.range_loop_spec _ rnd.len (fun i (st : Slice Std.I32 × Usize) =>
    EtaRun (etaAcc 2 rnd.val i) out st.1 st.2) _ ?_ ?_ 0#usize (out, 0#usize) (by simp)
    ⟨by simp [etaAcc], rfl, fun n hn => absurd hn (by simp), fun _ _ => rfl⟩
  · rintro i ⟨o, c⟩ hi hrun
    dsimp only at hrun
    simp only [simd.portable.sample.rejection_sample_less_than_eta_equals_2_loop.body]
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i rnd.len hi
    simp only [hn, bind_ok, libcrux_secrets.mem_requests.ct_declassify]
    have hil : i.val < rnd.length := by simpa [Slice.length] using hi
    have hcl : c.val ≤ 2 * i.val := by rw [hrun.1]; exact length_etaAcc_le _ _ _
    have hol : o.length = out.length := hrun.2.1
    step as ⟨byte, hbyte⟩
    step as ⟨t0, ht0⟩
    step as ⟨t1, ht1, ht1b⟩
    have hbv : byte = rnd.val[i.val]! := by rw [hbyte, getElem!_pos rnd.val i.val (by simpa using hil)]
    have ht0v : t0.val = rnd.val[i.val]!.val % 16 := by
      rw [ht0, ← hbv, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have ht1v : t1.val = rnd.val[i.val]!.val / 16 := by rw [← hbv, ht1]; simp [Nat.shiftRight_eq_div_pow]
    have hcap : c.val + 2 ≤ o.length := by
      have h1 := hout; have h2 := hol; simp only [Slice.length] at h1 h2 hil ⊢; omega
    apply WP.spec_bind (Pₘ := fun p : Slice Std.I32 × Usize =>
      EtaRun (etaAcc 2 rnd.val i.val ++ etaCand 2 (rnd.val[i.val]!.val % 16)) out p.1 p.2 ∧
        p.2.val ≤ c.val + 1)
    · by_cases h0 : t0 < 15#u8
      · rw [ite_eq_left h0]
        have h0' : t0.val < 15 := by scalar_tac
        step with UScalar.hcast_inBounds_spec .I32 t0 (by scalar_tac) as ⟨x1, hx1v⟩
        step as ⟨y1, hy1⟩
        step as ⟨y2, hy2, hy2b⟩
        step as ⟨y3, hy3⟩
        step as ⟨y4, hy4⟩
        step as ⟨x2, hx2⟩
        step with Slice.update_spec o c x2 (by omega) as ⟨o2, ho2⟩
        step as ⟨c2, hc2⟩
        refine ⟨etaRun_step _ out o c hrun _ 2 (by omega) x2 c2 hc2 o2 ho2 ?_, by omega⟩
        rw [etaCand, ← ht0v, ite_eq_left (by norm_num), ite_eq_left h0', hx2]
        have hm : y4.val = ((t0.val % 5 : ℕ) : ℤ) := by
          rw [hy4, hy3, hy2, Int.shiftRight_eq_div_pow, hy1, hx1v]; push_cast; omega
        rw [hm]
      · rw [ite_eq_right h0, WP.spec_ok]
        have h0' : ¬ t0.val < 15 := by scalar_tac
        exact ⟨etaRun_skip _ out o c hrun _ 2 (by rw [etaCand, ← ht0v, ite_eq_left (by norm_num),
          ite_eq_right h0']), Nat.le_succ _⟩
    rintro ⟨o1, c1⟩ ⟨hrun1, hc1⟩
    dsimp only at hrun1 hc1
    have hol1 : o1.length = out.length := hrun1.2.1
    by_cases h1 : t1 < 15#u8
    · simp only [ite_eq_left h1]
      have h1' : t1.val < 15 := by scalar_tac
      step with UScalar.hcast_inBounds_spec .I32 t1 (by scalar_tac) as ⟨x1, hx1v⟩
      step as ⟨y1, hy1⟩
      step as ⟨y2, hy2, hy2b⟩
      step as ⟨y3, hy3⟩
      step as ⟨y4, hy4⟩
      step as ⟨x2, hx2⟩
      step with Slice.update_spec o1 c1 x2 (by omega) as ⟨o2, ho2⟩
      step as ⟨c2, hc2⟩
      refine ⟨i', (o2, c2), hi', ?_, rfl⟩
      rw [etaAcc_succ]
      refine etaRun_step _ out o1 c1 hrun1 _ 2 (by omega) x2 c2 hc2 o2 ho2 ?_
      rw [etaCand, ← ht1v, ite_eq_left (by norm_num), ite_eq_left h1', hx2]
      have hm : y4.val = ((t1.val % 5 : ℕ) : ℤ) := by
        rw [hy4, hy3, hy2, Int.shiftRight_eq_div_pow, hy1, hx1v]; push_cast; omega
      rw [hm]
    · simp only [ite_eq_right h1]
      show WP.spec (ok (cont (({ start := i', «end» := rnd.len } : core.ops.range.Range Usize), o1, c1))) _
      rw [WP.spec_ok]
      have h1' : ¬ t1.val < 15 := by scalar_tac
      refine ⟨i', (o1, c1), hi', ?_, rfl⟩
      rw [etaAcc_succ]
      exact etaRun_skip _ out o1 c1 hrun1 _ 2 (by rw [etaCand, ← ht1v, ite_eq_left (by norm_num),
        ite_eq_right h1'])
  · rintro i ⟨o, c⟩ hi hrun
    have hb : simd.portable.sample.rejection_sample_less_than_eta_equals_2_loop.body rnd ⟨i, rnd.len⟩ o c =
        ok (done (c, o)) := by
      simp [simd.portable.sample.rejection_sample_less_than_eta_equals_2_loop.body,
        Bridge.Refine.next_of_not_lt i rnd.len (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    have : i.val = rnd.length := by simp [Slice.length] at hi ⊢; omega
    dsimp only at hrun ⊢
    simpa [Slice.length] using hrun

/-- The bound `η` as a number. -/
def etaNat : constants.Eta → ℕ
  | .Two => 2
  | .Four => 4

/-- **The η sampler on a run of bytes**, for either `η`. -/
theorem portable_eta_spec (eta : constants.Eta) (rnd : Slice Std.U8) (out : Slice Std.I32)
    (hout : 2 * rnd.length ≤ out.length) :
    (match eta with
      | .Two => simd.portable.sample.rejection_sample_less_than_eta_equals_2 rnd out
      | .Four => simd.portable.sample.rejection_sample_less_than_eta_equals_4 rnd out) ⦃ r =>
      EtaRun (etaAcc (etaNat eta) rnd.val rnd.length) out r.2 r.1 ⦄ := by
  cases eta
  · exact portable_eta2_spec rnd out hout
  · exact portable_eta4_spec rnd out hout

/-- A lane with `c` coefficients holds those of the first `T` bytes of `str`, or 256 or more of
them once there are that many. -/
def LaneE (eta : ℕ) (str : List Std.U8) (T c : ℕ) (o : Std.Array Std.I32 263#usize) : Prop :=
  c ≤ (etaAcc eta str T).length ∧ (c < 256 → c = (etaAcc eta str T).length) ∧ c ≤ 263 ∧
    ∀ n < c, (o.val[n]!).val = (etaAcc eta str T)[n]!

theorem etaAcc_add (eta : ℕ) (b : List Std.U8) (T m : ℕ) :
    etaAcc eta b (T + m) = etaAcc eta b T ++ (List.range' T m).flatMap
      (fun t => etaCand eta (b[t]!.val % 16) ++ etaCand eta (b[t]!.val / 16)) := by
  simp [etaAcc, List.range_add, List.flatMap_append, List.range'_eq_map_range]

theorem etaAcc_prefix (eta : ℕ) (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') (n : ℕ)
    (hn : n < (etaAcc eta b T).length) : (etaAcc eta b T')[n]! = (etaAcc eta b T)[n]! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [etaAcc_add, getElem!_append_left_int _ _ _ hn]

theorem length_etaAcc_mono (eta : ℕ) (b : List Std.U8) {T T' : ℕ} (h : T ≤ T') :
    (etaAcc eta b T).length ≤ (etaAcc eta b T').length := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [etaAcc_add, List.length_append]; omega

/-- The coefficients of a chunk of 4 bytes at byte `T` of `str`. -/
theorem etaAcc_chunk (eta : ℕ) (str ch : List Std.U8) (T : ℕ)
    (hch : ∀ j < 4, ch[j]! = str[T + j]!) :
    etaAcc eta str (T + 4) = etaAcc eta str T ++ etaAcc eta ch 4 := by
  rw [etaAcc_add, etaAcc, List.range'_eq_map_range, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun t ht => ?_
  have ht : t < 4 := List.mem_range.mp ht
  rw [hch t ht]

theorem laneE_keep (eta : ℕ) (str : List Std.U8) (T T' c : ℕ) (o : Std.Array Std.I32 263#usize)
    (h : T ≤ T') (hinv : LaneE eta str T c o) (hc : 256 ≤ c) : LaneE eta str T' c o := by
  obtain ⟨h1, -, h3, h4⟩ := hinv
  have := length_etaAcc_mono eta str h
  exact ⟨by omega, fun h => absurd h (by omega), h3,
    fun n hn => by rw [h4 n hn, etaAcc_prefix eta str h n (by omega)]⟩

theorem getElem!_append_right_int (l c : List ℤ) (n : ℕ) (h : l.length ≤ n) :
    (l ++ c)[n]! = c[n - l.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem laneE_take (eta : ℕ) (str ch : List Std.U8) (T c : ℕ) (o : Std.Array Std.I32 263#usize)
    (hch : ∀ j < 4, ch[j]! = str[T + j]!)
    (hinv : LaneE eta str T c o) (hc : c < 256) (cnt : ℕ) (hcnt : cnt = (etaAcc eta ch 4).length)
    (s2 : List Std.I32)
    (hv : ∀ n < cnt, (s2[n]!).val = (etaAcc eta ch 4)[n]!) (o' : Std.Array Std.I32 263#usize)
    (ho' : o'.val = o.val.setSlice! c s2) (hs2 : c + s2.length ≤ 263) (hcs : cnt ≤ s2.length) :
    LaneE eta str (T + 4) (c + cnt) o' := by
  obtain ⟨h1, h2, -, h4⟩ := hinv
  have hc' := h2 hc
  have hl8 := length_etaAcc_le eta ch 4
  unfold LaneE
  rw [etaAcc_chunk eta str ch T hch]
  refine ⟨by simp; omega, fun _ => by simp; omega, by omega, fun n hn => ?_⟩
  have hol : o.val.length = 263 := by simp
  rw [ho', setSlice!_getElem! _ _ _ _ (by omega)]
  by_cases hnc : n < c
  · rw [ite_eq_right (by omega), h4 n hnc, getElem!_append_left_int _ _ _ (by omega)]
  · rw [ite_eq_left
        ⟨by omega, by omega⟩, hv _ (by omega), getElem!_append_right_int _ _ _ (by omega),
      ← hc']

/-- **Rejection sampling on one block for `η`**, for a lane with fewer than 256 coefficients: the
lane takes the coefficients of each chunk of 4 bytes until it has 256, and says whether it has. -/
theorem rej_eta_block_spec (eta : constants.Eta) (randomness : Slice Std.U8) (str : List Std.U8)
    (T0 : ℕ) (hrand : ∀ j < randomness.length, randomness.val[j]! = str[T0 + j]!) (c : Usize)
    (out : Std.Array Std.I32 263#usize) (hinv : LaneE (etaNat eta) str T0 c.val out)
    (hc : c.val < 256) :
    sample.rejection_sample_less_than_eta portableOps eta randomness c out ⦃ r =>
      (r.1 = true ↔ 256 ≤ r.2.1.val) ∧
        LaneE (etaNat eta) str (T0 + 4 * (randomness.length / 4)) r.2.1.val r.2.2 ⦄ := by
  cases eta <;>
  simp only [sample.rejection_sample_less_than_eta, sample.rejection_sample_less_than_eta_equals_2,
    sample.rejection_sample_less_than_eta_equals_4,
    sample.rejection_sample_less_than_eta_equals_2_loop,
    sample.rejection_sample_less_than_eta_equals_4_loop, etaNat] at hinv ⊢ <;>
  · step with chunks_exact_spec randomness 4#usize (by simp) as ⟨ce, hcel, hcev⟩
    obtain ⟨cs, rem⟩ := ce
    dsimp only at hcel hcev
    refine chunksExact_loop_spec _ cs rem (fun j (st : Usize × Std.Array Std.I32 263#usize × Bool) =>
      (st.2.2 = true ↔ 256 ≤ st.1.val) ∧ LaneE _ str (T0 + 4 * j) st.1.val st.2.1) _ ?_ ?_ _
      ⟨by simp; omega, by simpa using hinv⟩
    · rintro j ⟨c1, o1, d1⟩ hj ⟨hd, hl⟩
      dsimp only at hd hl ⊢
      simp only [sample.rejection_sample_less_than_eta_equals_2_loop.body,
        sample.rejection_sample_less_than_eta_equals_4_loop.body]
      step with chunksExact_next_spec cs rem j hj as ⟨o, it, ho, hit⟩
      subst ho hit
      simp only
      have hjl : 4 * j + 4 ≤ randomness.val.length := by
        have := hj; rw [hcel] at this; simp only [Slice.length] at this; omega
      have hchl : cs[j].length = 4 := by
        rw [← getElem!_pos cs j hj]; simp only [Slice.length]; rw [hcev j hj]; simp; omega
      have hch : ∀ k < 4, cs[j].val[k]! = str[T0 + 4 * j + k]! := by
        intro k hk
        rw [← getElem!_pos cs j hj, hcev j hj, List.getElem!_take_of_lt _ _ _ hk,
          List.getElem!_drop, hrand _ (by simp only [Slice.length]; omega)]
        congr 1; ring
      by_cases hd1 : d1 = true
      · simp only [hd1, ↓reduceIte]
        rw [WP.spec_ok]
        refine ⟨(c1, o1, true), ?_, ?_, rfl⟩
        · simp only [true_iff]; exact hd.mp hd1
        · exact laneE_keep _ _ _ _ _ _ (by omega) hl (hd.mp hd1)
      · have hc1 : c1.val < 256 := by
          by_contra h; exact hd1 (hd.mpr (by omega))
        simp only [hd1, Bool.false_eq_true, ↓reduceIte]
        step with array_index_mut_from_spec o1 c1 (by simp; omega) as ⟨s, back, hs, hback⟩
        simp only [simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.rejection_sample_less_than_eta_equals_2,
          simd.portable.vector_type.Coefficients.Insts.Libcrux_ml_dsaSimdTraitsOperations.rejection_sample_less_than_eta_equals_4]
        have hsl : 2 * cs[j].length ≤ s.length := by
          simp only [Slice.length] at hchl ⊢; rw [hs]; simp; omega
        first
          | step with portable_eta2_spec cs[j] s hsl as ⟨cnt, s1, hrun⟩
          | step with portable_eta4_spec cs[j] s hsl as ⟨cnt, s1, hrun⟩
        obtain ⟨hcnt, hs1l, hs1v, -⟩ := hrun
        have hcnt8 : cnt.val ≤ 8 := by
          rw [hcnt]; refine le_trans (length_etaAcc_le _ _ _) ?_; rw [hchl]
        step as ⟨c2, hc2⟩
        rw [hchl] at hcnt hs1v
        have hs1l' : s1.val.length = 263 - c1.val := by
          simp only [Slice.length] at hs1l; rw [hs1l, hs]; simp
        have hl' := laneE_take _ str cs[j].val _ c1.val o1 hch hl hc1 cnt.val hcnt s1.val hs1v
          (back s1) (hback s1) (by omega) (by omega)
        rw [← hc2, show T0 + 4 * j + 4 = T0 + 4 * (j + 1) by ring] at hl'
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
      simp only [sample.rejection_sample_less_than_eta_equals_2_loop.body,
        sample.rejection_sample_less_than_eta_equals_4_loop.body,
        core.slice.iter.IteratorChunksExact.next, bind_ok]
      show WP.spec (ok (done (d1, c1, o1))) _
      rw [WP.spec_ok]
      refine ⟨_, rfl, hd, ?_⟩
      rw [hcel] at hl
      simpa [Slice.length] using hl

/-- A lane's count and flag for `η`: the flag says whether it has 256 coefficients. -/
def LaneSE (eta : ℕ) (str : List Std.U8) (T : ℕ) (s : Usize) (d : Bool)
    (o : Std.Array Std.I32 263#usize) : Prop :=
  (d = true ↔ 256 ≤ s.val) ∧ LaneE eta str T s.val o

/-- Four blocks of 136 bytes. -/
abbrev Blocks4E := Std.Array Std.U8 136#usize × Std.Array Std.U8 136#usize ×
  Std.Array Std.U8 136#usize × Std.Array Std.U8 136#usize

/-- Block `l` of four. -/
def blockAtE (R : Blocks4E) : ℕ → Std.Array Std.U8 136#usize
  | 0 => R.1
  | 1 => R.2.1
  | 2 => R.2.2.1
  | _ => R.2.2.2

/-- The four rows of the η sampler. -/
abbrev Rows4 := Std.Array (Std.Array Std.I32 263#usize) 4#usize

theorem laneSE_keep (eta : ℕ) (str : List Std.U8) (T T' : ℕ) (h : T ≤ T') (s : Usize)
    (o : Std.Array Std.I32 263#usize) (hst : LaneSE eta str T s true o) :
    LaneSE eta str T' s true o :=
  ⟨hst.1, laneE_keep eta str T T' s.val o h hst.2 (hst.1.mp rfl)⟩

/-- One block of 136 bytes for lane `l` of the rows. -/
theorem laneE_block_spec {β : Type} (eta : constants.Eta) (out : Rows4) (l : Usize)
    (hl : l.val < 4) (blk : Std.Array Std.U8 136#usize) (str : List Std.U8) (T0 : ℕ)
    (hrand : ∀ j < 136, blk.val[j]! = str[T0 + j]!) (s : Usize)
    (hinv : LaneE (etaNat eta) str T0 s.val (out.val[l.val]!)) (hs : s.val < 256) (R : β) :
    (do
      let sl ← lift (Std.Array.to_slice blk)
      let (a1, index_mut_back) ← Std.Array.index_mut_usize out l
      let (d2, s2, a2) ← sample.rejection_sample_less_than_eta portableOps eta sl s a1
      let a3 := index_mut_back a2
      ok (a3, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ (∀ k, k ≠ l.val → x.1.val[k]! = out.val[k]!) ∧
        LaneSE (etaNat eta) str (T0 + 136) x.2.1 x.2.2.1 (x.1.val[l.val]!) ⦄ := by
  step as ⟨sl, hsl⟩
  step as ⟨a1, back, ha1, hback⟩
  have ha1' : a1 = out.val[l.val]! := by rw [ha1, getElem!_pos out.val l.val (by simpa using hl)]
  rw [← ha1'] at hinv
  step with rej_eta_block_spec eta sl str T0 (fun j hj => by
      rw [hsl]; simp only [Slice.length, hsl] at hj; simp only [Std.Array.val_to_slice]
      exact hrand j (by simpa using hj)) s a1 hinv hs
    as ⟨d2, s2, a2, hd2, hl2⟩
  have : 4 * (sl.length / 4) = 136 := by simp [Slice.length, hsl]
  rw [this] at hl2
  have e : (back a2).val[l.val]! = a2 := by
    rw [hback]; simp [Std.Array.set, List.getElem?_set_self (show l.val < out.val.length by simp; omega)]
  have hne : ∀ k, k ≠ l.val → (back a2).val[k]! = out.val[k]! := fun k hk => by
    rw [hback]; simp [Std.Array.set, List.getElem?_set_ne (Ne.symm hk)]
  exact ⟨hne, by rw [e]; exact ⟨hd2, hl2⟩⟩

/-- Lane 0 of one round of the four-lane η sampler. -/
theorem laneE0_round_spec (eta : constants.Eta) (out : Rows4) (R : Blocks4E) (str : List Std.U8)
    (T0 : ℕ) (hrand : ∀ j < 136, (blockAtE R 0).val[j]! = str[T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSE (etaNat eta) str T0 s d (out.val[0]!)) :
    (if d then ok (out, s, d, R) else do
      let (a, _, _, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Std.Array.index_mut_usize out 0#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_eta portableOps eta sl s a1
      let a3 := index_mut_back a2
      ok (a3, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ (∀ k, k ≠ 0 → x.1.val[k]! = out.val[k]!) ∧
        LaneSE (etaNat eta) str (T0 + 136) x.2.1 x.2.2.1 (x.1.val[0]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, fun _ _ => rfl, laneSE_keep _ str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    exact laneE_block_spec eta out 0#usize (by simp) _ str T0 hrand s hst.2 hs (b0, b1, b2, b3)

/-- Lane 1 of one round of the four-lane η sampler. -/
theorem laneE1_round_spec (eta : constants.Eta) (out : Rows4) (R : Blocks4E) (str : List Std.U8)
    (T0 : ℕ) (hrand : ∀ j < 136, (blockAtE R 1).val[j]! = str[T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSE (etaNat eta) str T0 s d (out.val[1]!)) :
    (if d then ok (out, s, d, R) else do
      let (_, a, _, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Std.Array.index_mut_usize out 1#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_eta portableOps eta sl s a1
      let a3 := index_mut_back a2
      ok (a3, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ (∀ k, k ≠ 1 → x.1.val[k]! = out.val[k]!) ∧
        LaneSE (etaNat eta) str (T0 + 136) x.2.1 x.2.2.1 (x.1.val[1]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, fun _ _ => rfl, laneSE_keep _ str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    exact laneE_block_spec eta out 1#usize (by simp) _ str T0 hrand s hst.2 hs (b0, b1, b2, b3)

/-- Lane 2 of one round of the four-lane η sampler. -/
theorem laneE2_round_spec (eta : constants.Eta) (out : Rows4) (R : Blocks4E) (str : List Std.U8)
    (T0 : ℕ) (hrand : ∀ j < 136, (blockAtE R 2).val[j]! = str[T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSE (etaNat eta) str T0 s d (out.val[2]!)) :
    (if d then ok (out, s, d, R) else do
      let (_, _, a, _) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Std.Array.index_mut_usize out 2#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_eta portableOps eta sl s a1
      let a3 := index_mut_back a2
      ok (a3, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ (∀ k, k ≠ 2 → x.1.val[k]! = out.val[k]!) ∧
        LaneSE (etaNat eta) str (T0 + 136) x.2.1 x.2.2.1 (x.1.val[2]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, fun _ _ => rfl, laneSE_keep _ str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    exact laneE_block_spec eta out 2#usize (by simp) _ str T0 hrand s hst.2 hs (b0, b1, b2, b3)

/-- Lane 3 of one round of the four-lane η sampler. -/
theorem laneE3_round_spec (eta : constants.Eta) (out : Rows4) (R : Blocks4E) (str : List Std.U8)
    (T0 : ℕ) (hrand : ∀ j < 136, (blockAtE R 3).val[j]! = str[T0 + j]!) (s : Usize) (d : Bool)
    (hst : LaneSE (etaNat eta) str T0 s d (out.val[3]!)) :
    (if d then ok (out, s, d, R) else do
      let (_, _, _, a) := R
      let sl ← lift (Std.Array.to_slice a)
      let (a1, index_mut_back) ← Std.Array.index_mut_usize out 3#usize
      let (d2, s2, a2) ← sample.rejection_sample_less_than_eta portableOps eta sl s a1
      let a3 := index_mut_back a2
      ok (a3, s2, d2, R)) ⦃ x =>
      x.2.2.2 = R ∧ (∀ k, k ≠ 3 → x.1.val[k]! = out.val[k]!) ∧
        LaneSE (etaNat eta) str (T0 + 136) x.2.1 x.2.2.1 (x.1.val[3]!) ⦄ := by
  cases d with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    exact ⟨rfl, fun _ _ => rfl, laneSE_keep _ str T0 _ (by omega) s _ hst⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R
    have hs : s.val < 256 := by
      by_contra h; have := hst.1.mpr (by omega); simp at this
    exact laneE_block_spec eta out 3#usize (by simp) _ str T0 hrand s hst.2 hs (b0, b1, b2, b3)

/-- One round of the four-lane η sampler once some lane needs more. -/
def fourRoundE (eta : constants.Eta) (state : hash_functions.portable.Shake256X4) (out : Rows4)
    (sampled0 sampled1 sampled2 sampled3 : Usize) (done0 done1 done2 done3 : Bool) :
    Result (ControlFlow (hash_functions.portable.Shake256X4 × Rows4 ×
      Usize × Usize × Usize × Usize × Bool × Bool × Bool × Bool) Rows4) := do
  let (randomnesses, state1) ←
    hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.squeeze_next_block_x4 state
  let (out1, sampled01, done01, randomnesses1) ←
    if done0
    then ok (out, sampled0, done0, randomnesses)
    else
      do
      let (a, _, _, _) := randomnesses
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Array.index_mut_usize out 0#usize
      let (done02, sampled02, a2) ←
        sample.rejection_sample_less_than_eta portableOps eta s sampled0 a1
      let a3 := index_mut_back a2
      ok (a3, sampled02, done02, randomnesses)
  let (out2, sampled11, done11, randomnesses2) ←
    if done1
    then ok (out1, sampled1, done1, randomnesses1)
    else
      do
      let (_, a, _, _) := randomnesses1
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Array.index_mut_usize out1 1#usize
      let (done12, sampled12, a2) ←
        sample.rejection_sample_less_than_eta portableOps eta s sampled1 a1
      let a3 := index_mut_back a2
      ok (a3, sampled12, done12, randomnesses1)
  let (out3, sampled21, done21, randomnesses3) ←
    if done2
    then ok (out2, sampled2, done2, randomnesses2)
    else
      do
      let (_, _, a, _) := randomnesses2
      let s ← lift (Array.to_slice a)
      let (a1, index_mut_back) ← Array.index_mut_usize out2 2#usize
      let (done22, sampled22, a2) ←
        sample.rejection_sample_less_than_eta portableOps eta s sampled2 a1
      let a3 := index_mut_back a2
      ok (a3, sampled22, done22, randomnesses2)
  if done3
  then
    ok (cont (state1, out3, sampled01, sampled11, sampled21, sampled3,
      done01, done11, done21, done3))
  else
    let (_, _, _, a) := randomnesses3
    let s ← lift (Array.to_slice a)
    let (a1, index_mut_back) ← Array.index_mut_usize out3 3#usize
    let (done31, sampled31, a2) ←
      sample.rejection_sample_less_than_eta portableOps eta s sampled3 a1
    let a3 := index_mut_back a2
    ok (cont (state1, a3, sampled01, sampled11, sampled21, sampled31,
      done01, done11, done21, done31))

/-- The four-lane η loop's body: done once every lane is done, else one round. -/
theorem eta_loop0_body_eq (eta : constants.Eta) (state : hash_functions.portable.Shake256X4)
    (out : Rows4) (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool) :
    sample.sample_four_error_ring_elements_loop0.body portableOps
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta state out
      s0 s1 s2 s3 d0 d1 d2 d3 =
      if d0 && d1 && d2 && d3 then ok (done out)
      else fourRoundE eta state out s0 s1 s2 s3 d0 d1 d2 d3 := by
  cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> rfl

/-- What the four-lane η loop keeps after `n` blocks past the first. -/
def X4InvE (A : ℕ → _root_.Array UInt64) (eta : ℕ) (strs : ℕ → List Std.U8) (n : ℕ)
    (st : hash_functions.portable.Shake256X4) (out : Rows4)
    (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool) : Prop :=
  X4At256 st A n ∧ LaneSE eta (strs 0) (136 + 136 * n) s0 d0 (out.val[0]!) ∧
    LaneSE eta (strs 1) (136 + 136 * n) s1 d1 (out.val[1]!) ∧
    LaneSE eta (strs 2) (136 + 136 * n) s2 d2 (out.val[2]!) ∧
    LaneSE eta (strs 3) (136 + 136 * n) s3 d3 (out.val[3]!)

/-- One round of the four-lane η loop keeps the invariant one block further. -/
theorem fourRoundE_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (eta : constants.Eta) (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < limit + 136, (strs l)[i]! = xofOut (A l) 136 i) (n : ℕ)
    (hn : 136 + 136 * n < limit) (st : hash_functions.portable.Shake256X4) (out : Rows4)
    (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool)
    (hinv : X4InvE A (etaNat eta) strs n st out s0 s1 s2 s3 d0 d1 d2 d3) :
    fourRoundE eta st out s0 s1 s2 s3 d0 d1 d2 d3 ⦃ r => ∃ x : hash_functions.portable.Shake256X4 ×
      Rows4 × Usize × Usize × Usize × Usize × Bool × Bool × Bool × Bool,
      r = cont x ∧ X4InvE A (etaNat eta) strs (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 ⦄ := by
  obtain ⟨hst, hl0, hl1, hl2, hl3⟩ := hinv
  unfold fourRoundE
  simp only [hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.squeeze_next_block_x4]
  step with squeeze_next_block_x4_spec A hA n st hst as ⟨R, st2, hR0, hR1, hR2, hR3, hst2⟩
  have hb : ∀ l < 4, ∀ j < 136, (blockAtE R l).val[j]! = (strs l)[136 + 136 * n + j]! := by
    intro l hl j hj
    rw [hstr l hl _ (by omega)]
    interval_cases l
    · rw [show (blockAtE R 0) = R.1 from rfl, hR0, getElem!_xofBlock _ _ _ _ _ hj]; congr 1; ring
    · rw [show (blockAtE R 1) = R.2.1 from rfl, hR1, getElem!_xofBlock _ _ _ _ _ hj]; congr 1; ring
    · rw [show (blockAtE R 2) = R.2.2.1 from rfl, hR2, getElem!_xofBlock _ _ _ _ _
          hj]; congr 1; ring
    · rw [show (blockAtE R 3) = R.2.2.2 from rfl, hR3, getElem!_xofBlock _ _ _ _ _
          hj]; congr 1; ring
  step with laneE0_round_spec eta out R (strs 0) _ (hb 0 (by omega)) s0 d0 hl0
    as ⟨t1, s01, d01, R1, hR1e, hk1, hl01⟩
  subst hR1e
  rw [← hk1 1 (by omega)] at hl1
  rw [← hk1 2 (by omega)] at hl2
  rw [← hk1 3 (by omega)] at hl3
  step with laneE1_round_spec eta t1 R1 (strs 1) _ (hb 1 (by omega)) s1 d1 hl1
    as ⟨t2, s11, d11, R2, hR2e, hk2, hl11⟩
  subst hR2e
  rw [← hk2 0 (by omega)] at hl01
  rw [← hk2 2 (by omega)] at hl2
  rw [← hk2 3 (by omega)] at hl3
  step with laneE2_round_spec eta t2 R2 (strs 2) _ (hb 2 (by omega)) s2 d2 hl2
    as ⟨t3, s21, d21, R3, hR3e, hk3, hl21⟩
  subst hR3e
  rw [← hk3 0 (by omega)] at hl01
  rw [← hk3 1 (by omega)] at hl11
  rw [← hk3 3 (by omega)] at hl3
  have e136 : 136 + 136 * n + 136 = 136 + 136 * (n + 1) := by ring
  rw [e136] at hl01 hl11 hl21
  cases d3 with
  | true =>
    simp only [↓reduceIte]
    rw [WP.spec_ok]
    refine ⟨_, rfl, hst2, hl01, hl11, hl21, ?_⟩
    rw [← e136]; exact laneSE_keep _ _ _ _ (by omega) _ _ hl3
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b0, b1, b2, b3⟩ := R3
    have hs : s3.val < 256 := by
      by_contra h; have := hl3.1.mpr (by omega); simp at this
    have hb3 := hb 3 (by omega)
    step as ⟨sl, hsl⟩
    step as ⟨a1, back, ha1, hback⟩
    have ha1' : a1 = t3.val[3]! := by rw [ha1, getElem!_pos t3.val 3 (by simp)]
    have hl3' := hl3.2
    rw [← ha1'] at hl3'
    step with rej_eta_block_spec eta sl (strs 3) _ (fun j hj => by
        rw [hsl]; simp only [Slice.length, hsl] at hj; simp only [Std.Array.val_to_slice]
        exact hb3 j (by simpa using hj)) s3 a1 hl3' hs
      as ⟨d31, s31, a2, hd2, hl32⟩
    have : 4 * (sl.length / 4) = 136 := by simp [Slice.length, hsl]
    rw [this, e136] at hl32
    have hne : ∀ k, k ≠ 3 → (back a2).val[k]! = t3.val[k]! := fun k hk => by
      rw [hback]; simp [Std.Array.set, List.getElem?_set_ne (Ne.symm hk)]
    have e3 : (back a2).val[3]! = a2 := by
      rw [hback]; simp [Std.Array.set]
    refine ⟨_, rfl, hst2, ?_, ?_, ?_, ?_⟩
    · rw [hne 0 (by omega)]; exact hl01
    · rw [hne 1 (by omega)]; exact hl11
    · rw [hne 2 (by omega)]; exact hl21
    · rw [e3]; exact ⟨hd2, hl32⟩

/-- A lane that is done holds the first 256 coefficients of its stream. -/
theorem laneSE_final (eta : ℕ) (str : List Std.U8) (T limit : ℕ) (s : Usize)
    (o : Std.Array Std.I32 263#usize) (hst : LaneSE eta str T s true o)
    (hlim : 256 ≤ (etaAcc eta str limit).length) :
    ∀ k < 256, (o.val[k]!).val = (etaAcc eta str limit)[k]! := by
  intro k hk
  obtain ⟨hd, hc1, -, -, hc4⟩ := hst
  have hge := hd.mp rfl
  rw [hc4 k (by omega)]
  rcases le_total T limit with hT | hT
  · rw [etaAcc_prefix _ _ hT k (by omega)]
  · rw [etaAcc_prefix _ _ hT k (by omega)]

/-- A lane that is not done has had fewer bytes than the limit. -/
theorem laneSE_lt (eta : ℕ) (str : List Std.U8) (T limit : ℕ) (s : Usize)
    (o : Std.Array Std.I32 263#usize) (hst : LaneSE eta str T s false o)
    (hlim : 256 ≤ (etaAcc eta str limit).length) : T < limit := by
  obtain ⟨hd, -, hc2, -, -⟩ := hst
  have hs : s.val < 256 := by by_contra h; have := hd.mpr (by omega); simp at this
  have := hc2 hs
  by_contra hc
  have := length_etaAcc_mono eta str (show limit ≤ T by omega)
  omega

/-- **The four-lane η loop**: once every lane is done, each holds the first 256 coefficients of its
stream, if each stream gives 256 of them within `limit` bytes. -/
theorem eta_loop0_spec (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (eta : constants.Eta) (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < limit + 136, (strs l)[i]! = xofOut (A l) 136 i)
    (hlim : ∀ l < 4, 256 ≤ (etaAcc (etaNat eta) (strs l) limit).length) (n : ℕ)
    (st : hash_functions.portable.Shake256X4) (out : Rows4)
    (s0 s1 s2 s3 : Usize) (d0 d1 d2 d3 : Bool)
    (h0 : X4InvE A (etaNat eta) strs n st out s0 s1 s2 s3 d0 d1 d2 d3) :
    sample.sample_four_error_ring_elements_loop0 portableOps
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta st out
      s0 s1 s2 s3 d0 d1 d2 d3 ⦃ o =>
        ∀ l < 4, ∀ k < 256, ((o.val[l]!).val[k]!).val = (etaAcc (etaNat eta) (strs l) limit)[k]! ⦄ :=
            by
  unfold sample.sample_four_error_ring_elements_loop0
  refine loop_spec_counted _ (fun n x => X4InvE A (etaNat eta) strs n x.1 x.2.1 x.2.2.1 x.2.2.2.1
    x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
    x.2.2.2.2.2.2.2.2.2) _ limit ?_ n _ h0
  rintro m ⟨st1, t, c0, c1, c2, c3, e0, e1, e2, e3⟩ hinv
  dsimp only at hinv
  show WP.spec (sample.sample_four_error_ring_elements_loop0.body portableOps
    hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta st1 t
    c0 c1 c2 c3 e0 e1 e2 e3) _
  rw [eta_loop0_body_eq]
  obtain ⟨hstx, hl0, hl1, hl2, hl3⟩ := hinv
  by_cases hall : (e0 && e1 && e2 && e3) = true
  · rw [ite_eq_left hall, WP.spec_ok]
    simp only [Bool.and_eq_true] at hall
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hall
    intro l hl k hk
    interval_cases l
    · exact laneSE_final _ _ _ _ _ _ hl0 (hlim 0 (by omega)) k hk
    · exact laneSE_final _ _ _ _ _ _ hl1 (hlim 1 (by omega)) k hk
    · exact laneSE_final _ _ _ _ _ _ hl2 (hlim 2 (by omega)) k hk
    · exact laneSE_final _ _ _ _ _ _ hl3 (hlim 3 (by omega)) k hk
  · rw [ite_eq_right hall]
    have hT : 136 + 136 * m < limit := by
      simp only [Bool.and_eq_true, not_and_or, Bool.not_eq_true] at hall
      rcases hall with ((h | h) | h) | h <;> subst h
      · exact laneSE_lt _ _ _ _ _ _ hl0 (hlim 0 (by omega))
      · exact laneSE_lt _ _ _ _ _ _ hl1 (hlim 1 (by omega))
      · exact laneSE_lt _ _ _ _ _ _ hl2 (hlim 2 (by omega))
      · exact laneSE_lt _ _ _ _ _ _ hl3 (hlim 3 (by omega))
    apply WP.spec_mono (fourRoundE_spec A hA eta strs limit hstr m hT st1 t c0 c1 c2 c3 e0 e1 e2 e3
      ⟨hstx, hl0, hl1, hl2, hl3⟩)
    rintro r ⟨x, rfl, hx⟩
    exact ⟨hx, by omega⟩

/-- A 64-byte seed followed by the 16-bit separator `ds` in little-endian order: the SHAKE256 input
of row `ds` of `s1`, `s2` and of the mask. -/
def etaSeed (seed : List Std.U8) (ds : ℕ) : List Std.U8 :=
  seed ++ [byteOf (ds % 256), byteOf (ds / 256)]

/-- **`add_error_domain_separator`**: the seed, then the two bytes of the separator. -/
theorem add_error_domain_separator_spec (seed : Slice Std.U8) (hs : seed.length = 64)
    (ds : Std.U16) :
    sample.add_error_domain_separator seed ds ⦃ out => out.val = etaSeed seed.val ds.val ⦄ := by
  unfold sample.add_error_domain_separator
  step as ⟨s, back, hs0, hs1, hs2⟩
  step as ⟨s1, hs1e⟩
  step as ⟨i1, hi1e⟩
  step as ⟨out2, out2_post⟩
  step as ⟨i2, hi2, hi2b⟩
  step as ⟨i3, hi3e⟩
  step as ⟨out, out_post⟩
  have hi1 : i1 = byteOf (ds.val % 256) := by
    rw [UScalar.eq_equiv_bv_eq, hi1e, UScalar.cast_bv_eq]
    apply BitVec.eq_of_toNat_eq
    simp [byteOf, BitVec.toNat_setWidth]
  have hi3 : i3 = byteOf (ds.val / 256) := by
    rw [UScalar.eq_equiv_bv_eq, hi3e, UScalar.cast_bv_eq]
    apply BitVec.eq_of_toNat_eq
    have : i2.val = ds.val / 256 := by rw [hi2]; simp [Nat.shiftRight_eq_div_pow]
    have h2 : i2.bv.toNat = ds.val / 256 := this
    simp only [byteOf, BitVec.toNat_setWidth, h2]
    simp
  rw [out_post, out2_post, hi1, hi3, Std.Array.set_val_eq, Std.Array.set_val_eq, hs2 s1, hs1e]
  have hsl : seed.val.length = 64 := hs
  apply List.ext_getElem (by simp [etaSeed, hsl])
  intro n h1 h2
  simp only [List.length_set, List.length_setSlice!, Std.Array.repeat] at h1
  rcases (show n < 64 ∨ n = 64 ∨ n = 65 by simp at h1; omega) with h | rfl | rfl
  · simp only [etaSeed, List.getElem_set,
      List.getElem_append_left (show n < seed.val.length by omega)]
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega),
      List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
    simp
  · simp [etaSeed, List.getElem_append_right, hsl]
  · simp [etaSeed, List.getElem_append_right, hsl]

/-- **Writing the sampled rows of `s1`, `s2`**: entry `i` of `re`, for `start ≤ i < e`, takes row
`i mod 4` of the four rows. -/
theorem eta_loop1_spec (out : Rows4) (V : ℕ → ℕ → ℤ)
    (hv : ∀ l < 4, ∀ n < 256, ((out.val[l]!).val[n]!).val = V l n)
    (start e : Usize) (hse : start.val ≤ e.val) (re : Slice Poly) (hfit : e.val ≤ re.length) :
    sample.sample_four_error_ring_elements_loop1 portableOps ⟨start, e⟩ re out
      ⦃ m => m.length = re.length ∧
        (∀ i, start.val ≤ i → i < e.val → ∀ n < 256, coeffZ (m.val[i]!).simd_units n = V (i % 4) n) ∧
        ∀ j, (j < start.val ∨ e.val ≤ j) → m.val[j]! = re.val[j]! ⦄ := by
  unfold sample.sample_four_error_ring_elements_loop1
  refine range_loop_spec _ e (fun k (m : Slice Poly) => start.val ≤ k ∧ m.length = re.length ∧
    (∀ i, start.val ≤ i → i < k → ∀ n < 256, coeffZ (m.val[i]!).simd_units n = V (i % 4) n) ∧
    ∀ j, (j < start.val ∨ k ≤ j) → m.val[j]! = re.val[j]!) _ ?_ ?_ start re hse
    ⟨le_refl _, rfl, fun _ h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩
  · rintro k m hk ⟨hsk, hml, hvals, hrest⟩
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt k e hk
    simp only [sample.sample_four_error_ring_elements_loop1.body, hn, bind_ok]
    step as ⟨i1, hi1⟩
    have hi14 : i1.val < 4 := by rw [hi1]; exact Nat.mod_lt _ (by omega)
    step as ⟨a, ha⟩
    step as ⟨sl, hsl⟩
    have hil : k.val < m.length := by rw [hml]; omega
    step as ⟨pre, back, hpre, hback⟩
    step with from_i32_array_spec sl pre (by rw [hsl]; simp) as ⟨p1, hp1⟩
    refine ⟨k', _, hk', by omega, by rw [hback]; simpa using hml, fun k2 hk2a hk2 n hn2 => ?_,
      fun j hj => ?_, rfl⟩
    · by_cases hkk : k2 = k.val
      · subst hkk
        rw [hback, slice_set_self _ _ _ _ rfl hil, hp1 n hn2, hsl, Std.Array.val_to_slice, ha,
          ← getElem!_pos out.val i1.val (by simpa using hi14), hv _ hi14 _ hn2, hi1]
      · rw [hback, slice_set_ne _ _ _ _ hkk]
        exact hvals k2 hk2a (by omega) n hn2
    · rw [hback, slice_set_ne _ _ _ _ (by omega)]
      exact hrest j (by omega)
  · rintro k m hk ⟨hsk, hml, hvals, hrest⟩
    have hb : sample.sample_four_error_ring_elements_loop1.body portableOps out ⟨k, e⟩ m =
        ok (done m) := by
      simp [sample.sample_four_error_ring_elements_loop1.body,
        Bridge.Refine.next_of_not_lt k e (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hml, fun i h1 h2 => hvals i h1 (by omega), fun j hj => hrest j (by omega)⟩

/-- Every lane holds the coefficients of no byte. -/
theorem laneE_zero (eta : ℕ) (str : List Std.U8) (o : Std.Array Std.I32 263#usize) :
    LaneE eta str 0 0 o :=
  ⟨by simp, fun _ => by simp [etaAcc], by omega, fun n hn => absurd hn (by omega)⟩

/-- **Four rows of `s1` and `s2`**: entries `start`, …, `start + 3` of `re` (those that exist)
take the first 256 coefficients of the SHAKE256 streams of their seeds. The crate always runs four
lanes, so all four streams must give 256 coefficients within `limit` bytes. -/
theorem four_error_spec (eta : constants.Eta) (seed : Slice Std.U8) (hseed : seed.length = 64)
    (start : Std.U16) (h4 : start.val % 4 = 0) (hmax : start.val + 3 ≤ Std.U16.max)
    (re : Slice Poly) (hfit : start.val ≤ re.length) (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ l < 4, ∀ i < limit + 136,
      (strs l)[i]! = xofOut (shake256State (etaSeed seed.val (start.val + l))) 136 i)
    (hlim : ∀ l < 4, 256 ≤ (etaAcc (etaNat eta) (strs l) limit).length) :
    sample.sample_four_error_ring_elements portableOps
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta seed
      start re ⦃ m => m.length = re.length ∧
        (∀ k < 4, start.val + k < re.length → ∀ n < 256,
          coeffZ (m.val[start.val + k]!).simd_units n = (etaAcc (etaNat eta) (strs k) limit)[n]!) ∧
        ∀ j, (j < start.val ∨ start.val + 4 ≤ j) → m.val[j]! = re.val[j]! ⦄ := by
  unfold sample.sample_four_error_ring_elements
  step with add_error_domain_separator_spec seed hseed start as ⟨sd0, hsd0⟩
  step as ⟨i1, hi1⟩
  step with add_error_domain_separator_spec seed hseed i1 as ⟨sd1, hsd1⟩
  step as ⟨i2, hi2⟩
  step with add_error_domain_separator_spec seed hseed i2 as ⟨sd2, hsd2⟩
  step as ⟨i3, hi3⟩
  step with add_error_domain_separator_spec seed hseed i3 as ⟨sd3, hsd3⟩
  step as ⟨t0, ht0⟩
  step as ⟨t1, ht1⟩
  step as ⟨t2, ht2⟩
  step as ⟨t3, ht3⟩
  have hlen : ∀ (t : Slice Std.U8) (sd : Std.Array Std.U8 66#usize), t = sd.to_slice →
      t.val.length < 136 := fun t sd h => by rw [h]; simp
  simp only [hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.init_absorb_x4,
    hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4.squeeze_first_block_x4]
  rw [init_absorb_x4_eq _ _ _ _ (hlen _ _ ht0) (hlen _ _ ht1) (hlen _ _ ht2) (hlen _ _ ht3)]
  erw [bind_ok]
  let A : ℕ → _root_.Array UInt64 := fun l => shake256State (etaSeed seed.val (start.val + l))
  have hA : ∀ k, (A k).size = 25 := fun k => size_shake256State _
  have hX : X4At256 ⟨permState (shake256State t0.val) 0, permState (shake256State t1.val) 0,
      permState (shake256State t2.val) 0, permState (shake256State t3.val) 0⟩ A 0 := by
    rw [X4At256, ht0, ht1, ht2, ht3]
    simp only [Std.Array.val_to_slice, hsd0, hsd1, hsd2, hsd3, hi1, hi2, hi3, A, Nat.add_zero]
  step with squeeze_first_block_x4_spec A hA _ hX as ⟨q0, q1, q2, q3, st1, hq0, hq1, hq2, hq3, hst1⟩
  have hqr : ∀ (q : Std.Array Std.U8 136#usize) (l : ℕ), l < 4 → q.val = xofBlock (A l) 136 0 136 →
      ∀ j < q.to_slice.length, q.to_slice.val[j]! = (strs l)[0 + j]! := by
    intro q l hl hq j hj
    have hj' : j < 136 := by simpa [Slice.length] using hj
    rw [Std.Array.val_to_slice, hq, getElem!_xofBlock _ _ _ _ _ hj', hstr l hl _ (by omega)]
  have h34 : ∀ q : Std.Array Std.U8 136#usize, 4 * (q.to_slice.length / 4) = 136 := fun q => by
    simp [Slice.length]
  step as ⟨sl0, hsl0⟩
  step as ⟨a0, back0, ha0, hback0⟩
  step with rej_eta_block_spec eta sl0 (strs 0) 0 (by rw [hsl0]; exact hqr q0 0 (by omega) hq0)
    0#usize a0 (laneE_zero _ _ _) (by simp) as ⟨d0, c0, b0, hd0, hl0⟩
  step as ⟨sl1, hsl1⟩
  step as ⟨a1, back1, ha1, hback1⟩
  step with rej_eta_block_spec eta sl1 (strs 1) 0 (by rw [hsl1]; exact hqr q1 1 (by omega) hq1)
    0#usize a1 (laneE_zero _ _ _) (by simp) as ⟨d1, c1, b1, hd1, hl1⟩
  step as ⟨sl2, hsl2⟩
  step as ⟨a2, back2, ha2, hback2⟩
  step with rej_eta_block_spec eta sl2 (strs 2) 0 (by rw [hsl2]; exact hqr q2 2 (by omega) hq2)
    0#usize a2 (laneE_zero _ _ _) (by simp) as ⟨d2, c2, b2, hd2, hl2⟩
  step as ⟨sl3, hsl3⟩
  step as ⟨a3, back3, ha3, hback3⟩
  step with rej_eta_block_spec eta sl3 (strs 3) 0 (by rw [hsl3]; exact hqr q3 3 (by omega) hq3)
    0#usize a3 (laneE_zero _ _ _) (by simp) as ⟨d3, c3, b3, hd3, hl3⟩
  rw [hsl0, h34, Nat.zero_add] at hl0
  rw [hsl1, h34, Nat.zero_add] at hl1
  rw [hsl2, h34, Nat.zero_add] at hl2
  rw [hsl3, h34, Nat.zero_add] at hl3
  have gset : ∀ (o : Rows4) (l k : ℕ) (i : Usize) (x : Std.Array Std.I32 263#usize), i.val = l →
      l < 4 → (o.set i x).val[k]! = if k = l then x else o.val[k]! := by
    intro o l k i x hi hl
    by_cases hk : k = l
    · subst hk; rw [ite_eq_left rfl]
      simp [Std.Array.set, hi, List.getElem?_set_self (show k < o.val.length by simp; omega)]
    · rw [ite_eq_right hk]; simp [Std.Array.set, List.getElem?_set_ne (show i.val ≠ k by omega)]
  have hinv : X4InvE A (etaNat eta) strs 0 st1 (back3 b3) c0 c1 c2 c3 d0 d1 d2 d3 := by
    refine ⟨hst1, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hback3, hback2, hback1, hback0, gset _ 3 _ 3#usize _ rfl (by omega),
      gset _ 2 _ 2#usize _ rfl (by omega), gset _ 1 _ 1#usize _ rfl (by omega),
      gset _ 0 _ 0#usize _ rfl (by omega)] <;> simp
    · exact ⟨hd0, hl0⟩
    · exact ⟨hd1, hl1⟩
    · exact ⟨hd2, hl2⟩
    · exact ⟨hd3, hl3⟩
  step with eta_loop0_spec A hA eta strs limit hstr hlim 0 st1 (back3 b3) c0 c1 c2 c3 d0 d1 d2 d3
    hinv as ⟨o4, hv4⟩
  have hcast : (UScalar.cast .Usize start).val = start.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  step as ⟨u0, hu0⟩
  have hu0' : u0.val = start.val := by rw [hu0, hcast]
  step as ⟨mx, hmx⟩
  apply WP.spec_bind (Pₘ := fun e : Usize => e.val = min re.length (start.val + 4))
  · split
    · rw [WP.spec_ok]; simp only [Slice.length] at *; scalar_tac
    · rw [WP.spec_ok]; simp only [Slice.length] at *; scalar_tac
  intro e he
  step as ⟨u1, hu1⟩
  have hu1' : u1.val = start.val := by rw [hu1, hcast]
  step with eta_loop1_spec o4 (fun l n => (etaAcc (etaNat eta) (strs l) limit)[n]!) hv4 u1 e
    (by rw [hu1', he]; simp only [Slice.length] at *; scalar_tac)
    re (by rw [he]; omega) as ⟨m, hm1, hm2, hm3⟩
  refine ⟨hm1, fun k hk hkl n hn => ?_, fun j hj => hm3 j (by rw [hu1', he]; omega)⟩
  rw [hm2 _ (by rw [hu1']; omega) (by rw [he]; omega) n hn,
    show (start.val + k) % 4 = k by omega]

/-- The first `limit + 136` bytes of the SHAKE256 stream of row `r` of `s1`, `s2`. -/
def etaStream (seed : List Std.U8) (limit r : ℕ) : List Std.U8 :=
  (List.range (limit + 136)).map (xofOut (shake256State (etaSeed seed r)) 136)

theorem getElem!_etaStream (seed : List Std.U8) (limit r i : ℕ) (hi : i < limit + 136) :
    (etaStream seed limit r)[i]! = xofOut (shake256State (etaSeed seed r)) 136 i := by
  rw [getElem!_pos _ i (by simp [etaStream]; omega)]; simp [etaStream]

/-- **`sample_s1_and_s2`**: row `r` of the vector takes the first 256 coefficients of the SHAKE256
stream of its seed. The crate always samples four rows at a time, so the streams of the rows up to
the next multiple of four must give 256 coefficients within `limit` bytes. -/
theorem sample_s1_and_s2_spec (eta : constants.Eta) (seed : Slice Std.U8)
    (hseed : seed.length = 64) (v : Slice Poly) (hlen : v.length ≤ 64) (limit : ℕ)
    (hlim : ∀ r < 4 * ((v.length + 3) / 4),
      256 ≤ (etaAcc (etaNat eta) (etaStream seed.val limit r) limit).length) :
    samplex4.sample_s1_and_s2 portableOps
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta seed v
      ⦃ m => m.length = v.length ∧ ∀ r < v.length, ∀ n < 256,
        coeffZ (m.val[r]!).simd_units n = (etaAcc (etaNat eta) (etaStream seed.val limit r) limit)[n]! ⦄ := by
  unfold samplex4.sample_s1_and_s2 samplex4.sample_s1_and_s2_loop
  have four : ∀ (start : Std.U16) (m : Slice Poly), start.val % 4 = 0 → start.val ≤ v.length →
      start.val < 4 * ((v.length + 3) / 4) → m.length = v.length →
      sample.sample_four_error_ring_elements portableOps
        hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta seed
        start m ⦃ m' => m'.length = v.length ∧
          (∀ k < 4, start.val + k < v.length → ∀ n < 256, coeffZ (m'.val[start.val + k]!).simd_units n =
            (etaAcc (etaNat eta) (etaStream seed.val limit (start.val + k)) limit)[n]!) ∧
          ∀ j, (j < start.val ∨ start.val + 4 ≤ j) → m'.val[j]! = m.val[j]! ⦄ := by
    intro start m h4 hle hlt hml
    apply WP.spec_mono (four_error_spec eta seed hseed start h4 (by scalar_tac) m (by omega)
      (fun l => etaStream seed.val limit (start.val + l)) limit
      (fun l hl i hi => getElem!_etaStream _ _ _ _ hi) (fun l hl => hlim _ (by omega)))
    rintro m' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, hml], fun k hk hkl => h2 k hk (by omega), h3⟩
  step as ⟨q, hq⟩
  refine WP.spec_bind (Pₘ := fun m : Slice Poly => m.length = v.length ∧ ∀ r < 4 * q.val,
      ∀ n < 256, coeffZ (m.val[r]!).simd_units n =
        (etaAcc (etaNat eta) (etaStream seed.val limit r) limit)[n]!)
    (range_loop_spec _ q (fun i (m : Slice Poly) => m.length = v.length ∧ ∀ r < 4 * i,
      ∀ n < 256, coeffZ (m.val[r]!).simd_units n =
        (etaAcc (etaNat eta) (etaStream seed.val limit r) limit)[n]!) _ ?_ ?_ 0#usize v (by simp)
      ⟨rfl, fun r hr => by simp at hr⟩) ?_
  · rintro i m hi ⟨hml, hdone⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i q hi
    simp only [samplex4.sample_s1_and_s2_loop.body, hn, bind_ok]
    have hq4 : 4 * q.val ≤ v.length := by have := hq; simp [Slice.length] at this ⊢; omega
    step as ⟨c, hc⟩
    step as ⟨s, hs⟩
    have hcv : c.val = i.val := by
      rw [hc, UScalar.cast_val_eq]; simp only [UScalarTy.U16_numBits_eq]
      apply Nat.mod_eq_of_lt; omega
    have hsv : s.val = 4 * i.val := by rw [hs, hcv]
    step with four s m (by omega) (by omega) (by omega) hml as ⟨m', h1, h2, h3⟩
    refine ⟨i', m', hi', h1, fun r hr n hn => ?_, rfl⟩
    by_cases hr4 : r < 4 * i.val
    · rw [h3 r (by omega)]; exact hdone r hr4 n hn
    · have := h2 (r - s.val) (by omega) (by omega) n hn
      rwa [show s.val + (r - s.val) = r by omega] at this
  · rintro i m hi ⟨hml, hdone⟩
    have hb : samplex4.sample_s1_and_s2_loop.body portableOps
        hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4 eta seed
        ⟨i, q⟩ m = ok (done m) := by
      simp [samplex4.sample_s1_and_s2_loop.body, Bridge.Refine.next_of_not_lt i q (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hml, hdone⟩
  · rintro m ⟨hml, hdone⟩
    have hqv : q.val = v.length / 4 := by have := hq; simp [Slice.length] at this ⊢; omega
    step as ⟨rm, hrm⟩
    have hrmv : rm.val = v.length % 4 := by have := hrm; simp [Slice.length] at this ⊢; omega
    split
    · rename_i hne
      step as ⟨st, hst⟩
      step as ⟨st16, hst16⟩
      have hstv : st16.val = 4 * q.val := by
        rw [hst16, UScalar.cast_val_eq]; simp only [UScalarTy.U16_numBits_eq]
        have hst' : st.val = 4 * q.val := by
          have := hst; simp [Slice.length] at this hrmv hqv ⊢; omega
        rw [hst', Nat.mod_eq_of_lt (by omega)]
      have hrm0 : rm.val ≠ 0 := by
        simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv] at hne; simpa using hne
      step with four st16 m (by omega) (by omega) (by omega) hml as ⟨m', h1, h2, h3⟩
      refine ⟨h1, fun r hr n hn => ?_⟩
      by_cases hr4 : r < 4 * q.val
      · rw [h3 r (by omega)]; exact hdone r hr4 n hn
      · have := h2 (r - st16.val) (by omega) (by omega) n hn
        rwa [show st16.val + (r - st16.val) = r by omega] at this
    · rename_i heq
      rw [WP.spec_ok]
      have hrm0 : rm.val = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv] at heq; simpa using heq
      exact ⟨hml, fun r hr n hn => hdone r (by omega) n hn⟩

end Bridge.MlDsa
