module

public import Bridge.MlDsa.Unpack
public import Bridge.MlDsa.Hash

/-!
# Key and signature encodings in `libcrux-ml-dsa`

The crate packs a key or a signature by writing each polynomial into its own run of bytes, and
unpacks it by reading the runs back. The specifications here say which bits each run holds, as
`PackedBits` of the coefficients for packing and as `bitsNat` of the bits of the run (`window`) for
unpacking, in the forms `Bridge.MlDsa.EncodingBits` gives the model's encodings.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open MLDSA MLDSA.Concrete

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine

/-- Entries `off`, …, `off + W - 1` of `l`. -/
def window {α : Type} (l : List α) (off W : ℕ) : List α := (l.drop off).take W

/-- Writing `s` at `a` leaves `s` there. -/
theorem window_setSlice_self {α : Type} [Inhabited α] (l s : List α) (a : ℕ) (h : a + s.length ≤ l.length) :
    window (l.setSlice! a s) a s.length = s := by
  apply List.ext_getElem (by simp [window, List.length_setSlice!]; omega)
  intro k h1 h2
  have hk : k < s.length := h2
  have := setSlice!_getElem! l s a (a + k) h
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at this
  simp only [window, List.getElem_take, List.getElem_drop]
  rw [← getElem!_pos s k hk, ← this, getElem!_pos _ _ (by simp [List.length_setSlice!]; omega)]

/-- Writing at `a` leaves windows outside the written run unchanged. -/
theorem window_setSlice_disjoint {α : Type} [Inhabited α] (l s : List α) (a off W : ℕ)
    (h : a + s.length ≤ l.length) (hd : off + W ≤ a ∨ a + s.length ≤ off) :
    window (l.setSlice! a s) off W = window l off W := by
  apply List.ext_getElem (by simp [window, List.length_setSlice!])
  intro k h1 h2
  have hk : k < W ∧ off + k < l.length := by simp [window] at h2; omega
  have := setSlice!_getElem! l s a (off + k) h
  rw [ite_eq_right (by omega)] at this
  simp only [window, List.getElem_take, List.getElem_drop]
  rw [← getElem!_pos l (off + k) hk.2, ← this, getElem!_pos _ _ (by simp [List.length_setSlice!]; omega)]

/-- `l[a..b]` is the window at `a` of width `b - a`. -/
theorem slice_eq_window {α : Type} (l : List α) (a b : ℕ) : l.slice a b = window l a (b - a) := rfl

/-! ## The public key -/

/-- A packed `t1` polynomial has 320 bytes. -/
@[step]
theorem t1s_size_spec : constants.RING_ELEMENT_OF_T1S_SIZE ⦃ r => r.val = 320 ⦄ := by
  unfold constants.RING_ELEMENT_OF_T1S_SIZE constants.BITS_IN_UPPER_PART_OF_T
    constants.FIELD_MODULUS_MINUS_ONE_BIT_LENGTH constants.BITS_IN_LOWER_PART_OF_T
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- **Packing the public key**: `ρ`, then each polynomial of `t1` as ten-bit numbers. -/
theorem verification_key_serialize_spec (seed : Slice Std.U8) (hseed : seed.length = 32)
    (t1 : Slice Poly) (ht1 : ∀ i < t1.length, ∀ n < 256, 0 ≤ coeffZ (t1.val[i]!).simd_units n)
    (out : Slice Std.U8) (hout : out.length = 32 + 320 * t1.length) :
    encoding.verification_key.generate_serialized portableOps seed t1 out ⦃ r =>
      r.length = out.length ∧ window r.val 0 32 = seed.val ∧ ∀ i < t1.length,
        PackedBits 10 (fun n => (coeffZ (t1.val[i]!).simd_units n).toNat)
          ((window r.val (32 + 320 * i) 320).map toUInt8) ⦄ := by
  unfold encoding.verification_key.generate_serialized
    encoding.verification_key.generate_serialized_loop
  have hol : out.val.length = 32 + 320 * t1.length := hout
  have hsv : seed.val.length = 32 := hseed
  step as ⟨s, back, hs, hsl, hback⟩
  all_goals try (simp [constants.SEED_FOR_A_SIZE]; omega)
  rw [copy_from_slice_eq _ _ _ (by rw [hs]; simp [List.slice, constants.SEED_FOR_A_SIZE]; omega)]
  simp only [bind_ok, core.slice.Slice.iter, enumerate_eq, hback]
  have hA : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  refine iter_loop_spec _ t1 (fun j o => o.length = out.length ∧ window o.val 0 32 = seed.val ∧
    ∀ i < j, PackedBits 10 (fun n => (coeffZ (t1.val[i]!).simd_units n).toNat)
      ((window o.val (32 + 320 * i) 320).map toUInt8)) _ ?_ ?_ _ ⟨?_, ?_, fun i hi => absurd hi (by omega)⟩
  · intro j o hj ⟨hlen, hseed', hinv⟩
    have hov : o.val.length = 32 + 320 * t1.length := by rw [← hol]; exact hlen
    simp only [encoding.verification_key.generate_serialized_loop.body]
    step with iter_next_lt t1 j hj as ⟨o1, it, j', hj', ho, hit⟩
    subst ho hit
    simp only
    step as ⟨c, hc⟩
    step as ⟨i2, hi2⟩
    step as ⟨off, hoff⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, back, hs, hsl, hback⟩
    have hre := ht1 j.val hj
    step with poly_t1_serialize_spec (t1.val[j.val]!) s (by rw [hsl, hi3, hc]; omega)
      (by simpa using hre) as ⟨r, hr, hrb⟩
    refine ⟨j', _, hj', ?_, ?_, fun i hi => ?_, rfl⟩
    · simp [hback, Slice.length, hov, hol]
    · have hoff' : off.val = 32 + 320 * j.val := by rw [hoff, hi2, hc, hA]; ring
      rw [hback, Slice.setSlice!_val, hoff', window_setSlice_disjoint _ _ _ _ _
        (by simp only [Slice.length] at hr; rw [hr]; nlinarith) (Or.inl (by omega))]
      exact hseed'
    · have hoff' : off.val = 32 + 320 * j.val := by rw [hoff, hi2, hc, hA]; ring
      have hrl : r.val.length = 320 := hr
      rw [hback, Slice.setSlice!_val, hoff']
      by_cases hij : i = j.val
      · subst hij
        rw [← hrl, window_setSlice_self _ _ _ (by rw [hrl]; nlinarith)]
        exact hrb
      · rw [window_setSlice_disjoint _ _ _ _ _ (by rw [hrl]; nlinarith)
          (by rcases Nat.lt_or_gt_of_ne hij with h | h <;> [left; right] <;> nlinarith)]
        exact hinv i (by omega)
  · intro j o hj hinv
    simp only [encoding.verification_key.generate_serialized_loop.body]
    rw [iter_next_ge _ _ (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, hinv.1, hinv.2.1, fun i hi => hinv.2.2 i (by omega)⟩
  · simp [Slice.length, hol]
  · rw [Slice.setSlice!_val, ← hsv, window_setSlice_self _ _ _ (by omega)]

/-- **Unpacking the public key** (after `ρ`): polynomial `i` is read from the `i`-th run of 320
bytes. -/
theorem verification_key_deserialize_spec (rows vkSize : Usize) (serialized : Slice Std.U8)
    (t1 : Slice Poly) (hrows : rows.val = t1.length) (hvk : vkSize.val = 32 + 320 * rows.val)
    (hs : serialized.length = 320 * rows.val) :
    encoding.verification_key.deserialize portableOps rows vkSize serialized t1 ⦃ r =>
      r.length = t1.length ∧ ∀ i < rows.val, ∀ m < 256, coeffZ (r.val[i]!).simd_units m =
        bitsNat 10 (fun t => byteBit (window serialized.val (320 * i) 320) (10 * m + t)) ⦄ := by
  unfold encoding.verification_key.deserialize encoding.verification_key.deserialize_loop
  have hA : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  have hsv : serialized.val.length = 320 * rows.val := hs
  step as ⟨i1, hi1⟩
  have hl : Slice.len serialized = i1 := by scalar_tac
  simp only [hl, massert, ↓reduceIte, bind_ok]
  refine range_loop_spec _ rows (fun j o => o.length = t1.length ∧ ∀ i < j, ∀ m < 256,
    coeffZ (o.val[i]!).simd_units m =
      bitsNat 10 (fun t => byteBit (window serialized.val (320 * i) 320) (10 * m + t))) _ ?_ ?_
    0#usize t1 (by simp) ⟨rfl, fun i hi => absurd hi (by simp)⟩
  · intro j o hj ⟨hlen, hinv⟩
    simp only [encoding.verification_key.deserialize_loop.body]
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j rows hj
    simp only [hn, bind_ok]
    step as ⟨c, hc⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hidx := index_range serialized i2 i4 (by rw [hi2, hi4, hi3, hc]; nlinarith)
      (by rw [hi4, hi3, hc, hsv]; nlinarith)
    simp only [core.slice.index.Slice.index] at hidx
    rw [hidx]
    simp only [bind_ok]
    step as ⟨pre, back, hpre, hback⟩
    have e2 : i2.val = 320 * j.val := by rw [hi2, hc]; ring
    have e4 : i4.val = 320 * j.val + 320 := by rw [hi4, hi3, hc]; ring
    have hb : 320 * j.val + 320 ≤ serialized.val.length := by rw [hsv]; nlinarith
    have hsl : (List.slice i2.val i4.val serialized.val).length = 320 := by
      simp [List.slice]; omega
    refine WP.spec_bind (poly_t1_deserialize_spec _ ?hl pre) (fun r hr => ?_)
    case hl => simpa [Slice.length] using hsl
    rw [WP.spec_ok]
    refine ⟨j', _, hj', ?_, fun i hi m hm => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · rw [hback]
      by_cases hij : i = j.val
      · subst hij
        rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩, hr m hm]
        rw [Slice.from_val, slice_eq_window, e2, e4, show 320 * j.val + 320 - 320 * j.val = 320 by omega]
      · rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Slice.getElem!_Nat_eq]
        exact hinv i (by omega) m hm
  · intro j o hj hinv
    simp only [encoding.verification_key.deserialize_loop.body]
    rw [Bridge.Refine.next_of_not_lt j rows (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, hinv⟩

/-! ## The secret key -/

/-- `next` on a slice iterator before the end. -/
theorem sliceIter_next_lt {T : Type} [Inhabited T] (s : Slice T) (i : ℕ) (hi : i < s.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i]!, ⟨s, i + 1⟩) := by
  have hi' : i < s.len.val := by simpa using hi
  simp only [core.slice.iter.IteratorSliceIter.next, hi', ↓reduceDIte]
  rw [getElem!_pos s.val i hi]
  rfl

/-- `next` on a slice iterator at the end. -/
theorem sliceIter_next_ge {T : Type} (s : Slice T) (i : ℕ) (hi : s.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  have hi' : ¬ i < s.len.val := by simp [Slice.length] at hi; simp; omega
  simp only [core.slice.iter.IteratorSliceIter.next, hi', ↓reduceDIte]

/-- **Loop rule for a slice iterator, with an invariant.** -/
theorem sliceIter_loop_spec {T σ β : Type}
    (body : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) β))
    (s : Slice T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : ℕ) (st : σ), j < s.length → Inv j st →
      body (⟨s, j⟩, st) ⦃ r => ∃ st' : σ, Inv (j + 1) st' ∧ r = ControlFlow.cont (⟨s, j + 1⟩, st') ⦄)
    (hdone : ∀ (st : σ), Inv s.length st → body (⟨s, s.length⟩, st) ⦃ r => ∃ b, r = ControlFlow.done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (⟨s, 0⟩, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => s.length - x.1.i)
    (fun x => x.1.slice = s ∧ x.1.i ≤ s.length ∧ Inv x.1.i x.2)
  · rintro ⟨⟨s', i⟩, st⟩ ⟨hs, hj, hinv⟩
    dsimp only at hs hj hinv ⊢
    subst hs
    by_cases h : i < s'.length
    · apply WP.spec_mono (hstep i st h hinv)
      rintro r ⟨st', hs', rfl⟩
      refine ⟨⟨rfl, ?_, hs'⟩, ?_⟩ <;> simp only <;> omega
    · have he : i = s'.length := by omega
      subst he
      apply WP.spec_mono (hdone st hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨rfl, by simp, h0⟩

/-- A packed `t0` polynomial has 416 bytes. -/
@[step]
theorem t0s_size_spec : constants.RING_ELEMENT_OF_T0S_SIZE ⦃ r => r.val = 416 ⦄ := by
  unfold constants.RING_ELEMENT_OF_T0S_SIZE constants.BITS_IN_LOWER_PART_OF_T
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

/-- The secret key's loop over `s1` and `s2`: each polynomial packed in its own run of `W` bytes
from `off` on; anything `Keep` says about the bytes before `off` stays true. -/
theorem sk_loop0_spec (eta : constants.Eta) (W : Usize) (hW : W.val = 32 * etaWidth eta)
    (ps : Slice Poly)
    (hs : ∀ i < ps.length, ∀ n < 256, -etaInt eta ≤ coeffZ (ps.val[i]!).simd_units n ∧
      coeffZ (ps.val[i]!).simd_units n ≤ etaInt eta)
    (out : Slice Std.U8) (off : Usize) (hfit : off.val + W.val * ps.length ≤ out.length)
    (Keep : List Std.U8 → Prop)
    (hkeep : ∀ (l v : List Std.U8) (a : ℕ), off.val ≤ a → a + v.length ≤ l.length → Keep l →
      Keep (l.setSlice! a v))
    (hk0 : Keep out.val) :
    encoding.signing_key.generate_serialized_loop0 portableOps ⟨0#usize, Slice.len ps⟩ eta W ps
      out off ⦃ o off' => o.length = out.length ∧ off'.val = off.val + W.val * ps.length ∧
        Keep o.val ∧ ∀ i < ps.length, PackedBits (etaWidth eta)
          (fun n => (etaInt eta - coeffZ (ps.val[i]!).simd_units n).toNat)
          ((window o.val (off.val + W.val * i) W.val).map toUInt8) ⦄ := by
  unfold encoding.signing_key.generate_serialized_loop0
  have hol : out.val.length = out.length := rfl
  refine range_loop_spec _ (Slice.len ps) (fun j (st : Slice Std.U8 × Usize) =>
      st.1.length = out.length ∧ st.2.val = off.val + W.val * j ∧ Keep st.1.val ∧
      ∀ i < j, PackedBits (etaWidth eta)
          (fun n => (etaInt eta - coeffZ (ps.val[i]!).simd_units n).toNat)
          ((window st.1.val (off.val + W.val * i) W.val).map toUInt8)) _ ?_ ?_
    0#usize (out, off) (by simp) ⟨rfl, by simp, hk0, fun i hi => absurd hi (by simp)⟩
  · rintro j ⟨o, of⟩ hj ⟨hlen, hof, hk, hinv⟩
    dsimp only at hlen hof hk hinv
    have hj' : j.val < ps.length := by simpa using hj
    simp only [encoding.signing_key.generate_serialized_loop0.body]
    obtain ⟨j', hj'', hn⟩ := Bridge.Refine.next_of_lt j (Slice.len ps) hj
    simp only [hn, bind_ok]
    step as ⟨pre, hpre⟩
    have hfit' : of.val + W.val ≤ o.val.length := by
      rw [hof]; simp only [Slice.length] at hlen hfit; rw [hlen]; nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    have hpre' : pre = ps.val[j.val]! := by rw [hpre, getElem!_pos ps.val j.val hj']
    subst hpre'
    refine WP.spec_bind (poly_error_serialize_spec eta _ sl ?hl (hs j.val hj')) (fun r ⟨hr, hrb⟩ => ?_)
    case hl => rw [hsll, hi1, ← hW]; omega
    rw [WP.spec_ok]
    have hrl : r.val.length = W.val := by simp only [Slice.length] at hr; rw [hr, hW]
    have hofs : of.val + r.val.length ≤ o.val.length := by rw [hrl]; exact hfit'
    refine ⟨j', _, hj'', ?_, ?_, ?_, fun i hi => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · simp only; rw [hi1, hof]; ring
    · simp only [hback, Slice.setSlice!_val]
      exact hkeep _ _ _ (by rw [hof]; omega) hofs hk
    · simp only [hback, Slice.setSlice!_val]
      by_cases hij : i = j.val
      · subst hij
        rw [← hof, ← hrl, window_setSlice_self _ _ _ hofs]
        exact hrb
      · rw [window_setSlice_disjoint _ _ _ _ _ hofs
          (by rw [hrl, hof]; rcases Nat.lt_or_gt_of_ne hij with h | h <;> [left; right] <;> nlinarith)]
        exact hinv i (by omega)
  · rintro j ⟨o, of⟩ hj hinv
    simp only [encoding.signing_key.generate_serialized_loop0.body]
    rw [Bridge.Refine.next_of_not_lt j (Slice.len ps) (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done (o, of))) _
    rw [WP.spec_ok]
    refine ⟨(o, of), rfl, ?_⟩
    simpa using hinv

/-- The secret key's loop over `t0`: each polynomial packed in its own run of 416 bytes from
`off` on. -/
theorem sk_loop1_spec (ps : Slice Poly)
    (hs : ∀ i < ps.length, ∀ n < 256, -2 ^ 12 < coeffZ (ps.val[i]!).simd_units n ∧
      coeffZ (ps.val[i]!).simd_units n ≤ 2 ^ 12)
    (out : Slice Std.U8) (off : Usize) (hfit : off.val + 416 * ps.length ≤ out.length)
    (Keep : List Std.U8 → Prop)
    (hkeep : ∀ (l v : List Std.U8) (a : ℕ), off.val ≤ a → a + v.length ≤ l.length → Keep l →
      Keep (l.setSlice! a v))
    (hk0 : Keep out.val) :
    encoding.signing_key.generate_serialized_loop1 portableOps ⟨ps, 0⟩ out off ⦃ o =>
      o.length = out.length ∧ Keep o.val ∧ ∀ i < ps.length, PackedBits 13
          (fun n => (4096 - coeffZ (ps.val[i]!).simd_units n).toNat)
          ((window o.val (off.val + 416 * i) 416).map toUInt8) ⦄ := by
  unfold encoding.signing_key.generate_serialized_loop1
  refine sliceIter_loop_spec _ ps (fun j (st : Slice Std.U8 × Usize) =>
      st.1.length = out.length ∧ st.2.val = off.val + 416 * j ∧ Keep st.1.val ∧
      ∀ i < j, PackedBits 13 (fun n => (4096 - coeffZ (ps.val[i]!).simd_units n).toNat)
          ((window st.1.val (off.val + 416 * i) 416).map toUInt8)) _ ?_ ?_
    (out, off) ⟨rfl, by simp, hk0, fun i hi => absurd hi (by simp)⟩
  · rintro j ⟨o, of⟩ hj ⟨hlen, hof, hk, hinv⟩
    dsimp only at hlen hof hk hinv
    simp only [encoding.signing_key.generate_serialized_loop1.body, sliceIter_next_lt ps j hj, bind_ok]
    have hfit' : of.val + 416 ≤ o.val.length := by
      rw [hof]; simp only [Slice.length] at hlen hfit; rw [hlen]; nlinarith
    step as ⟨c, hc⟩
    step as ⟨i1, hi1⟩
    step as ⟨sl, back, hsl, hsll, hback⟩
    refine WP.spec_bind (poly_t0_serialize_spec _ sl ?hl (hs j hj)) (fun r ⟨hr, hrb⟩ => ?_)
    case hl => rw [hsll, hi1, hc]; omega
    step as ⟨of', hof'⟩
    have hrl : r.val.length = 416 := hr
    have hofs : of.val + r.val.length ≤ o.val.length := by rw [hrl]; exact hfit'
    refine ⟨_, ?_, ?_, ?_, fun i hi => ?_, rfl⟩
    · simp [hback, Slice.length, hlen]
    · simp only; rw [hof', hc, hof]; ring
    · simp only [hback, Slice.setSlice!_val]
      exact hkeep _ _ _ (by rw [hof]; omega) hofs hk
    · simp only [hback, Slice.setSlice!_val]
      by_cases hij : i = j
      · subst hij
        rw [← hof, ← hrl, window_setSlice_self _ _ _ hofs]
        exact hrb
      · rw [window_setSlice_disjoint _ _ _ _ _ hofs
          (by rw [hrl, hof]; rcases Nat.lt_or_gt_of_ne hij with h | h <;> [left; right] <;> nlinarith)]
        exact hinv i (by omega)
  · rintro ⟨o, of⟩ hinv
    simp only [encoding.signing_key.generate_serialized_loop1.body,
      sliceIter_next_ge ps ps.length le_rfl, bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, hinv.1, hinv.2.2.1, hinv.2.2.2⟩

/-- The portable SHAKE256 of the crate's hash traits. -/
abbrev portableShake256 : hash_functions.shake256.DsaXof hash_functions.portable.Shake256 :=
  hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof

/-- **Packing the secret key**: `ρ`, `K`, `tr = H(pk, 64)`, then `s1` and `s2` with the bits
of `η - s`, then `t0` with the bits of `2^12 - t`. -/
theorem signing_key_serialize_spec (eta : constants.Eta) (W : Usize)
    (hW : W.val = 32 * etaWidth eta) (seedA seedS vk : Slice Std.U8) (hA : seedA.length = 32)
    (hS : seedS.length = 32) (s12 t0 : Slice Poly)
    (hs12 : ∀ i < s12.length, ∀ n < 256, -etaInt eta ≤ coeffZ (s12.val[i]!).simd_units n ∧
      coeffZ (s12.val[i]!).simd_units n ≤ etaInt eta)
    (ht0 : ∀ i < t0.length, ∀ n < 256, -2 ^ 12 < coeffZ (t0.val[i]!).simd_units n ∧
      coeffZ (t0.val[i]!).simd_units n ≤ 2 ^ 12)
    (out : Slice Std.U8) (hout : out.length = 128 + W.val * s12.length + 416 * t0.length) :
    encoding.signing_key.generate_serialized portableOps portableShake256 eta W seedA seedS vk s12
      t0 out ⦃ r => r.length = out.length ∧ window r.val 0 32 = seedA.val ∧
        window r.val 32 32 = seedS.val ∧
        toByteArray (window r.val 64 64) = VCVio.Algorithms.Keccak.shake256 (toByteArray vk.val) 64 ∧
        (∀ i < s12.length, PackedBits (etaWidth eta)
          (fun n => (etaInt eta - coeffZ (s12.val[i]!).simd_units n).toNat)
          ((window r.val (128 + W.val * i) W.val).map toUInt8)) ∧
        ∀ i < t0.length, PackedBits 13 (fun n => (4096 - coeffZ (t0.val[i]!).simd_units n).toNat)
          ((window r.val (128 + W.val * s12.length + 416 * i) 416).map toUInt8) ⦄ := by
  unfold encoding.signing_key.generate_serialized
  have hol : out.val.length = 128 + W.val * s12.length + 416 * t0.length := hout
  have hAv : seedA.val.length = 32 := hA
  have hSv : seedS.val.length = 32 := hS
  have eA : constants.SEED_FOR_A_SIZE.val = 32 := by simp [constants.SEED_FOR_A_SIZE]
  have eS : constants.SEED_FOR_SIGNING_SIZE.val = 32 := by simp [constants.SEED_FOR_SIGNING_SIZE]
  have eH : constants.BYTES_FOR_VERIFICATION_KEY_HASH.val = 64 := by
    simp [constants.BYTES_FOR_VERIFICATION_KEY_HASH]
  step as ⟨i, hi⟩
  step as ⟨sa, backa, hsa, hsal, hbacka⟩
  rw [copy_from_slice_eq _ _ _ (by rw [hsa]; simp [List.slice, hi, eA]; omega)]
  simp only [bind_ok, hbacka]
  step as ⟨i1, hi1⟩
  step as ⟨ss, backs, hss, hssl, hbacks⟩
  rw [copy_from_slice_eq _ _ _ (by rw [hss]; simp [List.slice, hi, hi1, eA, eS]; omega)]
  simp only [bind_ok, hbacks,
    hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.shake256]
  step with shake256_spec vk (Std.Array.repeat 64#usize 0#u8) as ⟨h, hh⟩
  step as ⟨i2, hi2⟩
  step as ⟨sh, backh, hsh, hshl, hbackh⟩
  simp only [lift, bind_ok]
  rw [copy_from_slice_eq _ _ _ (by rw [hsh]; simp [List.slice, hi, hi1, hi2, eA, eS, eH]; omega)]
  simp only [bind_ok, hbackh]
  have ei : i.val = 32 := by rw [hi, eA]
  have ei1 : i1.val = 64 := by rw [hi1, ei, eS]
  have ei2 : i2.val = 128 := by rw [hi2, ei1, eH]
  have hhl : h.val.length = 64 := by simp
  let Keep0 : List Std.U8 → Prop := fun l => window l 0 32 = seedA.val ∧
    window l 32 32 = seedS.val ∧
    toByteArray (window l 64 64) = VCVio.Algorithms.Keccak.shake256 (toByteArray vk.val) 64
  have hk0 : Keep0 (((out.setSlice! 0 seedA.val).setSlice! i.val seedS.val).setSlice! i1.val
      h.to_slice.val).val := by
    simp only [Keep0, Slice.setSlice!_val, Std.Array.val_to_slice, ei, ei1]
    have l1 : 0 + seedA.val.length ≤ out.val.length := by omega
    have l2 : 32 + seedS.val.length ≤ (out.val.setSlice! 0 seedA.val).length := by
      simp [List.length_setSlice!]; omega
    have l3 : 64 + h.val.length ≤ ((out.val.setSlice! 0 seedA.val).setSlice! 32 seedS.val).length := by
      simp [List.length_setSlice!]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [window_setSlice_disjoint _ _ _ _ _ l3 (Or.inl (by omega)),
        window_setSlice_disjoint _ _ _ _ _ l2 (Or.inl (by omega))]
      have e := window_setSlice_self _ _ _ l1
      rw [hAv] at e
      exact e
    · have e := window_setSlice_self _ _ _ l2
      rw [hSv] at e
      rw [window_setSlice_disjoint _ _ _ _ _ l3 (Or.inl (by omega)), e]
    · have e := window_setSlice_self _ _ _ l3
      rw [hhl] at e
      rw [e, hh]
  have hL0 : (((out.setSlice! 0 seedA.val).setSlice! i.val seedS.val).setSlice! i1.val
      h.to_slice.val).length = out.length := by simp [Slice.length, List.length_setSlice!]
  refine WP.spec_bind (sk_loop0_spec eta W hW s12 hs12 _ i2 (by rw [hL0, ei2, hout]; omega) Keep0
    (fun l v a ha hav hk => ?_) hk0) ?_
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨?_, ?_, ?_⟩
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k1
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k2
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k3
  rintro ⟨o, off'⟩ ⟨hol', hoff', hk', hp⟩
  simp only [core.slice.Slice.iter, bind_ok]
  let Keep1 : List Std.U8 → Prop := fun l => Keep0 l ∧ ∀ i < s12.length, PackedBits (etaWidth eta)
    (fun n => (etaInt eta - coeffZ (s12.val[i]!).simd_units n).toNat)
    ((window l (128 + W.val * i) W.val).map toUInt8)
  refine WP.spec_mono (sk_loop1_spec t0 ht0 o off' (by rw [hol', hL0, hoff', ei2, hout]) Keep1
    (fun l v a ha hav hk => ?_) ⟨hk', fun i hi => by rw [← ei2]; exact hp i hi⟩) ?_
  · obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hk
    rw [hoff', ei2] at ha
    refine ⟨⟨?_, ?_, ?_⟩, fun i hi => ?_⟩
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k1
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k2
    · rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k3
    · have hm := Nat.mul_le_mul_left W.val (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hm
      rw [window_setSlice_disjoint _ _ _ _ _ hav (Or.inl (by omega))]; exact k4 i hi
  rintro r ⟨hrl, ⟨⟨k1, k2, k3⟩, k4⟩, k5⟩
  refine ⟨by rw [hrl, hol', hL0], k1, k2, k3, k4, fun i hi => ?_⟩
  have := k5 i hi
  rwa [hoff', ei2] at this

/-! ## Unpacking the secret key's vectors, then the NTT -/

/-- `nttZ a n` for `n < 256` reads `a` only below 256. -/
theorem nttZ_congr {a b : ℕ → Coeff} (h : ∀ m < 256, a m = b m) :
    ∀ n < 256, nttZ a n = nttZ b n := by
  have h1 := fun m (hm : m < 256) => fwdLayer_congr 0 (by norm_num) h hm
  have h2 := fun m (hm : m < 256) => fwdLayer_congr 1 (by norm_num) h1 hm
  have h3 := fun m (hm : m < 256) => fwdLayer_congr 2 (by norm_num) h2 hm
  have h4 := fun m (hm : m < 256) => fwdLayer_congr 3 (by norm_num) h3 hm
  have h5 := fun m (hm : m < 256) => fwdLayer_congr 4 (by norm_num) h4 hm
  have h6 := fun m (hm : m < 256) => fwdLayer_congr 5 (by norm_num) h5 hm
  have h7 := fun m (hm : m < 256) => fwdLayer_congr 6 (by norm_num) h6 hm
  exact fun m hm => fwdLayer_congr 7 (by norm_num) h7 hm

/-- The body of the loops that unpack a vector chunk by chunk, with the polynomial unpacker `f`,
and apply the NTT to each polynomial. -/
def deserNttBody (f : Slice Std.U8 → Poly → Result Poly)
    (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8) × Slice Poly) :
    Result (ControlFlow (core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.ChunksExact Std.U8) × Slice Poly) (Slice Poly)) := do
  let (o, iter1) ← core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorChunksExact Std.U8) x.1
  match o with
  | none => ok (done x.2)
  | some p =>
    let (i, bytes) := p
    let (pre, index_mut_back) ← Slice.index_mut_usize x.2 i
    let pre1 ← f bytes pre
    let ring_elements1 := index_mut_back pre1
    let (pre2, index_mut_back1) ← Slice.index_mut_usize ring_elements1 i
    let pre3 ← ntt.ntt portableOps pre2
    ok (cont (iter1, index_mut_back1 pre3))

/-- **Unpacking a vector chunk by chunk, then the NTT of each polynomial**: polynomial `i` is the
NTT of the coefficients `g m` of the bits of chunk `i`. -/
theorem deser_ntt_vec_spec (f : Slice Std.U8 → Poly → Result Poly) (W B : ℕ) (hW : 0 < W)
    (hB : B + 8 * 6285312 < 2 ^ 31) (g : ℕ → (ℕ → Bool) → ℤ)
    (hf : ∀ (s : Slice Std.U8) (p : Poly), s.length = W →
      f s p ⦃ r => ∀ m < 256, coeffZ r.simd_units m = g m (byteBit s.val) ⦄)
    (hg : ∀ m < 256, ∀ bit, -(B : ℤ) ≤ g m bit ∧ g m bit ≤ B)
    (serialized : Slice Std.U8) (ce : core.slice.iter.ChunksExact Std.U8)
    (hce : ∀ j < ce.chunks.length, (ce.chunks[j]!).val = (serialized.val.drop (W * j)).take W)
    (hlen : ce.chunks.length = serialized.length / W) (hcl : ce.chunks.length ≤ Usize.max)
    (re : Slice Poly) (hK : ce.chunks.length ≤ re.length) :
    loop (deserNttBody f) (⟨⟨ce.chunks, ce.remainder⟩, 0#usize⟩, re) ⦃ r =>
      r.length = re.length ∧ ∀ i < ce.chunks.length, (∀ n < 256, coeffQ (r.val[i]!).simd_units n =
        nttZ (fun m => ((g m (byteBit (window serialized.val (W * i) W)) : ℤ) : Coeff)) n) ∧
        Bounded (r.val[i]!).simd_units (B + 8 * 6285312) ⦄ := by
  refine chunk_loop_spec _ ce.chunks ce.remainder (fun j (o : Slice Poly) => o.length = re.length ∧
    ∀ i < j, (∀ n < 256, coeffQ (o.val[i]!).simd_units n =
      nttZ (fun m => ((g m (byteBit (window serialized.val (W * i) W)) : ℤ) : Coeff)) n) ∧
      Bounded (o.val[i]!).simd_units (B + 8 * 6285312)) _ ?_ ?_
    re ⟨rfl, fun i hi => absurd hi (by omega)⟩
  · intro j o hj ⟨hol, hinv⟩
    simp only [deserNttBody]
    step with chunk_next_lt ce.chunks ce.remainder j hj hcl as ⟨o1, it, j', hj', ho, hit⟩
    subst ho hit
    simp only
    step as ⟨pre, back, hpre, hback⟩
    have hcw : (ce.chunks[j.val]!).length = W := by
      have h1 := (Nat.le_div_iff_mul_le hW).1 (show j.val + 1 ≤ serialized.length / W by omega)
      simp only [Slice.length] at h1
      simp only [Slice.length, hce j.val hj, List.length_take, List.length_drop]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h1
      omega
    step with hf _ pre hcw as ⟨p1, hp1⟩
    step as ⟨pre2, back2, hpre2, hback2⟩
    all_goals try (rw [hback]; simp only [Slice.set_length]; omega)
    have hjo : j.val < o.length := by omega
    have hpre2' : pre2 = p1 := by
      have e : (back p1).val[j.val]! = p1 := by
        rw [hback, ← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by omega⟩]
      rw [hpre2, ← getElem!_pos (back p1).val j.val (by rw [hback]; simp [Slice.length] at hjo ⊢; omega)]
      exact e
    subst hpre2'
    have hbd : Bounded pre2.simd_units B := fun n hn => by rw [hp1 n hn]; exact hg n hn _
    step with poly_ntt_spec B pre2 hbd (by exact_mod_cast hB) as ⟨p3, hq, hb3⟩
    refine ⟨j', _, hj', ?_, fun i hi => ?_, rfl⟩
    · simp [hback2, hback, Slice.length, hol]
    · rw [hback2, hback]
      by_cases hij : i = j.val
      · subst hij
        rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simp; omega⟩]
        refine ⟨fun n hn => ?_, hb3⟩
        rw [hq n hn]
        refine nttZ_congr (fun m hm => ?_) n hn
        simp only [coeffQ, hp1 m hm, ← hce j.val hj, window]
      · rw [← Slice.getElem!_Nat_eq, Slice.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Slice.getElem!_Nat_set_ne _ _ _ _ (by omega), Slice.getElem!_Nat_eq]
        exact hinv i (by omega)
  · intro j o hj hinv
    simp only [deserNttBody]
    rw [chunk_next_ge _ _ _ (by omega)]
    simp only [bind_ok]
    show WP.spec (ok (done o)) _
    rw [WP.spec_ok]
    exact ⟨o, rfl, hinv⟩

/-- **`t0` of the secret key, unpacked and in the NTT domain.** -/
theorem t0_deserialize_vec_ntt_spec (serialized : Slice Std.U8) (K : ℕ)
    (hs : serialized.length = 416 * K) (re : Slice Poly) (hK : K ≤ re.length) :
    encoding.t0.deserialize_to_vector_then_ntt portableOps serialized re ⦃ r =>
      r.length = re.length ∧ ∀ i < K, (∀ n < 256, coeffQ (r.val[i]!).simd_units n =
        nttZ (fun m => ((4096 - bitsNat 13 (fun t =>
          byteBit (window serialized.val (416 * i) 416) (13 * m + t)) : ℤ) : Coeff)) n) ∧
        Bounded (r.val[i]!).simd_units (2 ^ 26) ⦄ := by
  unfold encoding.t0.deserialize_to_vector_then_ntt encoding.t0.deserialize_to_vector_then_ntt_loop
  step as ⟨c, hc⟩
  step with chunks_exact_spec serialized c (by omega) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have hbody : (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8) ×
      Slice Poly => encoding.t0.deserialize_to_vector_then_ntt_loop.body portableOps x.1 x.2) =
      deserNttBody (fun s p => encoding.t0.deserialize portableOps s p) := by
    funext x
    unfold encoding.t0.deserialize_to_vector_then_ntt_loop.body deserNttBody
    rfl
  rw [hbody]
  have hK' : ce.chunks.length = K := by rw [hlen, hs, hc]; simp
  rw [hc] at hce hlen
  refine WP.spec_mono (deser_ntt_vec_spec _ 416 4096 (by norm_num) (by norm_num)
    (fun m bit => 4096 - bitsNat 13 (fun t => bit (13 * m + t)))
    (fun s p hs => poly_t0_deserialize_spec s hs p)
    (fun m _ bit => ⟨by have := bitsNat_lt 13 (fun t => bit (13 * m + t)); push_cast; omega,
      by push_cast; omega⟩)
    serialized ce hce hlen (by have h := re.property; simp only [Slice.length] at hK; omega) re (by omega)) ?_
  rintro r ⟨hr, hq⟩
  exact ⟨hr, fun i hi => ⟨(hq i (by omega)).1, fun n hn => by
    have := (hq i (by omega)).2 n hn; constructor <;> omega⟩⟩

/-- **`s1` or `s2` of the secret key, unpacked and in the NTT domain.** -/
theorem error_deserialize_vec_ntt_spec (eta : constants.Eta) (W : Usize)
    (hW : W.val = 32 * etaWidth eta) (serialized : Slice Std.U8) (K : ℕ)
    (hs : serialized.length = W.val * K) (re : Slice Poly) (hK : K ≤ re.length) :
    encoding.error.deserialize_to_vector_then_ntt portableOps eta W serialized re ⦃ r =>
      r.length = re.length ∧ ∀ i < K, (∀ n < 256, coeffQ (r.val[i]!).simd_units n =
        nttZ (fun m => ((etaInt eta - bitsNat (etaWidth eta) (fun t =>
          byteBit (window serialized.val (W.val * i) W.val) (etaWidth eta * m + t)) : ℤ) : Coeff)) n) ∧
        Bounded (r.val[i]!).simd_units (2 ^ 26) ⦄ := by
  unfold encoding.error.deserialize_to_vector_then_ntt
    encoding.error.deserialize_to_vector_then_ntt_loop
  have hw : 0 < etaWidth eta ∧ etaWidth eta ≤ 4 ∧ etaInt eta ≤ 4 ∧ 0 ≤ etaInt eta := by
    cases eta <;> simp [etaWidth, etaInt]
  step with chunks_exact_spec serialized W (by omega) as ⟨ce, hlen, hce⟩
  rw [enumerate_eq]
  simp only [bind_ok]
  have hbody : (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact Std.U8) ×
      Slice Poly => encoding.error.deserialize_to_vector_then_ntt_loop.body portableOps eta x.1 x.2) =
      deserNttBody (fun s p => encoding.error.deserialize portableOps eta s p) := by
    funext x
    unfold encoding.error.deserialize_to_vector_then_ntt_loop.body deserNttBody
    rfl
  rw [hbody]
  have hK' : ce.chunks.length = K := by rw [hlen, hs]; exact Nat.mul_div_cancel_left K (by omega)
  refine WP.spec_mono (deser_ntt_vec_spec _ W.val 15 (by omega) (by norm_num)
    (fun m bit => etaInt eta - bitsNat (etaWidth eta) (fun t => bit (etaWidth eta * m + t)))
    (fun s p hs => poly_error_deserialize_spec eta s (by rw [hs, hW]) p)
    (fun m _ bit => ?_)
    serialized ce hce hlen (by have h := re.property; simp only [Slice.length] at hK; omega) re
      (by omega)) ?_
  · have h1 := bitsNat_lt (etaWidth eta) (fun t => bit (etaWidth eta * m + t))
    have h2 : 2 ^ etaWidth eta ≤ 16 := by
      calc 2 ^ etaWidth eta ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hw.2.1
        _ = 16 := by norm_num
    constructor <;> push_cast <;> omega
  rintro r ⟨hr, hq⟩
  exact ⟨hr, fun i hi => ⟨(hq i (by omega)).1, fun n hn => by
    have := (hq i (by omega)).2 n hn; constructor <;> omega⟩⟩

end Bridge.MlDsa
