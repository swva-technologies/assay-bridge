module

public import Bridge.MlDsa.Unpack

/-!
# Key and signature encodings in `libcrux-ml-dsa`

The crate packs a key or a signature by writing each polynomial into its own run of bytes, and
unpacks it by reading the runs back. The specifications here say which bits each run holds, as
`PackedBits` of the coefficients for packing and as `bitsNat` of the bits of the run (`window`) for
unpacking, in the forms `Bridge.MlDsa.EncodingBits` gives the model's encodings.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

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

end Bridge.MlDsa
