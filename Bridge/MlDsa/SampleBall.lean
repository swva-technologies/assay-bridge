module

public import Bridge.MlDsa.SampleEta

/-!
# The challenge and the mask in `libcrux-ml-dsa`

`SampleInBall` (FIPS 204, Algorithm 29) takes eight bytes of SHAKE256 output as signs and then
shuffles: a byte `j` at most the current position `i` moves `c_i := c_j` and puts the next sign at
`j`. The crate does this block by block (`inside_out_shuffle`), and keeps going through a block
once all positions are filled. `ballFeed` is the shuffle on a run of bytes, and the specification
of `sample_challenge_ring_element` gives the coefficients it ends with.

The mask (`ExpandMask`, Algorithm 34) unpacks SHAKE256 output of the seed and a 16-bit separator
with `γ₁`; the crate computes the first four rows with the four-lane hasher and the rest one by
one.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlDsa

open libcrux_ml_dsa Bridge.Refine Bridge.Keccak

/-- The state of the challenge shuffle: the position to fill, the signs not used yet, and the 256
coefficients. -/
abbrev BallC := ℕ × ℕ × List ℤ

/-- One byte of the shuffle (FIPS 204, Algorithm 29): a byte `j` at most the position `i` moves
`c_i := c_j` and sets `c_j` to the next sign; a larger byte is skipped. Nothing happens once all
positions are filled. -/
def ballByte (st : BallC) (j : ℕ) : BallC :=
  if st.1 = 256 then st
  else if j ≤ st.1 then
    (st.1 + 1, st.2.1 / 2,
      (st.2.2.set st.1 (st.2.2[j]!)).set j (1 - 2 * ((st.2.1 % 2 : ℕ) : ℤ)))
  else st

/-- The shuffle on a run of bytes. -/
def ballFeed (st : BallC) (l : List Std.U8) : BallC :=
  l.foldl (fun s b => ballByte s b.val) st

theorem ballFeed_take_succ (st : BallC) (l : List Std.U8) (k : ℕ) (hk : k < l.length) :
    ballFeed st (l.take (k + 1)) = ballByte (ballFeed st (l.take k)) l[k]!.val := by
  rw [List.take_add_one, ballFeed, List.foldl_append, getElem!_pos l k hk]
  simp [List.getElem?_eq_getElem hk, ballFeed]

/-- The crate's state of the shuffle is `st`. -/
def BallRel (st : BallC) (oi : Usize) (signs : Std.U64) (res : Std.Array Std.I32 256#usize)
    (done : Bool) : Prop :=
  oi.val = st.1 ∧ st.1 ≤ 256 ∧ signs.val = st.2.1 ∧ res.val.map (·.val) = st.2.2 ∧
    (done = true ↔ st.1 = 256) ∧ ∀ v ∈ st.2.2, -1 ≤ v ∧ v ≤ 1

/-- **`inside_out_shuffle`** runs the shuffle on its bytes. -/
theorem inside_out_shuffle_spec (rnd : Slice Std.U8) (st : BallC) (oi : Usize) (signs : Std.U64)
    (res : Std.Array Std.I32 256#usize) (hrel : BallRel st oi signs res false) :
    sample.inside_out_shuffle rnd oi signs res ⦃ r =>
      BallRel (ballFeed st rnd.val) r.2.1 r.2.2.1 r.2.2.2 r.1 ⦄ := by
  unfold sample.inside_out_shuffle sample.inside_out_shuffle_loop
  refine range_loop_spec _ rnd.len (fun k (x : Usize × Std.U64 × Std.Array Std.I32 256#usize ×
    Bool) => BallRel (ballFeed st (rnd.val.take k)) x.1 x.2.1 x.2.2.1 x.2.2.2) _ ?_ ?_ 0#usize
    (oi, signs, res, false) (by simp) (by simpa [ballFeed] using hrel)
  · rintro k ⟨o, sg, r, d⟩ hk hinv
    dsimp only at hinv
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt k rnd.len hk
    simp only [sample.inside_out_shuffle_loop.body, hn, bind_ok]
    have hkl : k.val < rnd.val.length := by simpa [Slice.length] using hk
    rw [ballFeed_take_succ _ _ _ hkl]
    generalize ballFeed st (rnd.val.take k.val) = s at hinv ⊢
    obtain ⟨ho, hle, hsg, hr, hd, hv⟩ := hinv
    step as ⟨byte, hbyte⟩
    have hbv : byte = rnd.val[k.val]! := by rw [hbyte, getElem!_pos rnd.val k.val hkl]
    by_cases hd1 : d = true
    · simp only [hd1, ↓reduceIte]
      rw [WP.spec_ok]
      refine ⟨k', _, hk', ?_, rfl⟩
      rw [ballByte, ite_eq_left (hd.mp hd1)]
      exact ⟨ho, hle, hsg, hr, by simp [hd.mp hd1], hv⟩
    · simp only [hd1, Bool.false_eq_true, ↓reduceIte]
      have hs : s.1 < 256 := by
        have : ¬ s.1 = 256 := fun h => hd1 (hd.mpr h); omega
      have hrl : r.val.length = 256 := by simp
      step as ⟨sa, hsa⟩
      have hsav : sa.val = rnd.val[k.val]!.val := by rw [hsa, ← hbv]; simp
      have hj : ∀ v ∈ (s.2.2.set s.1 (s.2.2[rnd.val[k.val]!.val]!)).set (rnd.val[k.val]!.val)
          (1 - 2 * ((s.2.1 % 2 : ℕ) : ℤ)), -1 ≤ v ∧ v ≤ 1 := by
        intro v hvm
        rcases List.mem_or_eq_of_mem_set hvm with hvm | rfl
        · rcases List.mem_or_eq_of_mem_set hvm with hvm | rfl
          · exact hv v hvm
          · by_cases hjl : rnd.val[k.val]!.val < s.2.2.length
            · rw [getElem!_pos s.2.2 _ hjl]; exact hv _ (List.getElem_mem _)
            · rw [getElem!_neg s.2.2 _ hjl]; simp
        · have := Nat.mod_lt s.2.1 (show 2 > 0 by omega)
          constructor <;> omega
      by_cases hjo : sa ≤ o
      · have hjo' : rnd.val[k.val]!.val ≤ s.1 := by
          have : sa.val ≤ o.val := hjo; omega
        simp only [hjo, ↓reduceIte]
        step as ⟨x, hx⟩
        have hxv : x.val = s.2.2[rnd.val[k.val]!.val]! := by
          have h1 : x = r.val[sa.val]! := by rw [hx, getElem!_pos r.val sa.val (by simp; omega)]
          rw [h1, ← hr, ← hsav, getElem!_pos (r.val.map (·.val)) sa.val (by simp; omega),
            getElem!_pos r.val sa.val (by simp; omega)]
          simp
        step as ⟨r2, hr2⟩
        step as ⟨o2, ho2⟩
        step as ⟨b, hb⟩
        step with UScalar.hcast_inBounds_spec .I32 b (by
          have : b.val < 2 := by rw [hb, UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_right (by simp)
          scalar_tac) as ⟨c, hc⟩
        step as ⟨c2, hc2⟩
        step as ⟨c3, hc3⟩
        step as ⟨r3, hr3⟩
        step as ⟨sg2, hsg2, hsg2b⟩
        step as ⟨sl, hsl⟩
        refine ⟨k', _, hk', ?_, rfl⟩
        have hbv' : b.val = s.2.1 % 2 := by
          rw [hb, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by rfl,
            Nat.and_two_pow_sub_one_eq_mod, hsg]
        rw [ballByte, ite_eq_right (by omega), ite_eq_left hjo']
        refine ⟨by simp only; omega, by simp only; omega, ?_, ?_, ?_, hj⟩
        · simp only; rw [hsg2, hsg]; simp [Nat.shiftRight_eq_div_pow]
        · simp only
          rw [hr3, hr2, Std.Array.set_val_eq, Std.Array.set_val_eq, List.map_set, List.map_set, hr,
            hc3, hc2, hc, hbv', hsav, ho]
          simp only [hxv]
        · have : r3.to_slice.len.val = 256 := by simp
          simp only [hsl, decide_eq_true_iff]
          rw [UScalar.eq_equiv, this, ho2, ho]
      · have hjo' : ¬ rnd.val[k.val]!.val ≤ s.1 := by
          have : ¬ sa.val ≤ o.val := hjo; omega
        simp only [hjo, ↓reduceIte, bind_ok]
        step as ⟨sl, hsl⟩
        refine ⟨k', _, hk', ?_, rfl⟩
        rw [ballByte, ite_eq_right (by omega), ite_eq_right hjo']
        refine ⟨ho, hle, hsg, hr, ?_, hv⟩
        have : r.to_slice.len.val = 256 := by simp
        simp only [hsl, decide_eq_true_iff]
        rw [UScalar.eq_equiv, this, ho]
  · rintro k ⟨o, sg, r, d⟩ hk hinv
    have hb : sample.inside_out_shuffle_loop.body rnd ⟨k, rnd.len⟩ o sg r d =
        ok (done (d, o, sg, r)) := by
      simp [sample.inside_out_shuffle_loop.body, Bridge.Refine.next_of_not_lt k rnd.len (by omega)]
    dsimp only at hinv ⊢
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    have : rnd.len.val = rnd.val.length := by simp [Slice.len]
    rw [this, List.take_length] at hinv
    exact hinv

/-- The little-endian number of a list of bytes. -/
def leVal : List Std.U8 → ℕ
  | [] => 0
  | b :: l => b.val + 256 * leVal l

theorem leVal_lt (l : List Std.U8) : leVal l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leVal]
  | cons b l ih =>
    simp only [leVal, List.length_cons]
    have := b.hBounds
    have hb : b.val < 256 := by simpa using b.hBounds
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
    have : leVal l + 1 ≤ 2 ^ (8 * l.length) := ih
    nlinarith

theorem toNat_fromLEBytes (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat = leVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (BitVec.fromLEBytes (b.bv :: l.map U8.bv)).toNat = _
    rw [BitVec.fromLEBytes]
    simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, ih, leVal,
      List.length_cons, List.length_map]
    have hb : b.bv.toNat < 256 := by simpa using b.bv.isLt
    have hl := leVal_lt l
    have e1 : b.bv.toNat % 2 ^ (8 * (l.length + 1)) = b.bv.toNat :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hb (by
        rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
        have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow; nlinarith))
    have e2 : leVal l % 2 ^ (8 * (l.length + 1)) = leVal l :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega)))
    have e3 : leVal l <<< 8 % 2 ^ (8 * (l.length + 1)) = leVal l <<< 8 := by
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftLeft_eq, show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hl (by norm_num)
    rw [e1, e2, e3, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    show _ = b.bv.toNat + _; ring

/-- The shuffle's first state: position `256 - τ`, the signs, and zeros. -/
def ballInit (tau sg : ℕ) : BallC := (256 - tau, sg, List.replicate 256 0)

/-- The first `n` bytes of SHAKE256 of a seed. -/
def ballStr (seed : List Std.U8) (n : ℕ) : List Std.U8 :=
  (List.range n).map (xofOut (shake256State seed) 136)

theorem ballFeed_append (st : BallC) (l r : List Std.U8) :
    ballFeed st (l ++ r) = ballFeed (ballFeed st l) r := by
  simp [ballFeed, List.foldl_append]

theorem ballFeed_done (st : BallC) (h : st.1 = 256) (l : List Std.U8) : ballFeed st l = st := by
  induction l generalizing st with
  | nil => rfl
  | cons b l ih =>
    simp only [ballFeed, List.foldl_cons]
    rw [show ballByte st b.val = st by rw [ballByte, ite_eq_left h]]
    exact ih st h

theorem ballStr_add (seed : List Std.U8) (a b : ℕ) :
    ballStr seed (a + b) = ballStr seed a ++ xofBlock (shake256State seed) 136 a b := by
  simp [ballStr, xofBlock, List.range_add]

theorem ballStr_prefix (seed : List Std.U8) {a b : ℕ} (h : a ≤ b) :
    ∃ r, ballStr seed b = ballStr seed a ++ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, ballStr_add seed a m⟩

theorem length_ballStr (seed : List Std.U8) (n : ℕ) : (ballStr seed n).length = n := by
  simp [ballStr]

/-- Two runs on prefixes of one stream that both finish agree. -/
theorem ballFeed_agree (st : BallC) (seed : List Std.U8) (a b : ℕ) (ha : 8 ≤ a) (hb : 8 ≤ b)
    (h1 : (ballFeed st ((ballStr seed a).drop 8)).1 = 256)
    (h2 : (ballFeed st ((ballStr seed b).drop 8)).1 = 256) :
    ballFeed st ((ballStr seed a).drop 8) = ballFeed st ((ballStr seed b).drop 8) := by
  rcases le_total a b with hab | hab
  · obtain ⟨r, hr⟩ := ballStr_prefix seed hab
    rw [hr, List.drop_append_of_le_length (by rw [length_ballStr]; omega), ballFeed_append,
      ballFeed_done _ h1]
  · obtain ⟨r, hr⟩ := ballStr_prefix seed hab
    rw [hr, List.drop_append_of_le_length (by rw [length_ballStr]; omega), ballFeed_append,
      ballFeed_done _ h2]

/-- A run that finishes on a prefix finishes on any longer prefix. -/
theorem ballFeed_done_mono (st : BallC) (seed : List Std.U8) {a b : ℕ} (ha : 8 ≤ a) (hab : a ≤ b)
    (h : (ballFeed st ((ballStr seed a).drop 8)).1 = 256) :
    (ballFeed st ((ballStr seed b).drop 8)).1 = 256 := by
  obtain ⟨r, hr⟩ := ballStr_prefix seed hab
  rw [hr, List.drop_append_of_le_length (by rw [length_ballStr]; omega), ballFeed_append,
    ballFeed_done _ h]
  exact h

/-- The challenge loop: `m` more blocks after the first. -/
def BallLoopInv (seed : List Std.U8) (init : BallC) (m : ℕ)
    (x : hash_functions.portable.Shake256 × Std.U64 × Std.Array Std.I32 256#usize × Usize × Bool) :
    Prop :=
  x.1 = ⟨permState (shake256State seed) m⟩ ∧
    BallRel (ballFeed init ((ballStr seed (136 * (m + 1))).drop 8)) x.2.2.2.1 x.2.1 x.2.2.1 x.2.2.2.2

/-- **The challenge loop** reads blocks until all positions are filled. -/
theorem challenge_loop_spec (seed : List Std.U8) (init : BallC) (limit : ℕ)
    (hlim : (ballFeed init ((ballStr seed (8 + limit)).drop 8)).1 = 256) (m : ℕ)
    (x : hash_functions.portable.Shake256 × Std.U64 × Std.Array Std.I32 256#usize × Usize × Bool)
    (hx : BallLoopInv seed init m x) :
    sample.sample_challenge_ring_element_loop
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ⦃ r =>
        r.val.map (·.val) = (ballFeed init ((ballStr seed (8 + limit)).drop 8)).2.2 ⦄ := by
  unfold sample.sample_challenge_ring_element_loop
  refine loop_spec_counted _ (BallLoopInv seed init) _ (8 + limit) ?_ m x hx
  rintro n ⟨st, sg, r, o, d⟩ ⟨hst, hrel⟩
  dsimp only at hst hrel
  show WP.spec (sample.sample_challenge_ring_element_loop.body
    hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof st sg r o d) _
  unfold sample.sample_challenge_ring_element_loop.body
  by_cases hd : d = true
  · simp only [hd, ↓reduceIte]
    rw [WP.spec_ok]
    have h1 := hrel.2.2.2.2.1.mp hd
    show r.val.map (·.val) = _
    rw [hrel.2.2.2.1, ballFeed_agree init seed _ _ (by omega) (by omega) h1 hlim]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    simp only [hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.squeeze_next_block]
    step with squeeze_next_block_shake256_spec (shake256State seed) (size_shake256State _) n st hst
      as ⟨blk, st2, hblk, hst2⟩
    step as ⟨sl, hsl⟩
    have hrel' : BallRel (ballFeed init ((ballStr seed (136 * (n + 1))).drop 8)) o sg r false := by
      cases d
      · exact hrel
      · exact absurd rfl hd
    step with inside_out_shuffle_spec sl _ o sg r hrel' as ⟨d2, o2, sg2, r2, hrel2⟩
    refine ⟨⟨hst2, ?_⟩, ?_⟩
    · have e : ballStr seed (136 * (n + 1 + 1)) = ballStr seed (136 * (n + 1)) ++ sl.val := by
        rw [hsl, Std.Array.val_to_slice, hblk, show 136 * (n + 1 + 1) = 136 * (n + 1) + 136 by ring,
          ballStr_add]
        congr 2; ring
      rw [e, List.drop_append_of_le_length (by rw [length_ballStr]; omega), ballFeed_append]
      exact hrel2
    · by_contra hc
      have := ballFeed_done_mono init seed (show 8 ≤ 8 + limit by omega)
        (show 8 + limit ≤ 136 * (n + 1) by omega) hlim
      exact hd (hrel.2.2.2.2.1.mpr this) |>.elim

theorem from_le_bytes_val (a : Std.Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leVal a.val := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, toNat_fromLEBytes]

/-- **`sample_challenge_ring_element` is `SampleInBall`**: the first eight bytes of SHAKE256 of
the seed give the signs, and the shuffle runs on the bytes that follow, if it fills its positions
within `limit` of them. -/
theorem sample_challenge_spec (seed : Slice Std.U8) (hseed : seed.val.length < 136)
    (tau : Usize) (htau : 0 < tau.val ∧ tau.val ≤ 256) (re : Poly) (limit : ℕ)
    (hlim : (ballFeed (ballInit tau.val (leVal (ballStr seed.val 8)))
      ((ballStr seed.val (8 + limit)).drop 8)).1 = 256) :
    sample.sample_challenge_ring_element portableOps
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof seed tau re
      ⦃ r => ∀ n < 256, coeffZ r.simd_units n = (ballFeed (ballInit tau.val (leVal (ballStr seed.val 8)))
        ((ballStr seed.val (8 + limit)).drop 8)).2.2[n]! ⦄ := by
  unfold sample.sample_challenge_ring_element
  simp only [hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.init_absorb_final,
    hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.squeeze_first_block]
  rw [init_absorb_final_shake256_eq _ hseed]
  erw [bind_ok]
  step with squeeze_first_block_shake256_spec (shake256State seed.val) (size_shake256State _) _ rfl
    as ⟨blk, st1, hblk, hst1⟩
  have hb136 : blk.val = ballStr seed.val 136 := by rw [hblk]; simp [xofBlock, ballStr]
  step as ⟨s8, hs8, hs8l⟩
  have hs8l' : s8.val.length = 8 := by simpa [Slice.length] using hs8l
  have htry : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 s8 =
      ok (.Ok (Std.Array.from s8.val (by simpa using hs8l'))) := by
    simp [core.array.TryFromArrayCopySlice.try_from, hs8l']
  rw [htry, bind_ok]
  simp only [core.result.Result.unwrap, bind_ok]
  have hsg : (core.num.U64.from_le_bytes (Std.Array.from s8.val (by simpa using hs8l'))).val =
      leVal (ballStr seed.val 8) := by
    rw [from_le_bytes_val, Std.Array.from_val, hs8, Std.Array.val_to_slice, hb136]
    simp only [List.slice, ballStr, List.drop_zero, Nat.sub_zero, ← List.map_take, List.take_range]
    rfl
  step as ⟨sg, hsg'⟩
  have hsgv : sg.val = leVal (ballStr seed.val 8) := by
    rw [← hsg]; exact congrArg BitVec.toNat hsg'
  step as ⟨s1, hs1⟩
  step as ⟨oi, hoi⟩
  step as ⟨s2, hs2⟩
  have hs1l : s1.len.val = 256 := by rw [hs1, Slice.len_val, Std.Array.length_to_slice]; rfl
  have hzero : (Std.Array.repeat 256#usize 0#i32).val.map (·.val) = List.replicate 256 0 := by
    rw [Std.Array.repeat_val, List.map_replicate]; rfl
  have hrel0 : BallRel (ballInit tau.val (leVal (ballStr seed.val 8))) oi sg
      (Std.Array.repeat 256#usize 0#i32) false := by
    refine ⟨by rw [hoi, hs1l]; rfl, by simp only [ballInit]; omega, hsgv, hzero, ?_, ?_⟩
    · simp only [ballInit, Bool.false_eq_true, false_iff]; omega
    · intro v hv
      simp only [ballInit] at hv
      rw [List.eq_of_mem_replicate hv]; omega
  step with inside_out_shuffle_spec s2 _ oi sg _ hrel0 as ⟨d1, o1, sg1, r1, hrel1⟩
  have hs2v : s2.val = (ballStr seed.val (136 * (0 + 1))).drop 8 := by
    rw [hs2, Std.Array.val_to_slice, hb136]
  rw [hs2v] at hrel1
  step with challenge_loop_spec seed.val _ limit hlim 0 (st1, sg1, r1, o1, d1) ⟨hst1, hrel1⟩
    as ⟨r2, hr2⟩
  step as ⟨s3, hs3⟩
  step with from_i32_array_spec s3 re (by rw [hs3]; simp) as ⟨p, hp⟩
  rename_i n hn
  rw [hp n hn, ← hr2, hs3, Std.Array.val_to_slice,
    getElem!_pos (r2.val.map (·.val)) n (by simp; omega), getElem!_pos r2.val n (by simp; omega)]
  simp

/-- The bytes of a `ByteArray` as `u8`. -/
def bytesU8 (b : ByteArray) : List Std.U8 := b.data.toList.map ofUInt8

theorem eq_bytesU8 (l : List Std.U8) (b : ByteArray) (h : toByteArray l = b) : l = bytesU8 b := by
  subst h; simp [bytesU8, toByteArray, Function.comp_def]

/-- The SHAKE256 output that gives row `r` of the mask: `n` bytes for the seed and the separator
`ds + r`. -/
def maskBytes (seed : List Std.U8) (ds r n : ℕ) : List Std.U8 :=
  bytesU8 (VCVio.Algorithms.Keccak.shake256 (toByteArray (etaSeed seed (ds + r))) n)

/-- **One row of the mask**: `γ₁` minus the runs of `e + 1` bits of SHAKE256 of the seed. -/
theorem sample_mask_ring_element_spec (seed : Std.Array Std.U8 66#usize) (re : Poly) (ge : Usize)
    (hge : ge.val = 17 ∨ ge.val = 19) :
    sample.sample_mask_ring_element portableOps
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof seed re ge
      ⦃ r => ∀ m < 256, coeffZ r.simd_units m = 2 ^ ge.val - bitsNat (ge.val + 1) (fun t =>
        byteBit (bytesU8 (VCVio.Algorithms.Keccak.shake256 (toByteArray seed.val) (32 * (ge.val + 1))))
          ((ge.val + 1) * m + t)) ⦄ := by
  unfold sample.sample_mask_ring_element
  simp only [hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof.shake256]
  rcases hge with h | h
  · rw [h]
    simp only
    step as ⟨s, hs⟩
    step with shake256_spec s _ as ⟨o, ho⟩
    step as ⟨s1, hs1⟩
    have hl : s1.length = 32 * (ge.val + 1) := by rw [hs1, h]; simp
    step with poly_gamma1_deserialize_spec ge (Or.inl h) s1 hl re as ⟨p, hp⟩
    rename_i m hm
    rw [hp m hm, hs1, Std.Array.val_to_slice, eq_bytesU8 _ _ ho, hs, Std.Array.val_to_slice, h]
  · rw [h]
    simp only
    step as ⟨s, hs⟩
    step with shake256_spec s _ as ⟨o, ho⟩
    step as ⟨s1, hs1⟩
    have hl : s1.length = 32 * (ge.val + 1) := by rw [hs1, h]; simp
    step with poly_gamma1_deserialize_spec ge (Or.inr h) s1 hl re as ⟨p, hp⟩
    rename_i m hm
    rw [hp m hm, hs1, Std.Array.val_to_slice, eq_bytesU8 _ _ ho, hs, Std.Array.val_to_slice, h]

/-- Row `k` of the mask is the `γ₁` unpacking of its SHAKE256 output. -/
def MaskRow (seed : List Std.U8) (ds : ℕ) (ge : ℕ) (k : ℕ) (p : Poly) : Prop :=
  ∀ m < 256, coeffZ p.simd_units m = 2 ^ ge - bitsNat (ge + 1) (fun t =>
    byteBit (maskBytes seed ds k (32 * (ge + 1))) ((ge + 1) * m + t))

/-- **The mask loop**: rows `4`, …, `dim - 1`. -/
theorem mask_loop_spec (dim ge : Usize) (hge : ge.val = 17 ∨ ge.val = 19)
    (seed : Std.Array Std.U8 64#usize) (ds : Std.U16) (hds : ds.val + dim.val ≤ Std.U16.max)
    (mask : Slice Poly) (hml : dim.val ≤ mask.length) (h4 : 4 ≤ dim.val)
    (hrows : ∀ k < 4, MaskRow seed.val ds.val ge.val k (mask.val[k]!)) (d4 : Std.U16)
    (hd4 : d4.val = ds.val + 4) :
    sample.sample_mask_vector_loop portableOps
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      ⟨4#usize, dim⟩ ge seed d4 mask ⦃ r => r.1.val = ds.val + dim.val ∧ r.2.length = mask.length ∧
        ∀ k < dim.val, MaskRow seed.val ds.val ge.val k (r.2.val[k]!) ⦄ := by
  unfold sample.sample_mask_vector_loop
  refine range_loop_spec _ dim (fun k (x : Std.U16 × Slice Poly) => x.1.val = ds.val + k ∧
    x.2.length = mask.length ∧ ∀ k' < k, MaskRow seed.val ds.val ge.val k' (x.2.val[k']!)) _ ?_ ?_
    4#usize (d4, mask) (by simp; omega) ⟨by simpa using hd4, rfl, by simpa using hrows⟩
  · rintro k ⟨d, m⟩ hk ⟨hd, hml', hr⟩
    dsimp only at hd hml' hr
    obtain ⟨k', hk', hn⟩ := Bridge.Refine.next_of_lt k dim hk
    simp only [sample.sample_mask_vector_loop.body, hn, bind_ok]
    step as ⟨s, hs⟩
    step with add_error_domain_separator_spec s (by rw [hs]; simp) d as ⟨sd, hsd⟩
    step as ⟨d2, hd2⟩
    have hkl : k.val < m.length := by omega
    step as ⟨pre, back, hpre, hback⟩
    step with sample_mask_ring_element_spec sd pre ge hge as ⟨p, hp⟩
    refine ⟨k', (d2, back p), hk', by simp only; omega, by simp only; rw [hback]; simpa using hml',
      fun k2 hk2 => ?_, rfl⟩
    simp only
    by_cases hkk : k2 = k.val
    · subst hkk
      rw [hback, slice_set_self _ _ _ _ rfl hkl]
      intro n hn
      rw [hp n hn, hsd, hs, Std.Array.val_to_slice, hd, maskBytes]
    · rw [hback, slice_set_ne _ _ _ _ hkk]
      exact hr k2 (by omega)
  · rintro k ⟨d, m⟩ hk ⟨hd, hml', hr⟩
    have hb : sample.sample_mask_vector_loop.body portableOps
        hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof ge seed
        ⟨k, dim⟩ d m = ok (done (d, m)) := by
      simp [sample.sample_mask_vector_loop.body, Bridge.Refine.next_of_not_lt k dim (by omega)]
    dsimp only at hd hml' hr ⊢
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, by omega, hml', hr⟩

/-- **`sample_mask_vector`**: row `k` of the mask is the `γ₁` unpacking of SHAKE256 of the seed
and the separator `ds + k`; the separator moves on by the dimension. -/
theorem sample_mask_vector_spec (dim ge : Usize) (hdim : dim.val = 4 ∨ dim.val = 5 ∨ dim.val = 7)
    (hge : ge.val = 17 ∨ ge.val = 19) (seed : Std.Array Std.U8 64#usize) (ds : Std.U16)
    (hds : ds.val + dim.val ≤ Std.U16.max) (mask : Slice Poly) (hml : dim.val ≤ mask.length) :
    sample.sample_mask_vector portableOps
      hash_functions.portable.Shake256.Insts.Libcrux_ml_dsaHash_functionsShake256DsaXof
      hash_functions.portable.Shake256X4.Insts.Libcrux_ml_dsaHash_functionsShake256XofX4
      dim ge seed ds mask ⦃ r => r.1.val = ds.val + dim.val ∧ r.2.length = mask.length ∧
        ∀ k < dim.val, MaskRow seed.val ds.val ge.val k (r.2.val[k]!) ⦄ := by
  unfold sample.sample_mask_vector
  have hass : (if dim = 4#usize then (ok () : Result Unit)
      else massert ((dim = 5#usize) || (dim = 7#usize))) = ok () := by
    rcases hdim with h | h | h
    · rw [ite_eq_left (by scalar_tac)]
    · rw [ite_eq_right (by scalar_tac)]; simp [massert, show dim = 5#usize by scalar_tac]
    · rw [ite_eq_right (by scalar_tac)]; simp [massert, show dim = 7#usize by scalar_tac]
  rw [hass, bind_ok]
  have hsl : ∀ s : Slice Std.U8, s = seed.to_slice → s.length = 64 := fun s h => by rw [h]; simp
  step as ⟨s0, hs0⟩
  step with add_error_domain_separator_spec s0 (hsl _ hs0) ds as ⟨sd0, hsd0⟩
  step as ⟨s1, hs1⟩
  have hds4 : ds.val + 4 ≤ Std.U16.max := by omega
  step as ⟨i1, hi1⟩
  step with add_error_domain_separator_spec s1 (hsl _ hs1) i1 as ⟨sd1, hsd1⟩
  step as ⟨s2, hs2⟩
  step as ⟨i2, hi2⟩
  step with add_error_domain_separator_spec s2 (hsl _ hs2) i2 as ⟨sd2, hsd2⟩
  step as ⟨s3, hs3⟩
  step as ⟨i3, hi3⟩
  step with add_error_domain_separator_spec s3 (hsl _ hs3) i3 as ⟨sd3, hsd3⟩
  step as ⟨d4, hd4⟩
  rw [hs0] at hsd0; rw [hs1] at hsd1; rw [hs2] at hsd2; rw [hs3] at hsd3
  simp only [Std.Array.val_to_slice] at hsd0 hsd1 hsd2 hsd3
  have hsd : ∀ (sd : Std.Array Std.U8 66#usize) (i : Std.U16) (k : ℕ), sd.val = etaSeed seed.val i.val →
      i.val = ds.val + k → sd.val = etaSeed seed.val (ds.val + k) := fun sd i k h1 h2 => by
    rw [h1, h2]
  have e0 := hsd sd0 ds 0 hsd0 rfl
  have e1 := hsd sd1 i1 1 hsd1 hi1
  have e2 := hsd sd2 i2 2 hsd2 hi2
  have e3 := hsd sd3 i3 3 hsd3 hi3
  apply WP.spec_bind (Pₘ := fun m : Slice Poly => m.length = mask.length ∧
    ∀ k < 4, MaskRow seed.val ds.val ge.val k (m.val[k]!))
  · have hrow : ∀ (N : Usize) (o : Std.Array Std.U8 N) (sd : Std.Array Std.U8 66#usize) (k : ℕ)
        (p : Poly), toByteArray o.val = VCVio.Algorithms.Keccak.shake256 (toByteArray sd.val) N.val →
        sd.val = etaSeed seed.val (ds.val + k) → N.val = 32 * (ge.val + 1) →
        (∀ m < 256, coeffZ p.simd_units m = 2 ^ ge.val - bitsNat (ge.val + 1) (fun t =>
          byteBit o.to_slice.val ((ge.val + 1) * m + t))) →
        MaskRow seed.val ds.val ge.val k p := by
      intro N o sd k p ho hsd hN hp m hm
      rw [hp m hm, Std.Array.val_to_slice, eq_bytesU8 _ _ ho, hsd, hN]
      rfl
    split
    pick_goal 3
    · rename_i hn17 hn19
      exfalso; rcases hge with h | h <;> simp_all
    all_goals
      rename_i hgv
      step as ⟨t0, ht0⟩
      step as ⟨t1, ht1⟩
      step as ⟨t2, ht2⟩
      step as ⟨t3, ht3⟩
      step with shake256_x4_spec as ⟨o0, o1, o2, o3, ho0, ho1, ho2, ho3⟩
      rw [ht0, Std.Array.val_to_slice] at ho0
      rw [ht1, Std.Array.val_to_slice] at ho1
      rw [ht2, Std.Array.val_to_slice] at ho2
      rw [ht3, Std.Array.val_to_slice] at ho3
      have hm4 : 4 ≤ mask.length := by omega
      step as ⟨u0, hu0⟩
      step as ⟨q0, back0, hq0, hback0⟩
      step with poly_gamma1_deserialize_spec ge hge u0 (by rw [hu0]; simp; omega) q0 as ⟨p0, hp0⟩
      step as ⟨u1, hu1⟩
      have hL1 : (back0 p0).length = mask.length := by rw [hback0]; simp
      step as ⟨q1, back1, hq1, hback1⟩
      step with poly_gamma1_deserialize_spec ge hge u1 (by rw [hu1]; simp; omega) q1 as ⟨p1, hp1⟩
      step as ⟨u2, hu2⟩
      have hL2 : (back1 p1).length = mask.length := by rw [hback1]; simp [hL1]
      step as ⟨q2, back2, hq2, hback2⟩
      step with poly_gamma1_deserialize_spec ge hge u2 (by rw [hu2]; simp; omega) q2 as ⟨p2, hp2⟩
      step as ⟨u3, hu3⟩
      have hL3 : (back2 p2).length = mask.length := by rw [hback2]; simp [hL2]
      step as ⟨q3, back3, hq3, hback3⟩
      step with poly_gamma1_deserialize_spec ge hge u3 (by rw [hu3]; simp; omega) q3 as ⟨p3, hp3⟩
      refine ⟨by rw [hback3]; simp [hL3], fun k hk => ?_⟩
      interval_cases k
      · rw [hback3, slice_set_ne _ _ _ _ (by simp), hback2, slice_set_ne _ _ _ _ (by simp), hback1,
          slice_set_ne _ _ _ _ (by simp), hback0, slice_set_self _ _ _ _ (by simp) (by omega)]
        exact hrow _ o0 sd0 0 p0 ho0 e0 (by simp; omega) (by rw [← hu0]; exact hp0)
      · rw [hback3, slice_set_ne _ _ _ _ (by simp), hback2, slice_set_ne _ _ _ _ (by simp), hback1,
          slice_set_self _ _ _ _ (by simp) (by omega)]
        exact hrow _ o1 sd1 1 p1 ho1 e1 (by simp; omega) (by rw [← hu1]; exact hp1)
      · rw [hback3, slice_set_ne _ _ _ _ (by simp), hback2, slice_set_self _ _ _ _ (by simp)
          (by omega)]
        exact hrow _ o2 sd2 2 p2 ho2 e2 (by simp; omega) (by rw [← hu2]; exact hp2)
      · rw [hback3, slice_set_self _ _ _ _ (by simp) (by omega)]
        exact hrow _ o3 sd3 3 p3 ho3 e3 (by simp; omega) (by rw [← hu3]; exact hp3)
  · intro m ⟨hm1, hm2⟩
    rw [← hm1]
    exact mask_loop_spec dim ge hge seed ds hds m (by omega) (by omega) hm2 d4 (by omega)

end Bridge.MlDsa
