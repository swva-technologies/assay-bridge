module

public import Bridge.MlKem.Sample
public import Bridge.MlKem.Model

/-!
# Sampling the matrix entries in `libcrux-ml-kem`

`sample_from_xof` absorbs `K` seeds in `K` SHAKE128 instances, squeezes three blocks and then one
block at a time, and runs rejection sampling on each lane until every lane has 256 numbers. It
loops forever on a stream that never gives 256 numbers, so the results here assume what the
model's `matrixWithin` checks: `limit` iterations of `SampleNTT` suffice.

* `shake128_init_absorb_final_spec`, `shake128_squeeze_first_three_blocks_spec`,
  `shake128_squeeze_next_block_spec`: the `K`-lane hash functions of the portable build;
* `sample_from_xof_loop_spec`: the squeeze loop, ending within `limit` triples;
* `sampleNTTWithin_eq`: the model's `sampleNTTWithin` in terms of `accN`;
* `sample_from_xof_eq`: `sample_from_xof` computes `SampleNTT` for every seed.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-- The assertion that `K` is 2, 3 or 4 passes. -/
theorem massert_K {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4) {β : Type} (b : Result β) :
    (do (if K = 2#usize then ok () else massert ((K = 3#usize) || (K = 4#usize))); b) = b := by
  rcases hK with h | h | h
  · have : K = 2#usize := by scalar_tac
    simp [this]
  · have h1 : K ≠ 2#usize := by scalar_tac
    have h2 : K = 3#usize := by scalar_tac
    simp [h2, massert]
  · have h1 : K ≠ 2#usize := by scalar_tac
    have h2 : K ≠ 3#usize := by scalar_tac
    have h3 : K = 4#usize := by scalar_tac
    simp [h3, massert]

/-- The zero state, for reading arrays of states. -/
instance : Inhabited libcrux_sha3.portable.KeccakState := ⟨⟨ofLanes (_root_.Array.replicate 25 0)⟩⟩

/-- The state of a fresh SHAKE128 instance. -/
abbrev zeroKS : libcrux_sha3.portable.KeccakState := ⟨ofLanes (_root_.Array.replicate 25 0)⟩

/-- The state after absorbing `seed`. -/
abbrev absorbedKS (seed : List Std.U8) : libcrux_sha3.portable.KeccakState := ⟨ofLanes (shake128State seed)⟩

/-- The absorbing loop absorbs every lane's seed. -/
theorem absorb_loop_spec {K : Usize} (input : Std.Array (Std.Array Std.U8 34#usize) K) :
    loop (fun x => hash_functions.portable.shake128_init_absorb_final_loop.body input x.1 x.2)
      (⟨0#usize, K⟩, Std.Array.repeat K zeroKS) ⦃ a => ∀ k < K.val, a[k]! = absorbedKS (input[k]!).val ⦄ := by
  refine range_loop_spec _ K (fun i a => (∀ k < i, a[k]! = absorbedKS (input[k]!).val) ∧
    ∀ k, i ≤ k → k < K.val → a[k]! = zeroKS) _ ?_ ?_ 0#usize _ (by simp)
    ⟨fun k hk => absurd hk (by simp), fun k _ hk => ?_⟩
  · rintro i a hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    simp only [hash_functions.portable.shake128_init_absorb_final_loop.body, hn, bind_ok]
    step*
    have hiK : i.val < a.val.length := by simpa using hi
    have hks : ks = zeroKS := by
      rw [ks_post, ← getElem!_pos a.val i.val hiK, ← Array.getElem!_Nat_eq]; exact h2 _ le_rfl hi
    rw [hks, shake128_absorb_final_eq s (by rw [s_post]; simp)]
    simp only [bind_ok, WP.spec_ok]
    have hin : s.val = (input[i.val]!).val := by
      rw [s_post, a1_post, Array.val_to_slice, ← getElem!_pos input.val i.val (by simpa using hi),
        ← Array.getElem!_Nat_eq]
    refine ⟨i', _, hi', fun k hk => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · by_cases hki : k = i.val
      · subst hki; rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiK⟩, hin]
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki)]; exact h1 k (by omega)
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact h2 k (by omega) hk2
  · rintro i a hi ⟨h1, -⟩
    have hb : hash_functions.portable.shake128_init_absorb_final_loop.body input ⟨i, K⟩ a = ok (done a) := by
      simp [hash_functions.portable.shake128_init_absorb_final_loop.body,
        Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, h1⟩
  · simp [Array.getElem!_Nat_eq, hk]

/-- `shake128_init_absorb_final` absorbs every lane's seed. -/
theorem shake128_init_absorb_final_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (input : Std.Array (Std.Array Std.U8 34#usize) K) :
    hash_functions.portable.shake128_init_absorb_final input ⦃ st => ∀ k < K.val,
      st.shake128_state[k]! = absorbedKS (input[k]!).val ⦄ := by
  unfold hash_functions.portable.shake128_init_absorb_final hash_functions.portable.shake128_init_absorb_final_loop
  rw [massert_K hK, shake128_init_eq]
  simp only [bind_ok]
  step with absorb_loop_spec input as ⟨a, ha⟩
  exact ha
/-- The state `f1600^[m] A`. -/
abbrev permKS (A : _root_.Array UInt64) (m : ℕ) : libcrux_sha3.portable.KeccakState :=
  ⟨ofLanes (Keccak.f1600^[m] A)⟩

/-- The loop of `shake128_squeeze_first_three_blocks`: each lane's first 504 bytes. -/
theorem squeeze3_loop_spec {K : Usize} (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (st : hash_functions.portable.PortableHash K) (hst : ∀ k < K.val, st.shake128_state[k]! = permKS (A k) 0)
    (out : Std.Array (Std.Array Std.U8 504#usize) K) :
    hash_functions.portable.shake128_squeeze_first_three_blocks_loop ⟨0#usize, K⟩ st out ⦃ p =>
      (∀ k < K.val, ∀ j < 504, (p.1[k]!)[j]! = xofOut (A k) 168 j) ∧
      ∀ k < K.val, p.2.shake128_state[k]! = permKS (A k) 2 ⦄ := by
  unfold hash_functions.portable.shake128_squeeze_first_three_blocks_loop
  refine range_loop_spec _ K (fun i x =>
    (∀ k < i, (∀ j < 504, (x.2[k]!)[j]! = xofOut (A k) 168 j) ∧ x.1.shake128_state[k]! = permKS (A k) 2) ∧
    ∀ k, i ≤ k → k < K.val → x.1.shake128_state[k]! = permKS (A k) 0) _ ?_ ?_ 0#usize (st, out) (by simp)
    ⟨fun k hk => absurd hk (by simp), fun k _ hk => hst k hk⟩
  · rintro i ⟨st1, out1⟩ hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    simp only [hash_functions.portable.shake128_squeeze_first_three_blocks_loop.body, hn, bind_ok]
    step*
    have hiK : i.val < st1.shake128_state.val.length := by simpa using hi
    have hiO : i.val < out1.val.length := by simpa using hi
    have hks : ks = permKS (A i.val) 0 := by
      rw [ks_post, ← getElem!_pos _ i.val hiK, ← Array.getElem!_Nat_eq]; exact h2 _ le_rfl hi
    have hslen : 504 ≤ s.val.length := by rw [s_post]; simp
    obtain ⟨s1, hsq, hs1⟩ := shake128_squeeze_first_three_blocks_eq (A i.val) (hA _) s hslen
    rw [hks, show permKS (A i.val) 0 = ⟨ofLanes (A i.val)⟩ from rfl, hsq]
    simp only [bind_ok]
    show WP.spec (ok (cont ((⟨i', K⟩ : core.ops.range.Range Usize),
      ({ shake128_state := index_mut_back ⟨ofLanes (Keccak.f1600^[2] (A i.val))⟩ } :
        hash_functions.portable.PortableHash K), index_mut_back1 (to_slice_mut_back s1)))) _
    rw [WP.spec_ok]
    have hs1len : s1.val.length = 504 := by rw [hs1, length_overwrite, s_post]; simp
    refine ⟨i', _, hi', fun k hk => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · by_cases hki : k = i.val
      · subst hki
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [index_mut_back1_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiO⟩, to_slice_mut_back_post,
            Array.getElem!_Nat_eq, Array.from_slice_val _ _ hs1len, getElem!_pos _ _ (by omega),
            ← List.getD_eq_getElem _ (0#u8), hs1, getD_overwrite _ _ _ _ _ _ (by rw [s_post]; simp; omega)]
          simp [hj]
        · rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiK⟩]
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki),
          index_mut_back1_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki)]
        exact h1 k (by omega)
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact h2 k (by omega) hk2
  · rintro i ⟨st1, out1⟩ hi ⟨h1, -⟩
    have hb : hash_functions.portable.shake128_squeeze_first_three_blocks_loop.body ⟨i, K⟩ st1 out1 =
        ok (done (out1, st1)) := by
      simp [hash_functions.portable.shake128_squeeze_first_three_blocks_loop.body,
        Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, fun k hk => (h1 k hk).1, fun k hk => (h1 k hk).2⟩

/-- The loop of `shake128_squeeze_next_block`: each lane's next 168 bytes. -/
theorem squeeze_next_loop_spec {K : Usize} (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (st : hash_functions.portable.PortableHash K) (m : ℕ) (hst : ∀ k < K.val, st.shake128_state[k]! = permKS (A k) m)
    (out : Std.Array (Std.Array Std.U8 168#usize) K) :
    hash_functions.portable.shake128_squeeze_next_block_loop ⟨0#usize, K⟩ st out ⦃ p =>
      (∀ k < K.val, ∀ j < 168, (p.1[k]!)[j]! = xofOut (A k) 168 ((m + 1) * 168 + j)) ∧
      ∀ k < K.val, p.2.shake128_state[k]! = permKS (A k) (m + 1) ⦄ := by
  unfold hash_functions.portable.shake128_squeeze_next_block_loop
  refine range_loop_spec _ K (fun i x =>
    (∀ k < i, (∀ j < 168, (x.2[k]!)[j]! = xofOut (A k) 168 ((m + 1) * 168 + j)) ∧ x.1.shake128_state[k]! = permKS (A k) (m + 1)) ∧
    ∀ k, i ≤ k → k < K.val → x.1.shake128_state[k]! = permKS (A k) m) _ ?_ ?_ 0#usize (st, out) (by simp)
    ⟨fun k hk => absurd hk (by simp), fun k _ hk => hst k hk⟩
  · rintro i ⟨st1, out1⟩ hi ⟨h1, h2⟩
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    simp only [hash_functions.portable.shake128_squeeze_next_block_loop.body, hn, bind_ok]
    step*
    have hiK : i.val < st1.shake128_state.val.length := by simpa using hi
    have hiO : i.val < out1.val.length := by simpa using hi
    have hks : ks = permKS (A i.val) m := by
      rw [ks_post, ← getElem!_pos _ i.val hiK, ← Array.getElem!_Nat_eq]; exact h2 _ le_rfl hi
    have hslen : 168 ≤ s.val.length := by rw [s_post]; simp
    obtain ⟨s1, hsq, hs1⟩ := shake128_squeeze_next_block_eq (A i.val) (hA _) m s hslen
    rw [hks, show permKS (A i.val) m = ⟨ofLanes (Keccak.f1600^[m] (A i.val))⟩ from rfl, hsq]
    simp only [bind_ok]
    show WP.spec (ok (cont ((⟨i', K⟩ : core.ops.range.Range Usize),
      ({ shake128_state := index_mut_back ⟨ofLanes (Keccak.f1600^[m + 1] (A i.val))⟩ } :
        hash_functions.portable.PortableHash K), index_mut_back1 (to_slice_mut_back s1)))) _
    rw [WP.spec_ok]
    have hs1len : s1.val.length = 168 := by rw [hs1, length_overwrite, s_post]; simp
    refine ⟨i', _, hi', fun k hk => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · by_cases hki : k = i.val
      · subst hki
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [index_mut_back1_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiO⟩, to_slice_mut_back_post,
            Array.getElem!_Nat_eq, Array.from_slice_val _ _ hs1len, getElem!_pos _ _ (by omega),
            ← List.getD_eq_getElem _ (0#u8), hs1, getD_overwrite _ _ _ _ _ _ (by rw [s_post]; simp; omega)]
          simp [hj]
        · rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hiK⟩]
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki),
          index_mut_back1_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hki)]
        exact h1 k (by omega)
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]; exact h2 k (by omega) hk2
  · rintro i ⟨st1, out1⟩ hi ⟨h1, -⟩
    have hb : hash_functions.portable.shake128_squeeze_next_block_loop.body ⟨i, K⟩ st1 out1 =
        ok (done (out1, st1)) := by
      simp [hash_functions.portable.shake128_squeeze_next_block_loop.body,
        Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, fun k hk => (h1 k hk).1, fun k hk => (h1 k hk).2⟩

/-- `shake128_squeeze_first_three_blocks`: each lane's first 504 bytes, and the state after them. -/
theorem shake128_squeeze_first_three_blocks_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25)
    (st : hash_functions.portable.PortableHash K) (hst : ∀ k < K.val, st.shake128_state[k]! = permKS (A k) 0) :
    hash_functions.portable.shake128_squeeze_first_three_blocks st ⦃ p =>
      (∀ k < K.val, ∀ j < 504, (p.1[k]!)[j]! = xofOut (A k) 168 j) ∧
      ∀ k < K.val, p.2.shake128_state[k]! = permKS (A k) 2 ⦄ := by
  unfold hash_functions.portable.shake128_squeeze_first_three_blocks
  rw [massert_K hK]
  exact squeeze3_loop_spec A hA st hst _

/-- `shake128_squeeze_next_block` from `f1600^[m]`: each lane's block `m + 1`. -/
theorem shake128_squeeze_next_block_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25) (m : ℕ)
    (st : hash_functions.portable.PortableHash K) (hst : ∀ k < K.val, st.shake128_state[k]! = permKS (A k) m) :
    hash_functions.portable.shake128_squeeze_next_block st ⦃ p =>
      (∀ k < K.val, ∀ j < 168, (p.1[k]!)[j]! = xofOut (A k) 168 ((m + 1) * 168 + j)) ∧
      ∀ k < K.val, p.2.shake128_state[k]! = permKS (A k) (m + 1) ⦄ := by
  unfold hash_functions.portable.shake128_squeeze_next_block
  rw [massert_K hK]
  exact squeeze_next_loop_spec A hA st m hst _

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

/-- What the squeeze loop keeps after `m` rounds past the first three blocks. -/
def XofInv {K : Usize} (A : ℕ → _root_.Array UInt64) (strs : ℕ → List Std.U8) (m : ℕ)
    (x : Std.Array Usize K × Std.Array (Std.Array Std.I16 272#usize) K ×
      hash_functions.portable.PortableHash K × Bool) : Prop :=
  (∀ k < K.val, x.2.2.1.shake128_state[k]! = permKS (A k) (m + 2)) ∧
  (∀ k < K.val, LaneInv (strs k) (168 + 56 * m) (x.1[k]!).val (x.2.1[k]!)) ∧
  (x.2.2.2 = true ↔ ∀ k < K.val, 256 ≤ (x.1[k]!).val)

/-- The squeeze loop, from the invariant after `m` rounds: each lane's first 256 numbers of `accN`. -/
theorem sample_from_xof_loop_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (A : ℕ → _root_.Array UInt64) (hA : ∀ k, (A k).size = 25) (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ k < K.val, ∀ i < 3 * limit + 504, (strs k)[i]! = xofOut (A k) 168 i)
    (hlim : ∀ k < K.val, 256 ≤ (accN (strs k) limit).length)
    (m : ℕ) (sc : Std.Array Usize K) (out : Std.Array (Std.Array Std.I16 272#usize) K)
    (st : hash_functions.portable.PortableHash K) (dn : Bool)
    (h0 : XofInv A strs m (sc, out, st, dn)) :
    sampling.sample_from_xof_loop portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      sc out st dn ⦃ o => ∀ k < K.val, ∀ n < 256, ((o[k]!).val[n]!).val = (((accN (strs k) limit)[n]! : ℕ) : ℤ) ⦄ := by
  unfold sampling.sample_from_xof_loop
  refine loop_spec_counted _ (XofInv A strs) _ limit ?_ m _ h0
  rintro n ⟨sc1, out1, st1, dn1⟩ ⟨hst, hlane, hdn⟩
  simp only [sampling.sample_from_xof_loop.body]
  cases dn1 with
  | true =>
    simp only [ite_true, WP.spec_ok]
    intro k hk j hj
    obtain ⟨hc1, -, -, hc4⟩ := hlane k hk
    have hge := (hdn.1 rfl) k hk
    rw [hc4 j (by omega)]
    rcases le_total (168 + 56 * n) limit with hT | hT
    · rw [accN_prefix _ hT j (by omega)]
    · rw [accN_prefix _ hT j (by have := hlim k hk; omega)]
  | false =>
    simp only [Bool.false_eq_true, ite_false,
      hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.shake128_squeeze_next_block]
    have hT : 168 + 56 * n < limit := by
      have hnot : ¬ ∀ k < K.val, 256 ≤ (sc1[k]!).val := fun h => by simpa using hdn.2 h
      push Not at hnot
      obtain ⟨k, hk, hlt⟩ := hnot
      have hceq : (sc1[k]!).val = _ := (hlane k hk).2.1 hlt
      by_contra hc
      have := length_accN_mono (strs k) (show limit ≤ 168 + 56 * n by omega)
      have := hlim k hk
      omega
    step with shake128_squeeze_next_block_spec hK A hA (n + 2) st1 hst as ⟨rand, st2, hr, hs2⟩
    step with sample_from_uniform_distribution_next_spec rand strs (168 + 56 * n) (fun k hk j hj => by
      rw [hr k hk j hj, hstr k hk _ (by simp at hj; omega)]; congr 1; ring) sc1 out1 hlane
      as ⟨dn2, sc2, out2, hl2, hd2⟩
    refine ⟨⟨hs2, fun k hk => ?_, hd2⟩, by omega⟩
    have := hl2 k hk
    rwa [show 168 + 56 * n + 8 * (168 / 24) = 168 + 56 * (n + 1) by omega] at this

/-- Mapping a stateless closure over a list, entry by entry. -/
theorem mapState_unit_spec {T U : Type} [Inhabited T] [Inhabited U] (f : Unit → T → Result (U × Unit))
    (P : T → U → Prop) (hf : ∀ x, f () x ⦃ p => P x p.1 ⦄) (l : List T) :
    List.mapState_with_length f l () ⦃ r => ∀ k < l.length, P l[k]! r.val[k]! ⦄ := by
  induction l with
  | nil => simp [List.mapState_with_length]
  | cons x l ih =>
    simp only [List.mapState_with_length]
    apply WP.spec_bind (hf x)
    rintro ⟨y, u⟩ hy
    step with ih as ⟨r, hr⟩
    intro k hk
    cases k with
    | zero => simpa using hy
    | succ k => simpa using hr k (by simpa using hk)

/-- `<[T; N]>::map` with a stateless closure, entry by entry. -/
theorem array_map_unit_spec {T U : Type} [Inhabited T] [Inhabited U] {N : Usize}
    (inst : core.ops.function.FnMut Unit T U) (P : T → U → Prop)
    (hf : ∀ x, inst.call_mut () x ⦃ p => P x p.1 ⦄) (a : Std.Array T N) :
    core.array.Array.map inst a () ⦃ r => ∀ k < N.val, P a[k]! r[k]! ⦄ := by
  unfold core.array.Array.map
  step with mapState_unit_spec inst.call_mut P hf a.val as ⟨l, hl⟩
  intro k hk
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq]
  simpa using hl k (by simpa using hk)

/-- The closure of `sample_from_xof` reads the first 256 numbers of a lane. -/
theorem sample_from_xof_closure_spec {K : Usize} (t : Std.Array Std.I16 272#usize) :
    sampling.sample_from_xof.closure.Insts.CoreOpsFunctionFnMutTupleArrayI16272PolynomialRingElement.call_mut
      portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) () t
      ⦃ p => ∀ n < 256, coeffZ p.1 n = (t.val[n]!).val ⦄ := by
  unfold sampling.sample_from_xof.closure.Insts.CoreOpsFunctionFnMutTupleArrayI16272PolynomialRingElement.call_mut
  obtain ⟨s, hs, hidx⟩ := array_index_range t 0#usize 256#usize (by simp) (by simp)
  rw [hidx]
  simp only [bind_ok, polynomial.PolynomialRingElement.from_i16_array]
  have hlen : s.length = 256 := by simp [Slice.length, hs]
  step with from_i16_array_spec s hlen as ⟨re, hre⟩
  intro n hn
  have htn : n < t.val.length := by simp; omega
  rw [hre n hn, hs]
  simp [List.getElem!_eq_getElem?_getD, hn, List.getElem?_eq_getElem htn]

/-- An empty lane before any triple. -/
theorem laneInv_zero (str : List Std.U8) (o : Std.Array Std.I16 272#usize) : LaneInv str 0 0 o :=
  ⟨Nat.zero_le _, fun _ => by simp [accN], by omega, fun n hn => absurd hn (Nat.not_lt_zero n)⟩

/-- `sample_from_xof` writes each lane's first 256 numbers of `accN`, if `limit` triples give 256. -/
theorem sample_from_xof_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (seeds : Std.Array (Std.Array Std.U8 34#usize) K) (strs : ℕ → List Std.U8) (limit : ℕ)
    (hstr : ∀ k < K.val, ∀ i < 3 * limit + 504,
      (strs k)[i]! = xofOut (shake128State (seeds[k]!).val) 168 i)
    (hlim : ∀ k < K.val, 256 ≤ (accN (strs k) limit).length) :
    sampling.sample_from_xof portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      seeds ⦃ r => ∀ k < K.val, ∀ n < 256, coeffZ (r[k]!) n = (((accN (strs k) limit)[n]! : ℕ) : ℤ) ⦄ := by
  unfold sampling.sample_from_xof
  simp only [hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.shake128_init_absorb_final,
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.shake128_squeeze_first_three_blocks]
  let A : ℕ → _root_.Array UInt64 := fun k => shake128State (seeds[k]!).val
  have hA : ∀ k, (A k).size = 25 := fun k => size_shake128State _
  step with shake128_init_absorb_final_spec hK seeds as ⟨st0, hst0⟩
  step with shake128_squeeze_first_three_blocks_spec hK A hA st0 hst0 as ⟨rand, st1, hr, hs1⟩
  step with sample_from_uniform_distribution_next_spec rand strs 0 (fun k hk j hj => by
      rw [hr k hk j (by simpa using hj), hstr k hk _ (by simp at hj; omega)]; simp)
      (Std.Array.repeat K 0#usize) (Std.Array.repeat K (Std.Array.repeat 272#usize 0#i16)) (fun k hk => by
        have h0 : ((Std.Array.repeat K 0#usize)[k]!).val = 0 := by
          rw [Array.getElem!_Nat_eq]; simp [hk]
        rw [h0]; exact laneInv_zero _ _)
    as ⟨dn, sc, out, hl, hd⟩
  step with sample_from_xof_loop_spec hK A hA strs limit hstr hlim 0 sc out st1 dn ⟨hs1, by simpa using hl, hd⟩
    as ⟨o, ho⟩
  apply WP.spec_mono (array_map_unit_spec _ (fun (t : Std.Array Std.I16 272#usize) re =>
    ∀ n < 256, coeffZ re n = (t.val[n]!).val) (fun t => sample_from_xof_closure_spec t) o)
  intro r hr k hk n hn
  rw [hr k hk n hn]
  exact ho k hk n hn

/-- `toUInt8` keeps the value. -/
theorem toNat_toUInt8 (x : Std.U8) : (toUInt8 x).toNat = x.val := rfl

/-- The model's candidates of triple `t` are those of `candN` on the bytes of the stream. -/
theorem candidates_eq (data : List Std.U8) (strs : List Std.U8) (limit t : ℕ) (ht : t < limit)
    (hstr : ∀ i < 3 * limit, strs[i]! = xofOut (shake128State data) 168 i) :
    Bridge.MlKem.candidates (Keccak.shake128 (toByteArray data) (3 * limit)) t =
      (candN strs t).map (Nat.cast : ℕ → MLKEM.Coeff) := by
  have byte : ∀ j < 3, ((Keccak.shake128 (toByteArray data) (3 * limit)).data.getD (3 * t + j) 0).toNat =
      strs[3 * t + j]!.val := fun j hj => by
    rw [← xofOut_shake128 data _ _ (by omega), hstr _ (by omega), toNat_toUInt8]
  have b0 : ((Keccak.shake128 (toByteArray data) (3 * limit)).data.getD (3 * t) 0).toNat =
      strs[3 * t]!.val := byte 0 (by omega)
  simp only [Bridge.MlKem.candidates, candN, byte 1 (by omega), byte 2 (by omega),
    MLKEM.modulus, Nat.add_zero]
  rw [b0]
  rfl

/-- The model's accepted numbers are those of `accN` on the bytes of the stream. -/
theorem accepted_eq (data : List Std.U8) (strs : List Std.U8) (limit : ℕ)
    (hstr : ∀ i < 3 * limit, strs[i]! = xofOut (shake128State data) 168 i) :
    Bridge.MlKem.accepted (toByteArray data) limit = (accN strs limit).map (Nat.cast : ℕ → MLKEM.Coeff) := by
  simp only [Bridge.MlKem.accepted, accN, List.map_flatMap]
  exact List.flatMap_congr fun t ht => candidates_eq data strs limit t (List.mem_range.1 ht) hstr

/-- The model's `sampleNTTWithin` returns the first 256 numbers of `accN`. -/
theorem sampleNTTWithin_eq (data : List Std.U8) (strs : List Std.U8) (limit : ℕ)
    (hstr : ∀ i < 3 * limit, strs[i]! = xofOut (shake128State data) 168 i)
    (hlim : 256 ≤ (accN strs limit).length) :
    ∃ p, Bridge.MlKem.sampleNTTWithin limit (toByteArray data) = some p ∧
      ∀ n (hn : n < 256), p.coeffs.get ⟨n, hn⟩ = (((accN strs limit)[n]! : ℕ) : MLKEM.Coeff) := by
  have hacc := accepted_eq data strs limit hstr
  refine ⟨⟨Vector.ofFn fun i => ((accN strs limit).map (Nat.cast : ℕ → MLKEM.Coeff)).toArray.getD i 0⟩,
    ?_, fun n hn => ?_⟩
  · simp only [Bridge.MlKem.sampleNTTWithin, hacc, List.size_toArray, List.length_map, MLKEM.ringDegree]
    rw [ite_eq_left hlim]
  · have : n < (accN strs limit).length := by omega
    simp [Vector.get_ofFn, Array.getD, this]

/-- SHAKE128's first bytes of a seed, as many as `limit` iterations of `SampleNTT` may read. -/
def xofBytes (seed : List Std.U8) (limit : ℕ) : List Std.U8 :=
  (List.range (3 * limit + 504)).map (xofOut (shake128State seed) 168)

/-- The bytes of `xofBytes`. -/
theorem getElem!_xofBytes (seed : List Std.U8) (limit i : ℕ) (hi : i < 3 * limit + 504) :
    (xofBytes seed limit)[i]! = xofOut (shake128State seed) 168 i := by
  simp [xofBytes, hi]

/-- Every number that rejection sampling accepts is below `q`. -/
theorem accN_lt (b : List Std.U8) (t n : ℕ) (hn : n < (accN b t).length) : (accN b t)[n]! < 3329 := by
  rw [getElem!_pos (accN b t) n hn]
  have hm := List.getElem_mem hn
  simp only [accN, candN, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨_, _, _, h⟩ := hm
  exact h

/-- **`sample_from_xof` is `SampleNTT`** for every seed whose matrix entry `limit` iterations
suffice for. -/
theorem sample_from_xof_eq {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (seeds : Std.Array (Std.Array Std.U8 34#usize) K) (limit : ℕ)
    (hlim : ∀ k < K.val, (Bridge.MlKem.sampleNTTWithin limit (toByteArray (seeds[k]!).val)).isSome) :
    sampling.sample_from_xof portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      seeds ⦃ r => ∀ k (hk : k < K.val), ∀ n (hn : n < 256),
        coeffQ (r[k]!) n = ((Bridge.MlKem.sampleNTTWithin limit (toByteArray (seeds[k]!).val)).get (hlim k hk)).coeffs.get ⟨n, hn⟩ ∧
        0 ≤ coeffZ (r[k]!) n ∧ coeffZ (r[k]!) n < 3329 ⦄ := by
  have hstr : ∀ k < K.val, ∀ i < 3 * limit, (xofBytes (seeds[k]!).val limit)[i]! =
      xofOut (shake128State (seeds[k]!).val) 168 i := fun k _ i hi => getElem!_xofBytes _ _ _ (by omega)
  have hlen : ∀ k < K.val, 256 ≤ (accN (xofBytes (seeds[k]!).val limit) limit).length := by
    intro k hk
    have h := hlim k hk
    simp only [Bridge.MlKem.sampleNTTWithin, accepted_eq _ _ _ (hstr k hk), List.size_toArray,
      List.length_map, MLKEM.ringDegree] at h
    by_contra hc
    rw [ite_eq_right_iff.2 (fun h' => absurd h' hc)] at h
    simp at h
  apply WP.spec_mono (sample_from_xof_spec hK seeds (fun k => xofBytes (seeds[k]!).val limit) limit
    (fun k _ i hi => getElem!_xofBytes _ _ _ hi) hlen)
  intro r hr k hk n hn
  obtain ⟨p, hp, hpc⟩ := sampleNTTWithin_eq _ _ limit (hstr k hk) (hlen k hk)
  refine ⟨by simp only [hp, Option.get_some, hpc n hn, coeffQ, hr k hk n hn, Int.cast_natCast], ?_⟩
  rw [hr k hk n hn]
  exact ⟨by omega, by exact_mod_cast accN_lt _ _ _ (by have := hlen k hk; omega)⟩

end Bridge.MlKem
