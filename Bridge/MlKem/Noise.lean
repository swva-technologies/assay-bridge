module

public import Bridge.MlKem.SampleMatrix
public import Bridge.Keccak.Hash
public import Bridge.MlKem.Forward
import all LatticeCrypto.Ring.NTTSplitCert

/-!
# Sampling noise vectors in `libcrux-ml-kem`

`sample_vector_cbd_then_ntt` copies the 33-byte PRF input `K` times, sets the last byte of copy `k`
to the domain separator `N + k`, hashes each with SHAKE-256 (`PRFxN`), samples a polynomial from
each output by the centred binomial distribution and applies the NTT.

* `prf_input_inc_spec`, `PRFxN_spec`, `sample_from_binomial_distribution_spec`, `cbd_ntt_loop_spec`:
  the four steps;
* `sample_vector_cbd_then_ntt_spec`: entry `k` is the model's
  `NTT (SamplePolyCBD_η (PRF_η (σ, N + k)))` (`NoiseNtt`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-- A byte is `byteOf` its value. -/
theorem u8_eq_byteOf (x : Std.U8) : x = byteOf x.val := by
  apply UScalar.eq_of_val_eq
  show x.val = (BitVec.ofNat 8 x.val).toNat
  have h : x.val < 256 := by scalar_tac
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `prf_input_inc` sets byte 32 of copy `k` to `N + k` and returns `N + K`. -/
theorem prf_input_inc_spec {K : Usize} (inp : Std.Array Std.U8 33#usize) (ds : Std.U8)
    (hds : ds.val + K.val ≤ 255) :
    utils.prf_input_inc (Std.Array.repeat K inp) ds ⦃ p => p.1.val = ds.val + K.val ∧
      ∀ k < K.val, (p.2[k]!).val = inp.val.set 32 (byteOf (ds.val + k)) ⦄ := by
  unfold utils.prf_input_inc utils.prf_input_inc_loop
  refine range_loop_spec _ K (fun j x => x.2.val = ds.val + j ∧
      (∀ k < j, (x.1[k]!).val = inp.val.set 32 (byteOf (ds.val + k))) ∧ ∀ k, j ≤ k → k < K.val → x.1[k]! = inp)
    _ ?_ ?_ 0#usize (Std.Array.repeat K inp, ds) (by simp)
    ⟨by simp, fun k hk => absurd hk (by simp), fun k _ hk => by simp [Array.getElem!_Nat_eq, hk]⟩
  · rintro j ⟨ins, d⟩ hj ⟨hd, h1, h2⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [utils.prf_input_inc_loop.body, hn, bind_ok]
    have hjK : j.val < ins.val.length := by simpa using hj
    step*
    refine ⟨j', _, hj', ?_, fun k hk => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · simp only at hd ⊢; omega
    · by_cases hkj : k = j.val
      · subst hkj
        have ha : a = inp := by
          rw [a_post, ← getElem!_pos ins.val _ hjK, ← Array.getElem!_Nat_eq]; exact h2 _ le_rfl hj
        rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hjK⟩, a1_post, ha, u8_eq_byteOf d, hd]
        simp
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj)]
        exact h1 k (by omega)
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact h2 k (by omega) hk2
  · rintro j ⟨ins, d⟩ hj ⟨hd, h1, -⟩
    have hb : utils.prf_input_inc_loop.body ⟨j, K⟩ ins d = ok (done (d, ins)) := by
      simp [utils.prf_input_inc_loop.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hd, h1⟩

/-- The portable `PRFxN` is SHAKE-256 on each of the `K` inputs. -/
theorem PRFxN_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4) (LEN : Usize)
    (input : Std.Array (Std.Array Std.U8 33#usize) K) :
    hash_functions.portable.PRFxN LEN input ⦃ out => ∀ k < K.val,
      toByteArray (out[k]!).val = Keccak.shake256 (toByteArray (input[k]!).val) LEN.val ⦄ := by
  unfold hash_functions.portable.PRFxN hash_functions.portable.PRFxN_loop
  rw [massert_K hK]
  refine range_loop_spec _ K (fun j o => ∀ k < j,
      toByteArray (o[k]!).val = Keccak.shake256 (toByteArray (input[k]!).val) LEN.val) _ ?_ ?_ 0#usize _
    (by simp) (fun k hk => absurd hk (by simp))
  · intro j o hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [hash_functions.portable.PRFxN_loop.body, hn, bind_ok]
    step*
    obtain ⟨s2, hs2, hv⟩ := shake256_eq s s1
    rw [hs2]
    simp only [bind_ok, WP.spec_ok]
    have hjK : j.val < o.val.length := by simpa using hj
    have hs2len : s2.val.length = LEN.val := by
      have := congrArg ByteArray.size hv
      simp only [size_toByteArray] at this
      rw [this, s_post, a_post]; simp
    refine ⟨j', _, hj', fun k hk => ?_, rfl⟩
    by_cases hkj : k = j.val
    · subst hkj
      rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hjK⟩, to_slice_mut_back_post,
        Array.from_slice_val _ _ hs2len, hv, s_post, a_post, s1_post, a1_post, Array.val_to_slice,
        Array.getElem!_Nat_eq _ j.val, getElem!_pos input.val j.val (by simpa using hj)]
      simp
    · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj)]
      exact hinv k (by omega)
  · intro j o hj hinv
    have hb : hash_functions.portable.PRFxN_loop.body input ⟨j, K⟩ o = ok (done o) := by
      simp [hash_functions.portable.PRFxN_loop.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hinv⟩
/-- A bit read by the CBD sampler is 0 or 1. -/
theorem rbit_bound (b : List Std.U8) (k : ℕ) : 0 ≤ rbit b k ∧ rbit b k ≤ 1 := by
  unfold rbit; split <;> omega

/-- A bound on every coefficient bounds every lane. -/
theorem vBound_of_coeffZ (re : Poly) (B : ℤ) (h : ∀ n < 256, -B ≤ coeffZ re n ∧ coeffZ re n ≤ B) :
    VBound re B := by
  intro r hr l hl
  have := h (16 * r + l) (by omega)
  have e1 : (16 * r + l) / 16 = r := by omega
  have e2 : (16 * r + l) % 16 = l := by omega
  simpa only [coeffZ, vecZ, e1, e2] using this

/-- `sample_from_binomial_distribution` for `η = 2, 3`: the model's `SamplePolyCBD_η`, with
coefficients in `[-3, 3]`. -/
theorem sample_from_binomial_distribution_spec (ETA : Usize) (heta : ETA.val = 2 ∨ ETA.val = 3)
    (b : Slice Std.U8) (hb : b.length = 64 * ETA.val) :
    sampling.sample_from_binomial_distribution ETA portableOps b ⦃ re => VBound re 3 ∧
      ∀ i (hi : i < 256), coeffQ re i = (MLKEM.Concrete.samplePolyCBD ETA.val (toByteArray b.val)).get ⟨i, hi⟩ ⦄ := by
  unfold sampling.sample_from_binomial_distribution
  rcases heta with h | h
  · have hc : UScalar.cast .U32 ETA = 2#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (sampling.sample_from_binomial_distribution_2 portableOps b) _
    have hb' : b.length = 128 := by rw [hb, h]
    obtain ⟨re, hr, h1⟩ := exists_ok_of_spec (sample_from_binomial_distribution_2_spec b hb')
    obtain ⟨re', hr', h2⟩ := exists_ok_of_spec (sample_from_binomial_distribution_2_eq b hb')
    rw [hr] at hr' ⊢
    obtain rfl := Result.ok_injective hr'
    rw [WP.spec_ok]
    refine ⟨vBound_of_coeffZ _ _ fun n hn => ?_, fun i hi => by rw [h2 i hi, h]⟩
    rw [h1 n hn]
    have := rbit_bound b.val (4 * n); have := rbit_bound b.val (4 * n + 1)
    have := rbit_bound b.val (4 * n + 2); have := rbit_bound b.val (4 * n + 3)
    constructor <;> omega
  · have hc : UScalar.cast .U32 ETA = 3#u32 := by
      apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h]
    simp only [lift, hc, bind_ok]
    show WP.spec (sampling.sample_from_binomial_distribution_3 portableOps b) _
    have hb' : b.length = 192 := by rw [hb, h]
    obtain ⟨re, hr, h1⟩ := exists_ok_of_spec (sample_from_binomial_distribution_3_spec b hb')
    obtain ⟨re', hr', h2⟩ := exists_ok_of_spec (sample_from_binomial_distribution_3_eq b hb')
    rw [hr] at hr' ⊢
    obtain rfl := Result.ok_injective hr'
    rw [WP.spec_ok]
    refine ⟨vBound_of_coeffZ _ _ fun n hn => ?_, fun i hi => by rw [h2 i hi, h]⟩
    rw [h1 n hn]
    have := rbit_bound b.val (6 * n); have := rbit_bound b.val (6 * n + 1)
    have := rbit_bound b.val (6 * n + 2); have := rbit_bound b.val (6 * n + 3)
    have := rbit_bound b.val (6 * n + 4); have := rbit_bound b.val (6 * n + 5)
    constructor <;> omega
/-- Entry `re` is the model's `NTT (SamplePolyCBD_η bytes)`, reduced to `[-1664, 1664]`. -/
def NoiseNtt (eta : ℕ) (bytes : ByteArray) (re : Poly) : Prop :=
  VBound re 1664 ∧ ∀ n (hn : n < 256), coeffQ re n = (MLKEM.Concrete.ntt (MLKEM.Concrete.samplePolyCBD eta bytes)).coeffs.get ⟨n, hn⟩

/-- `NoiseNtt` from a CBD sample followed by the NTT. -/
theorem noiseNtt_of {eta : ℕ} {bytes : ByteArray} {re res : Poly}
    (hc : ∀ i (hi : i < 256), coeffQ re i = (MLKEM.Concrete.samplePolyCBD eta bytes).get ⟨i, hi⟩)
    (hb : VBound res 1664) (hn : ∀ n < 256, coeffQ res n = nttZ (coeffQ re) n) : NoiseNtt eta bytes res := by
  refine ⟨hb, fun n hn' => ?_⟩
  rw [hn n hn']
  have := ntt_coeff (MLKEM.Concrete.samplePolyCBD eta bytes) ⟨n, hn'⟩
  refine Eq.trans ?_ this.symm
  refine nttZ_congr (fun m hm => ?_) n hn'
  rw [hc m hm, LatticeCrypto.NTTCert.coeffAt, dite_eq_left (show m < MLKEM.polyBackend.degree from hm)]
  rfl

/-- The loop of `sample_vector_cbd_then_ntt`: polynomial `k` is the NTT of the CBD sample of output `k`. -/
theorem cbd_ntt_loop_spec {K : Usize} (ETA ETA_RANDOMNESS_SIZE : Usize) (heta : ETA.val = 2 ∨ ETA.val = 3)
    (hR : ETA_RANDOMNESS_SIZE.val = 64 * ETA.val)
    (outs : Std.Array (Std.Array Std.U8 ETA_RANDOMNESS_SIZE) K) (re0 : Std.Array Poly K) :
    ind_cpa.sample_vector_cbd_then_ntt_loop ETA portableOps ⟨0#usize, K⟩ re0 outs ⦃ re =>
      ∀ k < K.val, NoiseNtt ETA.val (toByteArray (outs[k]!).val) (re[k]!) ⦄ := by
  unfold ind_cpa.sample_vector_cbd_then_ntt_loop
  refine range_loop_spec _ K (fun j re => ∀ k < j, NoiseNtt ETA.val (toByteArray (outs[k]!).val) (re[k]!))
    _ ?_ ?_ 0#usize re0 (by simp) (fun k hk => absurd hk (by simp))
  · intro j re hj hinv
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [ind_cpa.sample_vector_cbd_then_ntt_loop.body, hn, bind_ok]
    have hjK : j.val < re.val.length := by simpa using hj
    step as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step with sample_from_binomial_distribution_spec ETA heta a.to_slice (by simp [Slice.length, hR]) as
      ⟨pre, hpb, hpc⟩
    step as ⟨re1, hre1⟩
    step as ⟨pre1, back, hpre1, hback⟩
    have hp1 : pre1 = pre := by
      rw [hpre1, hre1, ← getElem!_pos _ j.val (by simpa using hj), ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hjK⟩]
    rw [hp1]
    step with ntt_binomially_sampled_ring_element_spec pre hpb as ⟨pre2, h2b, h2c⟩
    refine ⟨j', _, hj', fun k hk => ?_, rfl⟩
    by_cases hkj : k = j.val
    · subst hkj
      rw [hback, hre1, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj⟩]
      have ha' : a = outs[j.val]! := by rw [ha, Array.getElem!_Nat_eq, getElem!_pos outs.val j.val (by simpa using hj)]
      rw [← ha']
      exact noiseNtt_of (by simpa using hpc) h2b h2c
    · rw [hback, hre1, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj), Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj)]
      exact hinv k (by omega)
  · intro j re hj hinv
    have hb : ind_cpa.sample_vector_cbd_then_ntt_loop.body ETA portableOps outs ⟨j, K⟩ re = ok (done re) := by
      simp [ind_cpa.sample_vector_cbd_then_ntt_loop.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, hinv⟩
/-- Zeroizing an array succeeds when zeroizing each element does. -/
theorem array_zeroize_ok {T : Type} {N : Usize} (inst : libcrux_ml_kem.libcrux_secrets.zeroization.Zeroize T)
    (hz : ∀ x, ∃ y, inst.zeroize x = ok y) (a : Std.Array T N) :
    ∃ y, libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize inst a = ok y := by
  have hm := List.mapM_with_length_spec (post := fun _ _ => True) (f := inst.zeroize) (l := a.val)
    (fun i hi => by obtain ⟨y, hy⟩ := hz a.val[i]; simp [hy])
  simp only [libcrux_ml_kem.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hr : List.mapM_with_length inst.zeroize a.val <;> simp_all

/-- Zeroizing a byte succeeds. -/
theorem u8_zeroize_ok (x : Std.U8) : ∃ y, U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize x = ok y :=
  ⟨_, rfl⟩

/-- A dropped zeroization that succeeds. -/
theorem bind_zeroize_ok {α β : Type} {z : Result α} (hz : ∃ y, z = ok y) (b : Result β) :
    (do let _ ← z; b) = b := by
  obtain ⟨y, rfl⟩ := hz; rw [bind_ok]
/-- **`sample_vector_cbd_then_ntt`**: entry `k` is the model's `NTT (SamplePolyCBD_η (PRF (seed, N + k)))`,
with `seed` the first 32 bytes of `prf_input` and `N` the domain separator. -/
theorem sample_vector_cbd_then_ntt_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (ETA ETA_RANDOMNESS_SIZE : Usize) (heta : ETA.val = 2 ∨ ETA.val = 3)
    (hR : ETA_RANDOMNESS_SIZE.val = 64 * ETA.val) (re0 : Std.Array Poly K)
    (prf_input : Std.Array Std.U8 33#usize) (ds : Std.U8) (hds : ds.val + K.val ≤ 255) :
    ind_cpa.sample_vector_cbd_then_ntt ETA ETA_RANDOMNESS_SIZE portableOps
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) re0 prf_input ds
      ⦃ p => p.1.val = ds.val + K.val ∧ ∀ k < K.val, NoiseNtt ETA.val
        (Keccak.shake256 (toByteArray (prf_input.val.set 32 (byteOf (ds.val + k)))) (64 * ETA.val)) (p.2[k]!) ⦄ := by
  unfold ind_cpa.sample_vector_cbd_then_ntt
  simp only [clone_bytes, bind_ok,
    hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRFxN]
  step with prf_input_inc_spec prf_input ds hds as ⟨ds1, ins, hds1, hins⟩
  step with PRFxN_spec hK ETA_RANDOMNESS_SIZE ins as ⟨outs, houts⟩
  step with cbd_ntt_loop_spec ETA ETA_RANDOMNESS_SIZE heta hR outs re0 as ⟨re, hre⟩
  rw [bind_zeroize_ok (array_zeroize_ok _ (fun x => array_zeroize_ok _ u8_zeroize_ok x) _),
    bind_zeroize_ok (array_zeroize_ok _ (fun x => array_zeroize_ok _ u8_zeroize_ok x) _), WP.spec_ok]
  refine ⟨hds1, fun k hk => ?_⟩
  have := hre k hk
  rwa [houts k hk, hins k hk, hR] at this
end Bridge.MlKem
