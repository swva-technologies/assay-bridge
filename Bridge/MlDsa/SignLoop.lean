module

public import Bridge.MlDsa.SignAttempt
public import Bridge.MlDsa.SignWithin
public import Bridge.MlDsa.Fips204Keygen
import all LatticeCrypto.MLDSA.Concrete.Encoding
import all LatticeCrypto.MLDSA.Concrete.NTT
import all LatticeCrypto.MLDSA.Concrete.Rounding

/-!
# The signing loop of `libcrux-ml-dsa` against FIPS 204

The pieces of `sign_internal` shared by the three parameter sets: the message representative
(`derive_message_representative_spec`), the links of the crate's `A y` and `c v` to the model's
(`w_link`, `smul_link`), the commitment hash (`commit_hash_link`), one attempt of the crate against the model's attempt (`crate_attempt`),
with the accepted signature in relation `SigRel`, the loop of attempts (`sign_loop_spec`), and the
challenge of every attempt the loop reaches within the bound (`ball_of_attempts`), and the bytes
of the accepted signature (`sig_bytes_of_rel`). The model's signing as a search over the
attempts (`signInternal_eq`), its message representative (`msgRep`, `formatPure_eq`), and the
range of the secret key's `s₁` and `s₂` that signing needs (`skInRange`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result MLDSA MLDSA.Concrete LatticeCrypto.NTTCert Bridge.Refine libcrux_ml_dsa
  VCVio.Algorithms

namespace Bridge.MlDsa

/-- The crate's accepted attempt (`c̃`, the response `z` and the hint rows) holds the signature
`b` that FIPS 204 encodes. -/
def SigRel (p : Params) (b : ByteArray) (ch : List Std.U8) (sr : List Poly)
    (hint : Slice (Std.Array Std.I32 256#usize)) : Prop :=
  ∃ (cT : CommitHashBytes p) (z : RqVec p.l) (h : Vector Hint p.k),
    b = sigEncode p cT z h ∧ toByteArray ch = vectorToByteArray cT ∧
    (∀ i (hi : i < p.l) n (hn : n < 256),
      LatticeCrypto.centeredRepr ((z.get ⟨i, hi⟩).get ⟨n, hn⟩) = coeffZ (sr[i]!).simd_units n ∧
      |coeffZ (sr[i]!).simd_units n| < ((p.gamma1 - p.beta : ℕ) : ℤ)) ∧
    (∀ i < p.k, ∀ j < 256, hintRows hint i j = modelHintRows h i j) ∧
    hintTotal (modelHintRows h) p.k ≤ p.omega

/-- A row of the model's hint vector, read by `modelHintRows`. -/
theorem modelHintRows_get {k : ℕ} (h : Vector Hint k) (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < 256) :
    modelHintRows h i j = (h.get ⟨i, hi⟩).get ⟨j, hj⟩ := by
  unfold modelHintRows
  have e1 : h.toArray.getD i (Vector.ofFn fun _ => false) = h.get ⟨i, hi⟩ := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some]; rfl
  rw [e1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa [ringDegree] using hj), Option.getD_some]
  rfl

open Classical in
/-- **One attempt of the crate against FIPS 204's**, on the crate's integers: the mask `Y`, the
commitment `W`, and the crate's products `X1`, `X2`, `X0` of the challenge with `s₁`, `s₂`, `t₀`.
When the crate rejects, the model's attempt gives nothing; when it accepts, the model's attempt is
the signature the crate holds. -/
theorem crate_attempt (p : Params) (N : ℕ) (hg2 : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (hb : 2 * p.beta < p.gamma2) (hb1 : p.beta < p.gamma1) (hg1 : p.gamma1 ≤ 2 ^ 19)
    (htau : 0 < p.tau ∧ p.tau ≤ 256) (hte : p.tau * 4096 ≤ 4169218) (heta : p.eta ≤ 4) (hN : 8 ≤ N)
    (sk : SecretKey p) (aHat : TqMatrix p.k p.l) (mu rhoP : Bytes 64) (kappa : ℕ)
    (E1 E2 E0 : ℕ → ℕ → ℤ)
    (hE1 : ∀ (j : Fin p.l) (n : Fin ringDegree), (sk.s1.get j).get n = (E1 j.val n.val : Coeff))
    (hE1b : ∀ j < p.l, ∀ n < 256, -(p.eta : ℤ) ≤ E1 j n ∧ E1 j n ≤ p.eta)
    (hE2 : ∀ (j : Fin p.k) (n : Fin ringDegree), (sk.s2.get j).get n = (E2 j.val n.val : Coeff))
    (hE2b : ∀ j < p.k, ∀ n < 256, -(p.eta : ℤ) ≤ E2 j n ∧ E2 j n ≤ p.eta)
    (hE0 : ∀ (j : Fin p.k) (n : Fin ringDegree), (sk.t0.get j).get n = (E0 j.val n.val : Coeff))
    (hE0b : ∀ j < p.k, ∀ n < 256, -4096 ≤ E0 j n ∧ E0 j n ≤ 4096)
    (ch : List Std.U8)
    (hch : toByteArray ch = vectorToByteArray (attemptHash p ((within N).prims p) aHat mu rhoP kappa))
    (Y W X1 X2 X0 : ℕ → ℕ → ℤ)
    (hY : ∀ (j : Fin p.l) (n : Fin ringDegree),
      ((((within N).prims p).expandMask rhoP kappa).get j).get n = (Y j.val n.val : Coeff))
    (hYb : ∀ j < p.l, ∀ n < 256, -(p.gamma1 : ℤ) < Y j n ∧ Y j n ≤ p.gamma1)
    (hW : ∀ (r : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffMatVecMul aHat (((within N).prims p).expandMask rhoP kappa)).get r).get n =
        (W r.val n.val : Coeff))
    (hX1 : ∀ (j : Fin p.l) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul (((within N).prims p).sampleInBall
        (attemptHash p ((within N).prims p) aHat mu rhoP kappa)) sk.s1).get j).get n = (X1 j.val n.val : Coeff))
    (hX1b : ∀ j < p.l, ∀ n < 256, -4211198 ≤ X1 j n ∧ X1 j n ≤ 4211198)
    (hX2 : ∀ (j : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul (((within N).prims p).sampleInBall
        (attemptHash p ((within N).prims p) aHat mu rhoP kappa)) sk.s2).get j).get n = (X2 j.val n.val : Coeff))
    (hX2b : ∀ j < p.k, ∀ n < 256, -4211198 ≤ X2 j n ∧ X2 j n ≤ 4211198)
    (hX0 : ∀ (j : Fin p.k) (n : Fin ringDegree),
      ((concreteNTTRingOps.coeffScalarVecMul (((within N).prims p).sampleInBall
        (attemptHash p ((within N).prims p) aHat mu rhoP kappa)) sk.t0).get j).get n = (X0 j.val n.val : Coeff))
    (hX0b : ∀ j < p.k, ∀ n < 256, -4211198 ≤ X0 j n ∧ X0 j n ≤ 4211198) :
    ((∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Y j n + X1 j n|) →
        encAttempt (within N) p sk aHat mu rhoP kappa = none) ∧
    ((∃ r < p.k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
        |decomposeLow p.gamma2 (W r n % 8380417) - X2 r n|) →
        encAttempt (within N) p sk aHat mu rhoP kappa = none) ∧
    ((∃ r < p.k, ∃ n < 256, (p.gamma2 : ℤ) ≤ |X0 r n|) →
        encAttempt (within N) p sk aHat mu rhoP kappa = none) ∧
    (p.omega < hintTotal (crateHintRows p.gamma2 W X2 X0) p.k →
        encAttempt (within N) p sk aHat mu rhoP kappa = none) ∧
    (∀ (sr : List Poly) (hint : Slice (Std.Array Std.I32 256#usize)),
      (∀ j < p.l, ∀ n < 256, coeffZ (sr[j]!).simd_units n = Y j n + X1 j n) →
      (∀ i < p.k, ∀ j < 256, hintRows hint i j = crateHintRows p.gamma2 W X2 X0 i j) →
      ¬ (∃ j < p.l, ∃ n < 256, ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ |Y j n + X1 j n|) →
      ¬ (∃ r < p.k, ∃ n < 256, ((p.gamma2 - p.beta : ℕ) : ℤ) ≤
        |decomposeLow p.gamma2 (W r n % 8380417) - X2 r n|) →
      ¬ (∃ r < p.k, ∃ n < 256, (p.gamma2 : ℤ) ≤ |X0 r n|) →
      hintTotal (crateHintRows p.gamma2 W X2 X0) p.k ≤ p.omega →
      ∃ b, encAttempt (within N) p sk aHat mu rhoP kappa = some b ∧ SigRel p b ch sr hint) := by
  -- The challenge has `ℓ₁` norm at most `τ`, so the crate's products are the small centered ones.
  set c := ((within N).prims p).sampleInBall (attemptHash p ((within N).prims p) aHat mu rhoP kappa) with hc
  have hl1 : LatticeCrypto.l1Norm c ≤ p.tau := by
    have := l1Norm_sampleInBallWithin p.tau N htau hN ch
    rw [hch] at this
    exact this
  have hpb : p.beta = p.tau * p.eta := rfl
  have b1 := smul_rep_bound c sk.s1 p.tau p.eta hl1 E1 hE1 hE1b (by omega) (by nlinarith) X1 hX1 hX1b
  have b2 := smul_rep_bound c sk.s2 p.tau p.eta hl1 E2 hE2 hE2b (by omega) (by nlinarith) X2 hX2 hX2b
  have b0 := smul_rep_bound c sk.t0 p.tau 4096 hl1 E0 hE0 hE0b (by norm_num) hte X0 hX0 hX0b
  have hs := fipsSignAttempt_eq p (within N) hg2 hb hb1 hg1 sk aHat mu rhoP kappa Y W X1 X2 X0 hY hYb hW
    hX1 (fun j hj n hn => by
      have := b1 j hj n hn
      have h' : ((p.tau * p.eta : ℕ) : ℤ) ≤ 2 ^ 20 := by
        have : p.tau * p.eta ≤ 256 * 4 := Nat.mul_le_mul htau.2 heta
        exact_mod_cast (show p.tau * p.eta ≤ 2 ^ 20 by omega)
      omega)
    hX2 (fun j hj n hn => by have := b2 j hj n hn; rw [hpb]; exact this)
    hX0 (fun j hj n hn => by
      have := b0 j hj n hn
      have h' : ((p.tau * 4096 : ℕ) : ℤ) ≤ 4190208 := by exact_mod_cast (show p.tau * 4096 ≤ 4190208 by omega)
      omega)
  have he : encAttempt (within N) p sk aHat mu rhoP kappa =
      (fipsSignAttempt p ((within N).prims p) concreteNTTRingOps sk aHat mu rhoP kappa).map
        (fun sig => sigEncode p sig.cTilde sig.z sig.h) := rfl
  rw [he, hs]
  refine ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h], fun h => by simp [h], ?_⟩
  intro sr hint hsr hh n1 n2 n3 n4
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right (not_lt.2 n4)]
  refine ⟨_, rfl, attemptHash p ((within N).prims p) aHat mu rhoP kappa, _, _, rfl, hch, ?_, ?_, ?_⟩
  · intro i hi n hn
    push Not at n1
    have hlt := n1 i hi n hn
    have hz : (((((within N).prims p).expandMask rhoP kappa) +
        concreteNTTRingOps.coeffScalarVecMul c sk.s1).get ⟨i, hi⟩).get ⟨n, hn⟩ = ((Y i n + X1 i n : ℤ) : Coeff) := by
      rw [rqVec_add_get, hY, hX1]; push_cast; rfl
    have hg : ((p.gamma1 - p.beta : ℕ) : ℤ) ≤ 2 ^ 19 := by exact_mod_cast (show p.gamma1 - p.beta ≤ 2 ^ 19 by omega)
    rw [hz, centeredRepr_intCast _ (by constructor <;> cases abs_lt.1 hlt <;> omega), hsr i hi n hn]
    exact ⟨rfl, hlt⟩
  · intro i hi j hj
    push Not at n2 n3
    rw [hh i hi j hj]
    erw [modelHintRows_get _ i hi j hj]
    exact (hint_get p hg2 hb _ _ _ W X2 X0 hW hX2 hX0 ⟨i, hi⟩ ⟨j, hj⟩ (n2 i hi j hj) (n3 i hi j hj)).symm
  · push Not at n2 n3
    refine le_trans (le_of_eq ?_) n4
    refine hintTotal_congr _ _ _ fun i hi j hj => ?_
    erw [modelHintRows_get _ i hi j hj]
    exact hint_get p hg2 hb _ _ _ W X2 X0 hW hX2 hX0 ⟨i, hi⟩ ⟨j, hj⟩ (n2 i hi j hj) (n3 i hi j hj)

/-- **The commitment `A y`**: the crate's `compute_matrix_x_mask`, on a matrix whose entries are
the model's `Â` and the NTT of the model's mask, gives the model's `A y`. -/
theorem w_link (p : Params) (aHat : TqMatrix p.k p.l) (y : RqVec p.l) (A Yn res : Slice Poly)
    (hA : ∀ (r : Fin p.k) (s : Fin p.l) (m : Fin polyBackend.degree),
      polyBackend.coeff ((aHat.get r).get s).coeffs m = coeffQ (A[r.val * p.l + s.val]!).simd_units m.val)
    (hYn : ∀ j (hj : j < p.l), ∀ m < 256, coeffQ (Yn[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (y.get ⟨j, hj⟩))) m)
    (hres : ∀ r < p.k, ∀ n < 256, coeffQ (res[r]!).simd_units n = 8347681 * invZ (rowDotM A Yn p.l r) n)
    (r : Fin p.k) (n : Fin ringDegree) :
    ((concreteNTTRingOps.coeffMatVecMul aHat y).get r).get n = (coeffZ (res[r.val]!).simd_units n.val : Coeff) := by
  show polyBackend.coeff ((concreteNTTRingOps.coeffMatVecMul aHat y).get r) n = _
  rw [coeffMatVecMul_coeff, show ((coeffZ (res[r.val]!).simd_units n.val : ℤ) : Coeff) =
    coeffQ (res[r.val]!).simd_units n.val from rfl, hres r.val r.isLt n.val n.isLt]
  refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n.val n.isLt)
  unfold rowDotM
  rw [← Fin.sum_univ_eq_sum_range (fun j => coeffQ (Yn[j]!).simd_units m * coeffQ (A[r.val * p.l + j]!).simd_units m)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffAt_of_lt _ (show m < polyBackend.degree from hm), hA r j ⟨m, hm⟩, hYn j.val j.isLt m hm, mul_comm]

/-- **A product `c v`**: the crate's `vector_times_ring_element`, on the NTT of the model's `v`
and of the model's challenge, gives the model's `c v`. -/
theorem smul_link {k : ℕ} (c : Rq) (v : RqVec k) (Vn res : Slice Poly) (Cn : Poly)
    (hC : ∀ m < 256, coeffQ Cn.simd_units m = nttZ (coeffAt (polyBackend.coeff c)) m)
    (hV : ∀ j (hj : j < k), ∀ m < 256, coeffQ (Vn[j]!).simd_units m =
      nttZ (coeffAt (polyBackend.coeff (v.get ⟨j, hj⟩))) m)
    (hres : ∀ j < k, ∀ n < 256, coeffQ (res[j]!).simd_units n =
      8347681 * invZ (fun m => coeffQ (Vn[j]!).simd_units m * coeffQ Cn.simd_units m) n)
    (j : Fin k) (n : Fin ringDegree) :
    ((concreteNTTRingOps.coeffScalarVecMul c v).get j).get n = (coeffZ (res[j.val]!).simd_units n.val : Coeff) := by
  show polyBackend.coeff ((concreteNTTRingOps.coeffScalarVecMul c v).get j) n = _
  rw [coeffScalarVecMul_coeff, show ((coeffZ (res[j.val]!).simd_units n.val : ℤ) : Coeff) =
    coeffQ (res[j.val]!).simd_units n.val from rfl, hres j.val j.isLt n.val n.isLt]
  refine congrArg (8347681 * ·) (invZ_congr (fun m hm => ?_) n.val n.isLt)
  rw [hV j.val j.isLt m hm, hC m hm, mul_comm]

set_option maxRecDepth 4000 in
/-- **The crate's attempt loop** (`sign_internal_loop0`), for a body that runs attempt `a` as the
model's `F a`: it stops at the first attempt the model accepts, with the crate's signature in
relation `Rel` to the model's, and holds nothing if the model accepts none of the `814`. -/
theorem sign_loop_spec {C R H : Type} (l : ℕ)
    (body : Std.U16 × Usize × Option C × Option R × Option H →
      Result (ControlFlow (Std.U16 × Usize × Option C × Option R × Option H) (Option C × Option R × Option H)))
    (F : ℕ → Option ByteArray) (Rel : ByteArray → C → R → H → Prop)
    (hBody : ∀ (ds : Std.U16) (att : Usize) (o : Option C × Option R × Option H),
      att.val ≤ signingAttempts →
      (att.val < signingAttempts → ds.val = att.val * l ∧ o = (none, none, none) ∧
        (List.range' 0 att.val).findSome? F = none) →
      body (ds, att, o) ⦃ r => match r with
        | .done y => att.val = signingAttempts ∧ y = o
        | .cont st => att.val < signingAttempts ∧
          ((F att.val = none ∧ st.1.val = (att.val + 1) * l ∧ st.2.1.val = att.val + 1 ∧ st.2.2 = o) ∨
           (∃ b c rs h, F att.val = some b ∧ st.2.1.val = signingAttempts ∧
             st.2.2 = (some c, some rs, some h) ∧ Rel b c rs h)) ⦄) :
    loop body (0#u16, 0#usize, none, none, none) ⦃ y => match (List.range signingAttempts).findSome? F with
      | none => y = (none, none, none)
      | some b => ∃ c rs h, y = (some c, some rs, some h) ∧ Rel b c rs h ⦄ := by
  -- The invariant at round `n`: before acceptance the state is attempt `n` with nothing held and
  -- the model's first `n` attempts rejected; after acceptance the counter is `814`.
  let inv : ℕ → Std.U16 × Usize × Option C × Option R × Option H → Prop := fun n st =>
    (st.2.1.val = n ∧ st.1.val = n * l ∧ n ≤ signingAttempts ∧ st.2.2 = (none, none, none) ∧
      (List.range' 0 n).findSome? F = none) ∨
    (st.2.1.val = signingAttempts ∧ ∃ b c rs h, (List.range signingAttempts).findSome? F = some b ∧
      st.2.2 = (some c, some rs, some h) ∧ Rel b c rs h)
  refine loop_spec_counted body inv _ (signingAttempts + 1) ?_ 0 _ (Or.inl ⟨rfl, by simp, by decide, rfl, rfl⟩)
  rintro n ⟨ds, att, o⟩ hinv
  rcases hinv with ⟨hatt, hds, hn, ho, hF⟩ | ⟨hatt, b, c, rs, h, hF, ho, hrel⟩
  · dsimp only at hatt hds hn ho hF
    subst hatt
    refine WP.spec_mono (hBody ds att o hn (fun _ => ⟨hds, ho, hF⟩)) ?_
    rintro (⟨ds', att', o'⟩ | y)
    rotate_left
    · intro hy
      obtain ⟨h814, hy⟩ := hy
      have : (List.range signingAttempts).findSome? F = none := by
        rw [List.range_eq_range', ← h814]; exact hF
      rw [this, hy]; exact ho
    · rintro ⟨hlt, ⟨hFa, hds', hatt', ho'⟩ | ⟨b, c, rs, h, hFa, hatt', ho', hrel⟩⟩
      · dsimp only at hds' hatt' ho' ⊢
        refine ⟨Or.inl ⟨hatt', hds', by omega, by rw [ho', ho], ?_⟩, by omega⟩
        rw [List.range'_1_concat, List.findSome?_append, hF, Option.none_or, List.findSome?_singleton,
          Nat.zero_add, hFa]
      · dsimp only at hatt' ho' ⊢
        refine ⟨Or.inr ⟨hatt', b, c, rs, h, ?_, ho', hrel⟩, by omega⟩
        rw [List.range_eq_range', show signingAttempts = att.val + ((signingAttempts - att.val - 1) + 1) by omega,
          ← List.range'_append, List.findSome?_append, hF, Option.none_or, Nat.zero_add, Nat.one_mul,
          List.range'_succ, List.findSome?_cons, hFa]
  · dsimp only at hatt ho
    refine WP.spec_mono (hBody ds att o (by omega) (fun h => absurd h (by omega))) ?_
    rintro (st | y)
    · rintro ⟨hlt, -⟩
      omega
    · intro hy
      rw [hF, hy.2]
      exact ⟨c, rs, h, ho, hrel⟩

/-- The bytes the crate hashes after the key hash: with domain separation, the pre-hash flag, the
context length, the context and the pre-hash OID. -/
def domainPrefix (ds : Bool) (ctx : List Std.U8) (oid : Option (Std.Array Std.U8 11#usize)) : List UInt8 :=
  if ds then
    [if oid.isSome then 1 else 0, ctx.length.toUInt8] ++ ctx.map toUInt8 ++
      (match oid with | some o => o.val.map toUInt8 | none => [])
  else []

/-- **The message representative** `μ`: SHAKE256 of the key hash, the domain-separation prefix
and the message, 64 bytes. -/
theorem derive_message_representative_spec (vkh : Slice Std.U8) (hvkh : vkh.length = 64) (ds : Bool)
    (ctx : Slice Std.U8) (oid : Option (Std.Array Std.U8 11#usize)) (msg : Slice Std.U8)
    (out : Std.Array Std.U8 64#usize) :
    ml_dsa_generic.derive_message_representative
      hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof
      vkh ds ctx oid msg out ⦃ r => toByteArray r.val = Keccak.shake256
        ⟨(vkh.val.map toUInt8 ++ domainPrefix ds ctx.val oid ++ msg.val.map toUInt8).toArray⟩ 64 ⦄ := by
  unfold ml_dsa_generic.derive_message_representative
  have h64 : Slice.len vkh = 64#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len, Slice.length] using hvkh
  simp only [h64, massert, ↓reduceIte, bind_ok]
  step with xof_init_spec as ⟨x0, hx0⟩
  step with xof_absorb_spec x0 [] hx0 as ⟨x1, hx1⟩
  cases ds
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with xof_absorb_final_spec x1 _ hx1 as ⟨x2, hx2⟩
    simp only [Std.Array.to_slice_mut, lift, bind_ok]
    step with xof_squeeze_spec x2 _ hx2 as ⟨_, s3, hs3⟩
    have hs3l : s3.val.length = 64 := by
      have := congrArg ByteArray.size hs3; simp at this; exact this
    rw [Std.Array.from_slice_val _ _ (by simpa using hs3l), hs3]
    simp [domainPrefix]
  · simp only [↓reduceIte, lift, bind_ok]
    step with xof_absorb_spec x1 _ hx1 as ⟨x2, hx2⟩
    step with xof_absorb_spec x2 _ hx2 as ⟨x3, hx3⟩
    step with xof_absorb_spec x3 _ hx3 as ⟨x4, hx4⟩
    have hx5 : ml_dsa_generic.absorb_pre_hash_oid
        hash_functions.portable.Shake256Xof.Insts.Libcrux_ml_dsaHash_functionsShake256Xof x4 oid
        ⦃ x => Bridge.Keccak.ShakeAbsorbed x.state (vkh.val.map toUInt8 ++ domainPrefix true ctx.val oid) ⦄ := by
      unfold ml_dsa_generic.absorb_pre_hash_oid
      cases oid with
      | none =>
        simp only [WP.spec_ok]
        refine cast (congrArg (Bridge.Keccak.ShakeAbsorbed x4.state) ?_) hx4
        simp [domainPrefix, Slice.len, Std.Array.make, toUInt8_cast_u8]
        rfl
      | some o =>
        simp only [lift, bind_ok]
        step with xof_absorb_spec x4 _ hx4 as ⟨x5, hx5⟩
        refine cast (congrArg (Bridge.Keccak.ShakeAbsorbed x5.state) ?_) hx5
        simp [domainPrefix, Slice.len, Std.Array.make, toUInt8_cast_u8]
        rfl
    step with hx5 as ⟨x5, hx5'⟩
    step with xof_absorb_final_spec x5 _ hx5' as ⟨x6, hx6⟩
    simp only [Std.Array.to_slice_mut]
    step with xof_squeeze_spec x6 _ hx6 as ⟨_, s3, hs3⟩
    have hs3l : s3.val.length = 64 := by
      have := congrArg ByteArray.size hs3; simp at this; exact this
    rw [Std.Array.from_slice_val _ _ (by simpa using hs3l), hs3]
    simp

/-- The model's `w₁` coefficient is the crate's high part. -/
theorem coeffNat_highBits (p : Params) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888) (f : Rq) (x : ℤ)
    (m : ℕ) (hm : m < 256) (hf : f.get ⟨m, hm⟩ = (x : Coeff)) :
    coeffNat (highBits p f) m = (decomposeHigh p.gamma2 (x % 8380417)).toNat := by
  have hi := highBitsCoeff_int p.gamma2 hg x
  have hg' : (p.gamma2 : ℤ) = 95232 ∨ (p.gamma2 : ℤ) = 261888 := by rcases hg with h | h <;> simp [h]
  have hb := decomposeHigh_bounds hg' (Int.emod_nonneg x (b := 8380417) (by norm_num))
    (Int.emod_lt_of_pos x (b := 8380417) (by norm_num))
  simp only [coeffNat, dite_eq_left hm, highBits]
  have hq : modulus = 8380417 := rfl
  have hlt : highBitsCoeff (x : Coeff) p.gamma2 < modulus := by
    rcases hg' with h | h <;> rw [h] at hi hb <;> omega
  rw [Vector.get_ofFn, hf, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- **The commitment hash**: the crate hashes `μ` with the packed high parts of `w`, which is FIPS
204's `H(μ ‖ w1Encode(w₁))`. -/
theorem commit_hash_link (p : Params) (s : Samplers) (w : ℕ)
    (hw : simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) = w) (hg : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (v : RqVec p.k) (W : ℕ → ℕ → ℤ)
    (hW : ∀ (r : Fin p.k) (n : Fin ringDegree), (v.get r).get n = (W r.val n.val : Coeff))
    (mu : Bytes 64) (mr ser out : List Std.U8) (hmr : toByteArray mr = vectorToByteArray mu)
    (hlen : ser.length = 32 * w * p.k)
    (hser : ∀ i < p.k, PackedBits w (fun n => (decomposeHigh p.gamma2 (W i n % 8380417)).toNat)
      ((window ser (32 * w * i) (32 * w)).map toUInt8))
    (hout : toByteArray out = Keccak.shake256 ⟨(mr.map toUInt8 ++ ser.map toUInt8).toArray⟩ (p.lambda / 4)) :
    toByteArray out = vectorToByteArray ((s.prims p).hashCommitment mu
      ((s.prims p).w1Encode ((s.prims p).highBitsVec v))) := by
  have hw0 : 0 < w := by rw [← hw]; unfold simpleWidth; omega
  have he := w1_eq_w1Encode p w hw ((s.prims p).highBitsVec v) ser hlen (fun i hi => by
    refine PackedBits.congr hw0 (N := 256) ?_ (fun n hn => ?_) (hser i hi)
    · simp only [List.length_map, window, List.length_take]; omega
    · have hv : ((s.prims p).highBitsVec v).get ⟨i, hi⟩ = highBits p (v.get ⟨i, hi⟩) := Vector.get_map _ _ _
      erw [hv]; rw [coeffNat_highBits p hg _ (W i n) n hn (hW ⟨i, hi⟩ ⟨n, hn⟩)])
  show _ = vectorToByteArray (hashBytes _ _)
  unfold hashBytes
  rw [vectorToByteArray_byteArrayToVector _ _ (Keccak.shake256_size _ _), hout]
  congr 1
  apply ByteArray.ext
  rw [ByteArray.data_append, ← hmr]
  show _ = (mr.map toUInt8).toArray ++ (w1Encode p ((s.prims p).highBitsVec v)).toArray
  rw [← he]; simp

/-- **The challenge of an attempt the loop reaches** is found within `N` bytes, when
`attemptsWithin` holds and the model rejected every earlier attempt. -/
theorem ball_of_attempts {p : Params} {N : ℕ} (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoP : Bytes 64) (h : attemptsWithin p N sk aHat mu rhoP 0) (a : ℕ) (ha : a < signingAttempts)
    (hF : (List.range' 0 a).findSome? (fun i => encAttempt (within N) p sk aHat mu rhoP (i * p.l)) = none) :
    (sampleInBallWithin p.tau N
      (vectorToByteArray (attemptHash p ((within N).prims p) aHat mu rhoP (a * p.l)))).isSome := by
  suffices ∀ d i, i + d = a → attemptsWithin p N sk aHat mu rhoP i →
      (List.range' i d).findSome? (fun i => encAttempt (within N) p sk aHat mu rhoP (i * p.l)) = none →
      (sampleInBallWithin p.tau N
        (vectorToByteArray (attemptHash p ((within N).prims p) aHat mu rhoP (a * p.l)))).isSome from
    this a 0 (by omega) h hF
  intro d
  induction d with
  | zero =>
    intro i hi hw _
    rewrite [attemptsWithin, ite_eq_left (show i < signingAttempts by omega)] at hw
    simp only [Bool.and_eq_true] at hw
    rw [← hi, Nat.add_zero]; exact hw.1
  | succ d ih =>
    intro i hi hw hF
    rewrite [attemptsWithin, ite_eq_left (show i < signingAttempts by omega)] at hw
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hw
    rw [List.range'_succ, List.findSome?_cons] at hF
    rcases hw.2 with hacc | hnext
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hacc
      have : encAttempt (within N) p sk aHat mu rhoP (i * p.l) = some (sigEncode p x.cTilde x.z x.h) := by
        unfold encAttempt; rw [hx]; rfl
      rw [this] at hF; exact absurd hF (by simp)
    · cases he : encAttempt (within N) p sk aHat mu rhoP (i * p.l) with
      | some _ => rw [he] at hF; exact absurd hF (by simp)
      | none => rw [he] at hF; exact ih (i + 1) (by omega) hnext hF

/-- The crate's hint loop over a row reads only the row's 256 entries. -/
theorem hintRowFold_congr (row row' : ℕ → Bool) (h : ∀ j < 256, row j = row' j) (base : ℕ)
    (st : List Std.U8 × ℕ) : hintRowFold row base st 256 = hintRowFold row' base st 256 := by
  unfold hintRowFold
  refine List.foldl_ext _ _ _ fun st j hj => ?_
  unfold hintRowStep
  rw [h j (List.mem_range.1 hj)]

/-- The crate's hint loop over `k` rows reads only their entries. -/
theorem hintPackFold_congr (rows rows' : ℕ → ℕ → Bool) (k : ℕ)
    (h : ∀ i < k, ∀ j < 256, rows i j = rows' i j) (off ω : ℕ) (st : List Std.U8 × ℕ) :
    hintPackFold rows off ω st k = hintPackFold rows' off ω st k := by
  unfold hintPackFold
  refine List.foldl_ext _ _ _ fun st i hi => ?_
  unfold hintPackStep
  rw [hintRowFold_congr _ _ (h i (List.mem_range.1 hi))]

/-- **The signature bytes**: the crate's serialization of an accepted attempt in relation
`SigRel` with the signature `b` is `b`. -/
theorem sig_bytes_of_rel (p : Params) (ge : ℕ) (hge : ge = 17 ∨ ge = 19) (hg1 : p.gamma1 = 2 ^ ge)
    (W : ℕ) (hW : W = 32 * (ge + 1)) (b : ByteArray) (ch : List Std.U8) (sr : List Poly)
    (hint : Slice (Std.Array Std.I32 256#usize)) (hrel : SigRel p b ch sr hint)
    (r : List Std.U8) (hrl : r.length = p.lambda / 4 + W * p.l + (p.omega + p.k))
    (h0 : window r 0 (p.lambda / 4) = ch)
    (hz : ∀ i < p.l, PackedBits (ge + 1) (fun n => (2 ^ ge - coeffZ (sr[i]!).simd_units n).toNat)
      ((window r (p.lambda / 4 + W * i) W).map toUInt8))
    (hh : window r (p.lambda / 4 + W * p.l) (p.omega + p.k) =
      (hintPackFold (hintRows hint) 0 p.omega (List.replicate (p.omega + p.k) 0#u8, 0) p.k).1) :
    toByteArray r = b := by
  obtain ⟨cT, z, h, rfl, hch, hzr, hrows, htot⟩ := hrel
  have hw : rangeWidth (-(p.gamma1 : ℤ) + 1) p.gamma1 = ge + 1 := by
    rw [hg1]; rcases hge with rfl | rfl <;> decide
  refine sig_eq_sigEncode p cT z h W (by rw [hw, hW]) r hrl (by rw [h0]; exact hch) (fun i hi => ?_) ?_ htot
  · rw [hw]
    refine PackedBits.congr (by omega) (N := 256) ?_ (fun n hn => ?_) (hz i hi)
    · simp only [List.length_map, window, List.length_take]; rw [hW]; omega
    · simp only [shiftedNat, dite_eq_left hn]
      rw [(hzr i hi n hn).1, hg1]; push_cast; rfl
  · rw [hh, hintPackFold_congr _ _ p.k hrows]

/-- The coefficients of `s₁` and `s₂` in a secret key lie in `[-η, η]`, as in every key from key
generation. -/
def skInRange (p : Params) (sk : ByteArray) : Prop :=
  (∀ (j : Fin p.l) (n : Fin ringDegree),
    |LatticeCrypto.centeredRepr (((decodeSk p sk).s1.get j).get n)| ≤ p.eta) ∧
  ∀ (j : Fin p.k) (n : Fin ringDegree),
    |LatticeCrypto.centeredRepr (((decodeSk p sk).s2.get j).get n)| ≤ p.eta

/-- A small integer with the residue of a small coefficient is that coefficient's representative. -/
theorem small_of_centered (x : ℤ) (hx : -4211198 ≤ x ∧ x ≤ 4211198) (v : Coeff) (h : (x : Coeff) = v)
    (B : ℕ) (hB : B ≤ 4169218) (hv : |LatticeCrypto.centeredRepr v| ≤ B) : -(B : ℤ) ≤ x ∧ x ≤ B := by
  have h1 := abs_le.1 hv
  have := rep_eq_centered x hx v h (by omega)
  rw [this]; exact abs_le.1 hv

/-- `M'` as the crate builds it: `0 ‖ |ctx| ‖ ctx ‖ M` (or with the OID of a pre-hash) for a
domain separation context, `M` without one. -/
def msgRep (dsc : Option pre_hash.DomainSeparationContext) (msg : List Std.U8) : List MLDSA.Byte :=
  match dsc with
  | none => msg.map toUInt8
  | some d => domainPrefix true d.context.val d.pre_hash_oid ++ msg.map toUInt8

/-- A matrix entry that the model's bounded sampler finds gives the crate's sampler 256 numbers
within `L` groups. -/
theorem accD_of_within (L : ℕ) (rho : Bytes 32) (rhoL : List Std.U8)
    (hrho : toByteArray rhoL = vectorToByteArray rho) (cols idx : ℕ)
    (h : (rejNTTPolyWithin (3 * L) (entrySeed rho (idx / cols) (idx % cols))).isSome) :
    256 ≤ (accD (dsaStream rhoL cols L idx) L).length := by
  rw [← dsaSeed_eq _ _ hrho, rejNTTPolyWithin_eq _ (dsaStream rhoL cols L idx) (3 * L)
    (fun i hi => getElem!_dsaStream _ _ _ _ _ (by omega)), show 3 * L / 3 = L by omega] at h
  by_contra hc
  rw [ite_eq_right (by omega)] at h
  exact absurd h (by simp)

/-- The model's signing is the first accepted attempt among the 814, encoded. -/
theorem signInternal_eq (s : Samplers) (p : Params) (sk : ByteArray) (msg : List MLDSA.Byte) (rnd : Bytes 32) :
    signInternal s p sk msg rnd = (List.range signingAttempts).findSome? fun i =>
      encAttempt s p (decodeSk p sk) ((s.prims p).expandA (decodeSk p sk).rho)
        ((s.prims p).hashMessage (decodeSk p sk).tr msg)
        ((s.prims p).hashPrivateSeed (decodeSk p sk).key rnd ((s.prims p).hashMessage (decodeSk p sk).tr msg))
        (i * p.l) := by
  unfold signInternal fipsSignLoop
  dsimp only
  rw [map_findSome?]
  rfl

/-- `M'` of `ML-DSA.Sign` with a context of at most 255 bytes is the crate's. -/
theorem formatPure_eq (ctx : Slice Std.U8) (msg : List Std.U8) (h : ctx.length ≤ 255) :
    formatPure (toByteArray ctx.val) (toByteArray msg) = some (msgRep (some ⟨ctx, none⟩) msg) := by
  unfold formatPure msgRep domainPrefix
  rw [size_toByteArray, ite_eq_left h]
  simp [toByteArray]

/-- What the crate's public `sign` returns, by FIPS 204's `ML-DSA.Sign`: given the message `M'`
(`none` for a context of more than 255 bytes), the signature of `signInternal exact`, or the
crate's error when the context is too long or signing gives up. -/
def SignsAs {N : Usize} (p : Params) (sk : ByteArray) (rnd : Bytes 32) (F : Option (List MLDSA.Byte))
    (r : core.result.Result (types.MLDSASignature N) types.SigningError) : Prop :=
  match F with
  | none => r = .Err .ContextTooLongError
  | some M => match signInternal exact p sk M rnd with
    | none => r = .Err .RejectionSamplingError
    | some b => ∃ s, r = .Ok s ∧ toByteArray s.value.val = b

end Bridge.MlDsa
