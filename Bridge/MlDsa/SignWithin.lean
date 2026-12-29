module

public import Bridge.MlDsa.Model

/-!
# Signing with bounded samplers is FIPS 204's signing

`sign_within`: when `n` bytes of SHAKE output suffice for the matrix and for `SampleInBall` in each
attempt made (`signWithin`), `signInternal` with the bounded samplers equals `signInternal` with
FIPS 204's. Each attempt depends on the samplers only through its challenge (`encAttempt_eq_encWith`),
so an attempt whose `SampleInBall` succeeds within `n` bytes is the same with both
(`attempt_within`), and the loop stops at the same attempt (`attempts_within`).
-/

@[expose] public section

open MLDSA MLDSA.Concrete VCVio.Algorithms LatticeCrypto LatticeCrypto.TransformOps

namespace Bridge.MlDsa

/-- One attempt, encoded. -/
def encAttempt (s : Samplers) (p : Params) (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoPrime : Bytes 64) (kappa : ℕ) : Option ByteArray :=
  (fipsSignAttempt p (s.prims p) concreteNTTRingOps sk aHat mu rhoPrime kappa).map
    fun sig => sigEncode p sig.cTilde sig.z sig.h

attribute [local instance] concreteNTTRingOps in
/-- One attempt with the samplers `s` and the challenge `c`, encoded. -/
def encWith (s : Samplers) (p : Params) (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoPrime : Bytes 64) (kappa : ℕ) (c : Rq) : Option ByteArray :=
  let P := s.prims p
  let y := P.expandMask rhoPrime kappa
  let w := aHat * y
  let cTilde := P.hashCommitment mu (P.w1Encode (P.highBitsVec w))
  let z := y + c • sk.s1
  let ct0 := c • sk.t0
  let h := P.makeHintVec (-ct0) (w - c • sk.s2 + ct0)
  if polyVecNorm z < p.gamma1 - p.beta ∧ polyVecNorm (P.lowBitsVec (w - c • sk.s2)) < p.gamma2 - p.beta then
    if polyVecNorm ct0 < p.gamma2 ∧ P.hintWeight h ≤ p.omega then
      some (sigEncode p cTilde z h)
    else none
  else none

attribute [local instance] concreteNTTRingOps in
/-- An attempt depends on the samplers only through its challenge. -/
theorem encAttempt_eq_encWith (s : Samplers) (p : Params) (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoPrime : Bytes 64) (kappa : ℕ) :
    encAttempt s p sk aHat mu rhoPrime kappa =
      encWith s p sk aHat mu rhoPrime kappa ((s.prims p).sampleInBall ((s.prims p).hashCommitment mu
        ((s.prims p).w1Encode ((s.prims p).highBitsVec (aHat * (s.prims p).expandMask rhoPrime kappa))))) := by
  unfold encAttempt fipsSignAttempt encWith
  dsimp only
  split_ifs <;> rfl

/-- An attempt whose `SampleInBall` succeeds within `n` bytes is the same with bounded samplers. -/
theorem attempt_within {p : Params} {n : ℕ} (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoPrime : Bytes 64) (kappa : ℕ)
    (h : (sampleInBallWithin p.tau n
      (vectorToByteArray (attemptHash p ((within n).prims p) aHat mu rhoPrime kappa))).isSome) :
    encAttempt exact p sk aHat mu rhoPrime kappa = encAttempt (within n) p sk aHat mu rhoPrime kappa := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [encAttempt_eq_encWith, encAttempt_eq_encWith]
  have hB : sampleInBall p.tau (vectorToByteArray (attemptHash p ((within n).prims p) aHat mu rhoPrime kappa)) =
      (sampleInBallWithin p.tau n (vectorToByteArray (attemptHash p ((within n).prims p) aHat mu rhoPrime kappa))).getD 0 := by
    rw [sampleInBall_eq hc, hc, Option.getD_some]
  exact congrArg (encWith _ p sk aHat mu rhoPrime kappa) hB

/-- Mapping the first value found is finding the first mapped value. -/
theorem map_findSome? {α β γ : Type} (l : List α) (f : α → Option β) (g : β → γ) :
    (l.findSome? f).map g = l.findSome? fun a => (f a).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a <;> simp [ih]

/-- The attempts from number `i` on, up to the first accepted, are the same with bounded
samplers when `attemptsWithin` holds. -/
theorem attempts_within {p : Params} {n : ℕ} (sk : SecretKey p) (aHat : TqMatrix p.k p.l)
    (mu rhoPrime : Bytes 64) (m : ℕ) : ∀ i, i + m = signingAttempts →
    attemptsWithin p n sk aHat mu rhoPrime i →
    (List.range' i m).findSome? (fun i => encAttempt exact p sk aHat mu rhoPrime (i * p.l)) =
      (List.range' i m).findSome? (fun i => encAttempt (within n) p sk aHat mu rhoPrime (i * p.l)) := by
  induction m with
  | zero => intro i _ _; simp only [List.range'_zero, List.findSome?_nil]
  | succ m ih =>
    intro i hi h
    rewrite [attemptsWithin, ite_eq_left (show i < signingAttempts by omega)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hball, hrest⟩ := h
    simp only [List.range'_succ, List.findSome?_cons]
    rw [attempt_within sk aHat mu rhoPrime _ hball]
    rcases hrest with hacc | hnext
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hacc
      have : encAttempt (within n) p sk aHat mu rhoPrime (i * p.l) = some (sigEncode p x.cTilde x.z x.h) := by
        unfold encAttempt; rw [hx]; rfl
      rw [this]
    · cases encAttempt (within n) p sk aHat mu rhoPrime (i * p.l) with
      | some _ => rfl
      | none => exact ih (i + 1) (by omega) hnext

/-- **Signing with bounded samplers**: when `n` bytes suffice for the matrix and for
`SampleInBall` in every attempt made, `signInternal` with bounded samplers is FIPS 204's. -/
theorem sign_within {p : Params} {n : ℕ} {sk : ByteArray} {msg : List Byte} {rnd : Bytes 32}
    (h : signWithin p n sk msg rnd) :
    signInternal exact p sk msg rnd = signInternal (within n) p sk msg rnd := by
  simp only [signWithin, Bool.and_eq_true] at h
  obtain ⟨hA, hB⟩ := h
  unfold signInternal fipsSignLoop
  dsimp only
  rw [map_findSome?, map_findSome?, expandA_within hA, List.range_eq_range']
  exact attempts_within _ _ _ _ signingAttempts 0 (by rfl) hB

end Bridge.MlDsa
