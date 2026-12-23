module

public import Bridge.SlhDsa.Sign
public import HashSig.SLHDSA.Security.RomConformance

/-!
# The random-oracle scheme, answered by the crate's hash functions

VCVio bounds the security of SLH-DSA in the random-oracle model: `SLHDSA.Security.romScheme` queries
an oracle wherever FIPS 205 calls a hash function. This file is the first of the two steps from that
bound to the crate (`docs/PLAN.md` § 1.2). For every family of hash functions that the crate's
`Hashers` trait can be instantiated with and that satisfies `Refines` and `RefinesSecret`, answering
each query of `romScheme` with those functions gives the crate's `slh_keygen_internal`,
`slh_sign_internal` and `slh_verify_internal`, run with the same functions.

No theorem connects a fixed family of hash functions to a random oracle: that is the random-oracle
heuristic, which every citation of a bound must name.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Security OracleComp fips205

namespace Bridge.SlhDsa

variable {T : Type} {A D H HP K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {vp : ValidatedParams} {prims : Primitives vp.params} (R : Refines inst hs prims)
  (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
  [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [DecidableEq prims.Y]
  (e : prims.SkSeed ≃ prims.Y)
  (hprf : ∀ pkSeed skSeed (a : Adrs), a.IsSecretKey →
    prims.Thash pkSeed (prims.adrsToKey a) [e skSeed] = prims.PRF pkSeed skSeed a)
  (optRand : PublicKeyCore prims.core → ProbComp prims.Y) (pkSeedDist : ProbComp prims.PkSeed)

/-- `romScheme`, with every query answered by the hash functions of `prims`. -/
noncomputable abbrev answeredScheme :=
  (romScheme (vp := vp) prims.core e optRand pkSeedDist).map
    (simulateQ' (unifFwdAnswerImpl (romAnswer prims)))

include hprf S in
/-- **Key generation of the answered random-oracle scheme is the crate's**: it draws the three
seeds as the model does and returns what `slh_keygen_internal` returns on them. -/
theorem keygen_answeredScheme :
    (fun keys => ok (encodeSk Q keys.2, encodePk R keys.1)) <$>
        (answeredScheme e optRand pkSeedDist).keygen =
      (do
        let pkSeed ← pkSeedDist
        let skSeed ← $ᵗ prims.SkSeed
        let skPrf ← $ᵗ prims.SkPrf
        pure (slh.slh_keygen_internal D H HP inst hs (Q.skSeed skSeed) (Q.skPrf skPrf)
          (R.seed pkSeed)) : ProbComp _) := by
  rw [answeredScheme, romScheme_map_romAnswer prims e hprf optRand pkSeedDist]
  simp only [internalAlg, map_bind, map_pure, slh_keygen_internal_eq Q S]

include hprf in
/-- **Signing in the answered random-oracle scheme is the crate's**: it draws the randomizer as the
model does and returns what `slh_sign_internal` returns with it. -/
theorem sign_answeredScheme (pk : PublicKeyCore prims.core) (sk : SecretKeyCore prims.core)
    (m : Slice (Slice Std.U8)) (hmsg : R.msgOk (messageBytes m).length) :
    (fun sig => ok (.Ok (encodeSig R.node S.a_val S.d_val S.hp_val S.k_val S.len_val sig))) <$>
        (answeredScheme e optRand pkSeedDist).sign pk sk (messageBytes m) =
      (fun y => slh.slh_sign_internal A D H HP inst hs m (encodeSk Q sk) (R.node y)) <$>
        optRand pk := by
  rw [answeredScheme, romScheme_map_romAnswer prims e hprf optRand pkSeedDist]
  simp only [internalAlg, map_bind, map_pure, slh_sign_internal_eq Q S m sk _ hmsg]
  exact (bind_pure_comp _ _)

include hprf in
/-- **Verification in the answered random-oracle scheme is the crate's.** -/
theorem verify_answeredScheme (pk : PublicKeyCore prims.core) (m : Slice (Slice Std.U8))
    (sig : GeneralScheme.SignatureCore vp prims.core) (hmsg : R.msgOk (messageBytes m).length) :
    ok <$> (answeredScheme e optRand pkSeedDist).verify pk (messageBytes m) sig =
      pure (slh.slh_verify_internal H inst hs m
        (encodeSig R.node S.a_val S.d_val S.hp_val S.k_val S.len_val sig) (encodePk R pk)) := by
  rw [answeredScheme, romScheme_map_romAnswer prims e hprf optRand pkSeedDist,
    slh_verify_internal_eq R S _ _ _ hmsg]
  simp only [internalAlg, map_pure]

end Bridge.SlhDsa
