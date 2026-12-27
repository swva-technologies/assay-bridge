module

public import Bridge.MlKem.SampleXof
public import Bridge.MlKem.Matrix

/-!
# Sampling the matrix in `libcrux-ml-kem`

`sample_matrix_A` runs `sample_from_xof` on the `K` seeds `ρ ‖ i ‖ k` of each row `i` and writes
the `K` polynomials into row `i` or, transposed, into column `i`.

* `seeds_loop_spec`, `write_loop_spec`: the two inner loops;
* `sample_matrix_A_spec`: entry `(r, c)` is `SampleNTT` of `entryBytes seed i k` for the row `i`
  and lane `k` that write it;
* `sample_matrix_A_eq`: in terms of the model's `entrySeed`: transposed, entry `(r, c)` is
  `SampleNTT (ρ ‖ c ‖ r)`, as in FIPS 203's `Â`; otherwise `SampleNTT (ρ ‖ r ‖ c)`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow

namespace Bridge.MlKem
open libcrux_ml_kem Bridge.Keccak VCVio.Algorithms Bridge.Refine

/-- The byte `a mod 256`. -/
def byteOf (a : ℕ) : Std.U8 := ⟨BitVec.ofNat 8 a⟩

/-- The seed of a matrix entry: `seed` with bytes 32 and 33 set to `a` and `b`. -/
def entryBytes (seed : List Std.U8) (a b : ℕ) : List Std.U8 :=
  (seed.set 32 (byteOf a)).set 33 (byteOf b)

/-- A `usize` cast to `u8` is its value mod 256. -/
theorem cast_u8_eq (i : Usize) : UScalar.cast .U8 i = byteOf i.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  show i.val % 2 ^ 8 = (BitVec.ofNat 8 i.val).toNat
  rw [BitVec.toNat_ofNat]

/-- The seeds loop of row `i`: seed `k` is `entryBytes seed i k`. -/
theorem seeds_loop_spec {K : Usize} (i : Usize) (seed : Std.Array Std.U8 34#usize) :
    matrix.sample_matrix_A_loop0_loop0 ⟨0#usize, K⟩ i (Std.Array.repeat K seed) ⦃ s =>
      ∀ k < K.val, (s[k]!).val = entryBytes seed.val i.val k ⦄ := by
  unfold matrix.sample_matrix_A_loop0_loop0
  refine range_loop_spec _ K (fun j s => (∀ k < j, (s[k]!).val = entryBytes seed.val i.val k) ∧
    ∀ k, j ≤ k → k < K.val → s[k]! = seed) _ ?_ ?_ 0#usize _ (by simp)
    ⟨fun k hk => absurd hk (by simp), fun k _ hk => by simp [Array.getElem!_Nat_eq, hk]⟩
  · rintro j s hj ⟨h1, h2⟩
    obtain ⟨j', hj', hn⟩ := Bridge.Refine.next_of_lt j K hj
    simp only [matrix.sample_matrix_A_loop0_loop0.body, hn, bind_ok]
    step*
    have hjK : j.val < s.val.length := by simpa using hj
    have ha : a = seed := by
      rw [a_post, ← getElem!_pos _ j.val hjK, ← Array.getElem!_Nat_eq]; exact h2 _ le_rfl hj
    have ha2 : a2 = a1 := by
      rw [a2_post, index_mut_back_post, ← getElem!_pos _ j.val (by simpa using hj), ← Array.getElem!_Nat_eq,
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hjK⟩]
    refine ⟨j', _, hj', fun k hk => ?_, fun k hk1 hk2 => ?_, rfl⟩
    · by_cases hkj : k = j.val
      · subst hkj
        rw [index_mut_back1_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hj⟩, a3_post, ha2,
          a1_post, ha, i1_post, i2_post, cast_u8_eq, cast_u8_eq]
        simp [entryBytes]
      · rw [index_mut_back1_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj), index_mut_back_post,
          Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkj)]
        exact h1 k (by omega)
    · rw [index_mut_back1_post, Array.getElem!_Nat_set_ne _ _ _ _ (by omega), index_mut_back_post,
        Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
      exact h2 k (by omega) hk2
  · rintro j s hj ⟨h1, -⟩
    have hb : matrix.sample_matrix_A_loop0_loop0.body i ⟨j, K⟩ s = ok (done s) := by
      simp [matrix.sample_matrix_A_loop0_loop0.body, Bridge.Refine.next_of_not_lt j K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    exact ⟨_, rfl, h1⟩
/-- The enumeration of an array's elements at position `j`. -/
abbrev enumIntoAt {T : Type} {N : Usize} (l : List T) (j : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter T N) := ⟨l.drop j.val, j⟩

/-- The next element of an array's enumeration, inside the array. -/
theorem enumInto_next_lt {T : Type} [Inhabited T] {N : Usize} (l : List T) (hl : l.length ≤ N.val)
    (j : Usize) (hj : j.val < l.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) (enumIntoAt (N := N) l j) ⦃ o it =>
      ∃ j' : Usize, j'.val = j.val + 1 ∧ o = some (j, l[j.val]!) ∧ it = enumIntoAt l j' ⦄ := by
  have hd : l.drop j.val = l[j.val]! :: l.drop (j.val + 1) := by
    rw [getElem!_pos l j.val hj]; exact List.drop_eq_getElem_cons hj
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, enumIntoAt, hd,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  have : j.val + 1 ≤ Usize.max := by have := N.hBounds; scalar_tac
  show WP.spec (do
      let count' ← j + 1#usize
      ok (some (j, l[j.val]!), (⟨l.drop (j.val + 1), count'⟩ :
        core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter T N)))) _
  step*

/-- An array's enumeration past its end yields nothing. -/
theorem enumInto_next_ge {T : Type} {N : Usize} (l : List T) (j : Usize) (hj : l.length ≤ j.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N) (enumIntoAt (N := N) l j) =
      ok (none, enumIntoAt l j) := by
  simp only [enumIntoAt, List.drop_eq_nil_of_le hj, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok]
  rfl
/-- **Loop rule for the enumeration of an array's elements, with an invariant.** -/
theorem enumInto_loop_spec {T σ β : Type} [Inhabited T] {N : Usize}
    (body : core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter T N) × σ →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.array.iter.IntoIter T N) × σ) β))
    (l : List T) (Inv : ℕ → σ → Prop) (Post : β → Prop)
    (hstep : ∀ (j : Usize) (st : σ), j.val < l.length → Inv j.val st →
      body (enumIntoAt l j, st) ⦃ r => ∃ (j' : Usize) (st' : σ), j'.val = j.val + 1 ∧
        Inv (j.val + 1) st' ∧ r = cont (enumIntoAt l j', st') ⦄)
    (hdone : ∀ (j : Usize) (st : σ), j.val = l.length → Inv l.length st →
      body (enumIntoAt l j, st) ⦃ r => ∃ b, r = done b ∧ Post b ⦄)
    (st0 : σ) (h0 : Inv 0 st0) :
    loop body (enumIntoAt l 0#usize, st0) ⦃ Post ⦄ := by
  apply loop.spec_decr_nat (fun x => l.length - x.1.count.val)
    (fun x => x.1 = enumIntoAt l x.1.count ∧ x.1.count.val ≤ l.length ∧ Inv x.1.count.val x.2)
  · rintro ⟨it, st⟩ ⟨hit, hj, hinv⟩
    dsimp only at hit hj hinv ⊢
    rw [hit]
    by_cases h : it.count.val < l.length
    · apply WP.spec_mono (hstep it.count st h hinv)
      rintro r ⟨j', st', hj', hs', rfl⟩
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;> simp only [hj'] <;> omega
    · have he : it.count.val = l.length := by omega
      rw [he] at hinv
      apply WP.spec_mono (hdone it.count st he hinv)
      rintro r ⟨b, rfl, hb⟩
      exact hb
  · exact ⟨rfl, by simp, by simpa using h0⟩

/-- Whether the write of row `i` of the sampling reaches entry `(a, b)`. -/
def hits (transpose : Bool) (i a b : ℕ) : Bool := if transpose then b == i else a == i

/-- The sample that the write of row `i` puts at entry `(a, b)`. -/
def sampleIndex (transpose : Bool) (a b : ℕ) : ℕ := if transpose then a else b

/-- The write loop of row `i`: each entry that row `i` reaches gets its sample, the others stay. -/
theorem write_loop_spec {K : Usize} (transpose : Bool) (i : Usize) (hi : i.val < K.val)
    (sampled : Std.Array Poly K) (At : Std.Array (Std.Array Poly K) K) :
    matrix.sample_matrix_A_loop0_loop1 (enumIntoAt sampled.val 0#usize) At transpose i ⦃ At' =>
      ∀ a < K.val, ∀ b < K.val, (At'[a]!)[b]! =
        if hits transpose i.val a b then sampled[sampleIndex transpose a b]! else (At[a]!)[b]! ⦄ := by
  unfold matrix.sample_matrix_A_loop0_loop1
  refine enumInto_loop_spec _ sampled.val (fun j At1 => ∀ a < K.val, ∀ b < K.val, (At1[a]!)[b]! =
      if hits transpose i.val a b ∧ sampleIndex transpose a b < j then sampled[sampleIndex transpose a b]!
      else (At[a]!)[b]!) _ ?_ ?_ At (fun a _ b _ => by simp)
  · intro j At1 hj hinv
    have hjK : j.val < K.val := by simpa using hj
    obtain hn := enumInto_next_lt (N := K) sampled.val (by simp) j hj
    simp only [matrix.sample_matrix_A_loop0_loop1.body]
    apply WP.spec_bind hn
    rintro ⟨o, it⟩ ⟨j', hj', rfl, rfl⟩
    cases transpose with
    | true =>
      simp only [ite_true]
      step*
      refine ⟨j', _, hj', fun r hr c hc => ?_, rfl⟩
      have hAt1 : j.val < At1.val.length := by simpa using hjK
      have hav : a = At1[j.val]! := by rw [a_post, Array.getElem!_Nat_eq, getElem!_pos At1.val j.val hAt1]
      by_cases hrj : r = j.val
      · subst hrj
        rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hAt1⟩, a1_post]
        by_cases hci : c = i.val
        · subst hci
          rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hi⟩]
          simp [hits, sampleIndex, Array.getElem!_Nat_eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hci), hav, hinv _ hr _ hc]
          simp [hits, sampleIndex, hci]
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hrj), hinv _ hr _ hc]
        simp only [hits, sampleIndex, ite_true]
        congr 1
        apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step*
      refine ⟨j', _, hj', fun r hr c hc => ?_, rfl⟩
      have hAt1 : i.val < At1.val.length := by simpa using hi
      have hav : a = At1[i.val]! := by rw [a_post, Array.getElem!_Nat_eq, getElem!_pos At1.val i.val hAt1]
      by_cases hri : r = i.val
      · subst hri
        rw [index_mut_back_post, Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hAt1⟩, a1_post]
        by_cases hcj : c = j.val
        · subst hcj
          rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hjK⟩]
          simp [hits, sampleIndex, Array.getElem!_Nat_eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hcj), hav, hinv _ hr _ hc]
          simp only [hits, sampleIndex, Bool.false_eq_true, ite_false]
          congr 1
          apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · rw [index_mut_back_post, Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hri), hinv _ hr _ hc]
        simp [hits, sampleIndex, hri]
  · intro j At1 hj hinv
    have hb : matrix.sample_matrix_A_loop0_loop1.body transpose i (enumIntoAt sampled.val j) At1 =
        ok (done At1) := by
      simp only [matrix.sample_matrix_A_loop0_loop1.body, enumInto_next_ge sampled.val j (by omega), bind_ok]
      rfl
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, fun r hr c hc => ?_⟩
    rw [hinv r hr c hc]
    have : sampleIndex transpose r c < sampled.val.length := by
      simp only [sampleIndex]; split <;> simp <;> omega
    by_cases hh : hits transpose i.val r c = true
    · rw [ite_eq_left ⟨hh, this⟩, ite_eq_left hh]
    · rw [ite_eq_right (fun h => hh h.1), ite_eq_right hh]
/-- The row of the sampling that writes entry `(a, b)`. -/
def rowIndex (transpose : Bool) (a b : ℕ) : ℕ := if transpose then b else a

/-- Entry `re` is `SampleNTT` of `input` within `limit` iterations, with its numbers in `[0, q)`. -/
def SampledAs (limit : ℕ) (input : ByteArray) (re : Poly) : Prop :=
  ∃ p, Bridge.MlKem.sampleNTTWithin limit input = some p ∧
    ∀ n (hn : n < 256), coeffQ re n = p.coeffs.get ⟨n, hn⟩ ∧ 0 ≤ coeffZ re n ∧ coeffZ re n < 3329

/-- `sample_matrix_A`: entry `(r, c)` is `SampleNTT` of the seed of row `rowIndex` and lane `sampleIndex`. -/
theorem sample_matrix_A_spec {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (At : Std.Array (Std.Array Poly K) K) (seed : Std.Array Std.U8 34#usize) (transpose : Bool)
    (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val,
      (Bridge.MlKem.sampleNTTWithin limit (toByteArray (entryBytes seed.val a b))).isSome) :
    matrix.sample_matrix_A portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      At seed transpose ⦃ At' => ∀ r < K.val, ∀ c < K.val, SampledAs limit
        (toByteArray (entryBytes seed.val (rowIndex transpose r c) (sampleIndex transpose r c))) ((At'[r]!)[c]!) ⦄ := by
  unfold matrix.sample_matrix_A matrix.sample_matrix_A_loop0
  refine range_loop_spec _ K (fun i At1 => ∀ r < K.val, ∀ c < K.val, rowIndex transpose r c < i →
    SampledAs limit (toByteArray (entryBytes seed.val (rowIndex transpose r c) (sampleIndex transpose r c)))
      ((At1[r]!)[c]!)) _ ?_ ?_ 0#usize At (by simp) (fun r _ c _ h => absurd h (by simp))
  · intro i At1 hi hinv
    obtain ⟨i', hi', hn⟩ := Bridge.Refine.next_of_lt i K hi
    simp only [matrix.sample_matrix_A_loop0.body, hn, bind_ok, clone_bytes]
    step with seeds_loop_spec i seed as ⟨seeds1, hs1⟩
    step with sample_from_xof_eq hK seeds1 limit (fun k hk => by rw [hs1 k hk]; exact hlim _ hi _ hk)
      as ⟨sampled, hsam⟩
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
    erw [bind_ok]
    rw [show ({ iter := sampled.val, count := 0#usize } : core.iter.adapters.enumerate.Enumerate
        (core.array.iter.IntoIter Poly K)) = enumIntoAt sampled.val 0#usize by simp [enumIntoAt]]
    step with write_loop_spec transpose i hi sampled At1 as ⟨At2, hAt2⟩
    refine ⟨i', At2, hi', fun r hr c hc hrc => ?_, rfl⟩
    rw [hAt2 r hr c hc]
    by_cases hh : rowIndex transpose r c = i.val
    · have hhit : hits transpose i.val r c = true := by
        cases transpose <;> simp_all [hits, rowIndex]
      rw [ite_eq_left hhit]
      have hsk : sampleIndex transpose r c < K.val := by simp only [sampleIndex]; split <;> omega
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hlim _ hi _ hsk)
      refine ⟨p, by rw [hh, hp], fun n hn => ⟨?_, (hsam _ hsk n hn).2⟩⟩
      rw [(hsam _ hsk n hn).1]
      congr 2
      simp only [hs1 _ hsk, hp, Option.get_some]
    · have hhit : hits transpose i.val r c = false := by
        cases transpose <;> simp_all [hits, rowIndex]
      rw [ite_eq_right (by simp [hhit])]
      exact hinv r hr c hc (by omega)
  · intro i At1 hi hinv
    have hb : matrix.sample_matrix_A_loop0.body portableOps
        (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K) seed transpose
        ⟨i, K⟩ At1 = ok (done At1) := by
      simp [matrix.sample_matrix_A_loop0.body, Bridge.Refine.next_of_not_lt i K (by omega)]
    dsimp only
    rw [hb, WP.spec_ok]
    refine ⟨_, rfl, fun r hr c hc => hinv r hr c hc ?_⟩
    simp only [rowIndex]; split <;> omega
/-- `byteOf a` is `a.toUInt8`. -/
theorem toUInt8_byteOf (a : ℕ) : toUInt8 (byteOf a) = a.toUInt8 := rfl

/-- The seed of a matrix entry is the model's `ρ ‖ a ‖ b`. -/
theorem entryBytes_eq (seed : Std.Array Std.U8 34#usize) (rho : MLKEM.Seed32)
    (hrho : ∀ t (ht : t < 32), toUInt8 (seed.val[t]!) = rho.get ⟨t, ht⟩) (a b : ℕ) :
    toByteArray (entryBytes seed.val a b) = Bridge.MlKem.entrySeed rho a b := by
  have hlen : seed.val.length = 34 := by simp
  simp only [toByteArray, Bridge.MlKem.entrySeed, Bridge.MlKem.ofVector, ByteArray.push]
  congr 1
  apply Array.ext (by simp [entryBytes, hlen])
  intro t h1 h2
  simp only [List.getElem_toArray, List.getElem_map, entryBytes, Array.getElem_push]
  have ht : t < 34 := by simpa [entryBytes, hlen] using h1
  simp only [List.getElem_set, Array.size_push, Vector.size_toArray]
  by_cases h33 : t = 33
  · subst h33; simp [toUInt8_byteOf]
  by_cases h32 : t = 32
  · subst h32; simp [toUInt8_byteOf]
  have h32' : t < 32 := by omega
  rw [ite_eq_right (Ne.symm h33), ite_eq_right (Ne.symm h32), dite_eq_left (by omega), dite_eq_left h32', ← getElem!_pos seed.val t (by omega),
    hrho t h32']
  rfl
/-- **`sample_matrix_A` samples the model's matrix entries**: entry `(r, c)` is `SampleNTT` of
`ρ ‖ c ‖ r` when transposed (the model's `Â`) and of `ρ ‖ r ‖ c` otherwise (its transpose). -/
theorem sample_matrix_A_eq {K : Usize} (hK : K.val = 2 ∨ K.val = 3 ∨ K.val = 4)
    (At : Std.Array (Std.Array Poly K) K) (seed : Std.Array Std.U8 34#usize) (rho : MLKEM.Seed32)
    (hrho : ∀ t (ht : t < 32), toUInt8 (seed.val[t]!) = rho.get ⟨t, ht⟩) (transpose : Bool) (limit : ℕ)
    (hlim : ∀ a < K.val, ∀ b < K.val, (Bridge.MlKem.sampleNTTWithin limit (Bridge.MlKem.entrySeed rho a b)).isSome) :
    matrix.sample_matrix_A portableOps (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash K)
      At seed transpose ⦃ At' => ∀ r < K.val, ∀ c < K.val, SampledAs limit
        (Bridge.MlKem.entrySeed rho (rowIndex transpose r c) (sampleIndex transpose r c)) ((At'[r]!)[c]!) ⦄ := by
  apply WP.spec_mono (sample_matrix_A_spec hK At seed transpose limit (fun a ha b hb => by
    rw [entryBytes_eq seed rho hrho]; exact hlim a ha b hb))
  intro At' h r hr c hc
  rw [← entryBytes_eq seed rho hrho]
  exact h r hr c hc
end Bridge.MlKem
