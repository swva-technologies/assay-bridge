module

public import Bridge.SlhDsa.Random
public import HashSig.SLHDSA.Concrete.Prehash

/-!
# Signing a digest

`hash_verify` and `hash_sign` take the digest and the hash function's object identifier from the
caller. The crate checks both before use, with `check_pre_hash`. `preHashAccepts` is that check on
byte strings: the identifier has the form of a short DER encoding, and if it is one of the twelve
that VCVio's model names, the digest has the length of that function's output.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The hash function of the model with a given object identifier. -/
def preHashAlgorithm (oid : List UInt8) : Option Prehash.Algorithm :=
  Prehash.all.find? fun a => a.oidDer == oid

/-- Whether the crate accepts a digest with an object identifier. -/
def preHashAccepts (oid hash : List UInt8) : Bool :=
  3 ≤ oid.length && oid.getD 0 0 = 6 && oid.getD 1 0 < 128 &&
    (oid.getD 1 0).toNat + 2 = oid.length && hash.length ≤ 1024 &&
    match preHashAlgorithm oid with
    | none => true
    | some a => hash.length = a.outputLength

/-- The twelve hash functions of the model are accepted with digests of their own length. -/
theorem preHashAccepts_oidDer (a : Prehash.Algorithm) (hash : List UInt8)
    (h : hash.length = a.outputLength) : preHashAccepts a.oidDer hash = true := by
  rw [preHashAccepts, h]
  cases a <;> decide

/-- `==` for byte slices. -/
theorem eq_byte_slices (a b : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq]
  by_cases h : a.val.length = b.val.length
  · rw [ite_eq_left h]
    exact allM_eq_bytes _ _ h
  · rw [ite_eq_right h]
    exact congrArg ok (decide_eq_false fun e => h (by rw [e])).symm

/-- `&a[..]` for an array. -/
theorem array_index_full {α : Type} {n : Std.Usize} (a : Array α n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice α)) a () = ok a.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]

/-- The search in the table of digest lengths. -/
theorem digest_len_loop_eq (oid : Slice Std.U8) (s : Slice (Array Std.U8 11#usize × Std.Usize))
    (l : List (Array Std.U8 11#usize × Std.Usize)) : ∀ i, s.val.drop i = l →
    types.pre_hash.digest_len_loop ⟨s, i⟩ oid =
      ok ((l.find? fun e => e.1.val = oid.val).map (·.2)) := by
  induction l with
  | nil =>
    intro i hi
    rw [types.pre_hash.digest_len_loop, loop]
    simp only [types.pre_hash.digest_len_loop.body,
      iter_next_done s i (List.drop_eq_nil_iff.mp hi), bind_ok, uncurry_apply_pair]
    rfl
  | cons e l ih =>
    intro i hi
    have hlt : i < s.val.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hi
      simp at hi
    have h := List.drop_eq_getElem_cons hlt
    rw [hi] at h
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    have ih := ih (i + 1) h₂.symm
    obtain ⟨known, len⟩ := e
    have hbody : types.pre_hash.digest_len_loop.body oid ⟨s, i⟩ =
        ok (if known.val = oid.val then done (some len) else cont ⟨s, i + 1⟩) := by
      simp only [types.pre_hash.digest_len_loop.body, iter_next s i hlt, bind_ok,
        uncurry_apply_pair, ← h₁, array_index_full, eq_byte_slices, Array.val_to_slice,
        decide_eq_true_eq]
      split_ifs <;> rfl
    rw [types.pre_hash.digest_len_loop] at ih ⊢
    rw [loop, hbody, bind_ok]
    by_cases he : known.val = oid.val
    · simp [he]
    · rw [ite_eq_right he, List.find?_cons_of_neg (by simpa using he)]
      exact ih

/-- The table of digest lengths is that of the model. -/
theorem digest_lens_eq : types.pre_hash.DIGEST_LENS.val =
    Prehash.all.map fun a => (Array.from (n := 11#usize) (ofBytes a.oidDer) (by cases a <;> rfl),
      usz a.outputLength) := by
  have key : ∀ (v : Array Std.U8 11#usize) (n : Std.Usize) (a : Prehash.Algorithm)
      (h : (ofBytes a.oidDer).length = (11#usize : Std.Usize).val), v.val = ofBytes a.oidDer →
      n.val = a.outputLength → (v, n) = (Array.from (ofBytes a.oidDer) h, usz a.outputLength) :=
    fun v n a h hv hn => Prod.ext (Aeneas.Std.Array.ext _ _ (by rw [hv, Array.from_val]))
      (eq_usz hn)
  simp only [types.pre_hash.DIGEST_LENS, types.pre_hash.SHA2_224, types.pre_hash.SHA2_256,
    types.pre_hash.SHA2_384, types.pre_hash.SHA2_512, types.pre_hash.SHA2_512_224,
    types.pre_hash.SHA2_512_256, types.pre_hash.SHA3_224, types.pre_hash.SHA3_256,
    types.pre_hash.SHA3_384, types.pre_hash.SHA3_512, types.pre_hash.SHAKE_128,
    types.pre_hash.SHAKE_256, Array.make_val, Prehash.all, List.map_cons, List.map_nil]
  repeat refine congrArg₂ List.cons (key _ _ _ _ (by rw [Array.make_val]; rfl) rfl) ?_
  rfl

/-- **`digest_len` finds the output length of the hash function with a given identifier.** -/
theorem digest_len_eq (oid : Slice Std.U8) :
    types.pre_hash.digest_len oid =
      ok ((preHashAlgorithm (toBytes oid.val)).map fun a => usz a.outputLength) := by
  simp only [types.pre_hash.digest_len, shared_into_iter_eq, bind_ok]
  rw [digest_len_loop_eq oid _ _ 0 rfl, List.drop_zero, Array.val_to_slice, digest_lens_eq,
    List.find?_map, Option.map_map, preHashAlgorithm]
  refine congrArg ok (congrArg (Option.map _) (congrArg (fun f => List.find? f _) ?_))
  funext a
  have h : (ofBytes a.oidDer = oid.val) ↔ (a.oidDer = toBytes oid.val) :=
    ⟨fun h => by rw [← h, toBytes_ofBytes], fun h => by rw [h, ofBytes_toBytes]⟩
  simp only [Function.comp_apply, Array.from_val, h]
  by_cases h' : a.oidDer = toBytes oid.val <;> simp [h']

/-- **`check_pre_hash` is `preHashAccepts`.** -/
theorem check_pre_hash_eq (hash oid : Slice Std.U8) :
    ∃ r, check_pre_hash hash oid = ok r ∧
      ((r = .Ok () ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = true) ∨
        ((∃ msg, r = .Err msg) ∧ preHashAccepts (toBytes oid.val) (toBytes hash.val) = false)) := by
  have hlen : ∀ x : Slice Std.U8, (Slice.len x).val = x.val.length := fun x => by simp
  have hget : ∀ (i : Std.Usize) (h : i.val < oid.val.length),
      Slice.index_usize oid i = ok (oid.val[i.val]) := by
    intro i h
    simp [Slice.index_usize, h]
  have hD : ∀ (i : ℕ) (h : i < oid.val.length), (toBytes oid.val).getD i 0 = toUInt8 oid.val[i] := by
    intro i h
    simp [toBytes, List.getD_eq_getElem?_getD, h]
  have hU : ∀ x y : Std.U8, x = y ↔ toUInt8 x = toUInt8 y := by
    intro x y
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rw [← ofUInt8_toUInt8 x, h, ofUInt8_toUInt8]
  have hP : types.pre_hash.digest_len oid = ok ((preHashAlgorithm (toBytes oid.val)).map
    fun a => usz a.outputLength) := digest_len_eq oid
  have hM : MAX_PREHASH_LEN.val = 1024 := by rw [MAX_PREHASH_LEN]; rfl
  simp only [check_pre_hash, core.slice.Slice.is_empty, bind_ok, preHashAccepts, length_toBytes]
  have h3' : Slice.len oid ≥ 3#usize ↔ 3 ≤ oid.val.length := by
    rw [ge_iff_le, UScalar.le_equiv, hlen]; rfl
  have he : decide (oid.length = 0) = true ↔ oid.val.length = 0 := decide_eq_true_iff
  by_cases h3 : 3 ≤ oid.val.length
  swap
  · have hf : decide (3 ≤ oid.val.length) = false := decide_eq_false h3
    rw [ite_eq_right (mt h3'.mp h3), hf]
    by_cases h0 : oid.val.length = 0
    · rw [ite_eq_left (he.mpr h0)]
      exact ⟨_, rfl, .inr ⟨⟨_, rfl⟩, by simp⟩⟩
    · rw [ite_eq_right (mt he.mp h0)]
      exact ⟨_, rfl, .inr ⟨⟨_, rfl⟩, by simp⟩⟩
  have i₀ : (0#usize : Std.Usize).val < oid.val.length := by change 0 < _; omega
  have i₁ : (1#usize : Std.Usize).val < oid.val.length := by change 1 < _; omega
  rw [ite_eq_right (mt he.mp (by omega)), ite_eq_left (h3'.mpr h3),
    hget _ i₀, hget _ i₁, hD 0 (by omega), hD 1 (by omega)]
  simp only [bind_ok, lift]
  have c₀ : oid.val[(0#usize : Std.Usize).val] = 6#u8 ↔ toUInt8 oid.val[0] = 6 := hU _ _
  have c₁ : oid.val[(1#usize : Std.Usize).val] < 128#u8 ↔ toUInt8 oid.val[1] < 128 := by
    rw [UScalar.lt_equiv, UInt8.lt_iff_toNat_lt]; rfl
  have c₂ : core.convert.num.FromUsizeU8.from oid.val[(1#usize : Std.Usize).val] =
      Std.Usize.wrapping_sub (Slice.len oid) 2#usize ↔
      (toUInt8 oid.val[1]).toNat + 2 = oid.val.length := by
    have h2 : (Std.Usize.wrapping_sub (Slice.len oid) 2#usize).val = oid.val.length - 2 := by
      have hlt : oid.val.length - 2 < 2 ^ System.Platform.numBits := by
        have := (Slice.len oid).bv.isLt
        have h : (Slice.len oid).bv.toNat = oid.val.length := hlen oid
        change _ < 2 ^ System.Platform.numBits at this
        omega
      rw [eq_usz (hlen oid), show (2#usize : Std.Usize) = usz 2 from eq_usz rfl,
        usz_sub (by omega)]
      change (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    rw [UScalar.eq_equiv, h2, core.convert.num.FromUsizeU8.from_val_eq]
    change (toUInt8 oid.val[1]).toNat = _ ↔ _
    omega
  have c₃ : Slice.len hash ≤ MAX_PREHASH_LEN ↔ hash.val.length ≤ 1024 := by
    rw [UScalar.le_equiv, hlen, hM]
  have c₄ : ∀ a : Prehash.Algorithm, Slice.len hash = usz a.outputLength ↔
      hash.val.length = a.outputLength := by
    intro a
    rw [UScalar.eq_equiv, hlen, usz_val (by cases a <;> decide)]
  have e₂ : (Slice.len oid - 2#usize : Result Std.Usize) =
      ok (Std.Usize.wrapping_sub (Slice.len oid) 2#usize) := usize_sub (by
    rw [hlen]
    change 2 ≤ _
    omega)
  simp only [e₂, c₀, c₁, c₂, c₃, hP, bind_ok]
  by_cases k₀ : toUInt8 oid.val[0] = 6
  swap
  · exact ⟨_, ite_eq_right k₀, .inr ⟨⟨_, rfl⟩, by simp [k₀]⟩⟩
  by_cases k₁ : toUInt8 oid.val[1] < 128
  swap
  · exact ⟨_, (ite_eq_left k₀).trans (ite_eq_right k₁), .inr ⟨⟨_, rfl⟩, by simp [k₁]⟩⟩
  by_cases k₂ : (toUInt8 oid.val[1]).toNat + 2 = oid.val.length
  swap
  · exact ⟨_, (ite_eq_left k₀).trans ((ite_eq_left k₁).trans (ite_eq_right k₂)),
      .inr ⟨⟨_, rfl⟩, by simp [k₂]⟩⟩
  by_cases k₃ : hash.val.length ≤ 1024
  swap
  · exact ⟨_, (ite_eq_left k₀).trans ((ite_eq_left k₁).trans ((ite_eq_left k₂).trans
      (ite_eq_right k₃))), .inr ⟨⟨_, rfl⟩, by simp [k₃]⟩⟩
  rw [ite_eq_left k₀, ite_eq_left k₁, ite_eq_left k₂, ite_eq_left k₃]
  rcases preHashAlgorithm (toBytes oid.val) with _ | a
  · exact ⟨_, rfl, .inl ⟨rfl, by simp [h3, k₀, k₁, k₂, k₃]⟩⟩
  · by_cases k₄ : hash.val.length = a.outputLength
    · exact ⟨_, ite_eq_left ((c₄ a).mpr k₄),
        .inl ⟨rfl, by simp [h3, k₀, k₁, k₂, k₃, ← k₄]⟩⟩
    · exact ⟨_, ite_eq_right (mt (c₄ a).mp k₄), .inr ⟨⟨_, rfl⟩, by simp [k₄]⟩⟩

end Bridge.SlhDsa
