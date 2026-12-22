module

public import Bridge.SlhDsa.Serialize
public import Bridge.SlhDsa.Sign

/-!
# Keys as byte strings

`into_bytes` and `try_from_bytes` of the two key types, for any parameters whose hash functions
are SHAKE: they are the model's wire format of keys, FIPS 205's Figures 15 and 16. Reading a
private key also recomputes its public root and rejects the key if the root differs.
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {N PL SL : Std.Usize} {p : Params}

/-- A checked product of `usize` values that is a `usize` value. -/
theorem usize_mul_eq {a b c : Std.Usize} (h : a.val * b.val = c.val) :
    (a * b : Result Std.Usize) = ok c := by
  obtain ⟨z, hz, hv⟩ := exists_ok_of_spec (UScalar.mul_spec (x := a) (y := b)
    (by rw [h]; scalar_tac))
  rw [hz]
  exact congrArg ok ((UScalar.eq_equiv _ _).mpr (hv.trans h))

/-- Arrays with the same bytes are equal. -/
theorem bytes_ext {n : Std.Usize} {a b : Array Std.U8 n} (h : toBytes a.val = toBytes b.val) :
    a = b := by
  apply Aeneas.Std.Array.ext
  rw [← ofBytes_toBytes a.val, h, ofBytes_toBytes]

/-- A public key of the code and its bytes in the model's wire format. -/
theorem flatMap_publicKey (hn : N.val = p.n) (pk : PublicKeyCore (shakePrimitives p).core) :
    [encodeBytes hn pk.pkSeed, encodeBytes hn pk.pkRoot].flatMap (·.val) =
      ofBytes (encodePublicKey (shakeWireCodec p) pk) := by
  rw [encodePublicKey_eq, ofBytes_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact congrArg₂ _ (encodeBytes_val hn _) (encodeBytes_val hn _)

/-- A private key of the code and its bytes in the model's wire format. -/
theorem flatMap_secretKey (hn : N.val = p.n) (sk : SecretKeyCore (shakePrimitives p).core) :
    [encodeBytes hn sk.skSeed, encodeBytes hn sk.skPrf, encodeBytes hn sk.pkSeed,
      encodeBytes hn sk.pkRoot].flatMap (·.val) =
      ofBytes (encodeSecretKey (shakeWireCodec p) sk) := by
  rw [encodeSecretKey_eq, ofBytes_append, ofBytes_append, ofBytes_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  exact congrArg₂ _ (encodeBytes_val hn _) (congrArg₂ _ (encodeBytes_val hn _)
    (congrArg₂ _ (encodeBytes_val hn _) (encodeBytes_val hn _)))

/-- `into_bytes` of a public key writes its two halves. -/
theorem public_key_into_bytes_eq (hn : N.val = p.n) (hn32 : p.n < 2 ^ 29) (hPL : PL.val = 2 * p.n)
    (L : Std.Usize) (hL : L.val = 2 * p.n) (pk : PublicKeyCore (shakePrimitives p).core) :
    ∃ out : Array Std.U8 PL, toBytes out.val = encodePublicKey (shakeWireCodec p) pk ∧
      (do
        let i ← L / 2#usize
        let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (Array.repeat PL 0#u8)
          { start := 0#usize, «end» := i }
        let s1 ← lift (Array.to_slice (encodeBytes hn pk.pkSeed))
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let (s3, index_mut_back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (index_mut_back s2)
          { start := i }
        let s4 ← lift (Array.to_slice (encodeBytes hn pk.pkRoot))
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
        ok (index_mut_back1 s5)) = ok out := by
  set l := [encodeBytes hn pk.pkSeed, encodeBytes hn pk.pkRoot] with hl
  have hlen : l.length * p.n = PL.val := by rw [hPL, hl]; rfl
  refine ⟨written PL l 2, ?_, ?_⟩
  · have h := written_all (SL := PL) hn l hlen
    rw [hl, flatMap_publicKey hn pk] at h
    exact (congrArg toBytes h).trans (toBytes_ofBytes _)
  have h0 : (0#usize : Std.Usize) = usz (0 * p.n) := by rw [Nat.zero_mul]; exact eq_usz rfl
  have hi : (L / 2#usize : Result Std.Usize) = ok (usz (1 * p.n)) := by
    rw [eq_usz hL, show (2#usize : Std.Usize) = usz 2 from eq_usz rfl,
      usz_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ (by omega), Nat.one_mul]
  obtain ⟨b, back, e1, e2, e3⟩ := write_node_eq (SL := PL) hn l 0 _ _ rfl hlen.le (by omega)
  obtain ⟨b', back', e1', e2', e3'⟩ := write_last_node_eq (SL := PL) hn l 1 _ rfl hlen (by omega)
  rw [written_zero, show 0 * p.n + p.n = 1 * p.n by ring] at e1
  simp only [hi, bind_ok, lift, h0, e1, uncurry_apply_pair, e2, e3, e1', e2', e3']

/-- The offsets of the four parts of a private key. -/
theorem secret_key_offsets (hn32 : p.n < 2 ^ 27) (L : Std.Usize) (hL : L.val = 4 * p.n) :
    (L / 4#usize : Result Std.Usize) = ok (usz (1 * p.n)) ∧
      (L / 2#usize : Result Std.Usize) = ok (usz (2 * p.n)) ∧
      (Std.Usize.wrapping_mul 3#usize L / 4#usize : Result Std.Usize) = ok (usz (3 * p.n)) := by
  rw [eq_usz hL, show (2#usize : Std.Usize) = usz 2 from eq_usz rfl,
    show (4#usize : Std.Usize) = usz 4 from eq_usz rfl,
    show (3#usize : Std.Usize) = usz 3 from eq_usz rfl, usz_mul,
    usz_div (by omega) (by omega) (by omega), usz_div (by omega) (by omega) (by omega),
    usz_div (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg (fun k => ok (usz k)) ?_ <;> omega

/-- `into_bytes` of a private key writes its four parts. -/
theorem secret_key_into_bytes_eq (hn : N.val = p.n) (hn32 : p.n < 2 ^ 27) (hSL : SL.val = 4 * p.n)
    (L : Std.Usize) (hL : L.val = 4 * p.n) (sk : SecretKeyCore (shakePrimitives p).core) :
    ∃ out : Array Std.U8 SL, toBytes out.val = encodeSecretKey (shakeWireCodec p) sk ∧
      (do
        let i1 ← L / 4#usize
        let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (Array.repeat SL 0#u8)
          { start := 0#usize, «end» := i1 }
        let s1 ← lift (Array.to_slice (encodeBytes hn sk.skSeed))
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let i2 ← L / 4#usize
        let i3 ← L / 2#usize
        let (s3, index_mut_back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (index_mut_back s2)
          { start := i2, «end» := i3 }
        let s4 ← lift (Array.to_slice (encodeBytes hn sk.skPrf))
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
        let i4 ← L / 2#usize
        let i5 ← lift (Std.Usize.wrapping_mul 3#usize L)
        let i6 ← i5 / 4#usize
        let (s6, index_mut_back2) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (index_mut_back1 s5)
          { start := i4, «end» := i6 }
        let s7 ← lift (Array.to_slice (encodeBytes hn sk.pkSeed))
        let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
        let i7 ← lift (Std.Usize.wrapping_mul 3#usize L)
        let i8 ← i7 / 4#usize
        let (s9, index_mut_back3) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (index_mut_back2 s8)
          { start := i8 }
        let s10 ← lift (Array.to_slice (encodeBytes hn sk.pkRoot))
        let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
        ok (index_mut_back3 s11)) = ok out := by
  set l := [encodeBytes hn sk.skSeed, encodeBytes hn sk.skPrf, encodeBytes hn sk.pkSeed,
    encodeBytes hn sk.pkRoot] with hl
  have hlen : l.length * p.n = SL.val := by rw [hSL, hl]; rfl
  refine ⟨written SL l 4, ?_, ?_⟩
  · have h := written_all (SL := SL) hn l hlen
    rw [hl, flatMap_secretKey hn sk] at h
    exact (congrArg toBytes h).trans (toBytes_ofBytes _)
  have h0 : (0#usize : Std.Usize) = usz (0 * p.n) := by rw [Nat.zero_mul]; exact eq_usz rfl
  obtain ⟨hi1, hi2, hi3⟩ := secret_key_offsets hn32 L hL
  obtain ⟨b, back, e1, e2, e3⟩ := write_node_eq (SL := SL) hn l 0 _ _ rfl hlen.le (by omega)
  obtain ⟨b₁, back₁, f1, f2, f3⟩ := write_node_eq (SL := SL) hn l 1 _ _ rfl hlen.le (by omega)
  obtain ⟨b₂, back₂, g1, g2, g3⟩ := write_node_eq (SL := SL) hn l 2 _ _ rfl hlen.le (by omega)
  obtain ⟨b₃, back₃, k1, k2, k3⟩ := write_last_node_eq (SL := SL) hn l 3 _ rfl hlen (by omega)
  rw [written_zero, show 0 * p.n + p.n = 1 * p.n by ring] at e1
  rw [show 1 * p.n + p.n = 2 * p.n by ring] at f1
  rw [show 2 * p.n + p.n = 3 * p.n by ring] at g1
  simp only [hi1, hi2, hi3, bind_ok, lift, h0, uncurry_apply_pair, e1, e2, e3, f1, f2, f3, g1, g2,
    g3, k1, k2, k3]

/-- A slice of `N` bytes, copied into a new array. -/
theorem copy_part_eq {n : ℕ} (hn : N.val = n) (b : Slice Std.U8) (hb : b.val.length = N.val) :
    ∃ v : Bytes n, v.toList = toBytes b.val ∧
      (∀ a : Array Std.U8 N,
        core.slice.Slice.copy_from_slice core.marker.CopyU8 a.to_slice b = ok b) ∧
      ∀ a : Array Std.U8 N, a.from_slice b = encodeBytes hn v := by
  refine ⟨(encodeBytes hn).symm (Array.from b.val hb), ?_, ?_, ?_⟩
  · simp [encodeBytes, Vector.toList]
  · exact fun a => copy_from_slice_eq _ _ _ (by simp [hb])
  · intro a
    rw [Equiv.apply_symm_apply]
    apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ hb, Array.from_val]

/-- Private keys with the same encoding are equal. -/
theorem encodeSk_injective {T : Type} {K LEN M : Std.Usize} {inst : hashers.Hashers T K LEN M N}
    {hs : T} {vp : ValidatedParams} {prims : Primitives vp.params} {R : Refines inst hs prims}
    (Q : RefinesSecret R) {sk sk' : SecretKeyCore prims.core} (h : encodeSk Q sk = encodeSk Q sk') :
    sk = sk' := by
  rw [encodeSk, encodeSk, types.SlhPrivateKey.mk.injEq] at h
  cases sk
  cases sk'
  simpa using h

/-- Public keys with the same encoding are equal. -/
theorem public_key_injective (hn : N.val = p.n) {pk pk' : PublicKeyCore (shakePrimitives p).core}
    (h : (⟨encodeBytes hn pk.pkSeed, encodeBytes hn pk.pkRoot⟩ : types.SlhPublicKey N) =
      ⟨encodeBytes hn pk'.pkSeed, encodeBytes hn pk'.pkRoot⟩) : pk = pk' := by
  rw [types.SlhPublicKey.mk.injEq] at h
  cases pk
  cases pk'
  exact congrArg₂ _ ((encodeBytes hn).injective h.1) ((encodeBytes hn).injective h.2)

section Secret

variable {T : Type} {A D H HP K LEN M : Std.Usize} {vp : ValidatedParams}
variable {inst : hashers.Hashers T K LEN M N} {hs : T}

/-- Whether the public root in a private key is that of its seeds, on byte strings: the check that
the crate makes when it reads a private key. -/
def secretKeyConsistent (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (atomic : CoreWireCodec vp.params prims.core) (sk : List UInt8) : Bool :=
  match decodeSecretKey atomic sk with
  | .ok sk =>
    decide ((GeneralScheme.keygenInternal vp prims sk.skSeed sk.skPrf sk.pkSeed).2.pkRoot =
      sk.pkRoot)
  | .error _ => false

/-- `secretKeyConsistent` on the bytes of a key. -/
theorem secretKeyConsistent_iff (prims : Primitives vp.params) [DecidableEq prims.Y]
    (atomic : CoreWireCodec vp.params prims.core) (raw : List UInt8) (sk : SecretKeyCore prims.core)
    (h : decodeSecretKey atomic raw = .ok sk) :
    secretKeyConsistent vp prims atomic raw = true ↔
      (GeneralScheme.keygenInternal vp prims sk.skSeed sk.skPrf sk.pkSeed).2.pkRoot =
        sk.pkRoot := by
  rw [secretKeyConsistent, h]
  exact decide_eq_true_iff

/-- `try_from_bytes` of a private key splits it into its four parts, and accepts it if its public
root is that of its seeds. -/
theorem secret_key_try_from_bytes_eq (R : Refines inst hs (shakePrimitives vp.params))
    (Q : RefinesSecret R) (S : Sizes vp.params A D H HP K LEN M N)
    (hnode : R.node = encodeBytes S.n_val) (hseed : R.seed = encodeBytes S.n_val)
    (hskSeed : Q.skSeed = encodeBytes S.n_val) (hskPrf : Q.skPrf = encodeBytes S.n_val)
    (hSL : SL.val = 4 * vp.params.n) (L : Std.Usize) (hL : L.val = 4 * vp.params.n)
    (ba : Array Std.U8 SL) :
    ∃ sk : SecretKeyCore (shakePrimitives vp.params).core,
      decodeSecretKey (shakeWireCodec vp.params) (toBytes ba.val) = .ok sk ∧
      (do
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let i1 ← L / 4#usize
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) ba { start := 0#usize, «end» := i1 }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let i2 ← L / 4#usize
        let i3 ← L / 2#usize
        let s4 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) ba { start := i2, «end» := i3 }
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
        let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let i4 ← L / 2#usize
        let i5 ← lift (Std.Usize.wrapping_mul 3#usize L)
        let i6 ← i5 / 4#usize
        let s7 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) ba { start := i4, «end» := i6 }
        let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
        let (s9, to_slice_mut_back3) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let i7 ← lift (Std.Usize.wrapping_mul 3#usize L)
        let i8 ← i7 / 4#usize
        let s10 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) ba { start := i8 }
        let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
        let (sk_test, _) ← slh.slh_keygen_internal D H HP inst hs (to_slice_mut_back s2)
          (to_slice_mut_back1 s5) (to_slice_mut_back2 s8)
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 sk_test.pk_root
          (to_slice_mut_back3 s11)
        if b then
          ok (core.result.Result.Ok (E := Str)
            ({ sk_seed := to_slice_mut_back s2, sk_prf := to_slice_mut_back1 s5,
               pk_seed := to_slice_mut_back2 s8, pk_root := to_slice_mut_back3 s11 } :
              types.SlhPrivateKey N))
        else ok (core.result.Result.Err (toStr "Corrupted key"))) =
        ok (if secretKeyConsistent vp (shakePrimitives vp.params) (shakeWireCodec vp.params)
            (toBytes ba.val) then .Ok (encodeSk Q sk) else .Err (toStr "Corrupted key")) := by
  have hn := S.n_val
  have hn' := S.n_le
  have hl : ba.val.length = 4 * vp.params.n := by simp [hSL]
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  obtain ⟨hi1, hi2, hi3⟩ := secret_key_offsets (p := vp.params) (by omega) L hL
  have v0 : (usz 0).val = 0 := usz_val (by omega)
  have v1 : (usz (1 * vp.params.n)).val = 1 * vp.params.n := usz_val (by omega)
  have v2 : (usz (2 * vp.params.n)).val = 2 * vp.params.n := usz_val (by omega)
  have v3 : (usz (3 * vp.params.n)).val = 3 * vp.params.n := usz_val (by omega)
  obtain ⟨b₀, hb₀, e₀⟩ := array_index_range ba (usz 0) (usz (1 * vp.params.n)) (by omega) (by omega)
  obtain ⟨b₁, hb₁, e₁⟩ := array_index_range ba (usz (1 * vp.params.n)) (usz (2 * vp.params.n))
    (by omega) (by omega)
  obtain ⟨b₂, hb₂, e₂⟩ := array_index_range ba (usz (2 * vp.params.n)) (usz (3 * vp.params.n))
    (by omega) (by omega)
  obtain ⟨b₃, hb₃, e₃⟩ := array_index_from ba (usz (3 * vp.params.n)) (by omega)
  rw [v0, v1] at hb₀
  rw [v1, v2] at hb₁
  rw [v2, v3] at hb₂
  rw [v3] at hb₃
  obtain ⟨w₀, hw₀, c₀, d₀⟩ := copy_part_eq hn b₀
    (by rw [hb₀, List.length_take, List.length_drop]; omega)
  obtain ⟨w₁, hw₁, c₁, d₁⟩ := copy_part_eq hn b₁
    (by rw [hb₁, List.length_take, List.length_drop]; omega)
  obtain ⟨w₂, hw₂, c₂, d₂⟩ := copy_part_eq hn b₂
    (by rw [hb₂, List.length_take, List.length_drop]; omega)
  obtain ⟨w₃, hw₃, c₃, d₃⟩ := copy_part_eq hn b₃ (by rw [hb₃, List.length_drop]; omega)
  have hsk : decodeSecretKey (shakeWireCodec vp.params) (toBytes ba.val) =
      .ok ⟨w₀, w₁, w₂, w₃⟩ := by
    rw [decodeSecretKey_eq_ok_iff, encodeSecretKey_eq]
    change _ = w₀.toList ++ w₁.toList ++ w₂.toList ++ w₃.toList
    rw [hw₀, hw₁, hw₂, hw₃, ← toBytes_append, ← toBytes_append, ← toBytes_append, hb₀, hb₁, hb₂,
      hb₃]
    refine congrArg toBytes ?_
    rw [List.drop_zero, show 1 * vp.params.n - 0 = vp.params.n by omega,
      show 2 * vp.params.n - 1 * vp.params.n = vp.params.n by omega,
      show 3 * vp.params.n - 2 * vp.params.n = vp.params.n by omega, Nat.one_mul,
      show 2 * vp.params.n = vp.params.n + vp.params.n by ring,
      show 3 * vp.params.n = vp.params.n + vp.params.n + vp.params.n by ring,
      ← List.drop_drop, ← List.drop_drop, ← List.drop_drop, List.append_assoc, List.append_assoc,
      List.take_append_drop, List.take_append_drop, List.take_append_drop]
  refine ⟨⟨w₀, w₁, w₂, w₃⟩, hsk, ?_⟩
  have hkey := slh_keygen_internal_eq Q S w₀ w₁ w₂
  rw [hskSeed, hskPrf, hseed] at hkey
  have hcons := secretKeyConsistent_iff (vp := vp) (shakePrimitives vp.params)
    (shakeWireCodec vp.params) _ _ hsk
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair, hi1, hi2, hi3, h0, e₀, e₁, e₂,
    e₃, c₀, c₁, c₂, c₃, d₀, d₁, d₂, d₃, eq_bytes]
  refine (congrArg (· >>= _) hkey).trans ((bind_ok _ _).trans ?_)
  simp only [encodeSk, hnode, hskSeed, hskPrf, hseed, uncurry_apply_pair]
  by_cases h : (GeneralScheme.keygenInternal vp (shakePrimitives vp.params) w₀ w₁ w₂).2.pkRoot = w₃
  · rw [ite_eq_left (hcons.mpr h)]
    exact ite_eq_left (decide_eq_true (congrArg (encodeBytes hn) h))
  · rw [ite_eq_right (mt hcons.mp h)]
    exact ite_eq_right (fun e => h ((encodeBytes hn).injective (of_decide_eq_true e)))

end Secret

end Bridge.SlhDsa
