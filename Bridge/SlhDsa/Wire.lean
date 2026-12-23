module

public import Bridge.SlhDsa.ByteHashes
public import Bridge.SlhDsa.Shake
public import Bridge.SlhDsa.Verify
public import HashSig.SLHDSA.Concrete.Codec
public import HashSig.SLHDSA.External

/-!
# Byte strings at the interface

The crate's public functions take keys and signatures as byte arrays. Here the wire format that
`Bridge.SlhDsa.Parse` reads is shown to be the model's canonical encoding, FIPS 205's Figures 16
and 17, and `verify` is followed from its byte arguments to its verdict, for any parameters and any
family of hash functions on byte strings (`ByteHashes`: SHAKE or SHA-2).
-/

@[expose] public section

open Aeneas Aeneas.Std Result SLHDSA SLHDSA.Concrete Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- Flattening the images of a vector's entries, by index or along its list. -/
theorem flatten_ofFn_getElem {α β : Type} {n : ℕ} (v : Vector α n) (f : α → List β) :
    (List.ofFn fun i : Fin n => f v[i.val]).flatten = v.toList.flatMap f := by
  have h : (List.ofFn fun i : Fin n => f v[i.val]) = v.toList.map f := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [h, List.flatMap_def]

/-- `ofBytes` of a list made of blocks. -/
theorem ofBytes_flatMap {α : Type} (l : List α) (f : α → List UInt8) :
    ofBytes (l.flatMap f) = l.flatMap fun x => ofBytes (f x) := by
  simp [ofBytes, List.map_flatMap]

/-- **The nodes that `deserialize` reads are the model's wire format of a signature**, if a node
is encoded by the bytes that the model writes for it. -/
theorem flatMap_signatureNodes {N : Std.Usize} {vp : ValidatedParams} {prims : Primitives vp.params}
    (atomic : CoreWireCodec vp.params prims.core) (node : prims.Y ≃ Array Std.U8 N)
    (hnode : ∀ y, (node y).val = ofBytes (atomic.y.encode y))
    (sig : GeneralScheme.SignatureCore vp prims.core) :
    (signatureNodes node sig).flatMap (·.val) = ofBytes (encodeSignature vp atomic sig) := by
  rw [encodeSignature_eq_append, forsCodec_encode_eq, hypertreeCodec_encode_eq,
    flatten_ofFn_getElem sig.fors, flatten_ofFn_getElem sig.hypertree]
  simp only [signatureNodes, List.flatMap_cons, List.flatMap_append, List.flatMap_assoc,
    ofBytes_append, ofBytes_flatMap]
  refine congrArg₂ _ (hnode _) (congrArg₂ _ ?_ ?_)
  · refine congrArg (fun f => List.flatMap f _) (funext fun t => ?_)
    rw [forsTreeCodec_encode_eq, flatten_ofFn_getElem t.auth, ofBytes_append, ofBytes_flatMap,
      forsTreeNodes, List.flatMap_cons, List.flatMap_map]
    simp only [hnode]
  · refine congrArg (fun f => List.flatMap f _) (funext fun x => ?_)
    rw [xmssCodec_encode_eq, flatten_ofFn_getElem x.wots, flatten_ofFn_getElem x.auth,
      ofBytes_append, ofBytes_flatMap, ofBytes_flatMap, xmssNodes, List.flatMap_append,
      List.flatMap_map, List.flatMap_map]
    simp only [hnode]

/-- Every byte string of the right length is the encoding of a signature. -/
theorem exists_encodeSignature (vp : ValidatedParams) (B : ByteHashes vp.params) (raw : List UInt8)
    (h : raw.length = vp.params.signatureBytes) :
    ∃ sig, raw = encodeSignature vp B.codec sig := by
  obtain ⟨sig, hsig⟩ := (signatureCodec vp B.codec).equiv.surjective
    ⟨raw.toArray, by simpa using h⟩
  exact ⟨sig, by simp [encodeSignature, WireCodec.encode, hsig, Vector.toList]⟩

/-- `slh_verify`, FIPS 205's Algorithm 24, on byte strings in the model, given the wire format of
its nodes and seeds: decode the public key and the signature, reject if either has the wrong
length, and verify. -/
def verifyBytes (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (atomic : CoreWireCodec vp.params prims.core) (pk msg sig ctx : List UInt8) : Bool :=
  match decodePublicKey atomic pk, decodeSignature vp atomic sig with
  | .ok pk, .ok sig => External.verifyPure vp prims msg sig ctx pk
  | _, _ => false

/-- `verifyBytes` from the results of the two decoders. -/
theorem verifyBytes_eq (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (atomic : CoreWireCodec vp.params prims.core) (pk msg sig ctx : List UInt8)
    (pk' : Except CodecError (PublicKeyCore prims.core))
    (sig' : Except CodecError (GeneralScheme.SignatureCore vp prims.core))
    (hpk : decodePublicKey atomic pk = pk') (hsig : decodeSignature vp atomic sig = sig') :
    verifyBytes vp prims atomic pk msg sig ctx =
      match (generalizing := false) pk', sig' with
      | .ok pk, .ok sig => External.verifyPure vp prims msg sig ctx pk
      | _, _ => false := by
  rw [verifyBytes, hpk, hsig]
  cases pk' <;> cases sig' <;> rfl

/-- The message that `verify` hands to the internal algorithm. -/
theorem messageBytes_pure (b : Std.U8) (ctx m : Slice Std.U8) :
    messageBytes (Array.make 4#usize [(Array.make 1#usize [0#u8]).to_slice,
        (Array.make 1#usize [b]).to_slice, ctx, m]).to_slice =
      [0, toUInt8 b] ++ toBytes ctx.val ++ toBytes m.val := by
  simp [messageBytes, Array.to_slice, toBytes]
  rfl

/-- A downward-closed bound on message lengths that holds at `m.val.length + 257` holds for the
encoded message of `verify` and `sign`, whose context is at most 255 bytes. -/
theorem msgOk_pure {P : ℕ → Prop} (hmono : ∀ a b, a ≤ b → P b → P a) (b : Std.U8)
    (ctx m : Slice Std.U8) (hc : ctx.val.length ≤ 255) (hm : P (m.val.length + 257)) :
    P (messageBytes (Array.make 4#usize [(Array.make 1#usize [0#u8]).to_slice,
        (Array.make 1#usize [b]).to_slice, ctx, m]).to_slice).length := by
  refine hmono _ _ ?_ hm
  rw [messageBytes_pure]
  simp only [List.length_append, length_toBytes, List.length_cons, List.length_nil]
  omega

/-- The length byte of the context. -/
theorem context_length_eq (ctx : Slice Std.U8) (h : ctx.val.length ≤ 255) :
    Array.index_usize (core.num.Usize.to_le_bytes (Slice.len ctx)) 0#usize =
      ok (ofUInt8 (UInt8.ofNat ctx.val.length)) := by
  have hu : Slice.len ctx = usz ctx.val.length := eq_usz rfl
  obtain ⟨l, hl⟩ := to_le_bytes_head_usz (n := ctx.val.length) (by omega)
  rw [hu]
  simp [Array.index_usize, hl, Nat.mod_eq_of_lt (show ctx.val.length < 256 by omega)]

section Verify

variable {T : Type} {A D H HP K LEN M N PL SL : Std.Usize} {vp : ValidatedParams}
variable {inst : hashers.Hashers T K LEN M N} {hs : T} {B : ByteHashes vp.params}

/-- `try_from_bytes` splits a public key into its two halves. -/
theorem public_key_try_from_bytes_eq (hn : N.val = vp.params.n) (hPL : PL.val = 2 * vp.params.n)
    (L : Std.Usize) (hL : L.val = 2 * vp.params.n) (hn32 : vp.params.n < 2 ^ 31)
    (ba : Array Std.U8 PL) :
    ∃ pk : PublicKeyCore B.prims.core,
      decodePublicKey B.codec (toBytes ba.val) = .ok pk ∧
      (do
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let i ← L / 2#usize
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) ba { «end» := i }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut (Array.repeat N 0#u8))
        let s4 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) ba { start := i }
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
        ok (core.result.Result.Ok (E := Str)
          ({ pk_seed := to_slice_mut_back s2, pk_root := to_slice_mut_back1 s5 } :
            types.SlhPublicKey N))) =
        ok (.Ok ⟨encodeBytes hn pk.pkSeed, encodeBytes hn pk.pkRoot⟩) := by
  have hl : ba.val.length = 2 * vp.params.n := by simp [hPL]
  have hi : (L / 2#usize : Result Std.Usize) = ok N := by
    rw [eq_usz hL, eq_usz hn, show (2#usize : Std.Usize) = usz 2 from eq_usz rfl,
      usz_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have e1 := array_index_to ba N (by omega)
  generalize hs1 : Slice.from (ba.val.slice 0 N.val) _ = s1 at e1
  have h1 : s1.val = ba.val.take N.val := by rw [← hs1]; simp [List.slice]
  obtain ⟨s4, h4, e4⟩ := array_index_from ba N (by omega)
  have l1 : s1.val.length = N.val := by rw [h1, List.length_take]; omega
  have l4 : s4.val.length = N.val := by rw [h4, List.length_drop]; omega
  refine ⟨⟨(encodeBytes hn).symm (Array.from s1.val l1),
    (encodeBytes hn).symm (Array.from s4.val l4)⟩, ?_, ?_⟩
  · rw [decodePublicKey_eq_ok_iff, encodePublicKey_eq]
    change _ = ((encodeBytes hn).symm (Array.from s1.val l1)).toList ++
      ((encodeBytes hn).symm (Array.from s4.val l4)).toList
    simp [encodeBytes, Vector.toList, h1, h4, ← toBytes_append]
  · simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair, hi, e1, e4]
    rw [copy_from_slice_eq _ _ _ (by simp [l1])]
    simp only [bind_ok]
    rw [copy_from_slice_eq _ _ _ (by simp [l4])]
    simp only [bind_ok, Equiv.apply_symm_apply]
    refine congrArg (fun k => ok (core.result.Result.Ok k)) ?_
    congr 1 <;> apply Aeneas.Std.Array.ext <;> rw [Array.from_slice_val _ _ (by simp [l1, l4])] <;>
      simp

/-- Reading a signature and verifying it, for any encoded message. -/
theorem deserialize_verify_eq (R : Refines inst hs B.prims)
    (S : Sizes vp.params A D H HP K LEN M N) (hnode : R.node = encodeBytes S.n_val)
    (hseed : R.seed = encodeBytes S.n_val) (hSL : SL.val = vp.params.signatureBytes)
    (hSL' : vp.params.signatureBytes < 2 ^ 32)
    (pk : PublicKeyCore B.prims.core) (sig_bytes : Array Std.U8 SL) :
    ∃ (sig : GeneralScheme.SignatureCore vp B.prims.core)
      (esig : types.SlhDsaSig A D HP K LEN N),
      decodeSignature vp B.codec (toBytes sig_bytes.val) = .ok sig ∧
      helpers.SlhDsaSig.deserialize A D HP K LEN N sig_bytes.to_slice = ok esig ∧
      ∀ mp, R.msgOk (messageBytes mp).length → slh.slh_verify H inst hs mp esig
        ⟨encodeBytes S.n_val pk.pkSeed, encodeBytes S.n_val pk.pkRoot⟩ =
        ok (GeneralScheme.verifyInternal vp B.prims (messageBytes mp) sig
          pk) := by
  obtain ⟨sig, hsig⟩ := exists_encodeSignature vp B (toBytes sig_bytes.val) (by simp [hSL])
  have hwire : sig_bytes.to_slice.val =
      (signatureNodes (prims := B.prims) R.node sig).flatMap (·.val) := by
    rw [flatMap_signatureNodes B.codec R.node
      (fun y => by rw [hnode]; exact encodeBytes_val S.n_val y), ← hsig, ofBytes_toBytes,
      Array.val_to_slice]
  have hlen : (signatureNodes (prims := B.prims) R.node sig).length *
      vp.params.n = vp.params.signatureBytes := by
    rw [← length_flatMap (fun x : Array Std.U8 N => x.val) vp.params.n
      (fun x => by simp [S.n_val]), ← hwire]
    simp [hSL]
  have hk := S.k_le
  have hd := S.d_le
  have hpk' : (⟨encodeBytes S.n_val pk.pkSeed, encodeBytes S.n_val pk.pkRoot⟩ :
      types.SlhPublicKey N) = encodePk R pk := by rw [encodePk, hnode, hseed]; rfl
  refine ⟨sig, _, (decodeSignature_eq_ok_iff _ _ _ _).mpr hsig,
    deserialize_eq S.n_val S.a_val S.d_val S.hp_val S.k_val S.len_val R.node _ sig hwire
      (by rw [hlen]; exact hSL') (by omega) (by omega), fun mp hm => ?_⟩
  rw [slh.slh_verify, hpk', slh_verify_internal_eq R S _ _ _ hm]

/-- **`verify` on byte strings is the model's verification**, for any parameters within `Sizes`
and any family of hash functions on byte strings. -/
theorem verify_eq (R : Refines inst hs B.prims)
    (S : Sizes vp.params A D H HP K LEN M N) (hnode : R.node = encodeBytes S.n_val)
    (hseed : R.seed = encodeBytes S.n_val) (hSL : SL.val = vp.params.signatureBytes)
    (hSL' : vp.params.signatureBytes < 2 ^ 32) (pkb : List UInt8)
    (pk : PublicKeyCore B.prims.core)
    (hpk : decodePublicKey B.codec pkb = .ok pk)
    (m ctx : Slice Std.U8) (sig_bytes : Array Std.U8 SL)
    (hm : R.msgOk (m.val.length + 257)) :
    (if Slice.len ctx > 255#usize then ok false else do
      let s ← lift (Array.to_slice sig_bytes)
      let sig ← helpers.SlhDsaSig.deserialize A D HP K LEN N s
      let s1 ← lift (Array.to_slice (Array.make 1#usize [0#u8]))
      let a ← lift (core.num.Usize.to_le_bytes (Slice.len ctx))
      let i2 ← Array.index_usize a 0#usize
      let s2 ← lift (Array.to_slice (Array.make 1#usize [i2]))
      let mp ← lift (Array.to_slice (Array.make 4#usize [s1, s2, ctx, m]))
      slh.slh_verify H inst hs mp sig
        ⟨encodeBytes S.n_val pk.pkSeed, encodeBytes S.n_val pk.pkRoot⟩) =
      ok (verifyBytes vp B.prims B.codec pkb
        (toBytes m.val) (toBytes sig_bytes.val) (toBytes ctx.val)) := by
  obtain ⟨sig, esig, hsig, hdes, hver⟩ :=
    deserialize_verify_eq R S hnode hseed hSL hSL' pk sig_bytes
  have hmodel : verifyBytes vp B.prims B.codec pkb
      (toBytes m.val) (toBytes sig_bytes.val) (toBytes ctx.val) =
      External.verifyPure vp B.prims (toBytes m.val) sig (toBytes ctx.val)
        pk := verifyBytes_eq _ _ _ _ _ _ _ _ _ hpk hsig
  have hc : (Slice.len ctx > 255#usize) ↔ 255 < ctx.val.length := by
    simp [Slice.len, UScalar.lt_equiv]
  rw [hmodel, External.verifyPure]
  by_cases h : 255 < ctx.val.length
  · rw [ite_eq_left (hc.mpr h)]
    rw [External.encodePureMessage, External.encodeMessage,
      External.requireContext_eq_error _ (by simpa using h)]
    rfl
  · rw [ite_eq_right (mt hc.mp h), External.encodePureMessage_eq_ok _ _ (by simpa using h)]
    simp only [lift, bind_ok, hdes, context_length_eq ctx (by omega),
      hver _ (msgOk_pure R.msgOk_mono _ ctx m (by omega) hm), messageBytes_pure]
    simp

end Verify

end Bridge.SlhDsa
