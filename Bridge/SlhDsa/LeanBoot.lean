import Bridge.Sha2.Lean256
import Bridge.SlhDsa.Model
import Bridge.SlhDsa.Sha2
import Bridge.SlhDsa.Sha2Rom
import Bridge.SlhDsa.Verify
import Bridge.SlhDsa.Wire
import LeanBoot.SlhDsa.Spec
import HashSig.SLHDSA.Security.Sha2Bound
import HashSig.SLHDSA.Security.Sha2Conformance
import HashSig.SLHDSA.Security.Wire

/-!
# lean-boot's specification of SLH-DSA-SHA2-128s is VCVio's model

lean-boot (https://github.com/swva-technologies/lean-boot) checks signatures with code that is
proved against its own specification, `LeanBoot.Spec.SlhDsa.verify`. It was written from FIPS 205
and not from the model. `leanBoot_verify_eq` says that it is the model's `slh_verify_internal` for
SLH-DSA-SHA2-128s, on every key, signature and message of any length, and
`leanBoot_verify_message_eq` that it is `slh_verify` once the context is put before the message.

No translated code is involved. This file has no `module` header because `LeanBoot` has none.
-/

open SLHDSA SLHDSA.Concrete SLHDSA.Security VCVio.Algorithms.Sha2 OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Bridge.SlhDsa.LeanBoot

open _root_.LeanBoot.Spec (SlhDsa.short SlhDsa.chosen SlhDsa.chain SlhDsa.nibble SlhDsa.left
  SlhDsa.digit SlhDsa.chains SlhDsa.climb SlhDsa.choice SlhDsa.lowest SlhDsa.tree SlhDsa.leaf
  SlhDsa.rootOf SlhDsa.forest SlhDsa.layerRoot SlhDsa.top SlhDsa.part SlhDsa.number)

/-- The parameter set. -/
abbrev set128s : ValidatedParams := FipsParameterSet.validatedParams .SLHDSA_SHA2_128s

/-- `PRF`, with which a signer makes the secret values. Checking a signature does not use it. -/
abbrev SecretFunction : Type :=
  Bytes set128s.params.n → Bytes set128s.params.n → Adrs → Bytes set128s.params.n

/-- The hash functions of the parameter set, with any `PRF`. The model has two families that differ
only in it (`Bridge/SlhDsa/Sha2Rom.lean`), and the proofs here cover both. -/
def hashes (prf : SecretFunction) : ByteHashes set128s.params :=
  { sha2Hashes set128s.params with PRF := prf }

/-- The model's functions with them. -/
abbrev model (prf : SecretFunction) : Primitives set128s.params := (hashes prf).prims

/-- A node, which is 16 bytes. -/
abbrev Node (prf : SecretFunction) : Type := (model prf).Y

/-- A public seed, which is 16 bytes. -/
abbrev Seed (prf : SecretFunction) : Type := (model prf).PkSeed

variable {prf : SecretFunction}

/-- The bytes of a node. -/
def bytes (y : Node prf) : List UInt8 := Vector.toList (show Bytes 16 from y)

/-- The bytes of a public seed. -/
def seedBytes (s : Seed prf) : List UInt8 := Vector.toList (show Bytes 16 from s)

/-- A node has 16 bytes. -/
theorem length_bytes (y : Node prf) : (bytes y).length = 16 := Vector.length_toList

/-- A public seed has 16 bytes. -/
theorem length_seedBytes (s : Seed prf) : (seedBytes s).length = 16 := Vector.length_toList

/-! ## Numbers and bytes -/

/-- `toByte`. -/
theorem number_eq (n k : ℕ) : SlhDsa.number n k = toByte n k := by
  unfold SlhDsa.number toByte VCVio.Algorithms.Encoding.natToBytesBE
  refine List.map_congr_left fun i _ => ?_
  apply UInt8.toNat_inj.mp
  simp

/-- `toInt`. -/
theorem toInt_eq (l : List UInt8) : _root_.LeanBoot.Spec.SlhDsa.toInt l = SLHDSA.toInt l := by
  unfold _root_.LeanBoot.Spec.SlhDsa.toInt SLHDSA.toInt
  exact congrArg (fun f => List.foldl f 0 l) (funext fun n => funext fun b => by rw [Nat.mul_comm])

/-! ## Hashes -/

/-- An address of the model as one of the specification. -/
def address (a : Adrs) : _root_.LeanBoot.Spec.SlhDsa.Address :=
  ⟨a.layer, a.tree, a.type, a.word1, a.word2, a.word3⟩

/-- Both shorten an address to the same bytes. -/
theorem address_bytes (a : Adrs) : (address a).bytes = a.compressSha2 := by
  simp only [_root_.LeanBoot.Spec.SlhDsa.Address.bytes, address, number_eq, Adrs.compressSha2,
    Adrs.toBytesBE]

/-- The hash of a byte array. -/
theorem digest_eq (a : ByteArray) :
    (LeanSha256.Spec.digest a.data.toList).bytes = (sha256 a).data.toList :=
  (Bridge.Sha2.sha256_eq_digest a.data.toList).symm

/-- `F`, `H` and `Tₗ`. -/
theorem thash_eq (seed : Seed prf) (a : Adrs) (ha : InDomain a) (l : List (Node prf)) :
    bytes ((model prf).Thash seed ((model prf).adrsToKey a) l) =
      SlhDsa.short (seedBytes seed) (address a) (l.flatMap bytes) := by
  have hkey : sha2AdrsKey a = ⟨a.compressSha2.toArray, by simp⟩ :=
    sha2AdrsKey_eq_compressed a ha.canonical (Adrs.fits_iff.2 (by simpa using ha.layer))
      (Adrs.fits_iff.2 ha.tree)
  have h : sha2Thash set128s.params seed (sha2AdrsKey a) l = byteArrayPrefixOrZero
      (sha256 (sha2Prefix256Key seed (sha2AdrsKey a) ++ concatBytes l)) set128s.params.n := by
    unfold sha2Thash
    split
    · rfl
    · rw [ite_eq_left (show set128s.params.n = 16 from rfl)]
  have nodes : (concatBytes (n := set128s.params.n) l).data.toList = l.flatMap bytes :=
    toList_concatBytes l
  have front : ∀ (s : Bytes 16) (k : Bytes 22), (sha2Prefix256Key s k).data.toList =
      s.toList ++ (List.replicate 48 0 ++ k.toList) := by
    intro s k
    change (bytesToByteArray s ++ zeroByteArray 48 ++ bytesToByteArray k).data.toList = _
    rw [ByteArray.data_append, Array.toList_append, ByteArray.data_append, Array.toList_append,
      List.append_assoc]
    rfl
  refine (congrArg Vector.toList h).trans ?_
  rw [toList_byteArrayPrefixOrZero_le _ (by rw [sha256_size]; decide), ← digest_eq, hkey]
  unfold SlhDsa.short
  rw [address_bytes, ByteArray.data_append, Array.toList_append, nodes]
  refine congrArg (fun x => List.take 16 (LeanSha256.Spec.digest x).bytes) ?_
  refine (congrArg (· ++ l.flatMap bytes) (front seed ⟨a.compressSha2.toArray, by simp⟩)).trans ?_
  simp only [List.append_assoc]
  rfl

/-- One block of MGF1 is enough for 30 bytes. -/
theorem mgf1_eq (x : ByteArray) :
    (mgf1Sha256 x 30).data.toList = (sha256 (x ++ zeroByteArray 4)).data.toList.take 30 := by
  unfold mgf1Sha256
  rw [mgf1_toList]
  simp only [show (30 + 31) / 32 = 1 from rfl, List.range'_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

/-- It gives 30 bytes. -/
theorem size_mgf1 (x : ByteArray) : (mgf1Sha256 x 30).size = 30 := by
  have h : (sha256 (x ++ zeroByteArray 4)).data.toList.length = 32 := by
    rw [Array.length_toList, ByteArray.size_data, sha256_size]
  rw [← ByteArray.size_data, ← Array.length_toList, mgf1_eq, List.length_take, h]
  rfl

/-- `H_msg`, of which the specification keeps the 32 bytes of the last hash. -/
theorem hmsg_eq (r : Node prf) (seed : Seed prf) (root : Node prf) (m : List UInt8) :
    Vector.toList ((model prf).Hmsg r seed root m) =
      (SlhDsa.chosen (bytes r) (seedBytes seed ++ bytes root) m).take 30 := by
  let start := bytesToByteArray (n := 16) r ++ bytesToByteArray (n := 16) seed
  let inner := sha256 (start ++ bytesToByteArray (n := 16) root ++ ByteArray.mk m.toArray)
  have h : (model prf).Hmsg r seed root m =
      byteArrayPrefixOrZero (mgf1Sha256 (start ++ inner) 30) 30 := rfl
  have hr : (bytesToByteArray (n := 16) r).data.toList = bytes r := rfl
  have hs : (bytesToByteArray (n := 16) seed).data.toList = seedBytes seed := rfl
  have ht : (bytesToByteArray (n := 16) root).data.toList = bytes root := rfl
  have hz : (zeroByteArray 4).data.toList = List.replicate 4 0 := rfl
  have key : (seedBytes seed ++ bytes root).take 16 = seedBytes seed := by
    rw [List.take_append_of_le_length (by rw [length_seedBytes]), List.take_of_length_le
      (by rw [length_seedBytes])]
  refine (congrArg Vector.toList h).trans ?_
  refine (toList_byteArrayPrefixOrZero_le (n := 30) _ (by rw [size_mgf1])).trans ?_
  rw [mgf1_eq, List.take_take, Nat.min_self, ← digest_eq]
  unfold SlhDsa.chosen
  rw [key, ByteArray.data_append, Array.toList_append, ByteArray.data_append, Array.toList_append,
    hz, ← digest_eq]
  simp only [start, ByteArray.data_append, Array.toList_append, hr, hs, ht, List.append_assoc]

/-! ## Chains -/

/-- A chain. -/
theorem chain_eq_chain (seed : Seed prf) (a : Adrs) (x : Node prf) (i s : ℕ)
    (ha : ∀ j < i + s, InDomain (a.setHashAddress j)) :
    bytes (SLHDSA.chain (model prf) seed a x i s) =
      SlhDsa.chain (seedBytes seed) (address a) i (bytes x) s := by
  induction s with
  | zero => rw [SLHDSA.chain_zero]; rfl
  | succ s ih =>
    rw [SLHDSA.chain_succ]
    refine (thash_eq seed _ (ha (i + s) (by omega)) _).trans ?_
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, ih fun j hj => ha j (by omega)]
    rfl

/-! ## Trees -/

/-- The way up a tree, for the address `x` of its nodes. -/
theorem climb_eq_climb (seed : Seed prf) (nodeHash : ℕ → ℕ → (Node prf) → (Node prf) → (Node prf))
    (nodeAdrs : ℕ → ℕ → Adrs) (x : _root_.LeanBoot.Spec.SlhDsa.Address)
    (hhash : ∀ z t l r, nodeHash z t l r = (model prf).H seed (nodeAdrs z t) l r)
    (hadrs : ∀ z t, address (nodeAdrs z t) = { x with second := z, third := t })
    (index height : ℕ) (hdom : ∀ z ≤ height, InDomain (nodeAdrs z (index / 2 ^ z)))
    (leaf : Node prf) (auth : Vector (Node prf) height) (neighbour : ℕ → List UInt8)
    (hn : ∀ k (h : k < height), bytes auth[k] = neighbour k) :
    bytes (PerfectMerkleTree.climb nodeHash index leaf auth.toList) =
      SlhDsa.climb (seedBytes seed) x index neighbour (bytes leaf) height := by
  rw [climb_eq_climbTo _ _ _ _ leaf, Vector.length_toList]
  have key : ∀ k ≤ height, bytes (climbTo nodeHash index leaf auth.toList leaf k) =
      SlhDsa.climb (seedBytes seed) x index neighbour (bytes leaf) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hget : auth.toList.getD k leaf = auth[k] := by
        simp [List.getD_eq_getElem?_getD, show k < height by omega]
      have step : ∀ l r : (Node prf), bytes (nodeHash (k + 1) (index / 2 ^ (k + 1)) l r) =
          SlhDsa.short (seedBytes seed) { x with second := k + 1, third := index / 2 ^ (k + 1) }
            (bytes l ++ bytes r) := by
        intro l r
        rw [hhash, ← hadrs]
        refine (thash_eq seed _ (hdom (k + 1) hk) _).trans ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [climbTo, climbStep, hget, SlhDsa.climb, ← ih (by omega), ← hn k (by omega)]
      split <;> rw [step]
  exact key height (Nat.le_refl _)

/-! ## Digits -/

/-- A digit of a node. -/
theorem digits_eq (m : Node prf) (i : ℕ) (hi : i < 32) :
    (wotsMsgDigitsCore (model prf).core m).getD i 0 = SlhDsa.nibble (bytes m) i := by
  have h : wotsMsgDigitsCore (model prf).core m = base2b (bytes m) 4 32 := rfl
  rw [h, base2b_bigEndian _ _ _ (by rw [length_bytes]), length_bytes]
  unfold SlhDsa.nibble
  rw [toInt_eq, show (16 : ℕ) ^ (31 - i) = 2 ^ (8 * 16 - 4 * (i + 1)) by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; congr 1; omega]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The sum of what the digits leave. -/
theorem checksum_eq (m : Node prf) :
    WotsChecksum.wotsChecksumValue 16 (wotsMsgDigitsCore (model prf).core m) =
      SlhDsa.left (bytes m) 32 := by
  have hl : (wotsMsgDigitsCore (model prf).core m).length = 32 := wotsMsgDigitsCore_length _ _
  have key : ∀ n ≤ 32, (((wotsMsgDigitsCore (model prf).core m).take n).map
      fun d => 16 - 1 - d).sum = SlhDsa.left (bytes m) n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
        ih (by omega), SlhDsa.left, ← digits_eq m n (by omega)]
      simp [List.getD_eq_getElem?_getD, hl, show n < 32 by omega]
  have := key 32 (Nat.le_refl _)
  rwa [List.take_of_length_le (by omega)] at this

/-- All 35 digits. -/
theorem steps_eq (m : Node prf) (i : ℕ) (hi : i < 35) :
    chainStepsCore (model prf).core m i = SlhDsa.digit (bytes m) i := by
  have hl : (wotsMsgDigitsCore (model prf).core m).length = 32 := wotsMsgDigitsCore_length _ _
  have hc : WotsEncoding.checksumDigits set128s.params (wotsMsgDigitsCore (model prf).core m) =
      base2b (toByte (SlhDsa.left (bytes m) 32 * 2 ^ 4) 2) 4 3 := by
    rw [← checksum_eq, ← Nat.shiftLeft_eq]; rfl
  have bound : ∀ n, SlhDsa.left (bytes m) n ≤ 15 * n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [SlhDsa.left]; omega
  have hb := bound 32
  unfold chainStepsCore chainLengthsCore WotsEncoding.fullDigits SlhDsa.digit
  rw [hc, List.getD_eq_getElem?_getD]
  split
  · next h =>
    rw [List.getElem?_append_left (by omega), ← digits_eq m i h, List.getD_eq_getElem?_getD]
  · next h =>
    rw [List.getElem?_append_right (by omega), hl, base2b_bigEndian _ _ _ (by simp),
      toByte_length, toInt_toByte _ _ (by omega)]
    generalize SlhDsa.left (bytes m) 32 = c at hb
    obtain h | h | h : i = 32 ∨ i = 33 ∨ i = 34 := by omega
    all_goals subst h
    all_goals simp
    all_goals omega

/-- The key that chains lead to. -/
theorem wots_eq (seed : Seed prf) (a : Adrs) (ha : InDomain a) (index : ℕ) (hi : index < 2 ^ 32)
    (m : Node prf) (sig : WotsSig set128s.params (model prf).core) (ends : ℕ → List UInt8)
    (he : ∀ i (h : i < 35), bytes (sig[i]'h) = ends i) :
    bytes (wotsPkFromSig (model prf) sig m seed (wotsLeafAdrs a index)) =
      SlhDsa.chains (seedBytes seed) a.layer a.tree index ends (bytes m) := by
  rw [wotsPkFromSig_eq_tl]
  refine (thash_eq seed _ (ha.wotsLeaf hi).wotsPk _).trans ?_
  unfold SlhDsa.chains
  refine congrArg (SlhDsa.short (seedBytes seed) (address (wotsPkAdrs (wotsLeafAdrs a index)))) ?_
  rw [wotsPkFromSigTops_eq_ofFn, Vector.toList_ofFn, List.flatMap_def, List.flatMap_def,
    List.map_ofFn]
  refine congrArg List.flatten (List.ext_getElem (by simp; rfl) fun i h1 h2 => ?_)
  have hi' : i < 35 := by simpa using h2
  have hs := chainStepsCore_lt (model prf).core m i
  rw [show set128s.params.w = 16 from rfl] at hs
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [Function.comp_apply]
  refine (chain_eq_chain seed _ _ _ _ fun j hj => (ha.wotsLeaf hi).wotsChain (by omega) ?_).trans ?_
  · rw [show set128s.params.w = 16 from rfl] at hj; omega
  · rw [steps_eq m i hi', ← he i hi']
    rfl

/-! ## What the message chooses -/

/-- The parts of the digest are what the specification reads from `choices`. -/
structure Chooses (parts : DigestParts set128s.params) (choices : List UInt8) : Prop where
  /-- The digits for the 14 trees. -/
  md : parts.md.toList = choices.take 21
  /-- The tree of the lowest layer. -/
  tree : parts.idxTree.val = SlhDsa.lowest choices
  /-- Its leaf. -/
  leaf : parts.idxLeaf.val = SlhDsa.leaf choices 0

/-- They are, for the digest of 30 bytes. -/
theorem chooses (digest : Bytes 30) (choices : List UInt8)
    (h : digest.toList = choices.take 30) :
    Chooses (splitDigest set128s.params digest) choices where
  md := by
    refine (splitDigest_md_toList set128s.params digest).trans ?_
    refine (congrArg (List.take 21) h).trans ?_
    rw [List.take_take]; rfl
  tree := by
    refine (splitDigest_idxTree_val set128s.params digest).trans ?_
    unfold SlhDsa.lowest
    rw [toInt_eq]
    refine congrArg (fun l => SLHDSA.toInt l % 2 ^ 54) ?_
    refine (congrArg (fun l => List.take 7 (List.drop 21 l)) h).trans ?_
    simp [List.drop_take, List.take_take]
  leaf := by
    refine (splitDigest_idxLeaf_val set128s.params digest).trans ?_
    unfold SlhDsa.leaf
    rw [toInt_eq]
    refine congrArg (fun l => SLHDSA.toInt l % 512) ?_
    refine (congrArg (fun l => List.take 2 (List.drop 28 l)) h).trans ?_
    simp [List.drop_take, List.take_take]

variable {parts : DigestParts set128s.params} {choices : List UInt8}

/-- The leaf of a tree that signs the message. -/
theorem choice_eq (h : Chooses parts choices) (i : ℕ) (hi : i < 14) :
    i * 2 ^ 12 + forsIdx set128s.params parts.md.toList i = SlhDsa.choice choices i := by
  have hl : parts.md.toList.length = 21 := Vector.length_toList
  have hf : forsIdx set128s.params parts.md.toList i =
      (base2b parts.md.toList 12 14).getD i 0 := rfl
  rw [hf, base2b_bigEndian _ _ _ (by rw [hl]), hl, h.md]
  unfold SlhDsa.choice
  rw [toInt_eq, show (4096 : ℕ) ^ (13 - i) = 2 ^ (8 * 21 - 12 * (i + 1)) by
    rw [show (4096 : ℕ) = 2 ^ 12 from rfl, ← pow_mul]; congr 1; omega]
  simp [List.getD_eq_getElem?_getD, hi, Nat.mul_comm]

/-! ## The parts of a signature -/

/-- The nodes of a tree that signs the message. -/
def treeNodes (t : ForsTreeSigCore set128s.params (model prf).core) : List (Node prf) := t.sk :: t.auth.toList

/-- The nodes of a layer. -/
def layerNodes (s : XmssSigCore set128s.params (model prf).core) : List (Node prf) :=
  s.wots.toList ++ s.auth.toList

/-- The nodes of a signature, in the order in which they are written. -/
def nodes (sig : GeneralScheme.SignatureCore set128s (model prf).core) : List (Node prf) :=
  sig.randomness :: (sig.fors.toList.flatMap treeNodes ++ sig.hypertree.toList.flatMap layerNodes)

/-- A signature is the bytes of its nodes. -/
theorem encode_eq (sig : GeneralScheme.SignatureCore set128s (model prf).core) :
    encodeSignature set128s (hashes prf).codec sig = (nodes sig).flatMap bytes := by
  let node : (Node prf) ≃ Aeneas.Std.Array Aeneas.Std.U8 16#usize :=
    encodeBytes (n := set128s.params.n) (by rfl)
  have hnode : ∀ y : (Node prf), (node y).val = ofBytes (bytes y) := fun y => encodeBytes_val _ y
  have h := flatMap_signatureNodes (hashes prf).codec node hnode sig
  have hn : signatureNodes node sig = (nodes sig).map node := by
    simp only [signatureNodes, nodes, List.map_cons, List.map_append, List.map_flatMap]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
    refine congrArg (fun f => List.flatMap f _) (funext fun s => ?_)
    exact (List.map_append (f := node)).symm
  have h' := congrArg toBytes h
  rw [toBytes_ofBytes] at h'
  rw [← h', hn, List.flatMap_map]
  simp only [hnode]
  rw [← ofBytes_flatMap, toBytes_ofBytes]

/-- A part of a signature is a node. -/
theorem part_eq {signature : List UInt8} {l : List (Node prf)} (hs : signature = l.flatMap bytes)
    {i : ℕ} {y : Node prf} (h : l[i]? = some y) : SlhDsa.part signature i = bytes y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold SlhDsa.part
  rw [hs, Nat.mul_comm, drop_flatMap bytes 16 length_bytes l i hi,
    List.take_append_of_le_length (by rw [length_bytes]),
    List.take_of_length_le (by rw [length_bytes])]

/-- An entry of a list of blocks. -/
theorem getElem?_flatMap_blocks {α β : Type} (f : α → List β) (c : ℕ)
    (hc : ∀ x, (f x).length = c) (l : List α) (i r : ℕ) (hi : i < l.length) (hr : r < c) :
    (l.flatMap f)[i * c + r]? = (f l[i])[r]? := by
  rw [← List.getElem?_drop, drop_flatMap f c hc l i hi, List.getElem?_append_left (by rw [hc]; exact hr)]

/-- Entry `r` of tree `i` of the 14. -/
theorem nodes_fors (sig : GeneralScheme.SignatureCore set128s (model prf).core) (i r : ℕ) (hi : i < 14)
    (hr : r < 13) : (nodes sig)[1 + 13 * i + r]? = (treeNodes (sig.fors[i]'hi))[r]? := by
  have hc : ∀ t, (treeNodes (prf := prf) t).length = 13 := fun t => by
    rw [treeNodes, List.length_cons, Vector.length_toList]; rfl
  have hl : sig.fors.toList.length = 14 := Vector.length_toList
  rw [nodes, show 1 + 13 * i + r = (i * 13 + r) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by rw [length_flatMap _ 13 hc, hl]; omega),
    getElem?_flatMap_blocks _ 13 hc _ _ _ (by omega) hr, Vector.getElem_toList]
  rfl

/-- Entry `r` of layer `j`. -/
theorem nodes_layer (sig : GeneralScheme.SignatureCore set128s (model prf).core) (j r : ℕ) (hj : j < 7)
    (hr : r < 44) : (nodes sig)[183 + 44 * j + r]? = (layerNodes (sig.hypertree[j]'hj))[r]? := by
  have hc : ∀ t, (treeNodes (prf := prf) t).length = 13 := fun t => by
    rw [treeNodes, List.length_cons, Vector.length_toList]; rfl
  have hc' : ∀ s, (layerNodes (prf := prf) s).length = 44 := fun s => by
    rw [layerNodes, List.length_append, Vector.length_toList, Vector.length_toList]; rfl
  have hl : sig.fors.toList.length = 14 := Vector.length_toList
  have hl' : sig.hypertree.toList.length = 7 := Vector.length_toList
  rw [nodes, show 183 + 44 * j + r = (182 + (j * 44 + r)) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by rw [length_flatMap _ 13 hc, hl]; omega),
    length_flatMap _ 13 hc, hl, show 182 + (j * 44 + r) - 14 * 13 = j * 44 + r by omega,
    getElem?_flatMap_blocks _ 44 hc' _ _ _ (by omega) hr, Vector.getElem_toList]
  rfl

/-! ## The trees that sign the message -/

section Verify

variable {sig : GeneralScheme.SignatureCore set128s (model prf).core} {signature : List UInt8}

/-- The base address of the 14 trees is in the domain. -/
theorem inDomain_fors (parts : DigestParts set128s.params) : InDomain parts.forsAdrs :=
  inDomain_forsAdrs (by decide) (by decide) parts

/-- **The key of the 14 trees** (Algorithm 17). -/
theorem forest_eq (hs : signature = (nodes sig).flatMap bytes) (h : Chooses parts choices)
    (seed : Seed prf) :
    bytes (forsPkFromSig (model prf) sig.fors parts.md.toList seed parts.forsAdrs) =
      SlhDsa.forest (seedBytes seed) choices signature := by
  have hdom := inDomain_fors parts
  rw [forsPkFromSig_eq_tl]
  refine (thash_eq seed _ hdom.forsPk _).trans ?_
  unfold SlhDsa.forest
  have ha : address (forsPkAdrs parts.forsAdrs) =
      ⟨0, SlhDsa.lowest choices, 4, SlhDsa.leaf choices 0, 0, 0⟩ := by
    rw [← h.tree, ← h.leaf]; rfl
  rw [ha, Vector.toList_ofFn, List.flatMap_def, List.flatMap_def, List.map_ofFn]
  refine congrArg _ (congrArg List.flatten (List.ext_getElem (by simp; rfl) fun i h1 h2 => ?_))
  have hi : i < 14 := by simpa using h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [Function.comp_apply]
  have hc := choice_eq h i hi
  have hlt : SlhDsa.choice choices i < 2 ^ 32 := by
    unfold SlhDsa.choice
    have := Nat.mod_lt (_root_.LeanBoot.Spec.SlhDsa.toInt (choices.take 21) / 4096 ^ (13 - i))
      (show 0 < 4096 by decide)
    omega
  have hx : ∀ z t, address (forsNodeAdrs parts.forsAdrs z t) =
      ⟨0, SlhDsa.lowest choices, 3, SlhDsa.leaf choices 0, z, t⟩ := by
    intro z t; rw [← h.tree, ← h.leaf]; rfl
  have hsk : SlhDsa.part signature (1 + 13 * i) = bytes (sig.fors[i]'hi).sk :=
    part_eq hs ((nodes_fors sig i 0 hi (by omega)).trans rfl)
  have hleaf : bytes ((model prf).F seed (forsNodeAdrs parts.forsAdrs 0 (SlhDsa.choice choices i))
      (sig.fors[i]'hi).sk) = SlhDsa.short (seedBytes seed)
        ⟨0, SlhDsa.lowest choices, 3, SlhDsa.leaf choices 0, 0, SlhDsa.choice choices i⟩
        (SlhDsa.part signature (1 + 13 * i)) := by
    refine (thash_eq seed _ (hdom.forsNode (by decide) hlt) _).trans ?_
    rw [hx, List.flatMap_cons, List.flatMap_nil, List.append_nil, hsk]
  rw [show i * 2 ^ set128s.params.a + forsIdx set128s.params parts.md.toList i =
    SlhDsa.choice choices i from hc]
  unfold SlhDsa.rootOf
  dsimp only
  rw [← hleaf]
  refine climb_eq_climb seed (forsNodeHash (model prf) seed parts.forsAdrs)
    (forsNodeAdrs parts.forsAdrs) _ (forsNodeHash_eq_h (model prf) seed parts.forsAdrs) hx _ 12
    (fun z hz => hdom.forsNode (by omega) ((Nat.div_le_self _ _).trans_lt hlt)) _ _ _
    fun k hk => (part_eq hs ?_).symm
  rw [show 1 + 13 * i + 1 + k = 1 + 13 * i + (k + 1) by omega,
    nodes_fors sig i (k + 1) hi (by omega), treeNodes, List.getElem?_cons_succ,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hk), Vector.getElem_toList]
  rfl

/-! ## Layers -/

/-- **One layer** (Algorithm 11). -/
theorem layer_eq (hs : signature = (nodes sig).flatMap bytes) (seed : Seed prf)
    (pos : LayerPosition set128s) (hj : pos.layer.val < 7)
    (htree : pos.tree.val = SlhDsa.tree choices pos.layer.val)
    (hleaf : pos.leaf.val = SlhDsa.leaf choices pos.layer.val) (message : Node prf) :
    bytes (xmssPkFromSig (model prf) pos.leaf.val (sig.hypertree[pos.layer.val]'hj) message seed
        pos.toAdrs) =
      SlhDsa.layerRoot (seedBytes seed) choices signature pos.layer.val (bytes message) := by
  have hdom : InDomain pos.toAdrs := inDomain_toAdrs (by decide) (by decide) pos
  have hlt : pos.leaf.val < 2 ^ 32 := pos.leaf.isLt.trans (by decide)
  have hentry : ∀ r (hr : r < 44), ∀ y, (layerNodes (sig.hypertree[pos.layer.val]'hj))[r]? = some y →
      bytes y = SlhDsa.part signature (183 + 44 * pos.layer.val + r) := fun r hr y hy =>
    (part_eq hs ((nodes_layer sig _ r hj hr).trans hy)).symm
  rw [xmssPkFromSig_eq_climb]
  unfold SlhDsa.layerRoot
  rw [← hleaf, ← htree]
  have hwots : _ = SlhDsa.chains (seedBytes seed) pos.layer.val pos.tree.val pos.leaf.val
      (fun i => SlhDsa.part signature (183 + 44 * pos.layer.val + i)) (bytes message) :=
    wots_eq seed pos.toAdrs hdom pos.leaf.val hlt message
    (sig.hypertree[pos.layer.val]'hj).wots _ fun i hi => hentry i (by omega) _ (by
      rw [layerNodes, List.getElem?_append_left (by rw [Vector.length_toList]; exact hi),
        List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi), Vector.getElem_toList]
      rfl)
  rw [← hwots]
  refine climb_eq_climb seed (xmssNodeHash (model prf) seed pos.toAdrs) (xmssNodeAdrs pos.toAdrs)
    ⟨pos.layer.val, pos.tree.val, 2, 0, 0, 0⟩ (xmssNodeHash_eq_h (model prf) seed pos.toAdrs)
    (fun _ _ => rfl) _ 9
    (fun z hz => hdom.xmssNode (by omega) ((Nat.div_le_self _ _).trans_lt hlt)) _ _ _ fun k hk => ?_
  rw [show 183 + 44 * pos.layer.val + 35 + k = 183 + 44 * pos.layer.val + (35 + k) by omega]
  refine hentry (35 + k) (by omega) _ ?_
  have hl : (sig.hypertree[pos.layer.val]'hj).wots.toList.length = 35 := Vector.length_toList
  rw [layerNodes, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hk), Vector.getElem_toList]
  rfl

/-- The layers from a position on. -/
theorem recover_eq (hs : signature = (nodes sig).flatMap bytes) (seed : Seed prf) (n : ℕ) :
    ∀ (pos : LayerPosition set128s) (rem : pos.layer.val + (n + 1) = set128s.params.d)
      (message : Node prf) (s : Vector (XmssSig set128s.params (model prf).core) (n + 1)),
      s.toList = sig.hypertree.toList.drop pos.layer.val →
      pos.tree.val = SlhDsa.tree choices pos.layer.val →
      pos.leaf.val = SlhDsa.leaf choices pos.layer.val →
      bytes message = SlhDsa.top (seedBytes seed) choices signature pos.layer.val →
      bytes (GeneralHypertree.recoverFromPosition set128s (model prf) seed pos (n + 1) rem message s) =
        SlhDsa.top (seedBytes seed) choices signature 7 := by
  have hd : set128s.params.d = 7 := rfl
  have head : ∀ (n : ℕ) (pos : LayerPosition set128s) (hj : pos.layer.val < 7)
      (s : Vector (XmssSig set128s.params (model prf).core) (n + 1)),
      s.toList = sig.hypertree.toList.drop pos.layer.val →
      s.head = sig.hypertree[pos.layer.val]'hj := by
    intro n pos hj s h
    have h0 : s.toList[0]? = some s.head := by simp [Vector.head]
    rw [h, List.getElem?_drop, Nat.add_zero,
      List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hj),
      Vector.getElem_toList] at h0
    exact (Option.some.inj h0).symm
  induction n with
  | zero =>
    intro pos rem message s h htree hleaf hm
    have hj : pos.layer.val < 7 := by omega
    rw [GeneralHypertree.recoverFromPosition_one, head 0 pos hj s h,
      layer_eq hs seed pos hj htree hleaf, hm]
    rw [show (7 : ℕ) = pos.layer.val + 1 by omega]
    rfl
  | succ n ih =>
    intro pos rem message s h htree hleaf hm
    have hj : pos.layer.val < 7 := by omega
    rw [GeneralHypertree.recoverFromPosition_add_two, head (n + 1) pos hj s h]
    refine ih (pos.next (by omega)) _ _ _ ?_ ?_ ?_ ?_
    · rw [show (pos.next (by omega)).layer.val = pos.layer.val + 1 from rfl, ← List.drop_drop, ← h]
      simp [Vector.toList_cast, Vector.toList_extract]
    · change pos.tree.val / 2 ^ 9 = SlhDsa.tree choices (pos.layer.val + 1)
      rw [htree]
      unfold SlhDsa.tree
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      rfl
    · change pos.tree.val % 2 ^ 9 = SlhDsa.leaf choices (pos.layer.val + 1)
      rw [htree]
      rfl
    · rw [layer_eq hs seed pos hj htree hleaf, hm]
      rfl

/-- **The root that a signature leads to** (Algorithm 13). -/
theorem top_eq (hs : signature = (nodes sig).flatMap bytes) (h : Chooses parts choices)
    (seed : Seed prf) :
    bytes (GeneralHypertree.pkFromSig set128s (model prf)
        (forsPkFromSig (model prf) sig.fors parts.md.toList seed parts.forsAdrs) sig.hypertree seed
        parts) =
      SlhDsa.top (seedBytes seed) choices signature 7 := by
  rw [GeneralHypertree.pkFromSig_eq_recoverFromPosition]
  refine recover_eq hs seed 6 (LayerPosition.initial set128s parts) rfl _ sig.hypertree
    (by rfl) ?_ h.leaf (forest_eq hs h seed)
  refine h.tree.trans ?_
  change SlhDsa.lowest choices = SlhDsa.lowest choices / 2 ^ (9 * 0)
  simp

end Verify

/-! ## Verification -/

/-- `slh_verify_internal`, FIPS 205's Algorithm 20, on byte strings in VCVio's model of
SLH-DSA-SHA2-128s with the hash functions `B`. A key or signature of the wrong length is rejected. -/
def internalBytes (B : ByteHashes set128s.params) [DecidableEq B.prims.Y]
    (key message signature : List UInt8) : Bool :=
  match decodePublicKey B.codec key, SLHDSA.decodeSignature set128s B.codec signature with
  | .ok key, .ok signature => GeneralScheme.verifyInternal set128s B.prims message signature key
  | _, _ => false

/-- The same with the model's functions for any `PRF`. -/
abbrev modelVerifyInternal (prf : SecretFunction) (key message signature : List UInt8) : Bool :=
  internalBytes (hashes prf) key message signature

/-- `slh_verify` is `slh_verify_internal` of the message with its context before it. -/
theorem verifyBytes_eq_internal (B : ByteHashes set128s.params) [DecidableEq B.prims.Y]
    (key message signature context : List UInt8) (hc : context.length ≤ 255) :
    verifyBytes set128s B.prims B.codec key message signature context =
      internalBytes B key ([0, UInt8.ofNat context.length] ++ context ++ message) signature := by
  unfold verifyBytes internalBytes External.verifyPure
  rw [External.encodePureMessage_eq_ok _ _ hc]
  cases decodePublicKey B.codec key <;>
    cases SLHDSA.decodeSignature set128s B.codec signature <;> rfl

/-- A hash of the specification has 16 bytes. -/
theorem length_short (seed : List UInt8) (x : _root_.LeanBoot.Spec.SlhDsa.Address)
    (data : List UInt8) : (SlhDsa.short seed x data).length = 16 := by
  have h : ∀ s : LeanSha256.Spec.State, s.bytes.length = 32 := fun s => by
    simp [LeanSha256.Spec.State.bytes, LeanSha256.Spec.State.words]
  rw [SlhDsa.short, List.length_take, h]
  rfl

/-- The root that the specification compares has 16 bytes. -/
theorem length_top (seed choices signature : List UInt8) :
    (SlhDsa.top seed choices signature 7).length = 16 := by
  rw [SlhDsa.top, SlhDsa.layerRoot, SlhDsa.climb]
  exact length_short _ _ _

/-- Nodes are equal if their bytes are. -/
theorem bytes_inj {x y : Node prf} : bytes x = bytes y ↔ x = y :=
  ⟨fun h => Vector.toList_inj.mp h, congrArg bytes⟩

/-- **lean-boot's specification of a right signature is VCVio's model of FIPS 205's Algorithm 20**
for SLH-DSA-SHA2-128s, on every key, signature and message. -/
theorem leanBoot_verify_eq (key signature message : List UInt8) :
    _root_.LeanBoot.Spec.SlhDsa.verify key signature message =
      modelVerifyInternal prf key message signature := by
  unfold _root_.LeanBoot.Spec.SlhDsa.verify modelVerifyInternal internalBytes
  by_cases hs : signature.length = 7856
  · obtain ⟨sig, henc⟩ := exists_encodeSignature set128s (hashes prf) signature
      (hs.trans (show 7856 = set128s.params.signatureBytes by rfl))
    have hsig : SLHDSA.decodeSignature set128s (hashes prf).codec signature = .ok sig :=
      (SLHDSA.decodeSignature_eq_ok_iff _ _ _ _).2 henc
    have hnodes : signature = (nodes sig).flatMap bytes := henc.trans (encode_eq sig)
    simp only [hsig]
    by_cases hk : key.length = 32
    · obtain ⟨pk, hpk⟩ : ∃ pk : PublicKeyCore (model prf).core, key = encodePublicKey (hashes prf).codec pk := by
        obtain ⟨pk, hpk⟩ := (publicKeyCodec (hashes prf).codec).equiv.surjective
          ⟨key.toArray, by rw [List.size_toArray, hk]; rfl⟩
        exact ⟨pk, by simp [encodePublicKey, WireCodec.encode, hpk, Vector.toList]⟩
      have hkey : key = seedBytes pk.pkSeed ++ bytes pk.pkRoot :=
        hpk.trans (encodePublicKey_eq (hashes prf).codec pk)
      have hroot : key.drop 16 = bytes pk.pkRoot := by
        rw [hkey, List.drop_left' (length_seedBytes _)]
      have hseed : key.take 16 = seedBytes pk.pkSeed := by
        rw [hkey, List.take_left' (length_seedBytes _)]
      have hrandom : SlhDsa.part signature 0 =
          bytes sig.randomness := part_eq hnodes rfl
      have hdecode : decodePublicKey (hashes prf).codec key = .ok pk :=
        (decodePublicKey_eq_ok_iff _ _ _).2 hpk
      rw [hroot, hseed, hrandom]
      simp only [hdecode]
      rw [hkey]
      rw [GeneralScheme.verifyInternal_eq_decide]
      have h := chooses ((model prf).Hmsg sig.randomness pk.pkSeed pk.pkRoot message) _
        (hmsg_eq sig.randomness pk.pkSeed pk.pkRoot message)
      rw [← top_eq hnodes h pk.pkSeed]
      simp only [hs, true_and, bytes_inj]
    · rw [show decodePublicKey (hashes prf).codec key = _ from
        WireCodec.decode_eq_error_of_length_ne _ key hk]
      have hne : ¬ SlhDsa.top (key.take 16) (SlhDsa.chosen
          (SlhDsa.part signature 0) key message)
          signature 7 = key.drop 16 := by
        intro h
        have hl := congrArg List.length h
        rw [length_top, List.length_drop] at hl
        omega
      simp [hne]
  · rw [show SLHDSA.decodeSignature set128s (hashes prf).codec signature = _ from
      WireCodec.decode_eq_error_of_length_ne _ signature hs]
    simp only [hs, false_and, decide_false]
    split <;> simp_all

/-- **It is `slh_verify`, Algorithm 24, once the context is put before the message.** -/
theorem leanBoot_verify_message_eq (key signature message context : List UInt8)
    (hc : context.length ≤ 255) :
    _root_.LeanBoot.Spec.SlhDsa.verify key signature
        ([0, UInt8.ofNat context.length] ++ context ++ message) =
      modelVerify .SLHDSA_SHA2_128s key message signature context := by
  have e : hashes (sha2Hashes set128s.params).PRF = sha2Hashes set128s.params := rfl
  rw [leanBoot_verify_eq (prf := (sha2Hashes set128s.params).PRF), modelVerifyInternal, e]
  exact (verifyBytes_eq_internal _ key message signature context hc).symm

/-! ## The bound on forging a signature -/

/-- Keys and signatures of the random-oracle model as FIPS 205 writes them. -/
abbrev romCodec : CoreWireCodec set128s.params (sha2Core set128s) :=
  (sha2RomHashes set128s.params).codec

/-- **VCVio's random-oracle SLH-DSA-SHA2-128s**, signing with a fresh random value, for messages
signed in the context `ctx`, with keys and signatures as FIPS 205 writes them. Its hash functions
are oracles: SHA-256 for each layout of FIPS 205 § 11.2.1, a random function of whole messages. -/
noncomputable def romScheme (ctx : PureContext) :=
  Wire.scheme (sha2RomScheme set128s (fun _ => $ᵗ (sha2Core set128s).Y)
      ($ᵗ (sha2Core set128s).PkSeed)) ctx.encode
    (publicKeyCodec romCodec).canonicalEncoding (signatureCodec set128s romCodec).canonicalEncoding

/-- Verification of the internal algorithms on byte strings, for any hash functions. -/
theorem wire_verify_eq {E : Type} (B : ByteHashes set128s.params) [DecidableEq B.prims.Y]
    [SampleableType B.prims.SkSeed] [SampleableType B.prims.SkPrf]
    (optRand : PublicKeyCore B.prims.core → ProbComp B.prims.Y) (pkSeedDist : ProbComp B.prims.PkSeed)
    (encode : E → List UInt8) (key : List UInt8) (message : E) (signature : List UInt8) :
    (Wire.scheme (internalAlg set128s B.prims optRand pkSeedDist) encode
        (publicKeyCodec B.codec).canonicalEncoding
        (signatureCodec set128s B.codec).canonicalEncoding).verify key message signature =
      pure (internalBytes B key (encode message) signature) := by
  simp only [Wire.scheme, WireCodec.canonicalEncoding, internalAlg]
  unfold internalBytes decodePublicKey SLHDSA.decodeSignature
  cases (publicKeyCodec B.codec).decode key <;>
    cases (signatureCodec set128s B.codec).decode signature <;> rfl

/-- **The bound on forging a signature that lean-boot accepts.** With every oracle query of
`romScheme` answered by SHA-256, its verification is lean-boot's specification
`LeanBoot.Spec.SlhDsa.verify` of the message with the context before it, the input that lean-boot
checks. And for every adversary that makes at most `qh` queries to the oracle and `qs` to the
signer, VCVio bounds its chance of a strong forgery against `romScheme`.

The bound is in the random-oracle model: SHA-256 stands for a random function of whole messages,
which no theorem here shows that it is. It is a Merkle–Damgård hash, and the model hides its
length extension; the bound says nothing about attacks on its compression function. -/
theorem leanBoot_unforgeable (ctx : PureContext) (adv : StrongUnforgeableAdversary (romScheme ctx))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    (∀ key message signature,
      ((romScheme ctx).map (simulateQ' (unifFwdAnswerImpl sha2Answer))).verify key message
          signature =
        pure (_root_.LeanBoot.Spec.SlhDsa.verify key signature (ctx.encode message))) ∧
    strongUnforgeableAdvantage sha2Runtime adv ≤ sha2Bound set128s qh qs +
      3 / (256 ^ set128s.params.n : ℕ) := by
  refine ⟨fun key message signature => ?_, ?_⟩
  · rw [romScheme, Wire.map_scheme, sha2RomScheme_map_sha2Answer (by decide)]
    refine (@wire_verify_eq _ (sha2RomHashes set128s.params) (inferInstanceAs (DecidableEq (Bytes 16)))
      (inferInstanceAs (SampleableType (Bytes 16))) (inferInstanceAs (SampleableType (Bytes 16)))
      _ _ _ key message signature).trans ?_
    have e : hashes (sha2RomHashes set128s.params).PRF = sha2RomHashes set128s.params := rfl
    rw [leanBoot_verify_eq (prf := (sha2RomHashes set128s.params).PRF), modelVerifyInternal, e]
    congr 1
  · refine (Wire.strongUnforgeableAdvantage_le _ _ ctx.encode_injective _ _ adv).trans ?_
    exact (sha2StrongAdvantage_def (vp := set128s) _).symm.trans_le
      (sha2StrongAdvantage_le_sha2Bound_validatedParams .SLHDSA_SHA2_128s _
        (Wire.romQueryBound_reduce _ _ _ _ adv hadv))

end Bridge.SlhDsa.LeanBoot
