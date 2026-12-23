module

public import Bridge.SlhDsa.Digits
public import Bridge.SlhDsa.Hash
public import HashSig.SLHDSA.Wots

/-!
# WOTS+ public keys from signatures

`wots::chain` is FIPS 205's `chain` (Algorithm 5), and `wots::wots_pk_from_sig` is
`wots_pkFromSig` (Algorithm 8), for every hash family that satisfies `Refines`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p}

/-! ## Chains -/

/-- **`chain` is FIPS 205's Algorithm 5.** -/
theorem chain_eq (R : Refines inst hs prims) (sd : prims.PkSeed) (a : SLHDSA.Adrs) (x : prims.Y)
    (i s : ℕ) (his : i + s < 2 ^ 32 - 1) (ha : ∀ j < i + s, InDomain (a.setHashAddress j)) :
    wots.chain inst hs (R.node x) (u32 i) (u32 s) (R.seed sd).to_slice (encodeAdrs a) =
      ok (R.node (SLHDSA.chain prims sd a x i s)) := by
  let adrs : ℕ → SLHDSA.Adrs := fun j => if j = 0 then a else a.setHashAddress (i + j - 1)
  have hset : ∀ j, (adrs j).setHashAddress (i + j) = a.setHashAddress (i + j) := by
    intro j
    by_cases h : j = 0 <;> simp [adrs, h, Adrs.setHashAddress]
  have hle : u32 (i + s) < core.num.U32.MAX := by
    change (u32 (i + s)).val < 2 ^ 32 - 1
    rwa [u32_val (by omega)]
  simp only [wots.chain, u32_add_ok (show i + s < 2 ^ 32 by omega), massert_of hle, clone_adrs,
    bind_ok, wots.chain_loop]
  refine loop_of_states _ (fun j => ((⟨u32 (i + j), u32 (i + s)⟩, encodeAdrs (adrs j),
    R.node (SLHDSA.chain prims sd a x i j)) :
    core.ops.range.Range Std.U32 × types.Adrs × Array Std.U8 N)) s _ ?_ ?_
  · intro j hj
    simp only [wots.chain_loop.body]
    rw [next_u32 (by omega) (show i + s < 2 ^ 32 by omega)]
    simp only [bind_ok, uncurry_apply_pair, set_hash_address_eq, lift, hset,
      R.f_eq _ _ _ (ha (i + j) (by omega)), chain_succ]
    rfl
  · simp only [wots.chain_loop.body]
    rw [next_u32_done]
    simp only [bind_ok, uncurry_apply_pair]

/-! ## Digits -/

/-- `LGW`. -/
theorem lgw_eq : LGW = u32 4 := by unfold LGW; exact eq_u32 rfl

/-- `LEN2`. -/
theorem len2_eq : LEN2 = u32 3 := by unfold LEN2; exact eq_u32 rfl

/-- `W`. -/
theorem w_eq : W = u32 16 := by unfold W; exact eq_u32 rfl

/-- The checksum loop adds the complements of the first digits. -/
theorem checksum_loop_eq (s : Slice Std.U32) (ds : List ℕ) (t : List Std.U32)
    (hs : s.val = ds.map u32 ++ t) (hd : ∀ d ∈ ds, d < 16) (hl : ds.length < 2 ^ 16) :
    wots.wots_pk_from_sig_loop0 ⟨⟨s, 0⟩, usz ds.length⟩ 0#u32 =
      ok (u32 (WotsChecksum.wotsChecksumValue 16 ds)) := by
  let c : ℕ → ℕ := fun i => ((ds.take i).map fun d => 16 - 1 - d).sum
  have hc : ∀ i < ds.length, c (i + 1) = c i + (15 - ds.getD i 0) := by
    intro i hi
    simp only [c, List.take_succ_eq_append_getElem hi]
    simp [List.getD_eq_getElem?_getD, hi]
  have hcb : ∀ i ≤ ds.length, c i ≤ 15 * i := by
    intro i
    induction i with
    | zero => intro _; simp [c]
    | succ i ih =>
      intro hi
      have := ih (by omega)
      rw [hc i hi]
      omega
  have hr : WotsChecksum.wotsChecksumValue 16 ds = c ds.length := by
    simp only [c, List.take_length]
    rfl
  rw [hr, wots.wots_pk_from_sig_loop0]
  refine loop_of_states _ (fun i => ((⟨⟨s, i⟩, usz (ds.length - i)⟩, u32 (c i)) :
    core.iter.adapters.take.Take (core.slice.iter.Iter Std.U32) × Std.U32)) ds.length _ ?_ ?_
  · intro i hi
    have h1 : ds.length - i = ds.length - (i + 1) + 1 := by omega
    have hg : s.val.getD i 0#u32 = u32 (ds.getD i 0) := by
      simp [hs, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    have hlt : ds.getD i 0 ≤ 15 := by
      have := hd ds[i] (List.getElem_mem hi)
      simp [List.getD_eq_getElem?_getD, hi]
      omega
    have h1' : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
    have hsum : c i + (16 - 1 - ds.getD i 0) < 2 ^ 32 := by
      have := hcb i (by omega)
      omega
    simp only [wots.wots_pk_from_sig_loop0.body]
    rw [h1, take_next s i _ 0#u32 (by rw [hs]; simp; omega) (by omega)]
    simp only [bind_ok, uncurry_apply_pair, w_eq, h1', 
      u32_sub_ok (show 16 < 2 ^ 32 by norm_num) (show 1 ≤ 16 by norm_num),
      U32.Insts.CoreOpsArithSubShared0U32U32.sub, hg,
      u32_sub_ok (show 16 - 1 < 2 ^ 32 by norm_num) hlt, u32_add_ok hsum, hc i hi]
  · simp only [wots.wots_pk_from_sig_loop0.body, Nat.sub_self]
    rw [take_next_done]
    simp only [bind_ok, uncurry_apply_pair]

/-- **The digits of a message and its checksum** (steps 1 to 7 of Algorithms 7 and 8), as
`wots_sign` and `wots_pk_from_sig` compute them: the results of their calls, in order. -/
theorem wots_digits_eq (hlen : LEN.val = p.len) (hn : p.n ≤ 32) (hw : p.lgw = 4)
    (hl2 : p.len2 = 3) (m : prims.Y) (ms : Slice Std.U8)
    (hms : toBytes ms.val = (prims.yToBytes m).toList) :
    ∃ (s₁ : Slice Std.U32) (back₁ : Slice Std.U32 → Array Std.U32 LEN) (o₁ : Slice Std.U32)
      (c : ℕ) (b : Array Std.U8 2#usize) (s₂ : Slice Std.U32)
      (back₂ : Slice Std.U32 → Array Std.U32 LEN) (o₂ : Slice Std.U32),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) (Array.repeat LEN 0#u32)
        { start := 0#usize, «end» := usz (2 * p.n) } = ok (s₁, back₁) ∧
      helpers.base_2b ms (u32 4) (u32 (2 * p.n)) s₁ = ok o₁ ∧
      wots.wots_pk_from_sig_loop0 ⟨⟨(back₁ o₁).to_slice, 0⟩, usz (2 * p.n)⟩ 0#u32 =
        ok (u32 c) ∧
      helpers.to_byte (u32 (c * 2 ^ 4)) (u32 2) = ok b ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32)) (back₁ o₁)
        { start := usz (2 * p.n) } = ok (s₂, back₂) ∧
      helpers.base_2b b.to_slice (u32 4) (u32 3) s₂ = ok o₂ ∧
      (back₂ o₂).val = (chainLengthsCore prims.core m).map u32 := by
  have hl1 : p.len1 = 2 * p.n := by simp only [Params.len1, hw]; omega
  have hle : p.len = 2 * p.n + 3 := by rw [Params.len, hl1, hl2]
  have hw16 : p.w = 16 := by simp [Params.w, hw]
  set ds := wotsMsgDigitsCore prims.core m with hds
  have hdl : ds.length = 2 * p.n := by rw [hds, wotsMsgDigitsCore_length, hl1]
  have hdlt : ∀ x ∈ ds, x < 16 := by
    intro x hx
    rw [← hw16]
    exact wotsMsgDigitsCore_mem_lt prims.core m x hx
  set c := WotsChecksum.wotsChecksumValue 16 ds with hcdef
  have hc : c ≤ 2 * p.n * 15 := WotsChecksum.wotsChecksumValue_le hdl hdlt
  have hcs : WotsEncoding.checksumDigits p ds = base2b (toByte (c * 2 ^ 4) 2) 4 3 := by
    simp only [WotsEncoding.checksumDigits, WotsEncoding.checksumBytes,
      WotsEncoding.shiftedChecksumValue, WotsEncoding.checksumShift,
      WotsEncoding.checksumByteLength, WotsEncoding.checksumBitLength, hw, hl2, hw16, ← hcdef,
      Nat.shiftLeft_eq]
  -- The digits of the message.
  set z : Array Std.U32 LEN := Array.repeat LEN 0#u32 with hz
  have hzl : z.val.length = 2 * p.n + 3 := by rw [← hle, ← hlen]; simp
  have h2N : (usz (2 * p.n)).val = 2 * p.n := usz_val (by omega)
  have hmut := array_index_mut_range z 0#usize (usz (2 * p.n)) (by simp) (by omega)
  have hmsl : ms.val.length = p.n := by
    have h := congrArg List.length hms
    simpa using h
  obtain ⟨o₁, ho₁, hb₁⟩ := base_2b_eq ms (by omega) 4 (2 * p.n)
    (by norm_num) (by norm_num)
    (Slice.from (z.val.slice (0#usize : Std.Usize).val (usz (2 * p.n)).val) (by scalar_tac))
    (by simp [List.slice, h2N]; omega) (by omega) (by omega)
  have ho₁' : o₁.val = ds.map u32 := by
    rw [ho₁, hms, hds, wotsMsgDigitsCore, hl1, hw]
  set msg₁ : Array Std.U32 LEN := Array.from (z.val.setSlice! (0#usize : Std.Usize).val o₁.val)
    (by simp) with hmsg₁
  have hmsg₁v : msg₁.val = ds.map u32 ++ z.val.drop (2 * p.n) := by
    have := setSlice!_append [] z.val o₁.val (by rw [ho₁']; simp [hdl]; omega)
    simp only [hmsg₁, Array.from_val]
    simpa [ho₁', hdl] using this
  have hsum := checksum_loop_eq msg₁.to_slice ds _
    ((Array.val_to_slice _).trans hmsg₁v) hdlt (by omega)
  rw [hdl, ← hcdef] at hsum
  -- The digits of the checksum.
  obtain ⟨b, hbv, hb⟩ := to_byte_two_eq (c * 2 ^ 4) (by omega)
  obtain ⟨s₄, hs₄, hfrom⟩ := array_index_mut_from msg₁ (usz (2 * p.n)) (by omega)
  have hs₄l : s₄.val.length = 3 := by
    rw [hs₄, h2N, hmsg₁v]; simp [hdl]; omega
  obtain ⟨o₂, ho₂, hb₂⟩ := base_2b_eq b.to_slice (by simp) 4 3 (by norm_num) (by norm_num)
    s₄ hs₄l (by norm_num) (by simp)
  have ho₂' : o₂.val = (WotsEncoding.checksumDigits p ds).map u32 := by
    rw [ho₂, hcs]; simp [hbv]
  set msg₂ : Array Std.U32 LEN := Array.from (msg₁.val.setSlice! (usz (2 * p.n)).val o₂.val)
    (by simp) with hmsg₂
  have hmsg₂v : msg₂.val = (chainLengthsCore prims.core m).map u32 := by
    have h3 : o₂.val.length = 3 := by rw [ho₂']; simp [hl2]
    have := setSlice!_append (ds.map u32) (z.val.drop (2 * p.n)) o₂.val (by
      rw [h3]; simp; omega)
    simp only [hmsg₂, Array.from_val, h2N, hmsg₁v]
    rw [List.length_map, hdl] at this
    rw [this, h3, ho₂', List.drop_eq_nil_of_le (by simp; omega)]
    simp [chainLengthsCore, WotsEncoding.fullDigits, hds]
  exact ⟨_, _, o₁, c, b, s₄, _, o₂, hmut, hb₁, hsum, hb, hfrom, hb₂, hmsg₂v⟩

/-! ## Addresses -/

/-- The address with which `wots_pk_from_sig` is called: type `WOTS_HASH`, the key pair of `a`. -/
def wotsHashAdrs (a : SLHDSA.Adrs) : SLHDSA.Adrs :=
  (a.setTypeAndClear .wotsHash).setKeyPairAddress a.getKeyPairAddress

/-- The addresses of the chains are in the domain. -/
theorem InDomain.wotsChain {a : SLHDSA.Adrs} (h : InDomain a) {i j : ℕ} (hi : i < 2 ^ 32)
    (hj : j < 2 ^ 32) : InDomain ((wotsChainAdrs a i).setHashAddress j) :=
  ⟨wotsChainHashAdrs_isCanonical a i j h.canonical (Adrs.fits_iff.2 (by omega))
    (Adrs.fits_iff.2 (by omega)), h.layer, h.tree⟩

/-- The address of the public key is in the domain. -/
theorem InDomain.wotsPk {a : SLHDSA.Adrs} (h : InDomain a) : InDomain (wotsPkAdrs a) :=
  ⟨wotsPkAdrs_isCanonical a h.canonical, h.layer, h.tree⟩

/-! ## The public key -/

/-- `wots_pk_from_sig`'s second loop computes the ends of the chains. -/
theorem wots_tops_eq (R : Refines inst hs prims) (hlen : LEN.val = p.len) (hL : p.len < 2 ^ 32)
    (hw : p.lgw = 4) (sd : prims.PkSeed) (a : SLHDSA.Adrs) (ha : InDomain a) (m : prims.Y)
    (sig : WotsSig p prims.core) (msg : Array Std.U32 LEN)
    (hmsg : msg.val = (chainLengthsCore prims.core m).map u32) :
    ∃ a' : SLHDSA.Adrs, wotsPkAdrs a' = wotsPkAdrs a ∧
      wots.wots_pk_from_sig_loop1 inst ⟨0#usize, LEN⟩ hs ⟨encodeNodes R.node hlen sig⟩
        (R.seed sd).to_slice (encodeAdrs (wotsHashAdrs a))
        (Array.repeat LEN (Array.repeat N 0#u8)) msg =
      ok (encodeAdrs a', encodeNodes R.node hlen (wotsPkFromSigTops prims sig m sd a)) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8
  set tops := wotsPkFromSigTops prims sig m sd a with htops
  have hw16 : p.w = 16 := by simp [Params.w, hw]
  let adrs : ℕ → SLHDSA.Adrs := fun j => if j = 0 then wotsHashAdrs a else wotsChainAdrs a (j - 1)
  have hset : ∀ j, (adrs j).setChainAddress j = wotsChainAdrs a j := by
    intro j
    by_cases h : j = 0 <;> simp [adrs, h, wotsHashAdrs, wotsChainAdrs, Adrs.setChainAddress]
  refine ⟨adrs p.len, ?_, ?_⟩
  · by_cases h : p.len = 0 <;>
      simp [adrs, h, wotsHashAdrs, wotsChainAdrs, wotsPkAdrs, Adrs.setChainAddress,
        Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress]
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  have hlast : encodeNodes R.node hlen tops =
      filled LEN (tops.toList.map R.node) d p.len := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hlen]) hlen.symm, encodeNodes_val]
  rw [hlast, ← filled_zero (tops.toList.map R.node) d, wots.wots_pk_from_sig_loop1, h0]
  refine loop_of_states _ (fun i => ((⟨usz i, LEN⟩, encodeAdrs (adrs i),
    filled LEN (tops.toList.map R.node) d i) :
    core.ops.range.Range Std.Usize × types.Adrs × Array (Array Std.U8 N) LEN)) p.len _ ?_ ?_
  · intro i hi
    have hv : (usz i).val = i := usz_val (by omega)
    have hstep := chainStepsCore_lt prims.core m i
    rw [hw16] at hstep
    have hg : msg.val.getD (usz i).val 0#u32 = u32 (chainStepsCore prims.core m i) := by
      rw [hmsg, hv, chainStepsCore]
      simp [List.getD_eq_getElem?_getD, hi]
    have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
    have hsig := index_encodeNodes R.node hlen sig (usz i) (by omega)
    simp only [hv] at hsig
    have htop : (tops.toList.map R.node).getD i d = R.node (SLHDSA.chain prims sd
        (wotsChainAdrs a i) sig[i] (chainStepsCore prims.core m i)
        (15 - chainStepsCore prims.core m i)) := by
      rw [htops, wotsPkFromSigTops_eq_ofFn, hw16]
      simp [List.getD_eq_getElem?_getD, hi]
    have hup := update_filled (n := LEN) (tops.toList.map R.node) d (usz i)
      (by rw [hv, hlen]; exact hi)
    rw [hv, htop] at hup
    simp only [wots.wots_pk_from_sig_loop1.body]
    rw [next_usz_param hlen hi hL]
    simp only [bind_ok, uncurry_apply_pair, lift, cast_usz (show i < 2 ^ 32 by omega),
      set_chain_address_eq, hset, hsig]
    rw [index_eq _ _ 0#u32 (by rw [hv, hlen]; exact hi), hg]
    simp only [bind_ok, w_eq, h1,
      u32_sub_ok (show 16 < 2 ^ 32 by norm_num) (show 1 ≤ 16 by norm_num),
      u32_sub_ok (show 16 - 1 < 2 ^ 32 by norm_num) (show chainStepsCore prims.core m i ≤ 16 - 1 by omega)]
    rw [chain_eq R sd _ _ _ _ (by omega) (fun j hj => ha.wotsChain (by omega) (by omega))]
    simp only [bind_ok]
    refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
    rfl
  · simp only [wots.wots_pk_from_sig_loop1.body]
    rw [next_usz_param_done hlen]
    simp only [bind_ok, uncurry_apply_pair]

/-- **`wots_pk_from_sig` is FIPS 205's Algorithm 8.** -/
theorem wots_pk_from_sig_eq (R : Refines inst hs prims) (hlen : LEN.val = p.len)
    (hN : N.val = p.n) (hn : p.n ≤ 32) (hw : p.lgw = 4) (hl2 : p.len2 = 3) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a) (m : prims.Y) (sig : WotsSig p prims.core) :
    wots.wots_pk_from_sig inst hs ⟨encodeNodes R.node hlen sig⟩ (R.node m).to_slice
        (R.seed sd).to_slice (encodeAdrs (wotsHashAdrs a)) =
      ok (R.node (wotsPkFromSig prims sig m sd a)) := by
  have hNu : N = usz p.n := eq_usz hN
  obtain ⟨s₁, back₁, o₁, c, b, s₂, back₂, o₂, hmut, hb₁, hsum, hb, hfrom, hb₂, hmsg⟩ :=
    wots_digits_eq (LEN := LEN) hlen hn hw hl2 m (R.node m).to_slice (by simp [R.node_val])
  have hl1 : p.len1 = 2 * p.n := by simp only [Params.len1, hw]; omega
  have hle : p.len = 2 * p.n + 3 := by rw [Params.len, hl1, hl2]
  obtain ⟨a', ha', hloop⟩ := wots_tops_eq R hlen (by omega) hw sd a ha m sig (back₂ o₂) hmsg
  -- The run of the code.
  have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
  have h2' : (2#usize : Std.Usize) = usz 2 := eq_usz rfl
  have h7 : (7#u32 : Std.U32) = u32 (2 ^ 3 - 1) := eq_u32 rfl
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  have h2n : (2#usize * N : Result Std.Usize) = ok (usz (2 * p.n)) := by
    rw [h2', hNu, usz_mul_ok (by norm_num) (by omega) (by omega)]
  have hpk : (1#u32 : Std.U32) = u32 AddrType.wotsPk.toCode := eq_u32 rfl
  have hpk' : types.WOTS_PK = u32 AddrType.wotsPk.toCode := by unfold types.WOTS_PK; exact hpk
  simp only [wots.wots_pk_from_sig, try_from_usize hN (show p.n < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap, clone_adrs, lift, h2,
    u32_mul_ok (show 2 < 2 ^ 32 by norm_num) (show p.n < 2 ^ 32 by omega)
      (show 2 * p.n < 2 ^ 32 by omega), h2n]
  rw [hmut]
  simp only [bind_ok, uncurry_apply_pair, lgw_eq, len2_eq]
  rw [hb₁]
  simp only [bind_ok, core.slice.Slice.iter]
  refine (bind_ok _ _).trans ?_
  refine (congrArg (· >>= _) hsum).trans ((bind_ok _ _).trans ?_)
  simp only [u32_and_mask _ (show 3 ≤ 32 by norm_num), h8,
    u32_mul_ok (show 3 < 2 ^ 32 by norm_num) (show 4 < 2 ^ 32 by norm_num)
      (show 3 * 4 < 2 ^ 32 by norm_num), h7,
    u32_sub_ok (show 8 < 2 ^ 32 by norm_num) (show 3 * 4 % 2 ^ 3 ≤ 8 by norm_num),
    u32_div_ceil (show 3 * 4 < 2 ^ 32 by norm_num) (show 8 < 2 ^ 32 by norm_num) (by norm_num),
    bind_ok, u32_shl_ok _ (show (8 - 3 * 4 % 2 ^ 3) % 2 ^ 3 < 32 by norm_num)]
  refine (congrArg (· >>= _) hb).trans ((bind_ok _ _).trans ?_)
  rw [hfrom]
  simp only [bind_ok, uncurry_apply_pair]
  rw [hb₂]
  simp only [bind_ok]
  refine (congrArg (· >>= _) hloop).trans ((bind_ok _ _).trans ?_)
  simp only [uncurry_apply_pair, hpk', set_type_and_clear_eq, bind_ok, get_key_pair_address_eq,
    set_key_pair_address_eq]
  have hpka : (a'.setTypeAndClear .wotsPk).setKeyPairAddress a'.getKeyPairAddress =
      wotsPkAdrs a := ha'
  rw [hpka, R.t_l_eq sd _ hlen _ ha.wotsPk, ← wotsPkFromSig_eq_tl]
  exact bind_ok _ _

end Bridge.SlhDsa
