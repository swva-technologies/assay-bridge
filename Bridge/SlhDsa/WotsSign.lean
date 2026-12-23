module

public import Bridge.SlhDsa.Secret
public import Bridge.SlhDsa.Wots

/-!
# WOTS+ key generation and signing

`wots::wots_pkgen` is FIPS 205's `wots_pkGen` (Algorithm 6), and `wots::wots_sign` is `wots_sign`
(Algorithm 7).
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p} {R : Refines inst hs prims}

/-! ## Addresses -/

/-- `types::WOTS_PRF`. -/
theorem wots_prf_eq : types.WOTS_PRF = u32 AddrType.wotsPrf.toCode := by
  unfold types.WOTS_PRF; exact eq_u32 rfl

/-- `types::WOTS_PK`. -/
theorem wots_pk_eq : types.WOTS_PK = u32 AddrType.wotsPk.toCode := by
  unfold types.WOTS_PK; exact eq_u32 rfl

/-- The addresses of the secret values are in the domain. -/
theorem InDomain.wotsSk {a : SLHDSA.Adrs} (h : InDomain a) {i : ℕ} (hi : i < 2 ^ 32) :
    InDomain (wotsSkAdrs a i) :=
  ⟨wotsSkAdrs_isCanonical a i h.canonical (Adrs.fits_iff.2 (by omega)), h.layer, h.tree⟩

/-- The address for the secret values before the first chain is chosen. -/
def wotsPrfAdrs (a : SLHDSA.Adrs) : SLHDSA.Adrs :=
  (a.setTypeAndClear .wotsPrf).setKeyPairAddress a.getKeyPairAddress

/-- The address of the chains after `i` rounds of a loop over them. -/
def chainAdrsAt (a : SLHDSA.Adrs) (i : ℕ) : SLHDSA.Adrs :=
  if i = 0 then wotsHashAdrs a else wotsChainAdrs a (i - 1)

/-- The address of the secret values after `i` rounds of a loop over the chains. -/
def skAdrsAt (a : SLHDSA.Adrs) (i : ℕ) : SLHDSA.Adrs :=
  if i = 0 then wotsPrfAdrs a else wotsSkAdrs a (i - 1)

/-- Choosing chain `i` in the address of the chains. -/
theorem setChainAddress_chainAdrsAt (a : SLHDSA.Adrs) (i j : ℕ) :
    (chainAdrsAt a j).setChainAddress i = wotsChainAdrs a i := by
  by_cases h : j = 0 <;> simp [chainAdrsAt, h, wotsHashAdrs, wotsChainAdrs, Adrs.setChainAddress]

/-- Choosing chain `i` in the address of the secret values. -/
theorem setChainAddress_skAdrsAt (a : SLHDSA.Adrs) (i j : ℕ) :
    (skAdrsAt a j).setChainAddress i = wotsSkAdrs a i := by
  by_cases h : j = 0 <;> simp [skAdrsAt, h, wotsPrfAdrs, wotsSkAdrs, Adrs.setChainAddress]

/-- The address of the public key, from that of the chains. -/
theorem wotsPkAdrs_chainAdrsAt (a : SLHDSA.Adrs) (i : ℕ) :
    wotsPkAdrs (chainAdrsAt a i) = wotsPkAdrs a := by
  by_cases h : i = 0 <;>
    simp [chainAdrsAt, h, wotsHashAdrs, wotsChainAdrs, wotsPkAdrs, Adrs.setChainAddress,
      Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress]

/-! ## Key generation -/

/-- **`wots_pkgen` is FIPS 205's Algorithm 6.** -/
theorem wots_pkgen_eq (Q : RefinesSecret R) (hlen : LEN.val = p.len) (hL : p.len < 2 ^ 32)
    (hw : p.lgw = 4) (sk : prims.SkSeed) (sd : prims.PkSeed) (a : SLHDSA.Adrs)
    (ha : InDomain a) :
    wots.wots_pkgen inst hs (Q.skSeed sk).to_slice (R.seed sd).to_slice
        (encodeAdrs (wotsHashAdrs a)) =
      ok (R.node (wotsPkGen prims sk sd a)) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set tops := wotsPkGenTops prims sk sd a with htops
  have hw16 : p.w = 16 := by simp [Params.w, hw]
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
  have hlast : encodeNodes R.node hlen tops =
      filled LEN (tops.toList.map R.node) d p.len := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hlen]) hlen.symm, encodeNodes_val]
  have hloop : wots.wots_pkgen_loop inst ⟨0#u32, u32 p.len⟩ hs (Q.skSeed sk).to_slice
      (R.seed sd).to_slice (encodeAdrs (wotsHashAdrs a)) (Array.repeat LEN d)
      (encodeAdrs (wotsPrfAdrs a)) =
      ok (encodeAdrs (chainAdrsAt a p.len), encodeNodes R.node hlen tops) := by
    rw [hlast, ← filled_zero (tops.toList.map R.node) d, wots.wots_pkgen_loop, h0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 p.len⟩, encodeAdrs (chainAdrsAt a i),
      filled LEN (tops.toList.map R.node) d i, encodeAdrs (skAdrsAt a i)) :
      core.ops.range.Range Std.U32 × types.Adrs × Array (Array Std.U8 N) LEN × types.Adrs))
      p.len _ ?_ ?_
    · intro i hi
      have hv : (usz i).val = i := usz_val (by omega)
      have htop : (tops.toList.map R.node).getD i d = R.node (SLHDSA.chain prims sd
          (wotsChainAdrs a i) (prims.PRF sd sk (wotsSkAdrs a i)) 0 15) := by
        rw [htops, wotsPkGenTops_eq_ofFn, hw16]
        simp [List.getD_eq_getElem?_getD, hi]
      have hup := update_filled (n := LEN) (tops.toList.map R.node) d (usz i)
        (by rw [hv, hlen]; exact hi)
      rw [hv, htop] at hup
      simp only [wots.wots_pkgen_loop.body]
      rw [next_u32 hi hL]
      simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show i < 2 ^ 32 by omega),
        set_chain_address_eq, setChainAddress_skAdrsAt, setChainAddress_chainAdrsAt,
        Q.prf_eq _ _ _ (ha.wotsSk (show i < 2 ^ 32 by omega)), w_eq, h1,
        u32_sub_ok (show 16 < 2 ^ 32 by norm_num) (show 1 ≤ 16 by norm_num), h0]
      rw [chain_eq R sd _ _ _ _ (by omega) (fun j hj => ha.wotsChain (by omega) (by omega))]
      simp only [bind_ok]
      refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
      rfl
    · simp only [wots.wots_pkgen_loop.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]
  have hprf : ((wotsHashAdrs a).setTypeAndClear .wotsPrf).setKeyPairAddress
      (wotsHashAdrs a).getKeyPairAddress = wotsPrfAdrs a := rfl
  have hpk : ((chainAdrsAt a p.len).setTypeAndClear .wotsPk).setKeyPairAddress
      (chainAdrsAt a p.len).getKeyPairAddress = wotsPkAdrs a := wotsPkAdrs_chainAdrsAt a p.len
  simp only [wots.wots_pkgen, try_from_usize hlen hL, bind_ok, core.result.Result.unwrap,
    clone_adrs, wots_prf_eq, set_type_and_clear_eq, get_key_pair_address_eq,
    set_key_pair_address_eq, hprf, hloop, uncurry_apply_pair, wots_pk_eq, hpk,
    R.t_l_eq sd _ hlen _ ha.wotsPk, wotsPkGen_eq_tl, ← htops, ← hd]

/-! ## Signing -/

/-- A WOTS+ signature of the model as one of the code. -/
def encodeWots (node : prims.Y ≃ Array Std.U8 N) (hlen : LEN.val = p.len)
    (s : WotsSig p prims.core) : types.WotsSig LEN N := ⟨encodeNodes node hlen s⟩

/-- **`wots_sign` is FIPS 205's Algorithm 7.** -/
theorem wots_sign_eq (Q : RefinesSecret R) (hlen : LEN.val = p.len) (hN : N.val = p.n)
    (hn : p.n ≤ 32) (hw : p.lgw = 4) (hl2 : p.len2 = 3) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a) (m : prims.Y) :
    wots.wots_sign inst hs (R.node m).to_slice (Q.skSeed sk).to_slice (R.seed sd).to_slice
        (encodeAdrs (wotsHashAdrs a)) =
      ok (encodeWots R.node hlen (wotsSign prims m sk sd a)) := by
  have hNu : N = usz p.n := eq_usz hN
  obtain ⟨s₁, back₁, o₁, c, b, s₂, back₂, o₂, hmut, hb₁, hsum, hb, hfrom, hb₂, hmsg⟩ :=
    wots_digits_eq (LEN := LEN) hlen hn hw hl2 m (R.node m).to_slice (by simp [R.node_val])
  have hl1 : p.len1 = 2 * p.n := by simp only [Params.len1, hw]; omega
  have hle : p.len = 2 * p.n + 3 := by rw [Params.len, hl1, hl2]
  have hw16 : p.w = 16 := by simp [Params.w, hw]
  have hL : p.len < 2 ^ 32 := by omega
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set sig := wotsSign prims m sk sd a with hsig
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have hlast : encodeNodes R.node hlen sig = filled LEN (sig.toList.map R.node) d p.len := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hlen]) hlen.symm, encodeNodes_val]
  have hloop : wots.wots_sign_loop1 inst ⟨0#u32, u32 p.len⟩ hs (Q.skSeed sk).to_slice
      (R.seed sd).to_slice (encodeAdrs (wotsHashAdrs a)) (Array.repeat LEN d) (back₂ o₂)
      (encodeAdrs (wotsPrfAdrs a)) = ok (encodeNodes R.node hlen sig) := by
    rw [hlast, ← filled_zero (sig.toList.map R.node) d, wots.wots_sign_loop1, h0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 p.len⟩, encodeAdrs (chainAdrsAt a i),
      filled LEN (sig.toList.map R.node) d i, encodeAdrs (skAdrsAt a i)) :
      core.ops.range.Range Std.U32 × types.Adrs × Array (Array Std.U8 N) LEN × types.Adrs))
      p.len _ ?_ ?_
    · intro i hi
      have hv : (usz i).val = i := usz_val (by omega)
      have hstep := chainStepsCore_lt prims.core m i
      rw [hw16] at hstep
      have hg : (back₂ o₂).val.getD (usz i).val 0#u32 = u32 (chainStepsCore prims.core m i) := by
        rw [hmsg, hv, chainStepsCore]
        simp [List.getD_eq_getElem?_getD, hi]
      have htop : (sig.toList.map R.node).getD i d = R.node (SLHDSA.chain prims sd
          (wotsChainAdrs a i) (prims.PRF sd sk (wotsSkAdrs a i)) 0
            (chainStepsCore prims.core m i)) := by
        rw [hsig, wotsSign_eq_ofFn]
        simp [List.getD_eq_getElem?_getD, hi]
      have hup := update_filled (n := LEN) (sig.toList.map R.node) d (usz i)
        (by rw [hv, hlen]; exact hi)
      rw [hv, htop] at hup
      simp only [wots.wots_sign_loop1.body]
      rw [next_u32 hi hL]
      simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show i < 2 ^ 32 by omega),
        set_chain_address_eq, setChainAddress_skAdrsAt, setChainAddress_chainAdrsAt,
        Q.prf_eq _ _ _ (ha.wotsSk (show i < 2 ^ 32 by omega))]
      rw [index_eq _ _ 0#u32 (by rw [hv, hlen]; exact hi), hg]
      simp only [bind_ok, h0]
      rw [chain_eq R sd _ _ _ _ (by omega) (fun j hj => ha.wotsChain (by omega) (by omega))]
      simp only [bind_ok]
      refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
      rfl
    · simp only [wots.wots_sign_loop1.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]
  have hprf : ((wotsHashAdrs a).setTypeAndClear .wotsPrf).setKeyPairAddress
      (wotsHashAdrs a).getKeyPairAddress = wotsPrfAdrs a := rfl
  -- The run of the code.
  have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
  have h2' : (2#usize : Std.Usize) = usz 2 := eq_usz rfl
  have h7 : (7#u32 : Std.U32) = u32 (2 ^ 3 - 1) := eq_u32 rfl
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  have h2n : (2#usize * N : Result Std.Usize) = ok (usz (2 * p.n)) := by
    rw [h2', hNu, usz_mul_ok (by norm_num) (by omega) (by omega)]
  simp only [wots.wots_sign, try_from_usize hN (show p.n < 2 ^ 32 by omega), bind_ok,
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
  simp only [bind_ok, wots_prf_eq, set_type_and_clear_eq, get_key_pair_address_eq,
    set_key_pair_address_eq, hprf, try_from_usize hlen hL, ← hd, hloop, encodeWots]

end Bridge.SlhDsa
