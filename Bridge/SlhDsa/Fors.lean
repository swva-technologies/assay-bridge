module

public import Bridge.SlhDsa.Climb
public import Bridge.SlhDsa.Digits
public import Bridge.SlhDsa.Hash
public import HashSig.SLHDSA.ForsConformance

/-!
# FORS public keys from signatures

`fors::fors_pk_from_sig` is FIPS 205's `fors_pkFromSig` (Algorithm 17). The code takes the bits
that order the siblings from the index within a tree, the model from the index within the forest;
they agree below the height of a tree.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N A : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p}

/-! ## Addresses -/

/-- The address of a FORS node is in the domain. -/
theorem InDomain.forsNode {a : SLHDSA.Adrs} (h : InDomain a) {z t : ℕ} (hz : z < 2 ^ 32)
    (ht : t < 2 ^ 32) : InDomain (forsNodeAdrs a z t) :=
  ⟨ForsConformance.forsNodeAdrs_isCanonical a z t h.canonical (Adrs.fits_iff.2 (by omega))
    (Adrs.fits_iff.2 (by omega)), h.layer, h.tree⟩

/-- The address of a FORS public key is in the domain. -/
theorem InDomain.forsPk {a : SLHDSA.Adrs} (h : InDomain a) : InDomain (forsPkAdrs a) :=
  ⟨ForsConformance.forsPkAdrs_isCanonical a h.canonical, h.layer, h.tree⟩

/-- `types::FORS_ROOTS`. -/
theorem fors_roots_eq : types.FORS_ROOTS = u32 AddrType.forsRoots.toCode := by
  unfold types.FORS_ROOTS; exact eq_u32 rfl

/-! ## Signatures -/

/-- A FORS signature of the model as one of the code. -/
def encodeFors (node : prims.Y ≃ Array Std.U8 N) (hk : K.val = p.k) (ha : A.val = p.a)
    (s : ForsSigCore p prims.core) : types.ForsSig A K N where
  private_key_value := Array.from (s.toList.map fun t => node t.sk) (by simp [hk])
  auth := Array.from (s.toList.map fun t => ⟨encodeNodes node ha t.auth⟩) (by simp [hk])

/-- `Clone` for authentication paths. -/
@[simp] theorem clone_auth (s : types.Auth A N) :
    types.Auth.Insts.CoreCloneClone.clone s = ok s := by
  simp [types.Auth.Insts.CoreCloneClone.clone]

/-- Reading a mapped vector. -/
theorem index_map_vector {α β : Type} {m : ℕ} {X : Std.Usize} (v : Vector α m) (f : α → β)
    (h : (v.toList.map f).length = X.val) (i : Std.Usize) (hi : i.val < m) :
    Array.index_usize (Array.from (n := X) (v.toList.map f) h) i = ok (f v[i.val]) := by
  have hX : m = X.val := by simpa using h
  rw [index_eq _ _ (f v[i.val]) (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## One tree -/

/-- The inner loop of `fors_pk_from_sig` climbs from the leaf to the root of tree `i`. -/
theorem fors_climb_eq (R : Refines inst hs prims) (hA : A.val = p.a) (ha' : p.a ≤ 15)
    (hk : p.k ≤ 64) (sd : prims.PkSeed) (a : SLHDSA.Adrs) (ha : InDomain a)
    (indices : Array Std.U32 K) (i : ℕ) (hi : i < p.k) (hK : K.val = p.k) (f : ℕ)
    (hf : f < 2 ^ p.a) (hind : indices.val.getD i 0#u32 = u32 f) (leaf : prims.Y)
    (auth : Vector prims.Y p.a) :
    fors.fors_pk_from_sig_loop0_loop0 inst ⟨0#u32, u32 p.a⟩ hs (R.seed sd).to_slice
        (encodeAdrs (forsNodeAdrs a 0 (i * 2 ^ p.a + f))) indices (u32 i) (R.node leaf)
        ⟨encodeNodes R.node hA auth⟩ =
      ok (encodeAdrs (forsNodeAdrs a p.a ((i * 2 ^ p.a + f) / 2 ^ p.a)),
        R.node (PerfectMerkleTree.climb (forsNodeHash prims sd a) (i * 2 ^ p.a + f) leaf
          auth.toList)) := by
  rw [climb_eq_climbTo _ _ _ _ leaf, Vector.length_toList]
  have hpow : 2 ^ p.a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) ha'
  set idx := i * 2 ^ p.a + f with hidxdef
  have hidx : idx < 2 ^ 32 := by
    have : i * 2 ^ p.a ≤ 64 * 2 ^ 15 := Nat.mul_le_mul (by omega) hpow
    omega
  set c := climbTo (forsNodeHash prims sd a) idx leaf auth.toList leaf with hc
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
  have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
  have hstart : forsNodeAdrs a 0 idx = forsNodeAdrs a 0 (idx / 2 ^ 0) := by simp
  have hvi : (usz i).val = i := usz_val (by omega)
  have hindi : Array.index_usize indices (usz i) = ok (u32 f) := by
    rw [index_eq _ _ 0#u32 (by omega), hvi, hind]
  rw [fors.fors_pk_from_sig_loop0_loop0, h0, hstart]
  refine loop_of_states _ (fun k => ((⟨u32 k, u32 p.a⟩,
    encodeAdrs (forsNodeAdrs a k (idx / 2 ^ k)), R.node (c k)) :
    core.ops.range.Range Std.U32 × types.Adrs × Array Std.U8 N)) p.a _ ?_ ?_
  · intro k hk
    have hv : (usz k).val = k := usz_val (by omega)
    have hdiv : idx / 2 ^ k < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt hidx
    have hnext : idx / 2 ^ (k + 1) = idx / 2 ^ k / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hlow : f / 2 ^ k % 2 = idx / 2 ^ k % 2 := by
      have hsplit : 2 ^ p.a = 2 ^ k * (2 * 2 ^ (p.a - k - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have : idx = f + 2 ^ k * (2 * (i * 2 ^ (p.a - k - 1))) := by
        rw [hidxdef, hsplit]; ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    have hauth := index_encodeNodes R.node hA auth (usz k) (by omega)
    simp only [hv] at hauth
    have hcs : c (k + 1) = climbStep (forsNodeHash prims sd a) idx k (c k) auth[k] := by
      rw [hc, climbTo]
      simp [List.getD_eq_getElem?_getD, hk]
    have hget : ((forsNodeAdrs a k (idx / 2 ^ k)).setTreeHeight (k + 1)).getTreeIndex =
        idx / 2 ^ k := rfl
    have hset : ((forsNodeAdrs a k (idx / 2 ^ k)).setTreeHeight (k + 1)).setTreeIndex
        (idx / 2 ^ k / 2) = forsNodeAdrs a (k + 1) (idx / 2 ^ (k + 1)) := by
      rw [hnext]; rfl
    have hdom : InDomain (forsNodeAdrs a (k + 1) (idx / 2 ^ (k + 1))) :=
      ha.forsNode (by omega) ((Nat.div_le_self _ _).trans_lt hidx)
    simp only [fors.fors_pk_from_sig_loop0_loop0.body]
    rw [next_u32 hk (by omega)]
    simp only [bind_ok, uncurry_apply_pair, lift, h1, u32_add_ok (show k + 1 < 2 ^ 32 by omega),
      set_tree_height_eq,
      cast_u32 (show i < 2 ^ 32 by omega), hindi,
      u32_shr_ok (show f < 2 ^ 32 by omega) (show k < 32 by omega), get_tree_index_eq, hget]
    rw [← h1, u32_and_one, hlow]
    by_cases hbit : idx / 2 ^ k % 2 = 0
    · rw [ite_eq_left ((u32_eq_zero (by omega)).2 hbit), h2, u32_div hdiv (by norm_num)
        (by norm_num)]
      simp only [bind_ok, set_tree_index_eq, hset, cast_u32 (show k < 2 ^ 32 by omega), hauth,
        R.h_eq _ _ _ _ hdom, hcs, climbStep, hbit, ↓reduceIte, forsNodeHash_eq_h]
    · have hsub : (idx / 2 ^ k - 1) / 2 = idx / 2 ^ k / 2 := by omega
      rw [ite_eq_right (fun h => hbit ((u32_eq_zero (by omega)).1 h)), h1, h2,
        u32_sub_ok hdiv (by omega)]
      simp only [bind_ok]
      rw [u32_div (by omega) (by norm_num) (by norm_num)]
      simp only [bind_ok, set_tree_index_eq, hsub, hset, cast_u32 (show k < 2 ^ 32 by omega),
        hauth, R.h_eq _ _ _ _ hdom, hcs, climbStep, hbit, ↓reduceIte, forsNodeHash_eq_h]
  · simp only [fors.fors_pk_from_sig_loop0_loop0.body]
    rw [next_u32_done]
    simp only [bind_ok, uncurry_apply_pair]

/-! ## The public key -/

/-- The root of tree `i` that a signature leads to. -/
def forsRootFromSig (prims : Primitives p) (sig : ForsSigCore p prims.core) (md : List UInt8)
    (sd : prims.PkSeed) (a : SLHDSA.Adrs) (i : Fin p.k) : prims.Y :=
  PerfectMerkleTree.climb (forsNodeHash prims sd a) (i.val * 2 ^ p.a + forsIdx p md i.val)
    (prims.F sd (forsNodeAdrs a 0 (i.val * 2 ^ p.a + forsIdx p md i.val)) (sig[i.val]).sk)
    (sig[i.val]).auth.toList

/-- **`fors_pk_from_sig` is FIPS 205's Algorithm 17**, for an address of type `FORS_TREE` whose
last two words are zero. -/
theorem fors_pk_from_sig_eq (R : Refines inst hs prims) (hA : A.val = p.a) (hK : K.val = p.k)
    (ha0 : 0 < p.a) (ha' : p.a ≤ 15) (hk : p.k ≤ 64) (sd : prims.PkSeed) (a : SLHDSA.Adrs)
    (ha : InDomain a)
    (hat : (a.setTypeAndClear .forsTree).setKeyPairAddress a.getKeyPairAddress = a)
    (sig : ForsSigCore p prims.core) (md : Slice Std.U8)
    (hmd : md.val.length = p.digestBytes) :
    fors.fors_pk_from_sig inst hs (encodeFors R.node hK hA sig) md (R.seed sd).to_slice
        (encodeAdrs a) =
      ok ⟨R.node (forsPkFromSig prims sig (toBytes md.val) sd a)⟩ := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set roots : Vector prims.Y p.k :=
    Vector.ofFn (forsRootFromSig prims sig (toBytes md.val) sd a) with hroots
  have hpow : 2 ^ p.a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) ha'
  have hbits : p.k * p.a ≤ 64 * 15 := Nat.mul_le_mul hk ha'
  have hdb : p.digestBytes = (p.k * p.a + 7) / 8 := rfl
  -- The indices.
  obtain ⟨o, ho, hb⟩ := base_2b_eq md (by omega) p.a p.k ha0 (by omega)
    (Array.repeat K 0#u32).to_slice (by simp [hK]) (by omega) (by omega)
  have hol : o.val.length = K.val := by rw [ho]; simp [hK]
  let adrs : ℕ → SLHDSA.Adrs := fun j => if j = 0 then a else
    forsNodeAdrs a p.a (((j - 1) * 2 ^ p.a + forsIdx p (toBytes md.val) (j - 1)) / 2 ^ p.a)
  have hset : ∀ j t, ((adrs j).setTreeHeight 0).setTreeIndex t = forsNodeAdrs a 0 t := by
    intro j t
    by_cases h : j = 0
    · simp only [adrs, h, ↓reduceIte, forsNodeAdrs, hat]
    · simp only [adrs, h, ↓reduceIte]; rfl
  have hpk : (adrs p.k |>.setTypeAndClear .forsRoots).setKeyPairAddress
      (adrs p.k).getKeyPairAddress = forsPkAdrs a := by
    by_cases h : p.k = 0
    · simp only [adrs, h, ↓reduceIte]; rfl
    · simp only [adrs, h, ↓reduceIte]; rfl
  have hlast : encodeNodes R.node hK roots = filled K (roots.toList.map R.node) d p.k := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hK]) hK.symm, encodeNodes_val]
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  -- The loop over the trees.
  have hloop : ∀ ind : Array Std.U32 K, ind.val = o.val →
      fors.fors_pk_from_sig_loop0 inst ⟨0#u32, u32 p.k⟩ hs (encodeFors R.node hK hA sig)
        (R.seed sd).to_slice (u32 p.a) (encodeAdrs a) ind (Array.repeat K d) =
      ok (encodeAdrs (adrs p.k), encodeNodes R.node hK roots) := by
    intro ind hind
    rw [hlast, ← filled_zero (roots.toList.map R.node) d, fors.fors_pk_from_sig_loop0, h0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 p.k⟩, encodeAdrs (adrs i),
      filled K (roots.toList.map R.node) d i) :
      core.ops.range.Range Std.U32 × types.Adrs × Array (Array Std.U8 N) K)) p.k _ ?_ ?_
    · intro i hi
      have hv : (usz i).val = i := usz_val (by omega)
      have hf := forsIdx_lt p (toBytes md.val) i
      set f := forsIdx p (toBytes md.val) i with hfdef
      have hg : ind.val.getD i 0#u32 = u32 f := by
        rw [hind, ho, hfdef, forsIdx]
        simp [List.getD_eq_getElem?_getD, hi]
      have hgi : Array.index_usize ind (usz i) = ok (u32 f) := by
        rw [index_eq _ _ 0#u32 (by omega), hv, hg]
      have hidx : i * 2 ^ p.a + f < 2 ^ 32 := by
        have : i * 2 ^ p.a ≤ 64 * 2 ^ 15 := Nat.mul_le_mul (by omega) hpow
        omega
      have hsk : Array.index_usize (encodeFors R.node hK hA sig).private_key_value (usz i) =
          ok (R.node (sig[i]).sk) := by
        have := index_map_vector (X := K) sig (fun t => R.node t.sk) (by simp [hK]) (usz i)
          (by omega)
        simpa only [hv, encodeFors] using this
      have hau : Array.index_usize (encodeFors R.node hK hA sig).auth (usz i) =
          ok ⟨encodeNodes R.node hA (sig[i]).auth⟩ := by
        have := index_map_vector (X := K) sig
          (fun t => (⟨encodeNodes R.node hA t.auth⟩ : types.Auth A N)) (by simp [hK]) (usz i)
          (by omega)
        simpa only [hv, encodeFors] using this
      have hroot : (roots.toList.map R.node).getD i d =
          R.node (forsRootFromSig prims sig (toBytes md.val) sd a ⟨i, hi⟩) := by
        rw [hroots]
        simp [List.getD_eq_getElem?_getD, hi]
      have hup := update_filled (n := K) (roots.toList.map R.node) d (usz i)
        (by rw [hv, hK]; exact hi)
      rw [hv, hroot] at hup
      simp only [fors.fors_pk_from_sig_loop0.body]
      rw [next_u32 hi (by omega)]
      simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show i < 2 ^ 32 by omega), hsk,
        h0, set_tree_height_eq, u32_shl_ok _ (show p.a < 32 by omega), hgi, u32_add_ok hidx,
        set_tree_index_eq, hset, R.f_eq _ _ _ (ha.forsNode (show 0 < 2 ^ 32 by norm_num) hidx),
        hau, clone_auth]
      have hcl := fors_climb_eq R hA ha' hk sd a ha ind i hi hK f hf hg
        (prims.F sd (forsNodeAdrs a 0 (i * 2 ^ p.a + f)) (sig[i]).sk) (sig[i]).auth
      rw [h0] at hcl
      rw [hcl]
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
      rfl
    · simp only [fors.fors_pk_from_sig_loop0.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]
  simp only [fors.fors_pk_from_sig, try_from_usize hA (show p.a < 2 ^ 32 by omega),
    try_from_usize hK (show p.k < 2 ^ 32 by omega), bind_ok, core.result.Result.unwrap,
    clone_adrs, lift, Array.to_slice_mut, uncurry_apply_pair]
  rw [hb]
  simp only [bind_ok]
  rw [hloop _ (by simp [Array.from_slice, hol])]
  simp only [bind_ok, uncurry_apply_pair, fors_roots_eq, set_type_and_clear_eq,
    get_key_pair_address_eq, set_key_pair_address_eq, hpk, R.t_len_eq sd _ hK _ ha.forsPk,
    forsPkFromSig_eq_tl]
  rfl

end Bridge.SlhDsa
