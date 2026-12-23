module

public import Bridge.SlhDsa.AuthPath
public import Bridge.SlhDsa.Fors
public import Bridge.SlhDsa.Secret

/-!
# FORS trees and signatures

`fors::fors_node` is FIPS 205's `fors_node` (Algorithm 15), and `fors::fors_sign` is `fors_sign`
(Algorithm 16). Both return a Rust `Result`; the error value never occurs.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

variable {T : Type} {K LEN M N A : Std.Usize} {inst : hashers.Hashers T K LEN M N} {hs : T}
  {p : Params} {prims : Primitives p} {R : Refines inst hs prims}

/-! ## Addresses -/

/-- `types::FORS_PRF`. -/
theorem fors_prf_eq : types.FORS_PRF = u32 AddrType.forsPrf.toCode := by
  unfold types.FORS_PRF; exact eq_u32 rfl

/-- The addresses of the secret values are in the domain. -/
theorem InDomain.forsSk {a : SLHDSA.Adrs} (h : InDomain a) {t : ℕ} (ht : t < 2 ^ 32) :
    InDomain (forsSkAdrs a t) :=
  ⟨ForsConformance.forsSkAdrs_isCanonical a t h.canonical (Adrs.fits_iff.2 (by omega)), h.layer,
    h.tree⟩

/-! ## Nodes -/

/-- `scrub_hash_stack` has no effect on the values. -/
theorem scrub_hash_stack_eq : hashers.scrub_hash_stack = ok () := by
  obtain ⟨l, hl, -⟩ := exists_ok_of_spec (List.mapM_with_length_spec (post := fun _ _ => True)
    (f := (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize)
    (l := (Array.repeat 256#usize 0#u64).val) fun _ _ => (WP.spec_ok 0#u64).2 trivial)
  simp only [hashers.scrub_hash_stack, Array.Insts.ZeroizeZeroize.zeroize]
  rw [hl]
  simp only [bind_ok, core.hint.black_box]

/-- **`fors_sk_gen` is FIPS 205's Algorithm 14.** -/
theorem fors_sk_gen_eq (Q : RefinesSecret R) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a) (t : ℕ) (ht : t < 2 ^ 32) :
    fors.fors_sk_gen inst hs (Q.skSeed sk).to_slice (R.seed sd).to_slice (encodeAdrs a) (u32 t) =
      ok (R.node (forsSkGenCore prims.core sk sd a t)) := by
  have hadr : ((a.setTypeAndClear .forsPrf).setKeyPairAddress a.getKeyPairAddress).setTreeIndex t =
    forsSkAdrs a t := rfl
  simp only [fors.fors_sk_gen, clone_adrs, bind_ok, fors_prf_eq, set_type_and_clear_eq,
    get_key_pair_address_eq, set_key_pair_address_eq, set_tree_index_eq, hadr,
    Q.prf_eq _ _ _ (ha.forsSk ht)]
  rfl

/-- The model's node of a FORS tree at height `z` and index `t`. -/
def forsNode (prims : Primitives p) (sk : prims.SkSeed) (sd : prims.PkSeed) (a : SLHDSA.Adrs)
    (z t : ℕ) : prims.Y :=
  PerfectMerkleTree.merkleRoot (forsLeaf prims sk sd a) (forsNodeHash prims sd a) z t

/-- **`fors_node` is FIPS 205's Algorithm 15**, for an address of type `FORS_TREE` whose last two
words are zero, and a node whose leaves have 32-bit indices. -/
theorem fors_node_eq (A : Std.Usize) (Q : RefinesSecret R) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a)
    (hat : (a.setTypeAndClear .forsTree).setKeyPairAddress a.getKeyPairAddress = a)
    (z : ℕ) (hz : z ≤ 32) :
    ∀ t, (t + 1) * 2 ^ z ≤ 2 ^ 32 →
      fors.fors_node A inst hs (Q.skSeed sk).to_slice (u32 t) (u32 z) (R.seed sd).to_slice
          (encodeAdrs a) =
        ok (.Ok (R.node (forsNode prims sk sd a z t))) := by
  have hadr : ∀ z t, (a.setTreeHeight z).setTreeIndex t = forsNodeAdrs a z t := by
    intro z t
    simp only [forsNodeAdrs, hat]
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  induction z with
  | zero =>
    intro t ht
    have ht32 : t < 2 ^ 32 := by omega
    have hfull : ∀ x : Array Std.U8 N, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x () = ok x.to_slice := fun _ => rfl
    rw [fors.fors_node]
    simp only [clone_adrs, bind_ok]
    rw [ite_eq_left ((u32_eq_zero (by norm_num)).2 rfl)]
    simp only [fors_sk_gen_eq Q sk sd a ha t ht32, bind_ok, zeroize.Zeroizing.new, h0,
      set_tree_height_eq, set_tree_index_eq, hadr,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, hfull, scrub_hash_stack_eq]
    refine (bind_ok _ _).trans ((bind_ok _ _).trans ?_)
    simp only [R.f_eq _ _ _ (ha.forsNode (show 0 < 2 ^ 32 by norm_num) ht32), bind_ok]
    rw [forsNode, PerfectMerkleTree.merkleRoot_zero, forsLeaf_eq_f]
  | succ z ih =>
    intro t ht
    have hpos : 0 < 2 ^ z := by positivity
    have hle : (2 * t + 1 + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [pow_succ] at ht; nlinarith
    have hle' : (2 * t + 1) * 2 ^ z ≤ 2 ^ 32 := by nlinarith
    have ht2 : 2 * t + 1 + 1 ≤ 2 ^ 32 := (Nat.le_mul_of_pos_right _ hpos).trans hle
    have ht32 : t < 2 ^ 32 := by omega
    have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
    have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
    rw [fors.fors_node]
    simp only [clone_adrs, bind_ok]
    rw [ite_eq_right (fun h => by
      have := (u32_eq_zero (show z + 1 < 2 ^ 32 by omega)).1 h
      omega)]
    simp only [lift, bind_ok, h1, h2, u32_mul_ok (show 2 < 2 ^ 32 by norm_num) ht32
        (show 2 * t < 2 ^ 32 by omega), u32_add_ok (show 2 * t + 1 < 2 ^ 32 by omega),
      u32_sub_ok (show z + 1 < 2 ^ 32 by omega) (show 1 ≤ z + 1 by omega),
      Nat.add_sub_cancel, ih (by omega) (2 * t) hle', ih (by omega) (2 * t + 1) hle,
      core.result.Result.Insts.CoreOpsTry.branch,
      set_tree_height_eq, set_tree_index_eq, hadr,
      R.h_eq _ _ _ _ (ha.forsNode (show z + 1 < 2 ^ 32 by omega) ht32)]
    simp only [forsNode, PerfectMerkleTree.merkleRoot_succ, forsNodeHash_eq_h]

/-! ## Signatures -/

/-- The bounds that a leaf of the forest satisfies. -/
theorem fors_leaf_lt {i f a : ℕ} (ha : a ≤ 15) (hi : i < 64) (hf : f < 2 ^ a) :
    (i * 2 ^ a + f) < 2 ^ 31 := by
  have hpow : 2 ^ a ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) ha
  have : i * 2 ^ a ≤ 63 * 2 ^ 15 := Nat.mul_le_mul (by omega) hpow
  omega

/-- **`fors_auth_path` computes the authentication path** of leaf `f` of tree `i`. -/
theorem fors_auth_path_eq (Q : RefinesSecret R) (hA : A.val = p.a) (ha' : p.a ≤ 15)
    (sk : prims.SkSeed) (sd : prims.PkSeed) (a : SLHDSA.Adrs) (ha : InDomain a)
    (hat : (a.setTypeAndClear .forsTree).setKeyPairAddress a.getKeyPairAddress = a)
    (i f : ℕ) (hi : i < 64) (hf : f < 2 ^ p.a) :
    fors.fors_auth_path inst hs (Q.skSeed sk).to_slice (u32 i) (u32 f) (R.seed sd).to_slice
        (encodeAdrs a) ⟨Array.repeat A (Array.repeat N 0#u8)⟩ =
      ok (.Ok (), ⟨encodeNodes R.node hA (PerfectMerkleTree.intrinsicAuthPath
        (forsLeaf prims sk sd a) (forsNodeHash prims sd a) (i * 2 ^ p.a + f) p.a)⟩) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set auth := PerfectMerkleTree.intrinsicAuthPath (forsLeaf prims sk sd a)
    (forsNodeHash prims sd a) (i * 2 ^ p.a + f) p.a with hauth
  have hleaf := fors_leaf_lt ha' hi hf
  have hf32 : f < 2 ^ 32 := by omega
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have hlast : encodeNodes R.node hA auth = filled A (auth.toList.map R.node) d p.a := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [hA]) hA.symm, encodeNodes_val]
  simp only [fors.fors_auth_path, try_from_usize hA (show p.a < 2 ^ 32 by omega), bind_ok,
    core.result.Result.unwrap]
  rw [hlast, ← filled_zero (auth.toList.map R.node) d, fors.fors_auth_path_loop, h0]
  refine loop_of_states _ (fun j => ((⟨u32 j, u32 p.a⟩,
    ⟨filled A (auth.toList.map R.node) d j⟩) :
    core.ops.range.Range Std.U32 × types.Auth A N)) p.a _ ?_ ?_
  · intro j hj
    have hv : (usz j).val = j := usz_val (by omega)
    have hsplit : 2 ^ p.a = 2 * 2 ^ (p.a - j - 1) * 2 ^ j := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hsib : PerfectMerkleTree.sibling (f / 2 ^ j) < 2 * 2 ^ (p.a - j - 1) :=
      sibling_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hsplit]; exact hf))
    have hnode : i * 2 ^ (p.a - j) + PerfectMerkleTree.sibling (f / 2 ^ j) =
        PerfectMerkleTree.sibling ((i * 2 ^ p.a + f) / 2 ^ j) :=
      (PerfectMerkleTree.sibling_add_tree_offset hj i f).symm
    have hbound : (i * 2 ^ (p.a - j) + PerfectMerkleTree.sibling (f / 2 ^ j) + 1) * 2 ^ j ≤
        2 ^ 32 := by
      have h1 : 2 ^ (p.a - j) = 2 * 2 ^ (p.a - j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : i * 2 ^ (p.a - j) + PerfectMerkleTree.sibling (f / 2 ^ j) + 1 ≤
          64 * 2 ^ (p.a - j) := by
        have : i * 2 ^ (p.a - j) ≤ 63 * 2 ^ (p.a - j) := Nat.mul_le_mul_right _ (by omega)
        omega
      refine (Nat.mul_le_mul_right _ h2).trans ?_
      rw [Nat.mul_assoc, ← pow_add, show p.a - j + j = p.a by omega]
      exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by norm_num) ha')).trans (by norm_num)
    have hsum : i * 2 ^ (p.a - j) + PerfectMerkleTree.sibling (f / 2 ^ j) < 2 ^ 32 :=
      Nat.lt_of_succ_le ((Nat.le_mul_of_pos_right _ (by positivity)).trans hbound)
    have htop : (auth.toList.map R.node).getD j d = R.node (forsNode prims sk sd a j
        (i * 2 ^ (p.a - j) + PerfectMerkleTree.sibling (f / 2 ^ j))) := by
      rw [hnode, forsNode, ← intrinsicAuthPath_getElem _ _ _ p.a _ hj, ← hauth]
      simp [List.getD_eq_getElem?_getD, hj]
    have hup := update_filled (n := A) (auth.toList.map R.node) d (usz j)
      (by rw [hv, hA]; exact hj)
    rw [hv, htop] at hup
    simp only [fors.fors_auth_path_loop.body]
    rw [next_u32 hj (by omega)]
    simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show j < 2 ^ 32 by omega),
      u32_shr_ok hf32 (show j < 32 by omega), u32_xor_one_eq_sibling,
      u32_sub_ok (show p.a < 2 ^ 32 by omega) hj.le, u32_shl_ok _ (show p.a - j < 32 by omega),
      u32_add_ok hsum,
      fors_node_eq A Q sk sd a ha hat j (by omega) _ hbound,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine (congrArg (· >>= _) hup).trans ((bind_ok _ _).trans ?_)
    rfl
  · simp only [fors.fors_auth_path_loop.body]
    rw [next_u32_done]
    simp only [bind_ok, uncurry_apply_pair]

/-- **`fors_sign` is FIPS 205's Algorithm 16**, for an address of type `FORS_TREE` whose last two
words are zero. -/
theorem fors_sign_eq (Q : RefinesSecret R) (hA : A.val = p.a) (hK : K.val = p.k)
    (ha0 : 0 < p.a) (ha' : p.a ≤ 15) (hk : p.k ≤ 64) (sk : prims.SkSeed) (sd : prims.PkSeed)
    (a : SLHDSA.Adrs) (ha : InDomain a)
    (hat : (a.setTypeAndClear .forsTree).setKeyPairAddress a.getKeyPairAddress = a)
    (md : Slice Std.U8) (hmd : md.val.length = p.digestBytes) :
    fors.fors_sign A inst hs md (Q.skSeed sk).to_slice (encodeAdrs a) (R.seed sd).to_slice =
      ok (.Ok (encodeFors R.node hK hA (forsSign prims (toBytes md.val) sk sd a))) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set dA : types.Auth A N := ⟨Array.repeat A d⟩ with hdA
  set sig := forsSign prims (toBytes md.val) sk sd a with hsig
  set sks := sig.toList.map fun t => R.node t.sk with hsks
  set auths := sig.toList.map fun t => (⟨encodeNodes R.node hA t.auth⟩ : types.Auth A N)
    with hauths
  have hbits : p.k * p.a ≤ 64 * 15 := Nat.mul_le_mul hk ha'
  have hdb : p.digestBytes = (p.k * p.a + 7) / 8 := rfl
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  -- The indices.
  obtain ⟨o, ho, hb⟩ := base_2b_eq md (by omega) p.a p.k ha0 (by omega)
    (Array.repeat K 0#u32).to_slice (by simp [hK]) (by omega) (by omega)
  have hol : o.val.length = K.val := by rw [ho]; simp [hK]
  have hfn : core.array.from_fn K
      (fors.fors_sign.closure.Insts.CoreOpsFunctionFnMutTupleUsizeAuth A inst) () =
      ok (Array.repeat K dA) := from_fn_const _ _ _ fun _ => rfl
  have hloop : ∀ ind : Array Std.U32 K, ind.val = o.val →
      fors.fors_sign_loop inst ⟨0#u32, u32 p.k⟩ hs (Q.skSeed sk).to_slice (encodeAdrs a)
        (R.seed sd).to_slice (u32 p.a) (Array.repeat K d) (Array.repeat K dA) ind =
      ok (.Ok (encodeFors R.node hK hA sig)) := by
    intro ind hind
    rw [← filled_zero sks d, ← filled_zero auths dA, fors.fors_sign_loop, h0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 p.k⟩, filled K sks d i, filled K auths dA i) :
      core.ops.range.Range Std.U32 × Array (Array Std.U8 N) K × Array (types.Auth A N) K))
      p.k _ ?_ ?_
    · intro i hi
      have hv : (usz i).val = i := usz_val (by omega)
      have hf := forsIdx_lt p (toBytes md.val) i
      set f := forsIdx p (toBytes md.val) i with hfdef
      have hg : ind.val.getD i 0#u32 = u32 f := by
        rw [hind, ho, hfdef, forsIdx]
        simp [List.getD_eq_getElem?_getD, hi]
      have hgi : Array.index_usize ind (usz i) = ok (u32 f) := by
        rw [index_eq _ _ 0#u32 (by omega), hv, hg]
      have hidx := fors_leaf_lt ha' (show i < 64 by omega) hf
      have hentry : sig[i] = ForsTreeSigCore.mk (forsSkGenCore prims.core sk sd a (i * 2 ^ p.a + f))
          (PerfectMerkleTree.intrinsicAuthPath (forsLeaf prims sk sd a)
            (forsNodeHash prims sd a) (i * 2 ^ p.a + f) p.a) := by
        rw [hsig]
        simp only [forsSign_eq_ofFn, Vector.getElem_ofFn, ← hfdef]
      have hskd : sks.getD i d =
          R.node (forsSkGenCore prims.core sk sd a (i * 2 ^ p.a + f)) := by
        rw [hsks]
        simp [List.getD_eq_getElem?_getD, hi, hentry]
      have haud : auths.getD i dA = ⟨encodeNodes R.node hA (PerfectMerkleTree.intrinsicAuthPath
          (forsLeaf prims sk sd a) (forsNodeHash prims sd a) (i * 2 ^ p.a + f) p.a)⟩ := by
        rw [hauths]
        simp [List.getD_eq_getElem?_getD, hi, hentry]
      have hm₁ := index_mut_eq (filled K sks d i) (usz i) d (by omega)
      have hm₂ := index_mut_eq (filled K auths dA i) (usz i) dA (by omega)
      have hs₁ := set_filled (n := K) sks d (usz i) (by omega) _ rfl
      have hs₂ := set_filled (n := K) auths dA (usz i) (by omega) _ rfl
      rw [hv, hskd] at hs₁
      rw [hv, haud] at hs₂
      rw [hv, filled_getD_self] at hm₁ hm₂
      simp only [fors.fors_sign_loop.body]
      rw [next_u32 hi (by omega)]
      simp only [bind_ok, uncurry_apply_pair, lift, cast_u32 (show i < 2 ^ 32 by omega),
        u32_shl_ok _ (show p.a < 32 by omega), hgi,
        u32_add_ok (show i * 2 ^ p.a + f < 2 ^ 32 by omega),
        fors_sk_gen_eq Q sk sd a ha _ (show i * 2 ^ p.a + f < 2 ^ 32 by omega)]
      rw [hm₁]
      simp only [bind_ok, uncurry_apply_pair]
      rw [hm₂]
      simp only [bind_ok, uncurry_apply_pair, hdA, hd]
      rw [fors_auth_path_eq Q hA ha' sk sd a ha hat i f (by omega) hf]
      simp only [bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ← hd,
        ← hdA, hs₁, hs₂]
    · simp only [fors.fors_sign_loop.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]
      have h₁ : filled K sks d p.k = (encodeFors R.node hK hA sig).private_key_value := by
        apply Aeneas.Std.Array.ext
        rw [filled_val _ _ _ (by simp [hsks, hK]) hK.symm, encodeFors, Array.from_val]
      have h₂ : filled K auths dA p.k = (encodeFors R.node hK hA sig).auth := by
        apply Aeneas.Std.Array.ext
        rw [filled_val _ _ _ (by simp [hauths, hK]) hK.symm, encodeFors, Array.from_val]
      rw [h₁, h₂]
  simp only [fors.fors_sign, try_from_usize hA (show p.a < 2 ^ 32 by omega),
    try_from_usize hK (show p.k < 2 ^ 32 by omega), bind_ok, core.result.Result.unwrap, hfn,
    lift, Array.to_slice_mut, uncurry_apply_pair]
  rw [hb]
  simp only [bind_ok]
  exact hloop _ (by simp [Array.from_slice, hol])

end Bridge.SlhDsa
