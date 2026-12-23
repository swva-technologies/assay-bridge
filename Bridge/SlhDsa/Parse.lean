module

public import Bridge.SlhDsa.Fors
public import Bridge.SlhDsa.Hypertree
public import HashSig.SLHDSA.Scheme

/-!
# Reading a signature

A signature is a sequence of `N`-byte nodes: the randomizer, for each FORS tree its secret value
and authentication path, for each layer its WOTS+ chain values and authentication path.
`SlhDsaSig::deserialize` copies them one by one into a structure. Every loop of it is followed
through the list of nodes that is left to read.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## Lists of blocks -/

/-- Dropping whole blocks of a list made of blocks of one length. -/
theorem drop_flatMap {β γ : Type} (f : β → List γ) (c : ℕ) (hc : ∀ x, (f x).length = c) :
    ∀ (l : List β) (i : ℕ) (hi : i < l.length),
      (l.flatMap f).drop (i * c) = f l[i] ++ (l.drop (i + 1)).flatMap f
  | x :: l, 0, _ => by simp
  | x :: l, i + 1, hi => by
    have hx := hc x
    rw [List.flatMap_cons, show (i + 1) * c = (f x).length + i * c by rw [hx]; ring,
      List.drop_length_add_append, drop_flatMap f c hc l i (by simpa using hi)]
    simp

/-- The length of a list made of blocks of one length. -/
theorem length_flatMap {β γ : Type} (f : β → List γ) (c : ℕ) (hc : ∀ x, (f x).length = c)
    (l : List β) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, hc, List.length_cons]; ring

/-! ## Reading nodes -/

variable {N : Std.Usize} {n : ℕ}

/-- The bytes of block `s` of a slice that consists of blocks. -/
theorem index_block (hN : N.val = n) (x : Slice Std.U8) (L : List (Array Std.U8 N))
    (hx : x.val = L.flatMap (·.val)) (hL : L.length * n < 2 ^ 32) (s : ℕ) (v : Array Std.U8 N)
    (rest : List (Array Std.U8 N)) (hs : L.drop s = v :: rest) :
    ∃ b : Slice Std.U8, b.val = v.val ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) x
        ⟨usz (s * n), usz (s * n + n)⟩ = ok b := by
  have hlt : s < L.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hs
    simp at hs
  have hle : (s + 1) * n ≤ L.length * n := Nat.mul_le_mul_right n hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have hbl : ∀ a : Array Std.U8 N, a.val.length = n := fun a => by simp [hN]
  have hxl : x.val.length = L.length * n := by rw [hx, length_flatMap _ n hbl]
  have ha : (usz (s * n)).val = s * n := usz_val (by omega)
  have hb : (usz (s * n + n)).val = s * n + n := usz_val (by omega)
  refine ⟨_, ?_, index_range x _ _ (by omega) (by omega)⟩
  have hv : L[s] = v := by
    have := List.drop_eq_getElem_cons hlt
    rw [hs] at this
    exact (List.cons.inj this).1.symm
  rw [Slice.from_val, List.slice, ha, hb, hx, drop_flatMap _ n hbl L s hlt, hv,
    show s * n + n - s * n = v.val.length by rw [hbl]; omega, List.take_left]

/-- The end of block `s`, as the code computes it. -/
theorem add_node_ok (hN : N.val = n) {L : List (Array Std.U8 N)} (hL : L.length * n < 2 ^ 32)
    (s : ℕ) (v : Array Std.U8 N) (rest : List (Array Std.U8 N)) (hs : L.drop s = v :: rest) :
    (usz (s * n) + N : Result Std.Usize) = ok (usz (s * n + n)) := by
  have hlt : s < L.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hs
    simp at hs
  have hle : (s + 1) * n ≤ L.length * n := Nat.mul_le_mul_right n hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  rw [eq_usz hN, usz_add_ok (by omega)]

/-- An inner loop of `deserialize` copies as many nodes as its array holds. -/
theorem read_nodes_eq (hN : N.val = n) (x : Slice Std.U8) (L : List (Array Std.U8 N))
    (hx : x.val = L.flatMap (·.val)) (hL : L.length * n < 2 ^ 32) (s : ℕ)
    (l rest : List (Array Std.U8 N)) (hs : L.drop s = l ++ rest) (old : Slice (Array Std.U8 N))
    (hl : l.length = old.val.length) :
    ∃ it back, (back it).slice.val = l ∧
      helpers.SlhDsaSig.deserialize_loop0_loop0 ⟨old, 0⟩ (fun im => im) x (usz (s * n)) =
        ok (usz ((s + l.length) * n), it, back) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  let g : ℕ → Array Std.U8 N := fun i => l.getD i d
  refine ⟨⟨old, l.length⟩, putAll g l.length, ?_, ?_⟩
  · rw [putAll_val _ _ _ (by simp [hl]), List.drop_eq_nil_of_le (by simp [hl]), List.append_nil]
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [g, List.getD_eq_getElem?_getD, h₂]
  rw [helpers.SlhDsaSig.deserialize_loop0_loop0]
  refine loop_of_states _ (fun i => ((⟨old, i⟩, putAll g i, usz ((s + i) * n)) :
    core.slice.iter.IterMut (Array Std.U8 N) × (core.slice.iter.IterMut (Array Std.U8 N) →
      core.slice.iter.IterMut (Array Std.U8 N)) × Std.Usize)) l.length _ ?_ ?_
  · intro i hi
    have hdrop : L.drop (s + i) = l[i] :: (l.drop (i + 1) ++ rest) := by
      rw [← List.drop_drop, hs, List.drop_append_of_le_length (by omega),
        List.drop_eq_getElem_cons hi, List.cons_append]
    obtain ⟨b, hb, hidx⟩ := index_block hN x L hx hL (s + i) l[i] _ hdrop
    have hadd := add_node_ok hN hL (s + i) l[i] _ hdrop
    have hnode : ∀ a : Array Std.U8 N, Array.from_slice a b = g i := by
      intro a
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb]
      simp [g, List.getD_eq_getElem?_getD, hi]
    simp only [helpers.SlhDsaSig.deserialize_loop0_loop0.body]
    rw [iterMut_next old i d (by omega)]
    simp only [bind_ok, uncurry_apply_pair, lift, Array.to_slice_mut, hadd, hidx]
    rw [copy_from_slice_eq _ _ _ (by rw [hb]; simp)]
    simp only [bind_ok, hnode, show (s + (i + 1)) * n = (s + i) * n + n by ring]
    rfl
  · simp only [helpers.SlhDsaSig.deserialize_loop0_loop0.body]
    rw [hl, iterMut_next_done old]
    simp only [bind_ok, uncurry_apply_pair]

/-- The other two inner loops are the same function. -/
theorem deserialize_loop1_loop0_eq :
    @helpers.SlhDsaSig.deserialize_loop1_loop0 = @helpers.SlhDsaSig.deserialize_loop0_loop0 := rfl

/-- The other two inner loops are the same function. -/
theorem deserialize_loop1_loop1_eq :
    @helpers.SlhDsaSig.deserialize_loop1_loop1 = @helpers.SlhDsaSig.deserialize_loop0_loop0 := rfl

/-! ## Signatures -/

variable {A D HP K LEN : Std.Usize} {p : Params} {prims : Primitives p}

/-- The nodes of one FORS tree signature, in the order of the wire format. -/
def forsTreeNodes (node : prims.Y ≃ Array Std.U8 N) (t : ForsTreeSigCore p prims.core) :
    List (Array Std.U8 N) := node t.sk :: t.auth.toList.map node

/-- The nodes of one XMSS signature, in the order of the wire format. -/
def xmssNodes (node : prims.Y ≃ Array Std.U8 N) (s : XmssSigCore p prims.core) :
    List (Array Std.U8 N) := s.wots.toList.map node ++ s.auth.toList.map node

/-- The nodes of a signature, in the order of the wire format. -/
def signatureNodes (node : prims.Y ≃ Array Std.U8 N) (sig : SignatureCore p prims.core) :
    List (Array Std.U8 N) :=
  node sig.randomness :: (sig.fors.toList.flatMap (forsTreeNodes node) ++
    sig.hypertree.toList.flatMap (xmssNodes node))

/-- A signature of the model as one of the code. -/
def encodeSig (node : prims.Y ≃ Array Std.U8 N) (hA : A.val = p.a) (hD : D.val = p.d)
    (hHP : HP.val = p.hp) (hK : K.val = p.k) (hLEN : LEN.val = p.len)
    (sig : SignatureCore p prims.core) : types.SlhDsaSig A D HP K LEN N where
  randomness := node sig.randomness
  fors_sig := encodeFors node hK hA sig.fors
  ht_sig := encodeHt node hLEN hHP hD sig.hypertree

/-- The first loop of `deserialize` reads the FORS signature. -/
theorem deserialize_fors_eq (hN : N.val = n) (hA : A.val = p.a) (hK : K.val = p.k)
    (node : prims.Y ≃ Array Std.U8 N) (x : Slice Std.U8) (sig : SignatureCore p prims.core)
    (hx : x.val = (signatureNodes node sig).flatMap (·.val))
    (hL : (signatureNodes node sig).length * n < 2 ^ 32) (hk : p.k < 2 ^ 32) :
    helpers.SlhDsaSig.deserialize_loop0 ⟨0#usize, K⟩ x (Array.repeat K (Array.repeat N 0#u8))
        (Array.repeat K (⟨Array.repeat A (Array.repeat N 0#u8)⟩ : types.Auth A N)) N =
      ok ((encodeFors node hK hA sig.fors).private_key_value,
        (encodeFors node hK hA sig.fors).auth, usz ((1 + p.k * (1 + p.a)) * n)) := by
  set d : Array Std.U8 N := Array.repeat N 0#u8 with hd
  set d' : types.Auth A N := ⟨Array.repeat A d⟩ with hd'
  set sks : List (Array Std.U8 N) := sig.fors.toList.map fun t => node t.sk with hsks
  set auths : List (types.Auth A N) :=
    sig.fors.toList.map fun t => ⟨encodeNodes node hA t.auth⟩ with hauths
  have hlast : (encodeFors node hK hA sig.fors).private_key_value = filled K sks d p.k := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [sks, hK]) hK.symm, encodeFors, Array.from_val]
  have hlast' : (encodeFors node hK hA sig.fors).auth = filled K auths d' p.k := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [auths, hK]) hK.symm, encodeFors, Array.from_val]
  have hN' : N = usz ((1 + 0 * (1 + p.a)) * n) := by rw [Nat.zero_mul, Nat.one_mul, ← eq_usz hN]
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  rw [hlast, hlast', ← filled_zero sks d, ← filled_zero auths d',
    helpers.SlhDsaSig.deserialize_loop0, h0]
  conv_lhs => rw [show ∀ q w e, ((q, w, e, N) : core.ops.range.Range Std.Usize ×
    Array (Array Std.U8 N) K × Array (types.Auth A N) K × Std.Usize) =
    (q, w, e, usz ((1 + 0 * (1 + p.a)) * n)) from fun q w e => by rw [← hN']]
  refine loop_of_states _ (fun k => ((⟨usz k, K⟩, filled K sks d k, filled K auths d' k,
    usz ((1 + k * (1 + p.a)) * n)) : core.ops.range.Range Std.Usize ×
      Array (Array Std.U8 N) K × Array (types.Auth A N) K × Std.Usize)) p.k _ ?_ ?_
  · intro k hi
    have hv : (usz k).val = k := usz_val (by omega)
    have hkl : k < sig.fors.toList.length := by simpa using hi
    have hdrop : (signatureNodes node sig).drop (1 + k * (1 + p.a)) =
        node (sig.fors[k]).sk :: ((sig.fors[k]).auth.toList.map node ++
          ((sig.fors.toList.drop (k + 1)).flatMap (forsTreeNodes node) ++
            sig.hypertree.toList.flatMap (xmssNodes node))) := by
      have hfl := length_flatMap (forsTreeNodes node) (1 + p.a)
        (fun t => by simp [forsTreeNodes]; ring) sig.fors.toList
      have hle : k * (1 + p.a) ≤ (sig.fors.toList.flatMap (forsTreeNodes node)).length := by
        rw [hfl]; exact Nat.mul_le_mul_right _ hkl.le
      rw [signatureNodes, Nat.add_comm 1, List.drop_succ_cons, List.drop_append_of_le_length hle,
        drop_flatMap _ (1 + p.a) (fun t => by simp [forsTreeNodes]; ring) _ k hkl]
      simp [forsTreeNodes]
    obtain ⟨b, hb, hidx⟩ := index_block hN x _ hx hL _ _ _ hdrop
    have hdrop' : (signatureNodes node sig).drop (1 + k * (1 + p.a) + 1) =
        (sig.fors[k]).auth.toList.map node ++
          ((sig.fors.toList.drop (k + 1)).flatMap (forsTreeNodes node) ++
            sig.hypertree.toList.flatMap (xmssNodes node)) := by
      rw [← List.drop_drop, hdrop, List.drop_one, List.tail_cons]
    set old := (filled K auths d' k).val.getD k d' with hold
    obtain ⟨it, back, hback, hrd⟩ := read_nodes_eq hN x _ hx hL _ _ _ hdrop' old.tree.to_slice
      (by simp [hA])
    have hadd := add_node_ok hN hL (1 + k * (1 + p.a)) _ _ hdrop
    have hnode : ∀ a : Array Std.U8 N, Array.from_slice a b = node (sig.fors[k]).sk := by
      intro a
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb]
    have hau : ∀ a : Array (Array Std.U8 N) A, Array.from_slice a (back it).slice =
        encodeNodes node hA (sig.fors[k]).auth := by
      intro a
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by rw [hback]; simp [hA]), hback, encodeNodes_val]
    have hset := set_filled (n := K) sks d (usz k) (by omega) (node (sig.fors[k]).sk)
      (by rw [hv, hsks]; simp [List.getD_eq_getElem?_getD, hi])
    have hset' := set_filled (n := K) auths d' (usz k) (by omega)
      ⟨encodeNodes node hA (sig.fors[k]).auth⟩
      (by rw [hv, hauths]; simp [List.getD_eq_getElem?_getD, hi])
    rw [hv] at hset hset'
    have hpos : (1 + k * (1 + p.a) + 1 + ((sig.fors[k]).auth.toList.map node).length) * n =
        (1 + (k + 1) * (1 + p.a)) * n := by
      rw [List.length_map, Vector.length_toList]; ring
    rw [hpos] at hrd
    simp only [helpers.SlhDsaSig.deserialize_loop0.body]
    rw [next_usz_param hK hi hk]
    simp only [bind_ok, uncurry_apply_pair]
    rw [index_mut_eq _ _ d (by omega), index_mut_eq _ _ d' (by omega), hv, ← hold]
    simp only [bind_ok, uncurry_apply_pair, lift, Array.to_slice_mut, hadd, hidx]
    rw [copy_from_slice_eq _ _ _ (by rw [hb]; simp)]
    simp only [bind_ok, uncurry_apply_pair,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter]
    rw [show (1 + k * (1 + p.a)) * n + n = (1 + k * (1 + p.a) + 1) * n by ring, hrd]
    simp only [bind_ok, uncurry_apply_pair, hnode, hau, hset, hset']
  · simp only [helpers.SlhDsaSig.deserialize_loop0.body]
    rw [next_usz_param_done hK]
    simp only [bind_ok, uncurry_apply_pair]

/-- The second loop of `deserialize` reads the hypertree signature. -/
theorem deserialize_ht_eq (hN : N.val = n) (hD : D.val = p.d) (hHP : HP.val = p.hp)
    (hLEN : LEN.val = p.len) (node : prims.Y ≃ Array Std.U8 N) (x : Slice Std.U8)
    (sig : SignatureCore p prims.core)
    (hx : x.val = (signatureNodes node sig).flatMap (·.val))
    (hL : (signatureNodes node sig).length * n < 2 ^ 32) (hdlt : p.d < 2 ^ 32)
    (d : types.XmssSig HP LEN N) :
    helpers.SlhDsaSig.deserialize_loop1 ⟨0#usize, D⟩ x (Array.repeat D d)
        (usz ((1 + p.k * (1 + p.a)) * n)) =
      ok ((encodeHt node hLEN hHP hD sig.hypertree).xmss_sigs,
        usz ((1 + p.k * (1 + p.a) + p.d * (p.len + p.hp)) * n)) := by
  set xs : List (types.XmssSig HP LEN N) :=
    sig.hypertree.toList.map (encodeXmss node hLEN hHP) with hxs
  have hlast : (encodeHt node hLEN hHP hD sig.hypertree).xmss_sigs = filled D xs d p.d := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ _ (by simp [xs, hD]) hD.symm, encodeHt, Array.from_val]
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  set s₀ := 1 + p.k * (1 + p.a) with hs₀
  rw [hlast, ← filled_zero xs d, helpers.SlhDsaSig.deserialize_loop1, h0,
    show s₀ * n = (s₀ + 0 * (p.len + p.hp)) * n by ring]
  refine loop_of_states _ (fun j => ((⟨usz j, D⟩, filled D xs d j,
    usz ((s₀ + j * (p.len + p.hp)) * n)) : core.ops.range.Range Std.Usize ×
      Array (types.XmssSig HP LEN N) D × Std.Usize)) p.d _ ?_ ?_
  · intro j hj
    have hv : (usz j).val = j := usz_val (by omega)
    have hjl : j < sig.hypertree.toList.length := by simpa using hj
    have hdrop : (signatureNodes node sig).drop (s₀ + j * (p.len + p.hp)) =
        (sig.hypertree[j]).wots.toList.map node ++ ((sig.hypertree[j]).auth.toList.map node ++
          (sig.hypertree.toList.drop (j + 1)).flatMap (xmssNodes node)) := by
      have hfl := length_flatMap (forsTreeNodes node) (1 + p.a)
        (fun t => by simp [forsTreeNodes]; ring) sig.fors.toList
      rw [Vector.length_toList] at hfl
      rw [signatureNodes, hs₀, ← List.drop_drop, Nat.add_comm 1, List.drop_succ_cons, ← hfl,
        List.drop_left, drop_flatMap _ (p.len + p.hp) (fun t => by simp [xmssNodes]) _ j hjl]
      simp [xmssNodes]
    set old := (filled D xs d j).val.getD j d with hold
    obtain ⟨it, back, hback, hrd⟩ := read_nodes_eq hN x _ hx hL _ _ _ hdrop
      old.sig_wots.data.to_slice (by simp [hLEN])
    have hdrop' : (signatureNodes node sig).drop (s₀ + j * (p.len + p.hp) +
        ((sig.hypertree[j]).wots.toList.map node).length) =
        (sig.hypertree[j]).auth.toList.map node ++
          (sig.hypertree.toList.drop (j + 1)).flatMap (xmssNodes node) := by
      rw [← List.drop_drop, hdrop, List.drop_left]
    obtain ⟨it', back', hback', hrd'⟩ := read_nodes_eq hN x _ hx hL _ _ _ hdrop'
      old.auth.to_slice (by simp [hHP])
    have hwots : ∀ a : Array (Array Std.U8 N) LEN, Array.from_slice a (back it).slice =
        encodeNodes node hLEN (sig.hypertree[j]).wots := by
      intro a
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by rw [hback]; simp [hLEN]), hback, encodeNodes_val]
    have hauth : ∀ a : Array (Array Std.U8 N) HP, Array.from_slice a (back' it').slice =
        encodeNodes node hHP (sig.hypertree[j]).auth := by
      intro a
      apply Aeneas.Std.Array.ext
      rw [Array.from_slice_val _ _ (by rw [hback']; simp [hHP]), hback', encodeNodes_val]
    have hset := set_filled (n := D) xs d (usz j) (by omega)
      (encodeXmss node hLEN hHP sig.hypertree[j])
      (by rw [hv, hxs]; simp [List.getD_eq_getElem?_getD, hj])
    rw [hv] at hset
    have hpos : (s₀ + j * (p.len + p.hp) + ((sig.hypertree[j]).wots.toList.map node).length +
        ((sig.hypertree[j]).auth.toList.map node).length) * n =
        (s₀ + (j + 1) * (p.len + p.hp)) * n := by
      rw [List.length_map, List.length_map, Vector.length_toList, Vector.length_toList]; ring
    rw [hpos] at hrd'
    have hget : ∀ (t : Array (types.XmssSig HP LEN N) D) (y : types.XmssSig HP LEN N),
        (t.set (usz j) y).val.getD j d = y := by
      intro t y
      simp [hv, List.getD_eq_getElem?_getD, hD, hj]
    have hset2 : ∀ (t : Array (types.XmssSig HP LEN N) D) (y z : types.XmssSig HP LEN N),
        (t.set (usz j) y).set (usz j) z = t.set (usz j) z := by
      intro t y z
      apply Aeneas.Std.Array.ext
      simp
    simp only [helpers.SlhDsaSig.deserialize_loop1.body]
    rw [next_usz_param hD hj hdlt]
    simp only [bind_ok, uncurry_apply_pair]
    rw [index_mut_eq _ _ d (by omega), hv, ← hold]
    simp only [bind_ok, uncurry_apply_pair, deserialize_loop1_loop0_eq,
      deserialize_loop1_loop1_eq,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter]
    rw [hrd]
    simp only [bind_ok, uncurry_apply_pair, hwots]
    rw [index_mut_eq _ _ d (by omega), hv, hget]
    simp only [bind_ok, uncurry_apply_pair]
    rw [hrd']
    simp only [bind_ok, uncurry_apply_pair, hauth, hset2]
    rw [← hset]
    rfl
  · simp only [helpers.SlhDsaSig.deserialize_loop1.body]
    rw [next_usz_param_done hD]
    simp only [bind_ok, uncurry_apply_pair]

/-- The number of nodes of a signature. -/
theorem length_signatureNodes (node : prims.Y ≃ Array Std.U8 N)
    (sig : SignatureCore p prims.core) :
    (signatureNodes node sig).length = 1 + p.k * (1 + p.a) + p.d * (p.len + p.hp) := by
  rw [signatureNodes, List.length_cons, List.length_append,
    length_flatMap (forsTreeNodes node) (1 + p.a) (fun t => by simp [forsTreeNodes]; ring),
    length_flatMap (xmssNodes node) (p.len + p.hp) (fun t => by simp [xmssNodes]),
    Vector.length_toList, Vector.length_toList]
  ring

/-- **The length of a signature**, as the assertions of `serialize` and `deserialize` compute it:
no step overflows. The code computes the constant twice, with and without the checks. -/
theorem signature_length_ok {H M : Std.Usize} (S : Sizes p A D H HP K LEN M N) {β : Type}
    (f : Std.Usize → Result β) :
    (do
      let i ← N * K
      let i1 ← N + i
      let i2 ← K * A
      let i3 ← i2 * N
      let i4 ← i1 + i3
      let i5 ← HP * N
      let i6 ← LEN * N
      let i7 ← i5 + i6
      let i8 ← D * i7
      let _ ← i4 + i8
      let i9 ← lift (Std.Usize.wrapping_mul N K)
      let i10 ← lift (Std.Usize.wrapping_add N i9)
      let i11 ← lift (Std.Usize.wrapping_mul K A)
      let i12 ← lift (Std.Usize.wrapping_mul i11 N)
      let i13 ← lift (Std.Usize.wrapping_add i10 i12)
      let i14 ← lift (Std.Usize.wrapping_mul HP N)
      let i15 ← lift (Std.Usize.wrapping_mul LEN N)
      let i16 ← lift (Std.Usize.wrapping_add i14 i15)
      let i17 ← lift (Std.Usize.wrapping_mul D i16)
      let i18 ← lift (Std.Usize.wrapping_add i13 i17)
      f i18) = f (usz ((1 + p.k * (1 + p.a) + p.d * (p.len + p.hp)) * p.n)) := by
  have hn := S.n_le
  have hk := S.k_le
  have ha := S.a_le
  have hd := S.d_le
  have hhp := S.hp_le
  have hlen : p.len ≤ 67 := by
    have h1 : p.len1 = (8 * p.n + p.lgw - 1) / p.lgw := rfl
    rw [Params.len, S.len2_eq, h1, S.lgw]
    omega
  have b1 : p.n * p.k ≤ 32 * 64 := Nat.mul_le_mul hn hk
  have b2 : p.k * p.a ≤ 64 * 15 := Nat.mul_le_mul hk ha
  have b3 : p.k * p.a * p.n ≤ 64 * 15 * 32 := Nat.mul_le_mul b2 hn
  have b4 : p.hp * p.n ≤ 24 * 32 := Nat.mul_le_mul hhp hn
  have b5 : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul hlen hn
  have b6 : p.d * (p.hp * p.n + p.len * p.n) ≤ 64 * (24 * 32 + 67 * 32) :=
    Nat.mul_le_mul hd (Nat.add_le_add b4 b5)
  have e : (1 + p.k * (1 + p.a) + p.d * (p.len + p.hp)) * p.n =
      p.n + p.n * p.k + p.k * p.a * p.n + p.d * (p.hp * p.n + p.len * p.n) := by ring
  rw [e]
  clear e
  have c1 : (N * K : Result Std.Usize) = ok (usz (p.n * p.k)) := by
    rw [eq_usz S.n_val, eq_usz S.k_val, usz_mul_ok (by omega) (by omega) (by omega)]
  have c2 : (N + usz (p.n * p.k) : Result Std.Usize) = ok (usz (p.n + p.n * p.k)) := by
    rw [eq_usz S.n_val, usz_add_ok (by omega)]
  have c3 : (K * A : Result Std.Usize) = ok (usz (p.k * p.a)) := by
    rw [eq_usz S.k_val, eq_usz S.a_val, usz_mul_ok (by omega) (by omega) (by omega)]
  have c4 : (usz (p.k * p.a) * N : Result Std.Usize) = ok (usz (p.k * p.a * p.n)) := by
    rw [eq_usz S.n_val, usz_mul_ok (by omega) (by omega) (by omega)]
  have c5 : (HP * N : Result Std.Usize) = ok (usz (p.hp * p.n)) := by
    rw [eq_usz S.hp_val, eq_usz S.n_val, usz_mul_ok (by omega) (by omega) (by omega)]
  have c6 : (LEN * N : Result Std.Usize) = ok (usz (p.len * p.n)) := by
    rw [eq_usz S.len_val, eq_usz S.n_val, usz_mul_ok (by omega) (by omega) (by omega)]
  have c7 : (D * usz (p.hp * p.n + p.len * p.n) : Result Std.Usize) =
      ok (usz (p.d * (p.hp * p.n + p.len * p.n))) := by
    rw [eq_usz S.d_val, usz_mul_ok (by omega) (by omega) (by omega)]
  simp only [c1, c2, c3, c4, c5, c6, c7, bind_ok, lift,
    usz_add_ok (show p.n + p.n * p.k + p.k * p.a * p.n < 2 ^ 32 by omega),
    usz_add_ok (show p.hp * p.n + p.len * p.n < 2 ^ 32 by omega),
    usz_add_ok (show p.n + p.n * p.k + p.k * p.a * p.n +
      p.d * (p.hp * p.n + p.len * p.n) < 2 ^ 32 by omega)]
  refine congrArg f ?_
  rw [eq_usz S.n_val, eq_usz S.k_val, eq_usz S.a_val, eq_usz S.hp_val, eq_usz S.len_val,
    eq_usz S.d_val]
  simp only [usz_mul, usz_add]

/-- **`deserialize` inverts the wire format**: from the nodes of a signature it builds that
signature. -/
theorem deserialize_eq {H M : Std.Usize} (S : Sizes p A D H HP K LEN M N)
    (node : prims.Y ≃ Array Std.U8 N) (x : Slice Std.U8) (sig : SignatureCore p prims.core)
    (hx : x.val = (signatureNodes node sig).flatMap (·.val))
    (hL : (signatureNodes node sig).length * p.n < 2 ^ 32) :
    helpers.SlhDsaSig.deserialize A D HP K LEN N x =
      ok (encodeSig node S.a_val S.d_val S.hp_val S.k_val S.len_val sig) := by
  have hN := S.n_val
  have hk : p.k < 2 ^ 32 := by have := S.k_le; omega
  have hd : p.d < 2 ^ 32 := by have := S.d_le; omega
  have hlen : Slice.len x = usz ((1 + p.k * (1 + p.a) + p.d * (p.len + p.hp)) * p.n) := by
    refine eq_usz ?_
    rw [← length_signatureNodes node sig, Slice.len_val, Slice.length, hx,
      length_flatMap _ p.n (fun a => by simp [hN])]
  set n := p.n with hn
  obtain ⟨b, hb, hidx⟩ := index_block hN x _ hx hL 0 (node sig.randomness) _ rfl
  have h0 : (0#usize : Std.Usize) = usz (0 * n) := by rw [Nat.zero_mul]; exact eq_usz rfl
  have hNe : N = usz (0 * n + n) := by rw [Nat.zero_mul, Nat.zero_add]; exact eq_usz hN
  have hidx' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) x
      ⟨0#usize, N⟩ = ok b := by
    rw [← hidx, ← h0, ← hNe]
  have hnode : ∀ a : Array Std.U8 N, Array.from_slice a b = node sig.randomness := by
    intro a
    apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb]
  simp only [helpers.SlhDsaSig.deserialize]
  refine (signature_length_ok S _).trans ?_
  rw [massert_of hlen]
  simp only [bind_ok]
  rw [from_fn_const _ _ (⟨Array.repeat A (Array.repeat N 0#u8)⟩ : types.Auth A N)
      (fun _ => rfl)]
  simp only [bind_ok]
  rw [from_fn_const _ _ (⟨⟨Array.repeat LEN (Array.repeat N 0#u8)⟩,
    Array.repeat HP (Array.repeat N 0#u8)⟩ : types.XmssSig HP LEN N) (fun _ => rfl)]
  simp only [bind_ok, uncurry_apply_pair, lift, Array.to_slice_mut, hidx']
  rw [copy_from_slice_eq _ _ _ (by rw [hb]; simp)]
  simp only [bind_ok, hnode]
  rw [deserialize_fors_eq hN S.a_val S.k_val node x sig hx hL hk]
  simp only [bind_ok, uncurry_apply_pair]
  rw [deserialize_ht_eq hN S.d_val S.hp_val S.len_val node x sig hx hL hd]
  simp only [bind_ok, uncurry_apply_pair]
  rw [massert_of hlen.symm]
  exact bind_ok _ _

end Bridge.SlhDsa
