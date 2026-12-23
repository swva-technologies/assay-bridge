module

public import Bridge.SlhDsa.Wire

/-!
# Writing a signature

`SlhDsaSig::serialize` writes the nodes of a signature one after the other into an array of zeros.
Its loops are followed through the number of nodes already written: `written` is the array after
`s` nodes. The keys are written the same way, as two and as four nodes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-! ## Writing nodes -/

variable {N SL : Std.Usize} {n : ℕ}

/-- The output array once the first `s` nodes of `L` are written and the rest is still zero. -/
def written (SL : Std.Usize) (L : List (Array Std.U8 N)) (s : ℕ) : Array Std.U8 SL :=
  Array.from (((L.take s).flatMap (·.val) ++ List.replicate SL.val 0#u8).take SL.val) (by simp)

/-- Nothing is written yet. -/
theorem written_zero (L : List (Array Std.U8 N)) : written SL L 0 = Array.repeat SL 0#u8 := by
  apply Aeneas.Std.Array.ext
  simp [written, Array.repeat_val]

/-- Everything is written. -/
theorem written_all (hN : N.val = n) (L : List (Array Std.U8 N)) (hL : L.length * n = SL.val) :
    (written SL L L.length).val = L.flatMap (·.val) := by
  have hl : (L.flatMap (·.val)).length = SL.val := by
    rw [length_flatMap _ n (fun a => by simp [hN]), hL]
  rw [written, Array.from_val, List.take_length, List.take_append_of_le_length hl.ge,
    List.take_of_length_le hl.le]

/-- Putting a node back after the first `s` nodes writes the next one. -/
theorem written_succ (hN : N.val = n) (L : List (Array Std.U8 N)) (s : ℕ) (v : Array Std.U8 N)
    (rest : List (Array Std.U8 N)) (hs : L.drop s = v :: rest) (hL : L.length * n ≤ SL.val) :
    (written SL L s).val.setSlice! (s * n) v.val = (written SL L (s + 1)).val := by
  have hlt : s < L.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hs
    simp at hs
  have hle : (s + 1) * n ≤ L.length * n := Nat.mul_le_mul_right n hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have hv : L[s] = v := by
    have := List.drop_eq_getElem_cons hlt
    rw [hs] at this
    exact (List.cons.inj this).1.symm
  have hvl : v.val.length = n := by simp [hN]
  have hp : ((L.take s).flatMap (·.val)).length = s * n := by
    rw [length_flatMap _ n (fun a => by simp [hN]), List.length_take, Nat.min_eq_left hlt.le]
  have hw : ∀ (q : List Std.U8), q.length ≤ SL.val →
      (q ++ List.replicate SL.val 0#u8).take SL.val =
        q ++ List.replicate (SL.val - q.length) 0#u8 := by
    intro q hq
    rw [List.take_append, List.take_of_length_le hq, List.take_replicate,
      Nat.min_eq_left (by omega)]
  have ht : (L.take (s + 1)).flatMap (·.val) = (L.take s).flatMap (·.val) ++ v.val := by
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, hv]
    simp
  rw [written, written, Array.from_val, Array.from_val, ht, hw _ (by omega),
    hw _ (by rw [List.length_append]; omega), ← hp,
    setSlice!_append _ _ _ (by rw [List.length_replicate]; omega), List.drop_replicate,
    List.length_append, Nat.sub_sub]

/-- `out[start..end].copy_from_slice(node)` for the next node. -/
theorem write_node_eq (hN : N.val = n) (L : List (Array Std.U8 N)) (s : ℕ) (v : Array Std.U8 N)
    (rest : List (Array Std.U8 N)) (hs : L.drop s = v :: rest) (hL : L.length * n ≤ SL.val)
    (hSL : SL.val < 2 ^ 32) :
    ∃ (b : Slice Std.U8) (back : Slice Std.U8 → Array Std.U8 SL),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) (written SL L s)
        ⟨usz (s * n), usz (s * n + n)⟩ = ok (b, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 b v.to_slice = ok v.to_slice ∧
      back v.to_slice = written SL L (s + 1) := by
  have hlt : s < L.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hs
    simp at hs
  have hle : (s + 1) * n ≤ L.length * n := Nat.mul_le_mul_right n hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  have ha : (usz (s * n)).val = s * n := usz_val (by omega)
  have hb : (usz (s * n + n)).val = s * n + n := usz_val (by omega)
  refine ⟨_, _, array_index_mut_range _ _ _ (by omega) (by omega), copy_from_slice_eq _ _ _ ?_, ?_⟩
  · simp [List.slice, ha, hb, hN]; omega
  · apply Aeneas.Std.Array.ext
    rw [Array.from_val, ha, Array.val_to_slice, written_succ hN L s v rest hs hL]

/-- `out[start..].copy_from_slice(node)` for the last node. -/
theorem write_last_node_eq (hN : N.val = n) (L : List (Array Std.U8 N)) (s : ℕ)
    (v : Array Std.U8 N) (hs : L.drop s = [v]) (hL : L.length * n = SL.val)
    (hSL : SL.val < 2 ^ 32) :
    ∃ (b : Slice Std.U8) (back : Slice Std.U8 → Array Std.U8 SL),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) (written SL L s)
        ⟨usz (s * n)⟩ = ok (b, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 b v.to_slice = ok v.to_slice ∧
      back v.to_slice = written SL L (s + 1) := by
  have hl : L.length = s + 1 := by
    have := congrArg List.length hs
    rw [List.length_drop, List.length_singleton] at this
    omega
  have hle : s * n + n = SL.val := by rw [← hL, hl]; ring
  have ha : (usz (s * n)).val = s * n := usz_val (by omega)
  obtain ⟨b, hb, hidx⟩ := array_index_mut_from (written SL L s) (usz (s * n)) (by omega)
  refine ⟨b, _, hidx, copy_from_slice_eq _ _ _ ?_, ?_⟩
  · rw [hb, List.length_drop, ha, Array.val_to_slice]
    simp [hN]
    omega
  · apply Aeneas.Std.Array.ext
    rw [Array.from_val, ha, Array.val_to_slice, written_succ hN L s v [] hs hL.le]

/-- `next` on a slice iterator before the end. -/
theorem iter_next {α : Type} (s : Slice α) (i : ℕ) (hi : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  have h3 : i < s.len := by simpa using hi
  simp only [core.slice.iter.IteratorSliceIter.next, h3, ↓reduceDIte]
  rfl

/-- `next` on a slice iterator at the end. -/
theorem iter_next_done {α : Type} (s : Slice α) (i : ℕ) (hi : s.val.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  simp only [core.slice.iter.IteratorSliceIter.next]
  exact dite_eq_right (by simpa using hi)

/-- The iterator of a `for` loop over a borrowed array. -/
theorem shared_into_iter_eq {α : Type} {m : Std.Usize} (a : Array α m) :
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a =
      ok ⟨a.to_slice, 0⟩ := rfl

/-- An inner loop of `serialize` writes the nodes of its array. -/
theorem write_nodes_eq (hN : N.val = n) (L : List (Array Std.U8 N)) (s : ℕ)
    (l rest : List (Array Std.U8 N)) (hs : L.drop s = l ++ rest) (hL : L.length * n ≤ SL.val)
    (hSL : SL.val < 2 ^ 32) (x : Slice (Array Std.U8 N)) (hx : x.val = l) :
    helpers.SlhDsaSig.serialize_loop0_loop0 ⟨x, 0⟩ (written SL L s) (usz (s * n)) =
      ok (written SL L (s + l.length), usz ((s + l.length) * n)) := by
  subst hx
  rw [helpers.SlhDsaSig.serialize_loop0_loop0]
  refine loop_of_states _ (fun i => ((⟨x, i⟩, written SL L (s + i), usz ((s + i) * n)) :
    core.slice.iter.Iter (Array Std.U8 N) × Array Std.U8 SL × Std.Usize)) x.val.length _ ?_ ?_
  · intro i hi
    have hdrop : L.drop (s + i) = x.val[i] :: (x.val.drop (i + 1) ++ rest) := by
      rw [← List.drop_drop, hs, List.drop_append_of_le_length (by omega),
        List.drop_eq_getElem_cons hi, List.cons_append]
    obtain ⟨b, back, hidx, hcopy, hback⟩ := write_node_eq hN L (s + i) _ _ hdrop hL hSL
    have hadd := add_node_ok hN (hL.trans_lt hSL) (s + i) _ _ hdrop
    simp only [helpers.SlhDsaSig.serialize_loop0_loop0.body]
    rw [iter_next x i hi]
    simp only [bind_ok, uncurry_apply_pair, lift, hadd, hidx, hcopy, hback,
      show (s + (i + 1)) * n = (s + i) * n + n by ring]
    rfl
  · simp only [helpers.SlhDsaSig.serialize_loop0_loop0.body]
    rw [iter_next_done x _ le_rfl]
    simp only [bind_ok, uncurry_apply_pair]

/-- The other two inner loops are the same function. -/
theorem serialize_loop1_loop0_eq :
    @helpers.SlhDsaSig.serialize_loop1_loop0 = @helpers.SlhDsaSig.serialize_loop0_loop0 := rfl

/-- The other two inner loops are the same function. -/
theorem serialize_loop1_loop1_eq :
    @helpers.SlhDsaSig.serialize_loop1_loop1 = @helpers.SlhDsaSig.serialize_loop0_loop0 := rfl

/-! ## Signatures -/

variable {A D HP K LEN : Std.Usize} {p : Params} {prims : Primitives p}

/-- The nodes of a signature from FORS tree `k` on. -/
theorem drop_signatureNodes_fors (node : prims.Y ≃ Array Std.U8 N)
    (sig : SignatureCore p prims.core) (k : ℕ) (hk : k < p.k) :
    (signatureNodes node sig).drop (1 + k * (1 + p.a)) =
      node (sig.fors[k]).sk :: ((sig.fors[k]).auth.toList.map node ++
        ((sig.fors.toList.drop (k + 1)).flatMap (forsTreeNodes node) ++
          sig.hypertree.toList.flatMap (xmssNodes node))) := by
  have hkl : k < sig.fors.toList.length := by simpa using hk
  have hfl := length_flatMap (forsTreeNodes node) (1 + p.a)
    (fun t => by simp [forsTreeNodes]; ring) sig.fors.toList
  have hle : k * (1 + p.a) ≤ (sig.fors.toList.flatMap (forsTreeNodes node)).length := by
    rw [hfl]; exact Nat.mul_le_mul_right _ hkl.le
  rw [signatureNodes, Nat.add_comm 1, List.drop_succ_cons, List.drop_append_of_le_length hle,
    drop_flatMap _ (1 + p.a) (fun t => by simp [forsTreeNodes]; ring) _ k hkl]
  simp [forsTreeNodes]

/-- The nodes of a signature from hypertree layer `j` on. -/
theorem drop_signatureNodes_ht (node : prims.Y ≃ Array Std.U8 N)
    (sig : SignatureCore p prims.core) (j : ℕ) (hj : j < p.d) :
    (signatureNodes node sig).drop (1 + p.k * (1 + p.a) + j * (p.len + p.hp)) =
      (sig.hypertree[j]).wots.toList.map node ++ ((sig.hypertree[j]).auth.toList.map node ++
        (sig.hypertree.toList.drop (j + 1)).flatMap (xmssNodes node)) := by
  have hjl : j < sig.hypertree.toList.length := by simpa using hj
  have hfl := length_flatMap (forsTreeNodes node) (1 + p.a)
    (fun t => by simp [forsTreeNodes]; ring) sig.fors.toList
  rw [Vector.length_toList] at hfl
  rw [signatureNodes, ← List.drop_drop, Nat.add_comm 1, List.drop_succ_cons, ← hfl,
    List.drop_left, drop_flatMap _ (p.len + p.hp) (fun t => by simp [xmssNodes]) _ j hjl]
  simp [xmssNodes]

/-- The first loop of `serialize` writes the FORS signature. -/
theorem serialize_fors_eq (hN : N.val = n) (hA : A.val = p.a) (hK : K.val = p.k)
    (node : prims.Y ≃ Array Std.U8 N) (sig : SignatureCore p prims.core)
    (hL : (signatureNodes node sig).length * n ≤ SL.val) (hSL : SL.val < 2 ^ 32)
    (hk : p.k < 2 ^ 32) :
    helpers.SlhDsaSig.serialize_loop0 ⟨0#usize, K⟩ (encodeFors node hK hA sig.fors)
        (written SL (signatureNodes node sig) 1) N =
      ok (written SL (signatureNodes node sig) (1 + p.k * (1 + p.a)),
        usz ((1 + p.k * (1 + p.a)) * n)) := by
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  set d : Array Std.U8 N := Array.repeat N 0#u8
  rw [helpers.SlhDsaSig.serialize_loop0, h0]
  have hst : ((⟨usz 0, K⟩, written SL (signatureNodes node sig) 1, N) :
      core.ops.range.Range Std.Usize × Array Std.U8 SL × Std.Usize) =
      (⟨usz 0, K⟩, written SL (signatureNodes node sig) (1 + 0 * (1 + p.a)),
        usz ((1 + 0 * (1 + p.a)) * n)) := by
    rw [Nat.zero_mul, Nat.one_mul, ← eq_usz hN]
  rw [hst]
  refine loop_of_states _ (fun k => ((⟨usz k, K⟩,
    written SL (signatureNodes node sig) (1 + k * (1 + p.a)), usz ((1 + k * (1 + p.a)) * n)) :
      core.ops.range.Range Std.Usize × Array Std.U8 SL × Std.Usize)) p.k _ ?_ ?_
  · intro k hi
    have hv : (usz k).val = k := usz_val (by omega)
    have hdrop := drop_signatureNodes_fors node sig k hi
    obtain ⟨b, back, hidx, hcopy, hback⟩ := write_node_eq hN _ _ _ _ hdrop hL hSL
    have hdrop' : (signatureNodes node sig).drop (1 + k * (1 + p.a) + 1) =
        (sig.fors[k]).auth.toList.map node ++
          ((sig.fors.toList.drop (k + 1)).flatMap (forsTreeNodes node) ++
            sig.hypertree.toList.flatMap (xmssNodes node)) := by
      rw [← List.drop_drop, hdrop, List.drop_one, List.tail_cons]
    have hwr := write_nodes_eq hN _ _ _ _ hdrop' hL hSL
      (encodeNodes node hA (sig.fors[k]).auth).to_slice (by simp)
    have hadd := add_node_ok hN (hL.trans_lt hSL) (1 + k * (1 + p.a)) _ _ hdrop
    have hsk : Array.index_usize (encodeFors node hK hA sig.fors).private_key_value (usz k) =
        ok (node (sig.fors[k]).sk) := by
      rw [index_eq _ _ d (by omega), hv]
      simp [encodeFors, List.getD_eq_getElem?_getD, hi]
    have hau : Array.index_usize (encodeFors node hK hA sig.fors).auth (usz k) =
        ok ⟨encodeNodes node hA (sig.fors[k]).auth⟩ := by
      rw [index_eq _ _ ⟨Array.repeat A d⟩ (by omega), hv]
      simp [encodeFors, List.getD_eq_getElem?_getD, hi]
    have hpos : 1 + k * (1 + p.a) + 1 + ((sig.fors[k]).auth.toList.map node).length =
        1 + (k + 1) * (1 + p.a) := by
      rw [List.length_map, Vector.length_toList]; ring
    rw [hpos] at hwr
    simp only [helpers.SlhDsaSig.serialize_loop0.body]
    rw [next_usz_param hK hi hk]
    simp only [bind_ok, uncurry_apply_pair, lift, hadd, hidx, hsk, hau, hcopy, hback,
      shared_into_iter_eq]
    rw [show (1 + k * (1 + p.a)) * n + n = (1 + k * (1 + p.a) + 1) * n by ring, hwr]
    simp only [bind_ok, uncurry_apply_pair]
  · simp only [helpers.SlhDsaSig.serialize_loop0.body]
    rw [next_usz_param_done hK]
    simp only [bind_ok, uncurry_apply_pair]

/-- The second loop of `serialize` writes the hypertree signature. -/
theorem serialize_ht_eq (hN : N.val = n) (hD : D.val = p.d) (hHP : HP.val = p.hp)
    (hLEN : LEN.val = p.len) (node : prims.Y ≃ Array Std.U8 N)
    (sig : SignatureCore p prims.core)
    (hL : (signatureNodes node sig).length * n ≤ SL.val) (hSL : SL.val < 2 ^ 32)
    (hdlt : p.d < 2 ^ 32) :
    helpers.SlhDsaSig.serialize_loop1 ⟨0#usize, D⟩ (encodeHt node hLEN hHP hD sig.hypertree)
        (written SL (signatureNodes node sig) (1 + p.k * (1 + p.a)))
        (usz ((1 + p.k * (1 + p.a)) * n)) =
      ok (written SL (signatureNodes node sig) (signatureNodes node sig).length,
        usz ((signatureNodes node sig).length * n)) := by
  have h0 : (0#usize : Std.Usize) = usz 0 := eq_usz rfl
  set d : Array Std.U8 N := Array.repeat N 0#u8
  rw [helpers.SlhDsaSig.serialize_loop1, h0, length_signatureNodes]
  set s₀ := 1 + p.k * (1 + p.a) with hs₀
  conv_lhs => rw [show s₀ = s₀ + 0 * (p.len + p.hp) by ring]
  refine loop_of_states _ (fun j => ((⟨usz j, D⟩,
    written SL (signatureNodes node sig) (s₀ + j * (p.len + p.hp)),
    usz ((s₀ + j * (p.len + p.hp)) * n)) :
      core.ops.range.Range Std.Usize × Array Std.U8 SL × Std.Usize)) p.d _ ?_ ?_
  · intro j hj
    have hv : (usz j).val = j := usz_val (by omega)
    have hdrop := drop_signatureNodes_ht node sig j hj
    rw [← hs₀] at hdrop
    have hwr := write_nodes_eq hN _ _ _ _ hdrop hL hSL
      (encodeNodes node hLEN (sig.hypertree[j]).wots).to_slice (by simp)
    have hdrop' : (signatureNodes node sig).drop (s₀ + j * (p.len + p.hp) +
        ((sig.hypertree[j]).wots.toList.map node).length) =
        (sig.hypertree[j]).auth.toList.map node ++
          (sig.hypertree.toList.drop (j + 1)).flatMap (xmssNodes node) := by
      rw [← List.drop_drop, hdrop, List.drop_left]
    have hwr' := write_nodes_eq hN _ _ _ _ hdrop' hL hSL
      (encodeNodes node hHP (sig.hypertree[j]).auth).to_slice (by simp)
    have hpos : s₀ + j * (p.len + p.hp) + ((sig.hypertree[j]).wots.toList.map node).length +
        ((sig.hypertree[j]).auth.toList.map node).length = s₀ + (j + 1) * (p.len + p.hp) := by
      rw [List.length_map, List.length_map, Vector.length_toList, Vector.length_toList]; ring
    rw [hpos] at hwr'
    have hxs : Array.index_usize (encodeHt node hLEN hHP hD sig.hypertree).xmss_sigs (usz j) =
        ok (encodeXmss node hLEN hHP sig.hypertree[j]) := by
      rw [index_eq _ _ ⟨⟨Array.repeat LEN d⟩, Array.repeat HP d⟩ (by omega), hv]
      simp [encodeHt, List.getD_eq_getElem?_getD, hj]
    simp only [helpers.SlhDsaSig.serialize_loop1.body]
    rw [next_usz_param hD hj hdlt]
    simp only [bind_ok, uncurry_apply_pair, hxs, serialize_loop1_loop0_eq,
      serialize_loop1_loop1_eq, encodeXmss,
      shared_into_iter_eq]
    rw [hwr]
    simp only [bind_ok, uncurry_apply_pair]
    rw [hwr']
    simp only [bind_ok, uncurry_apply_pair]
  · simp only [helpers.SlhDsaSig.serialize_loop1.body]
    rw [next_usz_param_done hD]
    simp only [bind_ok, uncurry_apply_pair]

/-- **`serialize` writes the wire format**: the nodes of the signature, in order. -/
theorem serialize_eq {H M : Std.Usize} (S : Sizes p A D H HP K LEN M N)
    (node : prims.Y ≃ Array Std.U8 N) (sig : SignatureCore p prims.core)
    (hL : (signatureNodes node sig).length * p.n = SL.val) (hSL : SL.val < 2 ^ 32) :
    ∃ out, helpers.SlhDsaSig.serialize SL
        (encodeSig node S.a_val S.d_val S.hp_val S.k_val S.len_val sig) = ok out ∧
      out.val = (signatureNodes node sig).flatMap (·.val) := by
  have hN := S.n_val
  have hk : p.k < 2 ^ 32 := by have := S.k_le; omega
  have hd : p.d < 2 ^ 32 := by have := S.d_le; omega
  have hlen : ∀ a : Array Std.U8 SL, Slice.len a.to_slice =
      usz ((signatureNodes node sig).length * p.n) := by
    intro a
    refine eq_usz ?_
    simp [hL]
  have hlen' : ∀ a : Array Std.U8 SL, Slice.len a.to_slice =
      usz ((1 + p.k * (1 + p.a) + p.d * (p.len + p.hp)) * p.n) := by
    intro a
    rw [hlen, length_signatureNodes]
  set n := p.n with hn
  refine ⟨written SL (signatureNodes node sig) (signatureNodes node sig).length, ?_,
    written_all hN _ hL⟩
  obtain ⟨b, back, hidx, hcopy, hback⟩ :=
    write_node_eq (SL := SL) hN (signatureNodes node sig) 0 (node sig.randomness) _ rfl hL.le hSL
  have h0 : (0#usize : Std.Usize) = usz (0 * n) := by rw [Nat.zero_mul]; exact eq_usz rfl
  have hNe : N = usz (0 * n + n) := by rw [Nat.zero_mul, Nat.zero_add]; exact eq_usz hN
  rw [← h0, ← hNe, written_zero] at hidx
  simp only [helpers.SlhDsaSig.serialize]
  refine (bind_ok _ _).trans ((signature_length_ok S _).trans ?_)
  rw [massert_of (hlen' _)]
  simp only [bind_ok, lift]
  rw [hidx]
  simp only [bind_ok, uncurry_apply_pair, encodeSig, hcopy, hback]
  rw [serialize_fors_eq hN S.a_val S.k_val node sig hL.le hSL hk]
  simp only [bind_ok, uncurry_apply_pair]
  rw [serialize_ht_eq hN S.d_val S.hp_val S.len_val node sig hL.le hSL hd]
  simp only [bind_ok, uncurry_apply_pair]
  rw [massert_of (hlen _).symm]
  exact bind_ok _ _

end Bridge.SlhDsa
