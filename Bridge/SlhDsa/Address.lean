module

public import Bridge.Refine.Checked
public import Bridge.Refine.Loop
public import Bridge.Refine.Slice
public import Bridge.SlhDsa.Bytes
public import HashSig.SLHDSA.Address
public import Translated.Fips205.Funs

/-!
# Hash addresses

`fips205` keeps an address as eight big-endian words, the model as natural numbers. `encodeAdrs`
writes a model address in the form of the code. Each setter and getter of the code is the one of
the model, and `to_32_bytes` is the model's serialization.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- The four big-endian bytes of a word of an address. -/
def beWord (n : ℕ) : Array Std.U8 4#usize := core.num.U32.to_be_bytes (u32 n)

/-- The bytes of `beWord`. -/
@[simp] theorem beWord_val (n : ℕ) : (beWord n).val = ofBytes (toByte n 4) := to_be_bytes_u32 n

/-- An address of the model as `fips205` represents it. -/
def encodeAdrs (a : SLHDSA.Adrs) : types.Adrs where
  f0 := beWord a.layer
  f1 := beWord (a.tree / 256 ^ 8)
  f2 := beWord (a.tree / 256 ^ 4)
  f3 := beWord a.tree
  f4 := beWord a.type
  f5 := beWord a.word1
  f6 := beWord a.word2
  f7 := beWord a.word3

/-- `toByte` splits into the high and the low bytes. -/
theorem toByte_add (x m n : ℕ) : toByte x (m + n) = toByte (x / 256 ^ n) m ++ toByte x n := by
  induction n generalizing x with
  | zero => simp [toByte, VCVio.Algorithms.Encoding.natToBytesBE]
  | succ n ih =>
    rw [← Nat.add_assoc, toByte_succ, ih, toByte_succ x n, List.append_assoc, pow_succ',
      Nat.div_div_eq_div_mul]

/-- `Clone` for an address. -/
@[simp] theorem clone_adrs (a : types.Adrs) : types.Adrs.Insts.CoreCloneClone.clone a = ok a := by
  simp [types.Adrs.Insts.CoreCloneClone.clone]

/-- `set_layer_address`. -/
theorem set_layer_address_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_layer_address (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setLayerAddress n)) := by
  simp [helpers.Adrs.set_layer_address, lift, encodeAdrs, Adrs.setLayerAddress, beWord]

/-- `set_key_pair_address`. -/
theorem set_key_pair_address_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_key_pair_address (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setKeyPairAddress n)) := by
  simp [helpers.Adrs.set_key_pair_address, lift, encodeAdrs, Adrs.setKeyPairAddress, beWord]

/-- `set_chain_address`. -/
theorem set_chain_address_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_chain_address (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setChainAddress n)) := by
  simp [helpers.Adrs.set_chain_address, lift, encodeAdrs, Adrs.setChainAddress, beWord]

/-- `set_tree_height`. -/
theorem set_tree_height_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_tree_height (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setTreeHeight n)) := by
  simp [helpers.Adrs.set_tree_height, lift, encodeAdrs, Adrs.setTreeHeight, beWord]

/-- `set_hash_address`. -/
theorem set_hash_address_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_hash_address (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setHashAddress n)) := by
  simp [helpers.Adrs.set_hash_address, lift, encodeAdrs, Adrs.setHashAddress, beWord]

/-- `set_tree_index`. -/
theorem set_tree_index_eq (a : SLHDSA.Adrs) (n : ℕ) :
    helpers.Adrs.set_tree_index (encodeAdrs a) (u32 n) =
      ok (encodeAdrs (a.setTreeIndex n)) := by
  simp [helpers.Adrs.set_tree_index, lift, encodeAdrs, Adrs.setTreeIndex, beWord]

/-- `set_type_and_clear`. -/
theorem set_type_and_clear_eq (a : SLHDSA.Adrs) (t : AddrType) :
    helpers.Adrs.set_type_and_clear (encodeAdrs a) (u32 t.toCode) =
      ok (encodeAdrs (a.setTypeAndClear t)) := by
  have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  simp [helpers.Adrs.set_type_and_clear, lift, encodeAdrs, Adrs.setTypeAndClear, beWord, h0]

/-- `get_key_pair_address`. -/
theorem get_key_pair_address_eq (a : SLHDSA.Adrs) :
    helpers.Adrs.get_key_pair_address (encodeAdrs a) = ok (u32 a.getKeyPairAddress) :=
  congrArg ok (from_be_bytes_to_be_bytes _)

/-- `get_tree_index`. -/
theorem get_tree_index_eq (a : SLHDSA.Adrs) :
    helpers.Adrs.get_tree_index (encodeAdrs a) = ok (u32 a.getTreeIndex) :=
  congrArg ok (from_be_bytes_to_be_bytes _)

/-- `Adrs::default`. -/
theorem default_adrs_eq :
    types.Adrs.Insts.CoreDefaultDefault.default = ok (encodeAdrs Adrs.zero) := by
  have h : ∀ a : Array Std.U8 4#usize, a.val = List.replicate 4 0#u8 → a = beWord 0 := by
    intro a ha
    apply Aeneas.Std.Array.ext
    rw [ha, beWord_val]
    rfl
  obtain ⟨d, hd, hv⟩ : ∃ d : Array Std.U8 4#usize,
      core.default.DefaultArray.default 4#usize core.default.DefaultU8 = ok d ∧
        d.val = List.replicate 4 0#u8 := by
    refine ⟨Array.repeat 4#usize 0#u8, ?_, by simp⟩
    exact bind_ok _ _
  rw [types.Adrs.Insts.CoreDefaultDefault.default, hd, bind_ok, h d hv]
  rfl

/-- `set_tree_address`, which writes the low eight of the twelve bytes. -/
theorem set_tree_address_eq (a : SLHDSA.Adrs) (n : ℕ) (ha : a.tree < 256 ^ 8)
    (hn : n < 256 ^ 8) :
    helpers.Adrs.set_tree_address (encodeAdrs a) (u64 n) =
      ok (encodeAdrs (a.setTreeAddress n)) := by
  have hb : (core.num.U64.to_be_bytes (u64 n)).val =
      ofBytes (toByte (n / 256 ^ 4) 4) ++ ofBytes (toByte n 4) := by
    rw [to_be_bytes_u64, toByte_add n 4 4, ofBytes_append]
  have hto := array_index_to (core.num.U64.to_be_bytes (u64 n)) 4#usize (by simp)
  obtain ⟨s, hs, hfrom⟩ := array_index_from (core.num.U64.to_be_bytes (u64 n)) 4#usize (by simp)
  have hs' : s.val = ofBytes (toByte n 4) := by
    rw [hs, hb]
    simp
  have h2 : (beWord (n / 256 ^ 4)).val = (core.num.U64.to_be_bytes (u64 n)).val.slice 0 4 := by
    rw [hb, beWord_val]
    simp [List.slice]
  simp only [helpers.Adrs.set_tree_address, lift, bind_ok, Array.to_slice_mut,
    uncurry_apply_pair]
  rw [hto]
  simp only [bind_ok]
  rw [copy_from_slice_eq _ _ _ (by simp [hb, List.slice])]
  simp only [bind_ok]
  rw [hfrom]
  simp only [bind_ok]
  rw [copy_from_slice_eq _ _ _ (by simp [hs'])]
  simp only [bind_ok, encodeAdrs, Adrs.setTreeAddress]
  have h1 : a.tree / 256 ^ 8 = n / 256 ^ 8 := by
    rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hn]
  rw [h1]
  congr 2
  · apply Aeneas.Std.Array.ext
    rw [h2, Array.from_slice_val] <;> simp [hb, List.slice]
  · apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val] <;> simp [hs']

/-- The iterator of an array of which the entries `l` are left. -/
def intoIter {α : Type} (n : Std.Usize) (l : List α) : core.array.iter.IntoIter α n := l

/-- `next` on an array iterator with an entry left. -/
theorem intoIter_next_cons {α : Type} (n : Std.Usize) (x : α) (l : List α) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (intoIter n (x :: l)) =
      ok (some x, intoIter n l) := rfl

/-- `next` on an array iterator without an entry left. -/
theorem intoIter_next_nil {α : Type} (n : Std.Usize) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (intoIter n ([] : List α)) =
      ok (none, intoIter n []) := rfl

/-- **`to_32_bytes` is the serialization of FIPS 205.** -/
theorem to_32_bytes_eq (a : SLHDSA.Adrs) :
    ∃ r : Array Std.U8 32#usize, r.val = ofBytes a.toBytes ∧
      helpers.Adrs.to_32_bytes (encodeAdrs a) = ok r := by
  set parts : List (Array Std.U8 4#usize) := [beWord a.layer, beWord (a.tree / 256 ^ 8),
    beWord (a.tree / 256 ^ 4), beWord a.tree, beWord a.type, beWord a.word1, beWord a.word2,
    beWord a.word3] with hparts
  have hlen : ∀ i, ((parts.take i).flatMap (·.val)).length = 4 * min i 8 := by
    intro i
    have : ∀ l : List (Array Std.U8 4#usize), (l.flatMap (·.val)).length = 4 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    rw [this, List.length_take]
    simp [hparts]
  let ret : ℕ → Array Std.U8 32#usize := fun i =>
    Array.from ((parts.take i).flatMap (·.val) ++ List.replicate (32 - 4 * min i 8) 0#u8)
      (by rw [List.length_append, hlen]; simp; omega)
  refine ⟨ret 8, ?_, ?_⟩
  · simp only [ret, Array.from_val, hparts, Adrs.toBytes, Adrs.toBytesBE]
    rw [toByte_add a.tree 4 8, toByte_add a.tree 4 4]
    simp
  · have h0 : Array.repeat 32#usize 0#u8 = ret 0 := by
      apply Aeneas.Std.Array.ext
      simp [ret]
    have hz : (0#usize : Std.Usize) = usz (4 * 0) := eq_usz rfl
    rw [helpers.Adrs.to_32_bytes, h0]
    refine (bind_ok _ _).trans ?_
    change helpers.Adrs.to_32_bytes_loop
      (intoIter 8#usize (Array.make 8#usize parts (by simp [hparts])).val) _ _ = _
    rw [Array.make_val]
    unfold helpers.Adrs.to_32_bytes_loop
    rw [hz]
    refine loop_of_states _ (fun i => (intoIter _ (parts.drop i), ret i, usz (4 * i))) 8 (ret 8) ?_ ?_
    · intro i hi
      have hd : parts.drop i = parts[i]'(by simpa [hparts] using hi) :: parts.drop (i + 1) :=
        List.drop_eq_getElem_cons _
      have hb : (usz (4 * i)).val = 4 * i := usz_val (by omega)
      have hb' : (usz (4 * i + 4)).val = 4 * i + 4 := usz_val (by omega)
      have h4 : (4#usize : Std.Usize) = usz 4 := eq_usz rfl
      have e : usz (4 * i) + usz 4 = ok (usz (4 * i + 4)) := usz_add_ok (by omega)
      simp only [helpers.Adrs.to_32_bytes_loop.body, hd,
        intoIter_next_cons, bind_ok, uncurry_apply_pair, lift, h4, e]
      rw [array_index_mut_range _ _ _ (by omega) (by rw [hb']; simp; omega)]
      simp only [bind_ok, uncurry_apply_pair]
      rw [copy_from_slice_eq _ _ _ (by simp [List.slice, hb, hb']; omega)]
      simp only [bind_ok]
      refine congrArg (fun r => ok (cont (intoIter _ (parts.drop (i + 1)), r, usz (4 * i + 4)))) ?_
      apply Aeneas.Std.Array.ext
      simp only [Array.from_val, ret, hb]
      have hp : ((parts.take i).flatMap (·.val)).length = 4 * i := by rw [hlen]; omega
      have hset := setSlice!_append ((parts.take i).flatMap (·.val))
        (List.replicate (32 - 4 * min i 8) 0#u8) (parts[i]'(by simpa [hparts] using hi)).val
        (by simp; omega)
      rw [hp] at hset
      simp only [Array.to_slice, Slice.from_val]
      rw [hset, List.take_succ_eq_append_getElem (by simpa [hparts] using hi),
        List.flatMap_append]
      simp
      omega
    · simp only [helpers.Adrs.to_32_bytes_loop.body]
      rw [show parts.drop 8 = [] by simp [hparts]]
      simp only [intoIter_next_nil, bind_ok, uncurry_apply_pair]

end Bridge.SlhDsa
