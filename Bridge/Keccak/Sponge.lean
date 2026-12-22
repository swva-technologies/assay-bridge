module

public import Bridge.Refine.Byte
public import VCVio.Algorithms.Keccak

/-!
# The model's sponge, block by block

VCVio's `absorb` XORs one byte at a time into the state, and `squeezeXof` appends blocks. The
code works on words and writes into a buffer. This file rewrites the model in a form that both
share, without mentioning translated code:

* `absorb_eq`: absorbing is one `xorBlock` and one permutation per block, where the last block
  (`lastBlock`) holds the rest of the input and the padding;
* `toList_squeezeXof`: byte `k` of the output is byte `k % rate` of the state after `k / rate`
  further permutations (`xofByte`).
-/

@[expose] public section

open VCVio.Algorithms VCVio.Algorithms.Keccak

namespace Bridge.Keccak

open Bridge.Refine

/-! ## Definitions -/

/-- XOR a block of `q` words into the first `q` of 25 lanes. The bytes of the block are given by
`b`, and word `i` is the little-endian word of bytes `8 * i` to `8 * i + 7`. -/
def xorBlock (a : Array UInt64) (q : ℕ) (b : ℕ → UInt8) : Array UInt64 :=
  ((List.range 25).map fun i =>
    if i < q then a[i]! ^^^ leWord (fun k => b (8 * i + k)) else a[i]!).toArray

/-- Byte `k` of the lanes. -/
def laneByte (a : Array UInt64) (k : ℕ) : UInt8 := leByte a[k / 8]! (k % 8)

/-- Byte `k` of the unbounded output squeezed from the lanes `a`. -/
def xofByte (a : Array UInt64) (r k : ℕ) : UInt8 := laneByte (f1600^[k / r] a) (k % r)

/-- The last block absorbed for the message `l`: what is left of it after the full blocks, the
domain-separation byte, zeros, and the final padding bit. -/
def lastBlock (l : List UInt8) (r : ℕ) (pad : UInt8) (i : ℕ) : UInt8 :=
  let c := if i < l.length % r then l.getD (l.length / r * r + i) 0
    else if i = l.length % r then pad else 0
  if i = r - 1 then c ||| 0x80 else c

/-- Absorb the first `n` full blocks of the message `l`. -/
def absorbBlocks (l : List UInt8) (q n : ℕ) (a : Array UInt64) : Array UInt64 :=
  (List.range' 0 n).foldl
    (fun s b => f1600 (xorBlock s q fun i => l.getD (b * (8 * q) + i) 0)) a

/-! ## Lanes -/

@[simp] theorem size_xorBlock (a : Array UInt64) (q : ℕ) (b : ℕ → UInt8) :
    (xorBlock a q b).size = 25 := by
  simp [xorBlock]

/-- Only the first `8 * q` bytes of the block matter. -/
theorem xorBlock_congr (a : Array UInt64) (q : ℕ) {b c : ℕ → UInt8}
    (h : ∀ i < 8 * q, b i = c i) : xorBlock a q b = xorBlock a q c := by
  refine congrArg List.toArray (List.map_congr_left fun i _ => ?_)
  split_ifs with hi
  · rw [leWord_congr fun k hk => h (8 * i + k) (by omega)]
  · rfl

/-- The permutation returns 25 lanes. -/
@[simp] theorem size_f1600 (a : Array UInt64) : (f1600 a).size = 25 := by
  rw [f1600, List.range_succ (n := 23), List.foldl_append]
  simp [round]

/-! ## Absorbing -/

private theorem getElem_set! (a : Array UInt64) (j : ℕ) (x : UInt64) (k : ℕ)
    (h : k < (a.set! j x).size) :
    (a.set! j x)[k] = if j = k then x else a[k]'(by simpa using h) := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds (by simpa using h)

private theorem foldl_set!_same (l : List ℕ) (g : ℕ → UInt64) (j : ℕ) (a : Array UInt64)
    (hj : j < a.size) :
    l.foldl (fun s i => s.set! j (s[j]! ^^^ g i)) a =
      a.set! j (l.foldl (fun w i => w ^^^ g i) a[j]!) := by
  induction l generalizing a with
  | nil =>
    apply Array.ext (by simp)
    intro k h₁ h₂
    rw [getElem_set!]
    split_ifs with h
    · subst h
      simp [hj]
    · rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (by simpa using hj)]
    apply Array.ext (by simp)
    intro k h₁ h₂
    simp [hj]

private theorem foldl_xor_start (l : List ℕ) (g : ℕ → UInt64) (w : UInt64) :
    l.foldl (fun w i => w ^^^ g i) w = w ^^^ l.foldl (fun w i => w ^^^ g i) 0 := by
  induction l generalizing w with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih (w ^^^ g i), ih (0 ^^^ g i)]
    simp [UInt64.xor_assoc]

/-- The model's byte loop XORs a block into the lanes. -/
theorem foldl_byte_eq_xorBlock (a : Array UInt64) (ha : a.size = 25) (q : ℕ) (hq : q ≤ 25)
    (b : ℕ → UInt8) :
    (List.range' 0 (8 * q)).foldl (fun s i => s.set! (i / 8)
      (s[i / 8]! ^^^ ((b i).toNat.toUInt64 <<< (i % 8 * 8).toUInt64))) a = xorBlock a q b := by
  rw [← List.range_eq_range']
  induction q with
  | zero =>
    apply Array.ext (by simp [ha])
    intro i h₁ h₂
    simp [xorBlock] at h₁ ⊢
    simp [h₁]
  | succ q ih =>
    have hr : List.range (8 * (q + 1)) = List.range (8 * q) ++ (List.range 8).map (8 * q + ·) := by
      rw [Nat.mul_succ, List.range_add]
    have hstep : ∀ s : Array UInt64, (List.range 8).foldl (fun s i => s.set! ((8 * q + i) / 8)
        (s[(8 * q + i) / 8]! ^^^
          ((b (8 * q + i)).toNat.toUInt64 <<< ((8 * q + i) % 8 * 8).toUInt64))) s =
        (List.range 8).foldl (fun s i => s.set! q (s[q]! ^^^
          ((b (8 * q + i)).toNat.toUInt64 <<< (i * 8).toUInt64))) s := by
      intro s
      refine List.foldl_ext _ _ _ fun s i hi => ?_
      have hi' := List.mem_range.mp hi
      have h1 : (8 * q + i) / 8 = q := by omega
      have h2 : (8 * q + i) % 8 = i := by omega
      rw [h1, h2]
    rw [hr, List.foldl_append, ih (by omega), List.foldl_map, hstep,
      foldl_set!_same _ _ _ _ (by simp; omega), foldl_xor_start]
    apply Array.ext (by simp)
    intro i h₁ h₂
    have hi : i < 25 := by simpa using h₂
    have hq' : q < 25 := by omega
    rcases lt_trichotomy i q with h | h | h
    · have h' : i < q + 1 := by omega
      have h'' : q ≠ i := by omega
      rw [getElem_set!, ite_eq_right h'']
      simp only [xorBlock, List.getElem_toArray, List.getElem_map, List.getElem_range, h, h',
        ite_true]
    · subst h
      simp [xorBlock, hi, leWord]
    · have h' : ¬ i < q + 1 := by omega
      have h'' : q ≠ i := by omega
      have h''' : ¬ i < q := by omega
      rw [getElem_set!, ite_eq_right h'']
      simp only [xorBlock, List.getElem_toArray, List.getElem_map, List.getElem_range, h', h''',
        ite_false]

/-- The padding the model appends to a message of `n` bytes. -/
private def padding (n r : ℕ) (pad : UInt8) : List UInt8 :=
  if r - n % r = 1 then [pad ||| 0x80]
  else pad :: (List.replicate (r - n % r - 2) 0 ++ [0x80])

private theorem length_padding (n r : ℕ) (pad : UInt8) (hr : 0 < r) :
    (padding n r pad).length = r - n % r := by
  have := Nat.mod_lt n hr
  unfold padding
  split_ifs <;> simp <;> omega

/-- The bytes of the padding, as `lastBlock` describes them. -/
private theorem getD_padding (l : List UInt8) (r : ℕ) (pad : UInt8) (hr : 0 < r) (i : ℕ)
    (h : l.length % r ≤ i) (hi : i < r) :
    (padding l.length r pad).getD (i - l.length % r) 0 = lastBlock l r pad i := by
  have hm := Nat.mod_lt l.length hr
  unfold padding lastBlock
  by_cases h1 : r - l.length % r = 1
  · have h2 : i = l.length % r := by omega
    have h3 : i = r - 1 := by omega
    rw [ite_eq_left h1, ← h2, Nat.sub_self, ite_eq_right (lt_irrefl i), ite_eq_left rfl,
      ite_eq_left h3]
    rfl
  · rw [ite_eq_right h1]
    rcases Nat.eq_or_lt_of_le h with h2 | h2
    · have h3 : ¬ i = r - 1 := by omega
      simp [← h2, h2 ▸ h3]
    · obtain ⟨k, hk⟩ : ∃ k, i - l.length % r = k + 1 := ⟨i - l.length % r - 1, by omega⟩
      have h4 : ¬ i < l.length % r := by omega
      have h5 : ¬ i = l.length % r := by omega
      rw [hk, List.getD_cons_succ]
      by_cases h3 : i = r - 1
      · have : k = r - l.length % r - 2 := by omega
        simp [h3 ▸ h4, h3 ▸ h5, h3, this]
      · have : k < r - l.length % r - 2 := by omega
        simp [h4, h5, h3, List.getElem?_append, this]

private theorem getElem!_mk (l : List UInt8) (i : ℕ) :
    (ByteArray.mk l.toArray)[i]! = l.getD i 0 := by
  by_cases h : i < l.length
  · have h' : i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem!_pos (ByteArray.mk l.toArray) i h']
    simp [h, ByteArray.getElem_eq_getElem_data]
  · have h' : ¬ i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    rw [getElem!_neg (ByteArray.mk l.toArray) i h']
    simp [h]
    rfl

/-- Two folds over states of 25 lanes agree if their steps do. -/
private theorem foldl_congr_of_size (F G : Array UInt64 → ℕ → Array UInt64)
    (h : ∀ s b, s.size = 25 → F s b = G s b ∧ (G s b).size = 25) (l : List ℕ)
    (s : Array UInt64) (hs : s.size = 25) :
    l.foldl F s = l.foldl G s ∧ (l.foldl G s).size = 25 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons b l ih =>
    simp only [List.foldl_cons, (h s b hs).1]
    exact ih _ (h s b hs).2

/-- Absorbing keeps 25 lanes. -/
theorem size_absorbBlocks (l : List UInt8) (q n : ℕ) (a : Array UInt64) (ha : a.size = 25) :
    (absorbBlocks l q n a).size = 25 :=
  (foldl_congr_of_size _ _ (fun _ _ _ => ⟨rfl, size_f1600 _⟩) _ a ha).2

/-- The model's `absorb`, block by block. -/
theorem absorb_eq (l : List UInt8) (q : ℕ) (pad : UInt8) (hq : 0 < q) (hq' : q ≤ 25) :
    absorb ⟨l.toArray⟩ (8 * q) pad =
      f1600 (xorBlock (absorbBlocks l q (l.length / (8 * q)) (Array.replicate 25 0)) q
        (lastBlock l (8 * q) pad)) := by
  have hr : 0 < 8 * q := by omega
  have hl : (ByteArray.mk l.toArray).size = l.length := by simp [ByteArray.size]
  have hmod := Nat.mod_lt l.length hr
  have hpad : (ByteArray.mk l.toArray ++ ⟨(padding l.length (8 * q) pad).toArray⟩ : ByteArray) =
      ⟨(l ++ padding l.length (8 * q) pad).toArray⟩ := by
    apply ByteArray.ext
    simp
  have hsize : (ByteArray.mk (l ++ padding l.length (8 * q) pad).toArray).size / (8 * q) =
      l.length / (8 * q) + 1 := by
    have h1 : (ByteArray.mk (l ++ padding l.length (8 * q) pad).toArray).size =
        l.length + (8 * q - l.length % (8 * q)) := by
      simp [ByteArray.size, length_padding _ _ _ hr]
    have h2 : l.length + (8 * q - l.length % (8 * q)) =
        8 * q * (l.length / (8 * q) + 1) := by
      have := Nat.div_add_mod l.length (8 * q)
      rw [Nat.mul_succ]
      omega
    rw [h1, h2, Nat.mul_div_cancel_left _ hr]
  have hfold : absorb ⟨l.toArray⟩ (8 * q) pad =
      (List.range' 0 (l.length / (8 * q) + 1)).foldl (fun s b =>
        f1600 ((List.range' 0 (8 * q)).foldl (fun s i => s.set! (i / 8)
          (s[i / 8]! ^^^ (((l ++ padding l.length (8 * q) pad).getD (b * (8 * q) + i) 0
            ).toNat.toUInt64 <<< (i % 8 * 8).toUInt64))) s)) (Array.replicate 25 0) := by
    rw [← hsize]
    simp only [← getElem!_mk, ← hpad]
    unfold absorb padding
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      bind_pure_comp, map_pure, Std.Legacy.Range.size, hl]
    simp
  rw [hfold, (foldl_congr_of_size _ (fun s b => f1600 (xorBlock s q fun i =>
      (l ++ padding l.length (8 * q) pad).getD (b * (8 * q) + i) 0))
      (fun s b hs => ⟨by rw [foldl_byte_eq_xorBlock s hs q hq'], size_f1600 _⟩) _ _
      (by simp)).1, List.range'_1_concat, List.foldl_append]
  simp only [Nat.zero_add, List.foldl_cons, List.foldl_nil]
  have hblocks : (List.range' 0 (l.length / (8 * q))).foldl (fun s b => f1600 (xorBlock s q fun i =>
      (l ++ padding l.length (8 * q) pad).getD (b * (8 * q) + i) 0)) (Array.replicate 25 0) =
      absorbBlocks l q (l.length / (8 * q)) (Array.replicate 25 0) := by
    refine List.foldl_ext _ _ _ fun s b hb => ?_
    have hb' : b < l.length / (8 * q) := by simpa using hb
    refine congrArg f1600 (xorBlock_congr _ _ fun i hi => ?_)
    have h1 : b * (8 * q) + 8 * q ≤ l.length / (8 * q) * (8 * q) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hb'
    have h2 := Nat.div_mul_le_self l.length (8 * q)
    exact List.getD_append _ _ _ _ (by omega)
  rw [hblocks]
  refine congrArg f1600 (xorBlock_congr _ _ fun i hi => ?_)
  have h2 := Nat.div_add_mod' l.length (8 * q)
  by_cases h : i < l.length % (8 * q)
  · rw [List.getD_append _ _ _ _ (by omega)]
    have h3 : ¬ i = 8 * q - 1 := by omega
    simp only [lastBlock, h, h3, ite_true, ite_false]
  · rw [List.getD_append_right _ _ _ _ (by omega), ← getD_padding l _ pad hr i (by omega) hi]
    congr 1
    omega

/-! ## Squeezing -/

/-- One block squeezed by the model. -/
theorem toList_squeeze (a : Array UInt64) (n : ℕ) :
    (squeeze a n).data.toList = (List.range n).map (laneByte a) := by
  apply List.ext_getElem (by simp [squeeze])
  intro i h₁ h₂
  simp [squeeze, laneByte, leByte]

private theorem squeezeFullBlocks_eq (a : Array UInt64) (r m : ℕ) (hr : 0 < r) :
    (squeezeFullBlocks a r m).1 = f1600^[m] a ∧
      (squeezeFullBlocks a r m).2.data.toList = (List.range (m * r)).map (xofByte a r) := by
  induction m with
  | zero => simp [squeezeFullBlocks]
  | succ m ih =>
    refine ⟨by simp only [squeezeFullBlocks, ih.1, Function.iterate_succ_apply'], ?_⟩
    simp only [squeezeFullBlocks, ByteArray.data_append, Array.toList_append, ih.2, ih.1,
      toList_squeeze, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    have h1 : (m * r + i) / r = m := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hi', Nat.add_zero]
    have h2 : (m * r + i) % r = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    simp only [xofByte, Function.comp_apply, h1, h2]

/-- The bytes of the model's output. -/
theorem toList_squeezeXof (a : Array UInt64) (r n : ℕ) (hr : 0 < r) :
    (squeezeXof a r n).data.toList = (List.range n).map (xofByte a r) := by
  have hn : List.range n = List.range (n / r * r + n % r) := by rw [Nat.div_add_mod']
  obtain ⟨h1, h2⟩ := squeezeFullBlocks_eq a r (n / r) hr
  rw [squeezeXof, ite_eq_right hr.ne', hn, List.range_add, List.map_append, List.map_map]
  simp only [ByteArray.data_append, Array.toList_append, h1, h2, toList_squeeze]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have hi' : i < r := (List.mem_range.mp hi).trans (Nat.mod_lt _ hr)
  have h3 : (n / r * r + i) / r = n / r := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt hi', Nat.add_zero]
  have h4 : (n / r * r + i) % r = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
  simp only [xofByte, Function.comp_apply, h3, h4]

end Bridge.Keccak
