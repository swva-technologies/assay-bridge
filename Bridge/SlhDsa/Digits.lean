module

public import Bridge.Refine.Array
public import Bridge.Refine.Loop
public import Bridge.SlhDsa.Address
public import HashSig.SLHDSA.Encoding

/-!
# Integers and digits from bytes

FIPS 205 § 4.4 in the translated code: `to_int` (Algorithm 2), `to_byte` (Algorithm 3) and
`base_2b` (Algorithm 4). The code of `base_2b` keeps the bytes read so far in a `u32` that
overflows, the model in a natural number; a digit is the same as long as it lies in the low
32 bits.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow SLHDSA Bridge.Refine fips205

namespace Bridge.SlhDsa

/-- A byte as a `u64`. -/
theorem from_u8_u64 (x : Std.U8) : core.convert.num.FromU64U8.from x = u64 (toUInt8 x).toNat := by
  rw [← u64_of_val (core.convert.num.FromU64U8.from x)]
  refine congrArg u64 ?_
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by norm_num)

/-- A byte as a `u32`. -/
theorem from_u8_u32 (x : Std.U8) : core.convert.num.FromU32U8.from x = u32 (toUInt8 x).toNat := by
  refine eq_u32 ?_
  change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact x.bv.isLt.trans (by norm_num)

/-! ## `to_int` -/

/-- **`to_int` is FIPS 205's `toInt`**, modulo `2^64`, on the first `n` bytes. -/
theorem to_int_eq (x : Slice Std.U8) (n : ℕ) (hn : x.val.length = n) (hn8 : n ≤ 8) :
    helpers.to_int x (u32 n) = ok (u64 (toInt ((toBytes x.val).take n))) := by
  have hstep : ∀ i < n, toInt ((toBytes x.val).take (i + 1)) =
      toInt ((toBytes x.val).take i) * 2 ^ 8 + (toUInt8 (x.val.getD i 0#u8)).toNat := by
    intro i hi
    have hi' : i < (toBytes x.val).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hi', toInt_append_byte]
    simp [toBytes, List.getD_eq_getElem?_getD, show i < x.val.length by omega]
  have h32 : n < 2 ^ 32 := by omega
  have hbyte : ∀ i, (toUInt8 (x.val.getD i 0#u8)).toNat < 2 ^ 8 := fun i => UInt8.toNat_lt _
  have hp : ∀ i < n, (256 : ℕ) ^ ((toBytes x.val).take i).length ≤ 256 ^ 7 := fun i hi =>
    Nat.pow_le_pow_right (by norm_num) (by simp; omega)
  have hsum : ∀ i < n, toInt ((toBytes x.val).take i) * 2 ^ 8 +
      (toUInt8 (x.val.getD i 0#u8)).toNat < 2 ^ 64 := by
    intro i hi
    have h1 : toInt ((toBytes x.val).take i) + 1 ≤ 256 ^ 7 :=
      (toInt_lt_pow ((toBytes x.val).take i)).trans_le (hp i hi)
    calc _ < toInt ((toBytes x.val).take i) * 2 ^ 8 + 2 ^ 8 := Nat.add_lt_add_left (hbyte i) _
      _ = (toInt ((toBytes x.val).take i) + 1) * 2 ^ 8 := by ring
      _ ≤ 256 ^ 7 * 2 ^ 8 := Nat.mul_le_mul_right _ h1
      _ = 2 ^ 64 := by norm_num
  have a1 : Slice.len x = usz n := eq_usz (by simp [hn])
  have a2 : u32 n ≤ 8#u32 := by
    change (u32 n).val ≤ 8
    rwa [u32_val h32]
  simp only [helpers.to_int, massert_of a1, massert_of a2, core.slice.Slice.iter, lift, bind_ok, cast_u32 h32,
    core.iter.traits.iterator.Iterator.take.trait_default, helpers.to_int_loop]
  refine (bind_ok _ _).trans ?_
  refine loop_of_states _ (fun i => ((⟨⟨x, i⟩, usz (n - i)⟩, u64 (toInt ((toBytes x.val).take i))) :
    core.iter.adapters.take.Take (core.slice.iter.Iter Std.U8) × Std.U64)) n _ ?_ ?_
  · intro i hi
    have h1 : n - i = n - (i + 1) + 1 := by omega
    have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
    simp only [helpers.to_int_loop.body]
    rw [h1, take_next x i _ 0#u8 (by omega) (by omega)]
    simp only [bind_ok, uncurry_apply_pair, lift, h8, u64_shl_ok _ (show 8 < 64 by norm_num),
      from_u8_u64, u64_add_ok (hsum i hi), hstep i hi]
  · simp only [helpers.to_int_loop.body, Nat.sub_self]
    rw [take_next_done]
    simp only [bind_ok, uncurry_apply_pair]

/-! ## `to_byte` -/

/-- **`to_byte` is FIPS 205's `toByte`** for two bytes. -/
theorem to_byte_two_eq (x : ℕ) (hx : x < 2 ^ 32) :
    ∃ r : Array Std.U8 2#usize, r.val = ofBytes (toByte x 2) ∧
      helpers.to_byte (u32 x) (u32 2) = ok r := by
  obtain ⟨l₀, h₀⟩ := to_le_bytes_head_u32 x
  obtain ⟨l₁, h₁⟩ := to_le_bytes_head_u32 (x / 2 ^ 8)
  let b : ℕ → Std.U8 := fun n => ofUInt8 (UInt8.ofNat (n % 256))
  let r : ℕ → Array Std.U8 2#usize := fun
    | 0 => Array.make 2#usize [0#u8, 0#u8]
    | 1 => Array.make 2#usize [0#u8, b x]
    | _ => Array.make 2#usize [b (x / 2 ^ 8), b x]
  refine ⟨r 2, ?_, ?_⟩
  · rw [toByte_succ, toByte_succ]
    simp [r, b, toByte, VCVio.Algorithms.Encoding.natToBytesBE, ofBytes]
  · have hr : Array.repeat 2#usize 0#u8 = r 0 := Aeneas.Std.Array.ext _ _ (by simp [r])
    have h0 : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
    have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
    have h1 : (1#u32 : Std.U32) = u32 1 := eq_u32 rfl
    have hn : ((LEN2 * LGW) : Result Std.U32) = ok (u32 12) := by
      rw [show LEN2 = u32 3 by simp only [global_simps]; exact eq_u32 rfl,
        show LGW = u32 4 by simp only [global_simps]; exact eq_u32 rfl]
      exact u32_mul_ok (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2#u32 : Std.U32) = u32 2 := eq_u32 rfl
    simp only [helpers.to_byte, hr, hn, h8, h2, bind_ok, massert_of,
      u32_div_ceil (show 12 < 2 ^ 32 by norm_num) (show 8 < 2 ^ 32 by norm_num) (by norm_num)]
    rw [helpers.to_byte_loop, h0]
    have hx0 : u32 x = u32 (x / 2 ^ (8 * 0)) := by simp
    rw [hx0]
    refine loop_of_states _ (fun i => ((⟨u32 i, u32 2⟩, r i, u32 (x / 2 ^ (8 * i))) :
      core.ops.range.Range Std.U32 × Array Std.U8 2#usize × Std.U32)) 2 _ ?_ ?_
    · intro i hi
      simp only [helpers.to_byte_loop.body]
      rw [next_u32 hi (by norm_num)]
      simp only [bind_ok, uncurry_apply_pair, lift, h1, h8,
        u32_sub_ok (show 2 < 2 ^ 32 by norm_num) (show 1 ≤ 2 by norm_num),
        u32_sub_ok (show 2 - 1 < 2 ^ 32 by norm_num) (show i ≤ 2 - 1 by omega), cast_u32 (show 2 - 1 - i < 2 ^ 32 by omega),
        u32_shr_ok ((Nat.div_le_self _ _).trans_lt hx) (show 8 < 32 by norm_num),
        Nat.div_div_eq_div_mul, ← pow_add]
      have hv : (usz (2 - 1 - i)).val = 2 - 1 - i := usz_val (by omega)
      rw [index_eq _ _ 0#u8 (by simp)]
      simp only [bind_ok]
      rw [update_eq _ _ _ (by rw [hv]; simp)]
      simp only [bind_ok]
      have key : Array.from ((r i).val.set (usz (2 - 1 - i)).val
          ((core.num.U32.to_le_bytes (u32 (x / 2 ^ (8 * i)))).val.getD (0#usize : Usize).val 0#u8))
          (by simp) = r (i + 1) := by
        apply Aeneas.Std.Array.ext
        rw [Array.from_val, hv]
        interval_cases i
        · simp [r, h₀, b]
        · rw [show 8 * 1 = 8 by rfl, h₁]
          simp [r, b]
      rw [key, show 8 * i + 8 = 8 * (i + 1) by ring]
    · simp only [helpers.to_byte_loop.body]
      rw [next_u32_done]
      simp only [bind_ok, uncurry_apply_pair]

/-! ## `base_2b` -/

/-- The inner loop: read bytes until `b` bits are there. -/
theorem base_2b_fill_eq (x : Slice Std.U8) (hx : x.val.length < 2 ^ 32) (b : ℕ) (hb : b ≤ 24) :
    ∀ (k inn total bits : ℕ), b - bits ≤ k → inn ≤ x.val.length → bits < b + 8 →
      b ≤ bits + 8 * (x.val.length - inn) →
      ∃ inn' total' bits', b ≤ bits' ∧ bits' < b + 8 ∧ inn' ≤ x.val.length ∧
        8 * inn' + bits = 8 * inn + bits' ∧
        base2bFill b ((toBytes x.val).drop inn) total bits =
          ((toBytes x.val).drop inn', total', bits') ∧
        helpers.base_2b_loop0_loop0 x (u32 b) (usz inn) (u32 bits) (u32 total) =
          ok (usz inn', u32 bits', u32 total') := by
  have hlt : ∀ bits, bits < b + 8 → (u32 bits < u32 b ↔ bits < b) := by
    intro bits h
    change (u32 bits).val < (u32 b).val ↔ _
    rw [u32_val (by omega), u32_val (by omega)]
  have hstop : ∀ inn total bits, b ≤ bits → bits < b + 8 →
      base2bFill b ((toBytes x.val).drop inn) total bits =
        ((toBytes x.val).drop inn, total, bits) ∧
      helpers.base_2b_loop0_loop0 x (u32 b) (usz inn) (u32 bits) (u32 total) =
        ok (usz inn, u32 bits, u32 total) := by
    intro inn total bits h h'
    constructor
    · cases (toBytes x.val).drop inn with
      | nil => rfl
      | cons y l => rw [base2bFill, ite_eq_left h]
    · rw [helpers.base_2b_loop0_loop0, loop]
      simp only [helpers.base_2b_loop0_loop0.body, hlt bits h',
        show ¬ bits < b by omega, ite_false, bind_ok]
  intro k
  induction k with
  | zero =>
    intro inn total bits hk hinn hbits _
    exact ⟨inn, total, bits, by omega, hbits, hinn, by omega, hstop inn total bits (by omega) hbits⟩
  | succ k ih =>
    intro inn total bits hk hinn hbits henough
    by_cases h : b ≤ bits
    · exact ⟨inn, total, bits, h, hbits, hinn, by omega, hstop inn total bits h hbits⟩
    have hinn' : inn < x.val.length := by omega
    have hcons : (toBytes x.val).drop inn =
        toUInt8 (x.val.getD inn 0#u8) :: (toBytes x.val).drop (inn + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hinn')]
      simp [toBytes, List.getD_eq_getElem?_getD, hinn']
    obtain ⟨inn', total', bits', h1, h2, h3, h4, h5, h6⟩ := ih (inn + 1)
      (total * 256 + (toUInt8 (x.val.getD inn 0#u8)).toNat) (bits + 8) (by omega) hinn'
      (by omega) (by omega)
    refine ⟨inn', total', bits', h1, h2, h3, by omega, ?_, ?_⟩
    · rw [hcons, base2bFill, ite_eq_right h, h5]
    · rw [helpers.base_2b_loop0_loop0, loop]
      have hidx : Slice.index_usize x (usz inn) = ok (x.val.getD inn 0#u8) := by
        have hv : (usz inn).val = inn := usz_val (by omega)
        simp [Slice.index_usize, hv, hinn', List.getD_eq_getElem?_getD]
      have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
      have h1' : (1#usize : Std.Usize) = usz 1 := eq_usz rfl
      simp only [helpers.base_2b_loop0_loop0.body, hlt bits hbits,
        show bits < b by omega, ite_true, bind_ok, lift, h8, h1', hidx, from_u8_u32,
        u32_shl_ok _ (show 8 < 32 by norm_num), u32_shl_add_ok _ (UInt8.toNat_lt _),
        u32_add_ok (show bits + 8 < 2 ^ 32 by omega),
        usz_add_ok (show inn + 1 < 2 ^ 32 by omega)]
      rw [helpers.base_2b_loop0_loop0] at h6
      simpa only [helpers.base_2b_loop0_loop0.body, lift, bind_ok, h8, h1', from_u8_u32,
        show (256 : ℕ) = 2 ^ 8 by norm_num] using h6

/-- The state of the model before digit `i`: the bytes left, the bytes read, and the number of
bits not used yet. -/
def digitState (x : List UInt8) (b : ℕ) : ℕ → List UInt8 × ℕ × ℕ
  | 0 => (x, 0, 0)
  | i + 1 =>
    let r := base2bFill b (digitState x b i).1 (digitState x b i).2.1 (digitState x b i).2.2
    (r.1, r.2.1, r.2.2 - b)

/-- Digit `i` from the state after it. -/
def digitAt (x : List UInt8) (b i : ℕ) : ℕ :=
  ((digitState x b (i + 1)).2.1 >>> (digitState x b (i + 1)).2.2) % 2 ^ b

/-- `base2b` in terms of the states. -/
theorem base2b_eq_map (x : List UInt8) (b n : ℕ) :
    base2b x b n = (List.range n).map (digitAt x b) := by
  suffices h : ∀ (n i : ℕ), base2bGo b n (digitState x b i).1 (digitState x b i).2.1
      (digitState x b i).2.2 = (List.range' i n).map (digitAt x b) by
    rw [List.range_eq_range']
    exact h n 0
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    rw [base2bGo, List.range'_succ, List.map_cons, ← ih (i + 1)]
    rfl

/-- **`base_2b` is FIPS 205's `base_2^b`**: it fills the slice with the digits of the model. -/
theorem base_2b_eq (x : Slice Std.U8) (hx : x.val.length < 2 ^ 32) (b n : ℕ) (h0 : 0 < b)
    (hb : b < 16) (s : Slice Std.U32) (hs : s.val.length = n) (hn32 : n < 2 ^ 27)
    (hn : n * b ≤ 8 * x.val.length) :
    ∃ o : Slice Std.U32, o.val = (base2b (toBytes x.val) b n).map u32 ∧
      helpers.base_2b x (u32 b) (u32 n) s = ok o := by
  set X := toBytes x.val with hX
  let g : ℕ → Std.U32 := fun i => u32 (digitAt X b i)
  -- What is known of the state before digit `i`.
  have inv : ∀ i ≤ n, ∃ inn, (digitState X b i).1 = X.drop inn ∧ inn ≤ x.val.length ∧
      8 * inn = i * b + (digitState X b i).2.2 ∧ (digitState X b i).2.2 < 8 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, by simp [digitState], by omega, by simp [digitState],
        by simp [digitState]⟩
    | succ i ih =>
      intro hi
      obtain ⟨inn, h1, h2, h3, h4⟩ := ih (by omega)
      have hle : (i + 1) * b ≤ n * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, Nat.one_mul] at hle ⊢
      obtain ⟨inn', total', bits', k1, k2, k3, k4, k5, _⟩ := base_2b_fill_eq x hx b (by omega) _ inn
        (digitState X b i).2.1 (digitState X b i).2.2 le_rfl h2 (by omega) (by omega)
      have hst : digitState X b (i + 1) = (X.drop inn', total', bits' - b) := by
        rw [digitState, h1, k5]
      rw [hst]
      exact ⟨inn', rfl, k3, by simp only; omega, by simp only; omega⟩
  have hin : ∀ i, ∃ inn, i ≤ n → (digitState X b i).1 = X.drop inn ∧ inn ≤ x.val.length ∧
      8 * inn = i * b + (digitState X b i).2.2 ∧ (digitState X b i).2.2 < 8 := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨inn, h⟩ := inv i hi
      exact ⟨inn, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose inn hinn using hin
  have hinn0 : inn 0 = 0 := by
    have := (hinn 0 (by omega)).2.2
    simp [digitState] at this
    exact this
  have hout := putAll_val g n ⟨s, n⟩ (by simp [hs])
  refine ⟨(putAll g n ⟨s, n⟩).slice, ?_, ?_⟩
  · rw [hout, base2b_eq_map, List.map_map, List.drop_eq_nil_of_le (by simp [hs]),
      List.append_nil]
    rfl
  have hz : (0#usize : Std.Usize) = usz (inn 0) := by rw [hinn0]; exact eq_usz rfl
  have hz' : (0#u32 : Std.U32) = u32 0 := eq_u32 rfl
  have hloop : helpers.base_2b_loop0 ⟨s, 0⟩ (fun im => im) x (u32 b) 0#usize 0#u32 0#u32 =
      ok (putAll g n ⟨s, n⟩) := by
    rw [helpers.base_2b_loop0, hz, hz']
    refine loop_of_states _ (fun i => ((⟨s, i⟩, putAll g i, usz (inn i),
      u32 (digitState X b i).2.2, u32 (digitState X b i).2.1) :
      core.slice.iter.IterMut Std.U32 × (core.slice.iter.IterMut Std.U32 →
        core.slice.iter.IterMut Std.U32) × Std.Usize × Std.U32 × Std.U32)) n _ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2, h3, h4⟩ := hinn i (by omega)
      obtain ⟨h1', h2', h3', h4'⟩ := hinn (i + 1) (by omega)
      have hle : (i + 1) * b ≤ n * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, Nat.one_mul] at hle h3'
      obtain ⟨inn', total', bits', k1, k2, k3, k4, k5, k6⟩ := base_2b_fill_eq x hx b (by omega) _ (inn i)
        (digitState X b i).2.1 (digitState X b i).2.2 le_rfl h2 (by omega) (by omega)
      have hst : digitState X b (i + 1) = (X.drop inn', total', bits' - b) := by
        rw [digitState, h1, k5]
      have hdig : g i = u32 ((total' >>> (bits' - b)) % 2 ^ b) := by
        simp only [g, digitAt, hst]
      have hii : inn (i + 1) = inn' := by
        rw [hst] at h3'
        simp only at h3'
        omega
      have hmod : u32 total' = u32 (total' % 2 ^ 32) := by
        apply UScalar.eq_of_val_eq
        rw [u32_val_mod, u32_val_mod, Nat.mod_mod]
      have hdiv : total' % 2 ^ 32 / 2 ^ (bits' - b) % 2 ^ b = total' >>> (bits' - b) % 2 ^ b := by
        rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self,
          ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
        rw [← pow_add]
        exact pow_dvd_pow 2 (by omega)
      have h32 : (32#u32 : Std.U32) = u32 32 := eq_u32 rfl
      simp only [helpers.base_2b_loop0.body]
      rw [iterMut_next s i 0#u32 (by omega)]
      simp only [bind_ok, uncurry_apply_pair, k6, lift, h32,
        u32_sub_ok (show bits' < 2 ^ 32 by omega) k1,
        u32_sub_ok (show 32 < 2 ^ 32 by norm_num) (show b ≤ 32 by omega),
        u32_max_shr_ok h0 (show b ≤ 32 by omega)]
      rw [hmod, u32_shr_ok (Nat.mod_lt _ (by norm_num)) (by omega)]
      simp only [bind_ok]
      rw [u32_and_mask _ (by omega), hdiv,
        ← hdig, ← hmod, hst, hii]
      rfl
    · simp only [helpers.base_2b_loop0.body]
      have hd := iterMut_next_done s
      rw [hs] at hd
      rw [hd]
      simp only [bind_ok, uncurry_apply_pair]
  have hnb : n * b < 2 ^ 31 := by nlinarith
  have h8 : (8#u32 : Std.U32) = u32 8 := eq_u32 rfl
  have a1 : Slice.len x ≥ usz ((n * b + 8 - 1) / 8) := by
    change (usz _).val ≤ (Slice.len x).val
    rw [usz_val (by omega)]
    simp
    omega
  have a2 : u32 b < 16#u32 := by
    change (u32 b).val < 16
    rwa [u32_val (by omega)]
  have a3 : usz n = Slice.len s := (eq_usz (by simp [hs])).symm
  simp only [helpers.base_2b, h8, u32_mul_ok (show n < 2 ^ 32 by omega) (show b < 2 ^ 32 by omega)
    (show n * b < 2 ^ 32 by omega),
    u32_div_ceil (show n * b < 2 ^ 32 by omega) (show 8 < 2 ^ 32 by norm_num) (by norm_num), lift,
    cast_u32 (show (n * b + 8 - 1) / 8 < 2 ^ 32 by omega), cast_u32 (show n < 2 ^ 32 by omega),
    massert_of a1, massert_of a2, massert_of a3, core.slice.Slice.iter_mut, bind_ok, uncurry_apply_pair]
  rw [hloop]
  simp only [bind_ok]

end Bridge.SlhDsa
