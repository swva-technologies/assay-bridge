module

public import Bridge.Keccak.Absorb

/-!
# The translated squeeze phase

`store_block` writes the bytes of the lanes to the output, whole words first and then what is left
of the last one. The loop over the blocks writes the unbounded output `xofByte` of the sponge.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-- Byte `k` of the lanes, as the implementation's type. -/
def outByte (a : _root_.Array UInt64) (k : ℕ) : U8 := ofUInt8 (laneByte a k)

/-- Lane `i` read as the code does, by its coordinates. -/
theorem get_ij_eq (a : _root_.Array UInt64) (ha : a.size = 25) (i c d : Usize) (hi : i.val < 25)
    (hc : c.val = i.val / 5) (hd : d.val = i.val % 5) :
    traits.get_ij laneInst (ofLanes a).st c d = ok (ofUInt64 a[i.val]!) := by
  obtain ⟨k, hk, hget, -⟩ := ij_eq c d (by omega)
  have v : k.val = i.val := by omega
  rw [hget, index_eq _ _ 0#u64 (by rw [v]; exact hi), v, val_ofLanes a ha]
  simp [List.getD_eq_getElem?_getD, ha, hi]

/-- The bytes of lane `i`. -/
theorem to_le_bytes_lane (a : _root_.Array UInt64) (i : ℕ) :
    (core.num.U64.to_le_bytes (ofUInt64 a[i]!)).val =
      (List.range 8).map fun k => outByte a (8 * i + k) := by
  rw [to_le_bytes_val]
  refine List.map_congr_left fun k hk => ?_
  have : k < 8 := by simpa using hk
  rw [outByte, laneByte, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]

/-- The loop of `store_block` writes whole words. -/
theorem store_block_loop_eq (a : _root_.Array UInt64) (ha : a.size = 25) (out : Slice U8)
    (start e : Usize) (he : e.val ≤ 25) (hlen : start.val + 8 * e.val ≤ out.val.length) :
    ∃ out' : Slice U8, simd.portable.store_block_loop ⟨0#usize, e⟩ (ofLanes a).st out start =
      ok out' ∧ out'.val = overwrite out.val start.val (8 * e.val) (outByte a) := by
  have hmax : out.val.length ≤ Usize.max := out.property
  let step : Slice U8 → ℕ → Slice U8 := fun s i =>
    Slice.from (overwrite s.val (start.val + 8 * i) 8 fun k => outByte a (8 * i + k)) (by simp)
  have key := loop_range_eq_foldl_of_inv
    (fun (iter1, out1) => simd.portable.store_block_loop.body (ofLanes a).st start iter1 out1)
    id step (fun s => s.val.length = out.val.length) 0#usize e ?_ ?_ out rfl
  · refine ⟨_, key, ?_⟩
    have h0 : (0#usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]
    have : ∀ n, ((List.range' 0 n).foldl step out).val =
        overwrite out.val start.val (8 * n) (outByte a) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range'_concat, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, step, Slice.from_val, ih, Nat.zero_add,
          Nat.one_mul]
        rw [overwrite_overwrite, Nat.mul_succ]
    exact this _
  · intro i s _ hi hs
    refine ⟨by simp [step, hs], ?_⟩
    obtain ⟨i', hi', hnext⟩ := next_of_lt i e hi
    refine ⟨i', hi', ?_⟩
    have h8 : (8#usize).val = 8 := rfl
    obtain ⟨c, hc, hdiv⟩ := div_eq i 5#usize (by decide)
    obtain ⟨d, hd, hmod⟩ := mod_eq i 5#usize (by decide)
    have v1 := val_wrapping_mul 8#usize i (by rw [h8]; omega)
    rw [h8] at v1
    have v2 := val_wrapping_add start (Usize.wrapping_mul 8#usize i) (by omega)
    have v3 := val_wrapping_add (Usize.wrapping_add start (Usize.wrapping_mul 8#usize i)) 8#usize
      (by omega)
    rw [h8] at v3
    have e1 : 8#usize * i = ok _ := usize_mul (by rw [h8]; omega)
    have e2 : start + Usize.wrapping_mul 8#usize i = ok _ := usize_add (by omega)
    have e3 : Usize.wrapping_add start (Usize.wrapping_mul 8#usize i) + 8#usize = ok _ :=
      usize_add (by rw [h8]; omega)
    simp only [simd.portable.store_block_loop.body, hnext, bind_ok, lift, id, uncurry_apply_pair,
      hdiv, hmod, e1, e2, e3]
    rw [get_ij_eq a ha i c d (by omega) hc hd]
    simp only [bind_ok]
    rw [index_mut_range _ _ _ (by omega) (by omega)]
    simp only [bind_ok, uncurry_apply_pair]
    rw [copy_from_slice_eq _ _ _ (by
      simp only [Slice.from_val, Array.to_slice, List.slice, List.length_take, List.length_drop,
        to_le_bytes_lane, List.length_map, List.length_range]
      omega)]
    simp only [bind_ok, step, Slice.from_val, Array.to_slice, v2, v1, to_le_bytes_lane]
    refine congrArg (fun x => ok (cont ((⟨i', e⟩ : core.ops.range.Range Usize), x)))
      (from_congr _ ?_)
    rw [setSlice!_eq_overwrite _ _ _ _ (by omega)]
  · intro i t hi
    simp [simd.portable.store_block_loop.body, next_of_not_lt i _ hi]

/-- `store_block` writes the first `len` bytes of the lanes. -/
theorem store_block_eq (r : Usize) (a : _root_.Array UInt64) (ha : a.size = 25) (out : Slice U8)
    (start len : Usize) (hl : len.val ≤ 200) (hlen : start.val + len.val ≤ out.val.length) :
    ∃ out' : Slice U8, simd.portable.store_block r (ofLanes a).st out start len =
      ok out' ∧ out'.val = overwrite out.val start.val len.val (outByte a) := by
  have hmax : out.val.length ≤ Usize.max := out.property
  have h8 : (8#usize).val = 8 := rfl
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨n, hn, hdiv⟩ := div_eq len 8#usize (by decide)
  obtain ⟨m, hm, hmod⟩ := mod_eq len 8#usize (by decide)
  rw [h8] at hn hm
  obtain ⟨o, ho, hov⟩ := store_block_loop_eq a ha out start n (by omega) (by omega)
  simp only [simd.portable.store_block, hdiv, hmod, bind_ok, ho]
  by_cases hm0 : m.val = 0
  · rw [ite_eq_right (by scalar_tac)]
    exact ⟨o, rfl, by rw [hov, show 8 * n.val = len.val by omega]⟩
  · rw [ite_eq_left (by scalar_tac)]
    obtain ⟨c, hc, hdiv⟩ := div_eq n 5#usize (by decide)
    obtain ⟨d, hd, hmod⟩ := mod_eq n 5#usize (by decide)
    have hol : o.val.length = out.val.length := by simp [hov]
    have v1 := val_wrapping_add start len (by omega)
    have v2 := val_wrapping_sub (Usize.wrapping_add start len) m (by omega)
    have v3 := val_wrapping_add (Usize.wrapping_sub (Usize.wrapping_add start len) m) m (by omega)
    have e1 : start + len = ok _ := usize_add (by omega)
    have e2 : Usize.wrapping_add start len - m = ok _ := usize_sub (by omega)
    have e3 : Usize.wrapping_sub (Usize.wrapping_add start len) m + m = ok _ :=
      usize_add (by omega)
    simp only [bind_ok, lift, hdiv, hmod, e1, e2, e3]
    rw [get_ij_eq a ha n c d (by omega) hc hd]
    simp only [bind_ok]
    rw [index_mut_range _ _ _ (by omega) (by omega)]
    simp only [bind_ok, uncurry_apply_pair]
    rw [array_index_to _ _ (by simp; omega)]
    simp only [bind_ok]
    rw [copy_from_slice_eq _ _ _ (by
      simp only [Slice.from_val, List.slice, List.length_take, List.length_drop,
        to_le_bytes_lane, List.length_map, List.length_range]
      omega)]
    simp only [bind_ok]
    refine ⟨_, rfl, ?_⟩
    have hb : (List.range 8).take m.val = List.range m.val := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have hp : (Usize.wrapping_sub (Usize.wrapping_add start len) m).val =
        start.val + 8 * n.val := by omega
    simp only [Slice.from_val, to_le_bytes_lane, List.slice, List.drop_zero, Nat.sub_zero,
      ← List.map_take, hb, hp]
    rw [setSlice!_eq_overwrite _ _ _ _ (by omega), hov, overwrite_overwrite,
      show 8 * n.val + m.val = len.val by omega]

/-! ## The squeeze phase -/

/-- Byte `k` of the unbounded output, as the implementation's type. -/
def xofOut (a : _root_.Array UInt64) (r k : ℕ) : U8 := ofUInt8 (xofByte a r k)

/-- Block `i` of the unbounded output is read from the lanes after `i` permutations. -/
theorem outByte_iterate (a : _root_.Array UInt64) (r i k : ℕ) (hk : k < r) :
    outByte (Keccak.f1600^[i] a) k = xofOut a r (i * r + k) := by
  have hr : 0 < r := by omega
  rw [outByte, xofOut, xofByte, Nat.mul_comm, Nat.mul_add_div hr, Nat.mul_add_mod,
    Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, Nat.add_zero]

/-- Permuting keeps 25 lanes. -/
theorem size_iterate (a : _root_.Array UInt64) (ha : a.size = 25) (i : ℕ) :
    (Keccak.f1600^[i] a).size = 25 := by
  cases i with
  | zero => exact ha
  | succ i => rw [Function.iterate_succ_apply']; exact size_f1600 _

/-- Writing block `i` after the first `i` blocks extends the output by one block. -/
theorem overwrite_block (a : _root_.Array UInt64) (l : List U8) (r i n : ℕ) (hn : n ≤ r) :
    overwrite (overwrite l 0 (i * r) (xofOut a r)) (i * r) n (outByte (Keccak.f1600^[i] a)) =
      overwrite l 0 (i * r + n) (xofOut a r) := by
  rw [overwrite_congr _ _ _ fun k hk => outByte_iterate a r i k (by omega)]
  have h := overwrite_overwrite l 0 (i * r) n (xofOut a r)
  rwa [Nat.zero_add] at h

/-- The second loop of `keccak1` squeezes the full blocks after the first. -/
theorem keccak1_loop1_eq (r n : Usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (hr : r.val ≤ 200) (hn0 : 1 ≤ n.val) (l : List U8) (s : Slice U8)
    (hs : s.val = overwrite l 0 r.val (xofOut a r.val)) (hn : n.val * r.val ≤ l.length) :
    ∃ s' : Slice U8, portable.keccak1_loop1 r ⟨1#usize, n⟩ s (ofLanes a) =
        ok (s', ofLanes (Keccak.f1600^[n.val - 1] a)) ∧
      s'.val = overwrite l 0 (n.val * r.val) (xofOut a r.val) := by
  have hl : s.val.length = l.length := by simp [hs]
  have hmax : s.val.length ≤ Usize.max := s.property
  have h1 : (1#usize).val = 1 := rfl
  let step : Slice U8 × _root_.Array UInt64 → ℕ → Slice U8 × _root_.Array UInt64 := fun t i =>
    (Slice.from (overwrite t.1.val (i * r.val) r.val (outByte (Keccak.f1600 t.2))) (by simp),
      Keccak.f1600 t.2)
  have hstep : ∀ m, ((List.range' 1 m).foldl step (s, a)).2 = Keccak.f1600^[m] a ∧
      ((List.range' 1 m).foldl step (s, a)).1.val =
        overwrite l 0 ((m + 1) * r.val) (xofOut a r.val) := by
    intro m
    induction m with
    | zero => simp [hs]
    | succ m ih =>
      rw [List.range'_concat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, Slice.from_val, ih, Nat.one_mul,
        ← Function.iterate_succ_apply' Keccak.f1600 m a, true_and]
      rw [Nat.add_comm 1 m, overwrite_block a l r.val (m + 1) r.val le_rfl, ← Nat.succ_mul]
  have key := loop_range_eq_foldl_of_inv
    (fun (iter1, output1, s1) => portable.keccak1_loop1.body r iter1 output1 s1)
    (fun t : Slice U8 × _root_.Array UInt64 => (t.1, ofLanes t.2)) step
    (fun t => t.1.val.length = l.length ∧ t.2.size = 25) 1#usize n ?_ ?_ (s, a) ⟨hl, ha⟩
  · have h := hstep (n.val - 1)
    refine ⟨((List.range' 1 (n.val - 1)).foldl step (s, a)).1, ?_, ?_⟩
    · rw [← h.1]
      exact key
    · rw [h.2, show n.val - 1 + 1 = n.val by omega]
  · intro i t _ hi ht
    refine ⟨⟨by simp [step, ht.1], size_f1600 _⟩, ?_⟩
    obtain ⟨i', hi', hnext⟩ := next_of_lt i n hi
    refine ⟨i', hi', ?_⟩
    have hir : i.val * r.val + r.val ≤ l.length := by
      calc i.val * r.val + r.val = (i.val + 1) * r.val := by ring
        _ ≤ n.val * r.val := Nat.mul_le_mul_right _ hi
        _ ≤ _ := hn
    have v := val_wrapping_mul i r (by omega)
    obtain ⟨o, ho, hov⟩ := store_block_eq r (Keccak.f1600 t.2) (size_f1600 _) t.1
      (Usize.wrapping_mul i r) r hr (by omega)
    have e : i * r = ok _ := usize_mul (by omega)
    simp only [portable.keccak1_loop1.body, hnext, bind_ok, uncurry_apply_pair, e,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze]
    rw [keccakf1600_ofLanes _ ht.2]
    simp only [bind_ok, ho, step]
    refine congrArg (fun x => ok (cont ((⟨i', n⟩ : core.ops.range.Range Usize), x, _))) ?_
    rw [v] at hov
    exact eq_from _ hov
  · intro i t hi
    simp [portable.keccak1_loop1.body, next_of_not_lt i _ hi]

/-- Zeroizing the state succeeds, and the code drops the result. -/
theorem bind_zeroize_state {β : Type} (s : RustState) (b : Result β) :
    (do
      let _ ← KeccakState.Insts.Libcrux_secretsZeroizationZeroize.zeroize laneInst s
      b) = b := by
  have h := bind_zeroize laneInst.libcrux_secretszeroizationZeroizeInst s.st
    (fun _ => ⟨_, rfl⟩) b
  simp only [KeccakState.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  cases hz : Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    laneInst.libcrux_secretszeroizationZeroizeInst s.st <;> simp_all

/-- **The squeeze phase of `keccak1` writes the model's output**, for every output length. -/
theorem squeeze_phase (r n m : Usize) (a : _root_.Array UInt64) (ha : a.size = 25)
    (out : Slice U8) (hr0 : 0 < r.val) (hr : r.val ≤ 200) (hn : n.val = out.val.length / r.val)
    (hm : m.val = out.val.length % r.val) :
    ∃ out' : Slice U8,
      (if n = 0#usize then do
        let output1 ← KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze r (ofLanes a) out
          0#usize (Slice.len out)
        let _ ← KeccakState.Insts.Libcrux_secretsZeroizationZeroize.zeroize laneInst (ofLanes a)
        ok output1
      else do
        let output1 ← KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze r (ofLanes a) out
          0#usize r
        let (output2, s3) ← portable.keccak1_loop1 r ⟨1#usize, n⟩ output1 (ofLanes a)
        let (output3, s4) ←
          if m != 0#usize then do
            let s5 ← KeccakState.keccakf1600 laneInst s3
            let i1 ← Slice.len out - m
            let output4 ← KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze r s5 output2
              i1 m
            ok (output4, s5)
          else ok (output2, s3)
        let _ ← KeccakState.Insts.Libcrux_secretsZeroizationZeroize.zeroize laneInst s4
        ok output3) = ok out' ∧
      out'.val = (List.range out.val.length).map (xofOut a r.val) := by
  have hdm := Nat.div_add_mod' out.val.length r.val
  have hlt := Nat.mod_lt out.val.length hr0
  have h0 : (0#usize).val = 0 := rfl
  have hL : (Slice.len out).val = out.val.length := by simp
  rw [← hn, ← hm] at hdm
  simp only [KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze]
  by_cases hn0 : n = 0#usize
  · rw [ite_eq_left hn0]
    have hnv : n.val = 0 := by rw [hn0]; rfl
    rw [hnv, Nat.zero_mul, Nat.zero_add] at hdm
    obtain ⟨o, ho, hov⟩ := store_block_eq r a ha out 0#usize (Slice.len out) (by omega) (by omega)
    refine ⟨o, by simp only [ho, bind_ok, bind_zeroize_state], ?_⟩
    rw [hov, h0, hL, overwrite_congr _ _ _ fun k hk => ?_, overwrite_all]
    have h := outByte_iterate a r.val 0 k (by omega)
    simpa using h
  · rw [ite_eq_right hn0]
    have hnv : 1 ≤ n.val := by scalar_tac
    have hle : 1 * r.val ≤ n.val * r.val := Nat.mul_le_mul_right _ hnv
    obtain ⟨o, ho, hov⟩ := store_block_eq r a ha out 0#usize r hr (by omega)
    have hov' : o.val = overwrite out.val 0 r.val (xofOut a r.val) := by
      rw [hov, h0]
      refine overwrite_congr _ _ _ fun k hk => ?_
      simpa using outByte_iterate a r.val 0 k hk
    obtain ⟨s, hs, hsv⟩ := keccak1_loop1_eq r n a ha hr hnv out.val o hov' (by omega)
    simp only [ho, hs, bind_ok, uncurry_apply_pair]
    by_cases hm0 : m.val = 0
    · have hm' : m = 0#usize := by scalar_tac
      refine ⟨s, by simp [hm', bind_zeroize_state], ?_⟩
      rw [hsv, show n.val * r.val = out.val.length by omega, overwrite_all]
    · have hm' : (m != 0#usize) = true := by simp; scalar_tac
      have v := val_wrapping_sub (Slice.len out) m (by omega)
      have hsl : s.val.length = out.val.length := by simp [hsv]
      obtain ⟨o', ho', hov'⟩ := store_block_eq r (Keccak.f1600^[n.val] a) (size_iterate a ha _) s
        (Usize.wrapping_sub (Slice.len out) m) m (by omega) (by omega)
      have hf : Keccak.f1600 (Keccak.f1600^[n.val - 1] a) = Keccak.f1600^[n.val] a := by
        rw [← Function.iterate_succ_apply' Keccak.f1600, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hnv]
      rw [ite_eq_left hm', keccakf1600_ofLanes _ (size_iterate a ha _), hf]
      have e : Slice.len out - m = ok _ := usize_sub (by omega)
      simp only [bind_ok, e, ho', uncurry_apply_pair, bind_zeroize_state]
      refine ⟨o', rfl, ?_⟩
      rw [hov', hsv, v, hL, show out.val.length - m.val = n.val * r.val by omega,
        overwrite_block _ _ _ _ _ (by omega), hdm, overwrite_all]

end Bridge.Keccak
