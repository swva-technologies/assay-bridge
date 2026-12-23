module

public import Bridge.Sha2.ShaNiRounds
public import Bridge.Sha2.Compress256
import Mathlib.Tactic.NormNum

/-!
# One block of SHA-256 with the SHA extensions

On x86_64, the patched `libcrux-sha2` compresses a block with `shani::sha256_update` when the
processor has the SHA extensions, and with `sha256_update_portable` otherwise; `sha256_update`
asks `shani::available` and calls one of them. This file proves that the SHA-NI compression
computes `block256`, the model's compression of the block (`ShaNi.shani_update_eq`), and so that
`sha256_update` does whichever branch it takes (`Bridge.Sha2.update_eq`): the proof does a case
split on `shani.cpuHasShaNi`, an opaque constant, so nothing is assumed about the processor.

The code keeps the state as the registers `ABEF` and `CDGH` and the schedule as four registers of
four words. Pass `j` of its loop starts from `abef` and `cdgh` of the state after `4 j` rounds and
from the registers `quad` of words `4 j` to `4 j + 15` of the schedule (`loopState`); the lemmas of
`Bridge.Sha2.ShaNiRounds` show that it ends with those of pass `j + 1` (`loop_body`). The
intrinsics are the models of `Bridge.X86.Intrinsics`, which the translation's external functions
call.
-/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open VCVio.Algorithms.Sha2 Bridge.X86 Bridge.Refine libcrux_sha2

namespace Bridge.Sha2.ShaNi
open Bridge.Sha2

/-- `u32 as i32` keeps the bits. -/
theorem hcast_i32 (x : UInt32) : (UScalar.hcast .I32 (ofUInt32 x)).bv = x.toBitVec := by
  simp only [UScalar.hcast, ofUInt32]
  exact BitVec.setWidth_eq _

/-- `i32 as u32` keeps the bits. -/
theorem hcast_u32 (v : BitVec 32) : IScalar.hcast .U32 (⟨v⟩ : I32) = ⟨v⟩ := by
  simp only [IScalar.hcast]
  congr 1
  exact BitVec.signExtend_eq _

/-- `words` sets four words as a register. -/
theorem words_eq (a b c d : UInt32) :
    shani.words (ofUInt32 a) (ofUInt32 b) (ofUInt32 c) (ofUInt32 d) =
      ok (setEpi32 a.toBitVec b.toBitVec c.toBitVec d.toBitVec) := by
  simp only [shani.words, lift, bind_ok, core.core_arch.x86.sse2._mm_set_epi32, hcast_i32]

/-- The variables of the compression loop before pass `j`. -/
def loopState (b : ℕ → UInt8) (s : RoundState) (j : ℕ) :
    core.ops.range.Range Usize × M128 × M128 × M128 × M128 × M128 × M128 :=
  (⟨usz j, usz 16⟩, abef (rounds256 b s 0 (4 * j)), cdgh (rounds256 b s 0 (4 * j)),
    quad b (4 * j), quad b (4 * j + 4), quad b (4 * j + 8), quad b (4 * j + 12))

/-- Pass `j` of the loop runs rounds `4 j` to `4 j + 3` and computes the next four words of the
schedule. -/
theorem loop_body (b : ℕ → UInt8) (s : RoundState) (j : ℕ) (hj : j < 16) :
    shani.compress_loop.body ⟨usz j, usz 16⟩ (abef (rounds256 b s 0 (4 * j)))
      (cdgh (rounds256 b s 0 (4 * j))) (quad b (4 * j)) (quad b (4 * j + 4)) (quad b (4 * j + 8))
      (quad b (4 * j + 12)) = ok (cont (loopState b s (j + 1))) := by
  have h4 : (4#usize : Usize) = usz 4 := eq_usz (by simp)
  have h3 : (3#usize : Usize) = usz 3 := eq_usz (by simp)
  have h2 : (2#usize : Usize) = usz 2 := eq_usz (by simp)
  have h1 : (1#usize : Usize) = usz 1 := eq_usz (by simp)
  have e0 : usz 4 * usz j = ok _ := usz_mul_ok (by omega) (by omega) (by omega)
  have e1 : usz (4 * j) + usz 1 = ok _ := usz_add_ok (by omega)
  have e2 : usz (4 * j) + usz 2 = ok _ := usz_add_ok (by omega)
  have e3 : usz (4 * j) + usz 3 = ok _ := usz_add_ok (by omega)
  simp only [shani.compress_loop.body, next_usz hj (by norm_num), bind_ok, uncurry]
  simp only [h4, h3, h2, h1, e0, e1, e2, e3, bind_ok,
    index_k _ (show 4 * j + 3 < 64 by omega), index_k _ (show 4 * j + 2 < 64 by omega),
    index_k _ (show 4 * j + 1 < 64 by omega), index_k _ (show 4 * j < 64 by omega), words_eq,
    core.core_arch.x86.sse2._mm_add_epi32, core.core_arch.x86.sha._mm_sha256rnds2_epu32,
    core.core_arch.x86.sse2._mm_shuffle_epi32, core.core_arch.x86.sha._mm_sha256msg1_epu32,
    core.core_arch.x86.ssse3._mm_alignr_epi8, core.core_arch.x86.sha._mm_sha256msg2_epu32]
  have hi14 : BitVec.setWidth 8 (I32.bv 14#i32) = 14 := rfl
  have hi4 : BitVec.setWidth 8 (I32.bv 4#i32) = 4 := rfl
  have hq : quad b (4 * j) = setEpi32 (word b (4 * j + 3)) (word b (4 * j + 2))
      (word b (4 * j + 1)) (word b (4 * j)) := rfl
  have hw : ∀ t, word b t + k[t]!.toBitVec = (sched256 b t + k[t]!).toBitVec := fun _ => rfl
  rw [hi14, hi4, schedule_eq, hq, add_eq, hw, hw, hw, hw, rnds2_eq, shuffle_0E, ← cdgh_round2,
    rnds2_eq]
  simp only [loopState, show 4 * (j + 1) = 4 * j + 3 + 1 by omega, rounds256_succ, cdgh_round2,
    show 4 * j + 3 + 1 + 4 = 4 * j + 8 by omega, show 4 * j + 3 + 1 + 8 = 4 * j + 12 by omega,
    show 4 * j + 3 + 1 + 12 = 4 * j + 16 by omega, show 4 * j + 3 + 1 = 4 * j + 4 by omega]

/-- The loop runs the 64 rounds. -/
theorem compress_loop_eq (b : ℕ → UInt8) (s : RoundState) :
    shani.compress_loop { start := 0#usize, «end» := 16#usize } (abef s) (cdgh s) (quad b 0)
      (quad b 4) (quad b 8) (quad b 12) =
      ok (abef (rounds256 b s 0 64), cdgh (rounds256 b s 0 64)) := by
  have h := loop_of_states (fun (iter1, abef1, cdgh1, m01, m11, m21, m31) =>
      shani.compress_loop.body iter1 abef1 cdgh1 m01 m11 m21 m31) (loopState b s) 16
    (abef (rounds256 b s 0 64), cdgh (rounds256 b s 0 64))
    (fun i hi => by simp only [loopState]; exact loop_body b s i hi)
    (by simp [loopState, shani.compress_loop.body, next_usz_done, uncurry])
  rw [show (0#usize : Usize) = usz 0 from eq_usz (by simp),
    show (16#usize : Usize) = usz 16 from eq_usz (by simp)]
  simpa [loopState, shani.compress_loop, show rounds256 b s 0 0 = s from rfl] using h

/-- Reading a word of the window at any index below 16. -/
theorem index_encW' (w : ℕ → UInt32) (i : Usize) (hi : i.val < 16) :
    Array.index_usize (encW w) i = ok (ofUInt32 (w i.val)) := by
  rw [← index_encW w i.val hi, usz_of_val]

/-- A word given by its bits is `ofUInt32`. -/
theorem mk_toBitVec (x : UInt32) : (⟨x.toBitVec⟩ : U32) = ofUInt32 x := rfl

/-- Writing register `a` of the state slice. -/
theorem encR_set0 (s : RoundState) (x : UInt32) :
    (encR s).update 0#usize (ofUInt32 x) = ok (encR { s with a := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `b` of the state slice. -/
theorem encR_set1 (s : RoundState) (x : UInt32) :
    (encR s).update 1#usize (ofUInt32 x) = ok (encR { s with b := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `c` of the state slice. -/
theorem encR_set2 (s : RoundState) (x : UInt32) :
    (encR s).update 2#usize (ofUInt32 x) = ok (encR { s with c := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `d` of the state slice. -/
theorem encR_set3 (s : RoundState) (x : UInt32) :
    (encR s).update 3#usize (ofUInt32 x) = ok (encR { s with d := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `e` of the state slice. -/
theorem encR_set4 (s : RoundState) (x : UInt32) :
    (encR s).update 4#usize (ofUInt32 x) = ok (encR { s with e := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `f` of the state slice. -/
theorem encR_set5 (s : RoundState) (x : UInt32) :
    (encR s).update 5#usize (ofUInt32 x) = ok (encR { s with f := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `g` of the state slice. -/
theorem encR_set6 (s : RoundState) (x : UInt32) :
    (encR s).update 6#usize (ofUInt32 x) = ok (encR { s with g := x }) := by
  simp [encR, Slice.update, encL]

/-- Writing register `h` of the state slice. -/
theorem encR_set7 (s : RoundState) (x : UInt32) :
    (encR s).update 7#usize (ofUInt32 x) = ok (encR { s with h := x }) := by
  simp [encR, Slice.update, encL]

/-- `compress` runs the 64 rounds of a block and adds the result to the state. -/
theorem compress_eq (b : ℕ → UInt8) (s : RoundState) :
    shani.compress (encW (sched256 b)) (encR s) =
      ok (encR ⟨s.a + (rounds256 b s 0 64).a, s.b + (rounds256 b s 0 64).b,
        s.c + (rounds256 b s 0 64).c, s.d + (rounds256 b s 0 64).d,
        s.e + (rounds256 b s 0 64).e, s.f + (rounds256 b s 0 64).f,
        s.g + (rounds256 b s 0 64).g, s.h + (rounds256 b s 0 64).h⟩) := by
  simp only [shani.compress, encR_index0, encR_index1, encR_index2, encR_index3, encR_index4,
    encR_index5, encR_index6, encR_index7, bind_ok, words_eq]
  simp (disch := simp) only [index_encW', bind_ok, words_eq, UScalar.ofNatCore_val_eq]
  rw [show setEpi32 s.a.toBitVec s.b.toBitVec s.e.toBitVec s.f.toBitVec = abef s from rfl,
    show setEpi32 s.c.toBitVec s.d.toBitVec s.g.toBitVec s.h.toBitVec = cdgh s from rfl]
  rw [show ∀ t, setEpi32 (sched256 b (t + 3)).toBitVec (sched256 b (t + 2)).toBitVec
    (sched256 b (t + 1)).toBitVec (sched256 b t).toBitVec = quad b t from fun _ => rfl,
    show setEpi32 (sched256 b 7).toBitVec (sched256 b 6).toBitVec (sched256 b 5).toBitVec
      (sched256 b 4).toBitVec = quad b 4 from rfl,
    show setEpi32 (sched256 b 11).toBitVec (sched256 b 10).toBitVec (sched256 b 9).toBitVec
      (sched256 b 8).toBitVec = quad b 8 from rfl,
    show setEpi32 (sched256 b 15).toBitVec (sched256 b 14).toBitVec (sched256 b 13).toBitVec
      (sched256 b 12).toBitVec = quad b 12 from rfl, compress_loop_eq]
  simp only [bind_ok, uncurry, core.core_arch.x86.sse41._mm_extract_epi32, lift, hcast_u32]
  have k0 : BitVec.setWidth 8 (I32.bv 0#i32) = BitVec.ofNat 8 0 := rfl
  have k1 : BitVec.setWidth 8 (I32.bv 1#i32) = BitVec.ofNat 8 1 := rfl
  have k2 : BitVec.setWidth 8 (I32.bv 2#i32) = BitVec.ofNat 8 2 := rfl
  have k3 : BitVec.setWidth 8 (I32.bv 3#i32) = BitVec.ofNat 8 3 := rfl
  simp (disch := norm_num) only [k0, k1, k2, k3, abef, cdgh, extract_set]
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, mk_toBitVec, add_ofUInt32]
  simp only [encR_set0, encR_set1, encR_set2, encR_set3, encR_set4, encR_set5, encR_set6,
    encR_set7, encR_index1, encR_index2, encR_index3, encR_index4, encR_index5, encR_index6,
    encR_index7, bind_ok, add_ofUInt32]

/-- One pass of the loading loop reads one big-endian word of the block. -/
theorem load_body (b : Slice U8) (hb : 64 ≤ b.val.length) (i : ℕ) (hi : i < 16) :
    shani.sha256_update_loop.body b ⟨usz i, usz 16⟩
      (filled 16#usize (wordList (bytesOf b)) 0#u32 i) =
      ok (cont (⟨usz (i + 1), usz 16⟩,
        filled 16#usize (wordList (bytesOf b)) 0#u32 (i + 1))) := by
  have h4 : (4#usize : Usize) = usz 4 := eq_usz (by simp)
  have hv : (usz (4 * i)).val = 4 * i := usz_val (by omega)
  have e : usz 4 * usz i = ok _ := usz_mul_ok (by omega) (by omega) (by omega)
  simp only [shani.sha256_update_loop.body, next_usz hi (by norm_num), bind_ok, uncurry, h4, e]
  rw [slice_index_from _ _ (by rw [hv]; omega)]
  simp only [bind_ok, hv]
  rw [load_drop _ _ (by omega)]
  simp only [bind_ok]
  rw [update_filled_word b i hi (usz i) (usz_val (by omega)) (4 * i) rfl, bind_ok]

/-- The loading loop reads the 16 words of the block. -/
theorem load_eq (b : Slice U8) (hb : 64 ≤ b.val.length) :
    shani.sha256_update_loop { start := 0#usize, «end» := 16#usize } b
      (Array.repeat 16#usize 0#u32) = ok (encW (sched256 (bytesOf b))) := by
  have h := loop_of_states (fun (iter1, ws1) => shani.sha256_update_loop.body b iter1 ws1)
    (fun i => (⟨usz i, usz 16⟩, filled 16#usize (wordList (bytesOf b)) 0#u32 i)) 16
    (filled 16#usize (wordList (bytesOf b)) 0#u32 16)
    (fun i hi => load_body b hb i hi)
    (by simp [shani.sha256_update_loop.body, next_usz_done, uncurry])
  have hw : filled 16#usize (wordList (bytesOf b)) 0#u32 16 = encW (sched256 (bytesOf b)) := by
    apply Aeneas.Std.Array.ext
    rw [filled_val _ _ 16 (by simp [wordList]) (by simp)]
    simp only [wordList, encW, Array.from_val]
    exact List.map_congr_left fun p hp => by rw [sched256_of_lt _ (by simpa using hp)]
  have hr : ({ start := 0#usize, «end» := 16#usize } : core.ops.range.Range Usize) =
      ⟨usz 0, usz 16⟩ := by
    congr 1; exact eq_usz (by simp)
  rw [hr, ← filled_zero (n := 16#usize) (wordList (bytesOf b)) 0#u32, ← hw]
  simpa [shani.sha256_update_loop] using h

/-- `shani::sha256_update` compresses one block, as the model does. -/
theorem shani_update_eq (b : Slice U8) (hb : 64 ≤ b.val.length) (st : Array UInt32) :
    shani.sha256_update b (encR (initRound st)) =
      ok (encR (initRound (block256 st (bytesOf b)))) := by
  simp only [shani.sha256_update, load_eq b hb, bind_ok, compress_eq]
  rw [bind_zeroize _ _ (fun _ => ⟨_, rfl⟩)]
  rfl

end Bridge.Sha2.ShaNi

namespace Bridge.Sha2
open Bridge.Refine libcrux_sha2

/-- `sha256_update` compresses one block, as the model does, whichever compression the processor
runs: the SHA-NI one or the portable one. -/
theorem update_eq (b : Slice U8) (hb : 64 ≤ b.val.length) (st : Array UInt32) :
    hacl.sha256_update b (encR (initRound st)) =
      ok (encR (initRound (block256 st (bytesOf b)))) := by
  simp only [hacl.sha256_update, shani.available, bind_ok]
  cases shani.cpuHasShaNi
  · exact update_portable_eq b hb st
  · exact ShaNi.shani_update_eq b hb st

end Bridge.Sha2
