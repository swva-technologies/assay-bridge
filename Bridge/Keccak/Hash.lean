module

public import Bridge.Keccak.Squeeze

/-!
# SHA-3 and SHAKE for every input

The translated `keccak1` computes the model's sponge for every message and every output length, and
so the six portable functions of the crate compute VCVio's SHA3-224, SHA3-256, SHA3-384, SHA3-512,
SHAKE128 and SHAKE256. The only bounds are those of the types: a slice has at most `usize::MAX`
bytes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open VCVio.Algorithms

namespace Bridge.Keccak

open Bridge.Refine libcrux_sha3 libcrux_sha3.generic_keccak

/-- **`keccak1` is the model's sponge.** The output slice only gives the output length: its old
contents do not matter. -/
theorem keccak1_eq (r : Usize) (pad : U8) (input out : Slice U8) (q : ℕ) (hr : r.val = 8 * q)
    (hq : 0 < q) (hq' : q ≤ 25) :
    ∃ out' : Slice U8, portable.keccak1 r pad input out = ok out' ∧
      toByteArray out'.val = Keccak.squeezeXof
        (Keccak.absorb (toByteArray input.val) r.val (toUInt8 pad)) r.val out.val.length := by
  obtain ⟨n, hn, hdiv⟩ := div_eq (Slice.len input) r (by omega)
  obtain ⟨m, hm, hmod⟩ := mod_eq (Slice.len input) r (by omega)
  obtain ⟨n', hn', hdiv'⟩ := div_eq (Slice.len out) r (by omega)
  obtain ⟨m', hm', hmod'⟩ := mod_eq (Slice.len out) r (by omega)
  have hL : ∀ s : Slice U8, (Slice.len s).val = s.val.length := fun s => by simp
  rw [hL] at hn hm hn' hm'
  have hle : m.val ≤ input.val.length := by rw [hm]; exact Nat.mod_le _ _
  have hs : (Usize.wrapping_sub (Slice.len input) m).val = input.val.length - m.val := by
    rw [val_wrapping_sub _ _ (by rw [hL]; exact hle), hL]
  have e : Slice.len input - m = ok _ := usize_sub (by rw [hL]; exact hle)
  obtain ⟨s1, h1, hA⟩ := absorb_phase r n m _ pad input q hr hq hq' hn hm hs
  set A := Keccak.absorb (toByteArray input.val) r.val (toUInt8 pad) with hAdef
  have hsize : A.size = 25 := by
    rw [hAdef, toByteArray, hr, absorb_eq _ q _ hq hq']
    exact size_f1600 _
  obtain ⟨o, ho, hov⟩ := squeeze_phase r n' m' A hsize out (by omega) (by omega) hn' hm'
  refine ⟨o, ?_, ?_⟩
  · simp only [portable.keccak1, new_eq, bind_ok, hdiv, hmod, hdiv', hmod', e]
    rw [h1]
    simp only [bind_ok]
    rw [hA]
    simp only [bind_ok]
    exact ho
  · apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    rw [toList_squeezeXof _ _ _ (by omega), toByteArray, hov]
    simp [xofOut, Function.comp_def]

/-- An output shorter than the rate takes a single block, as the SHA-3 digests do. -/
theorem squeezeXof_of_lt (a : _root_.Array UInt64) (r n : ℕ) (h : n < r) :
    Keccak.squeezeXof a r n = Keccak.squeeze a n := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [toList_squeezeXof _ _ _ (by omega), toList_squeeze]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < r := lt_trans (by simpa using hk) h
  rw [xofByte, Nat.div_eq_of_lt hk', Nat.mod_eq_of_lt hk', Function.iterate_zero_apply]

/-- **`sha224` is SHA3-224**: on every message, writing to a 28-byte digest. -/
theorem sha224_eq (digest data : Slice U8) (h : digest.val.length = 28) :
    ∃ out : Slice U8, portable.sha224 digest data = ok out ∧
      toByteArray out.val = Keccak.sha3Digest224 (toByteArray data.val) := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 144#usize 6#u8 data digest 18 rfl (by decide) (by decide)
  exact ⟨o, ho, by rw [hov, h, squeezeXof_of_lt _ _ _ (by decide)]; rfl⟩

/-- **`sha256` is SHA3-256**: on every message, writing to a 32-byte digest. -/
theorem sha256_eq (digest data : Slice U8) (h : digest.val.length = 32) :
    ∃ out : Slice U8, portable.sha256 digest data = ok out ∧
      toByteArray out.val = Keccak.sha3Digest256 (toByteArray data.val) := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 136#usize 6#u8 data digest 17 rfl (by decide) (by decide)
  exact ⟨o, ho, by rw [hov, h, squeezeXof_of_lt _ _ _ (by decide)]; rfl⟩

/-- **`sha384` is SHA3-384**: on every message, writing to a 48-byte digest. -/
theorem sha384_eq (digest data : Slice U8) (h : digest.val.length = 48) :
    ∃ out : Slice U8, portable.sha384 digest data = ok out ∧
      toByteArray out.val = Keccak.sha3Digest384 (toByteArray data.val) := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 104#usize 6#u8 data digest 13 rfl (by decide) (by decide)
  exact ⟨o, ho, by rw [hov, h, squeezeXof_of_lt _ _ _ (by decide)]; rfl⟩

/-- **`sha512` is SHA3-512**: on every message, writing to a 64-byte digest. -/
theorem sha512_eq (digest data : Slice U8) (h : digest.val.length = 64) :
    ∃ out : Slice U8, portable.sha512 digest data = ok out ∧
      toByteArray out.val = Keccak.sha3Digest512 (toByteArray data.val) := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 72#usize 6#u8 data digest 9 rfl (by decide) (by decide)
  exact ⟨o, ho, by rw [hov, h, squeezeXof_of_lt _ _ _ (by decide)]; rfl⟩

/-- **`shake128` is SHAKE128**: on every message and for every output length. -/
theorem shake128_eq (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake128 digest data = ok out ∧
      toByteArray out.val = Keccak.shake128 (toByteArray data.val) digest.val.length := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 168#usize 31#u8 data digest 21 rfl (by decide) (by decide)
  exact ⟨o, ho, hov⟩

/-- **`shake256` is SHAKE256**: on every message and for every output length. -/
theorem shake256_eq (digest data : Slice U8) :
    ∃ out : Slice U8, portable.shake256 digest data = ok out ∧
      toByteArray out.val = Keccak.shake256 (toByteArray data.val) digest.val.length := by
  obtain ⟨o, ho, hov⟩ := keccak1_eq 136#usize 31#u8 data digest 17 rfl (by decide) (by decide)
  exact ⟨o, ho, hov⟩

end Bridge.Keccak
