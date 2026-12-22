module

public import Bridge.Keccak.State

/-!
# A Keccak round lane by lane

The step mappings of a Keccak round on named lanes, split up the way `libcrux-sha3` splits them:
θ only computes the five words that it adds to the columns, and ρ adds them before it rotates.
`laneArray_roundLanes` proves that together they are VCVio's round `VCVio.Algorithms.Keccak.round`.
-/

@[expose] public section

open VCVio.Algorithms VCVio.Algorithms.Keccak

namespace Bridge.Keccak

/-- The parity of column 0. -/
def parity0 (A : Keccak.State) : UInt64 := A.a0 ^^^ A.a5 ^^^ A.a10 ^^^ A.a15 ^^^ A.a20

/-- The parity of column 1. -/
def parity1 (A : Keccak.State) : UInt64 := A.a1 ^^^ A.a6 ^^^ A.a11 ^^^ A.a16 ^^^ A.a21

/-- The parity of column 2. -/
def parity2 (A : Keccak.State) : UInt64 := A.a2 ^^^ A.a7 ^^^ A.a12 ^^^ A.a17 ^^^ A.a22

/-- The parity of column 3. -/
def parity3 (A : Keccak.State) : UInt64 := A.a3 ^^^ A.a8 ^^^ A.a13 ^^^ A.a18 ^^^ A.a23

/-- The parity of column 4. -/
def parity4 (A : Keccak.State) : UInt64 := A.a4 ^^^ A.a9 ^^^ A.a14 ^^^ A.a19 ^^^ A.a24

/-- What θ adds to column 0: the parities of columns 4 and 1, the second rotated by one. -/
def mix0 (A : Keccak.State) : UInt64 := parity4 A ^^^ rotl64 (parity1 A) 1

/-- What θ adds to column 1: the parities of columns 0 and 2, the second rotated by one. -/
def mix1 (A : Keccak.State) : UInt64 := parity0 A ^^^ rotl64 (parity2 A) 1

/-- What θ adds to column 2: the parities of columns 1 and 3, the second rotated by one. -/
def mix2 (A : Keccak.State) : UInt64 := parity1 A ^^^ rotl64 (parity3 A) 1

/-- What θ adds to column 3: the parities of columns 2 and 4, the second rotated by one. -/
def mix3 (A : Keccak.State) : UInt64 := parity2 A ^^^ rotl64 (parity4 A) 1

/-- What θ adds to column 4: the parities of columns 3 and 0, the second rotated by one. -/
def mix4 (A : Keccak.State) : UInt64 := parity3 A ^^^ rotl64 (parity0 A) 1

/-- θ and ρ together: lane `(x, y)` is XORed with the word `d x` and rotated by its offset. -/
def rhoLanes (A : Keccak.State) (d0 d1 d2 d3 d4 : UInt64) : Keccak.State :=
  ⟨A.a0 ^^^ d0, rotl64 (A.a1 ^^^ d1) 1, rotl64 (A.a2 ^^^ d2) 62,
   rotl64 (A.a3 ^^^ d3) 28, rotl64 (A.a4 ^^^ d4) 27,
   rotl64 (A.a5 ^^^ d0) 36, rotl64 (A.a6 ^^^ d1) 44, rotl64 (A.a7 ^^^ d2) 6,
   rotl64 (A.a8 ^^^ d3) 55, rotl64 (A.a9 ^^^ d4) 20,
   rotl64 (A.a10 ^^^ d0) 3, rotl64 (A.a11 ^^^ d1) 10, rotl64 (A.a12 ^^^ d2) 43,
   rotl64 (A.a13 ^^^ d3) 25, rotl64 (A.a14 ^^^ d4) 39,
   rotl64 (A.a15 ^^^ d0) 41, rotl64 (A.a16 ^^^ d1) 45, rotl64 (A.a17 ^^^ d2) 15,
   rotl64 (A.a18 ^^^ d3) 21, rotl64 (A.a19 ^^^ d4) 8,
   rotl64 (A.a20 ^^^ d0) 18, rotl64 (A.a21 ^^^ d1) 2, rotl64 (A.a22 ^^^ d2) 61,
   rotl64 (A.a23 ^^^ d3) 56, rotl64 (A.a24 ^^^ d4) 14⟩

/-- π moves the lanes. -/
def piLanes (A : Keccak.State) : Keccak.State :=
  ⟨A.a0, A.a6, A.a12, A.a18, A.a24,
   A.a3, A.a9, A.a10, A.a16, A.a22,
   A.a1, A.a7, A.a13, A.a19, A.a20,
   A.a4, A.a5, A.a11, A.a17, A.a23,
   A.a2, A.a8, A.a14, A.a15, A.a21⟩

/-- χ combines each lane with the next two in its row. -/
def chiLanes (A : Keccak.State) : Keccak.State :=
  ⟨A.a0 ^^^ (~~~A.a1 &&& A.a2), A.a1 ^^^ (~~~A.a2 &&& A.a3),
   A.a2 ^^^ (~~~A.a3 &&& A.a4), A.a3 ^^^ (~~~A.a4 &&& A.a0),
   A.a4 ^^^ (~~~A.a0 &&& A.a1),
   A.a5 ^^^ (~~~A.a6 &&& A.a7), A.a6 ^^^ (~~~A.a7 &&& A.a8),
   A.a7 ^^^ (~~~A.a8 &&& A.a9), A.a8 ^^^ (~~~A.a9 &&& A.a5),
   A.a9 ^^^ (~~~A.a5 &&& A.a6),
   A.a10 ^^^ (~~~A.a11 &&& A.a12), A.a11 ^^^ (~~~A.a12 &&& A.a13),
   A.a12 ^^^ (~~~A.a13 &&& A.a14), A.a13 ^^^ (~~~A.a14 &&& A.a10),
   A.a14 ^^^ (~~~A.a10 &&& A.a11),
   A.a15 ^^^ (~~~A.a16 &&& A.a17), A.a16 ^^^ (~~~A.a17 &&& A.a18),
   A.a17 ^^^ (~~~A.a18 &&& A.a19), A.a18 ^^^ (~~~A.a19 &&& A.a15),
   A.a19 ^^^ (~~~A.a15 &&& A.a16),
   A.a20 ^^^ (~~~A.a21 &&& A.a22), A.a21 ^^^ (~~~A.a22 &&& A.a23),
   A.a22 ^^^ (~~~A.a23 &&& A.a24), A.a23 ^^^ (~~~A.a24 &&& A.a20),
   A.a24 ^^^ (~~~A.a20 &&& A.a21)⟩

/-- ι adds the round constant to lane `(0, 0)`. -/
def iotaLanes (A : Keccak.State) (rc : UInt64) : Keccak.State := { A with a0 := A.a0 ^^^ rc }

/-- One round on named lanes. -/
def roundLanes (A : Keccak.State) (rc : UInt64) : Keccak.State :=
  iotaLanes (chiLanes (piLanes (rhoLanes A (mix0 A) (mix1 A) (mix2 A) (mix3 A) (mix4 A)))) rc

private theorem range5 : List.range 5 = [0, 1, 2, 3, 4] := by decide

private theorem range25 : List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by
  decide

private theorem piLUT_eq : piLUT = #[0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8,
    18, 3, 13, 14, 24, 9, 19, 4] := by
  decide

private theorem replicate25 : Array.replicate 25 (0 : UInt64) = #[0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  simp [Array.replicate, List.replicate]

/-- The writes of ρ and π in VCVio's round put lane `i` at index `piLUT[i]!`. -/
private theorem foldl_set_piLUT (g : ℕ → UInt64) :
    (List.range 25).foldl (fun B i => B.set! piLUT[i]! (g i)) (Array.replicate 25 0) =
      #[g 0, g 6, g 12, g 18, g 24, g 3, g 9, g 10, g 16, g 22, g 1, g 7, g 13, g 19, g 20,
        g 4, g 5, g 11, g 17, g 23, g 2, g 8, g 14, g 15, g 21] := by
  simp only [range25, piLUT_eq, replicate25, List.foldl_cons, List.foldl_nil]
  simp

private theorem rotl64_zero (x : UInt64) : rotl64 x 0 = x := by
  simp [rotl64, ← UInt64.toBitVec_inj]

/-- The round on named lanes is VCVio's round. -/
theorem laneArray_roundLanes (A : Keccak.State) (rc : UInt64) :
    laneArray (roundLanes A rc) = Keccak.round (laneArray A) rc := by
  simp only [Keccak.round, foldl_set_piLUT]
  simp [range5, range25, rhoLUT, rotl64_zero, laneArray, roundLanes, iotaLanes, chiLanes, piLanes,
    rhoLanes, mix0, mix1, mix2, mix3, mix4, parity0, parity1, parity2, parity3, parity4]

end Bridge.Keccak
