import CyclicHadamard.Image

/-!
# Tables and polynomials for `v = 9135`

The orbits of `y ↦ 16 y` on ℤ/203 are the 15 cells `5 i + j`. Here `i` is the orbit of `y mod 7`
under `×2` (`{0}`, `{1, 2, 4}`, `{3, 5, 6}`) and `j` is the orbit of `y mod 29` under `×16` (`{0}`
and the four cosets of the subgroup of order 7, containing `1, 2, 4, 8` in that order). `cls y`
is the cell of `y` and `rep c` the least element of cell `c`. Nothing about the tables is
assumed: `V9135.orbit_cert` checks `16 ^ expo y * rep (cls y) ≡ y (mod 203)` for every `y`.

`nS x0 … x14` is the autocorrelation at shift `S` of the function on ℤ/203 that takes the value
`xc` on cell `c`, and `m1 a0 … a4` is the autocorrelation at shift 1 of the function on ℤ/29 that
takes the value `aj` on orbit `j`. The lemmas at the end check these formulas, and the formulas for
the images in ℤ/7 and ℤ/29, by writing out every term.
-/

namespace CyclicHadamard.V9135

def reps : List Nat := [0, 7, 14, 28, 56, 29, 1, 2, 4, 8, 87, 20, 3, 5, 10]

def clsPack : Nat :=
  0xde9b663cb7e764cd9c984bd8d771ad9e661dc6c971ec8e793eb8d872ba8e961bd7b792be7d974de6d882cb5d991bb8c674cb9c892ed9b883cc6a894bb6d762ec6e784ce8e683dc7b584eb6b871ce7b973ec9d963dd7c653ee6b682bc9c692de7e891dd8c760

def expPack : Nat :=
  0x14ab2c18351e1263c703219381243641ee20591311224468f814a11486661a0479dc823c436124633c8e4a449429a1a09628a8a72b4229aa411b4c3688c48512b78cf272d1321e8e04461628a1918c45a1e32166e4a541109c7405406cc54a2c615cc4d88545290e32b92131c009d1719b42040a4130291680400440000000

def cls (y : Nat) : Nat := (clsPack >>> (4 * y)) % 16

def expo (y : Nat) : Nat := (expPack >>> (5 * y)) % 32

def rep (c : Nat) : Nat := reps.getD c 0

def n0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 * x0 + 7 * x1 * x1 + 7 * x2 * x2 + 7 * x3 * x3 + 7 * x4 * x4 + 3 * x5 * x5 + 21 * x6 * x6 +
    21 * x7 * x7 + 21 * x8 * x8 + 21 * x9 * x9 + 3 * x10 * x10 + 21 * x11 * x11 + 21 * x12 * x12 +
    21 * x13 * x13 + 21 * x14 * x14

def n175 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 * x1 + x0 * x3 + 2 * x1 * x1 + 4 * x1 * x2 + 2 * x1 * x3 + 3 * x1 * x4 + x2 * x2 +
    3 * x2 * x3 + 5 * x2 * x4 + 2 * x3 * x3 + 4 * x3 * x4 + x4 * x4 + 3 * x5 * x6 + 3 * x5 * x8 +
    6 * x6 * x6 + 12 * x6 * x7 + 6 * x6 * x8 + 9 * x6 * x9 + 3 * x7 * x7 + 9 * x7 * x8 +
    15 * x7 * x9 + 6 * x8 * x8 + 12 * x8 * x9 + 3 * x9 * x9 + 3 * x10 * x11 + 3 * x10 * x13 +
    6 * x11 * x11 + 12 * x11 * x12 + 6 * x11 * x13 + 9 * x11 * x14 + 3 * x12 * x12 +
    9 * x12 * x13 + 15 * x12 * x14 + 6 * x13 * x13 + 12 * x13 * x14 + 3 * x14 * x14

def n1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 * x6 + x0 * x13 + 2 * x1 * x6 + 3 * x1 * x7 + 2 * x1 * x9 + x1 * x10 + 2 * x1 * x11 +
    x1 * x12 + 2 * x1 * x13 + x1 * x14 + x2 * x6 + x2 * x7 + 2 * x2 * x8 + 3 * x2 * x9 +
    3 * x2 * x11 + x2 * x12 + x2 * x13 + 2 * x2 * x14 + x3 * x5 + 2 * x3 * x6 + x3 * x7 +
    2 * x3 * x8 + x3 * x9 + 2 * x3 * x12 + 2 * x3 * x13 + 3 * x3 * x14 + x4 * x6 + 2 * x4 * x7 +
    3 * x4 * x8 + x4 * x9 + 2 * x4 * x11 + 3 * x4 * x12 + x4 * x13 + x4 * x14 + x5 * x6 + x5 * x8 +
    2 * x5 * x11 + x5 * x13 + 2 * x6 * x6 + 4 * x6 * x7 + 2 * x6 * x8 + 3 * x6 * x9 + x6 * x10 +
    6 * x6 * x11 + 7 * x6 * x12 + 2 * x6 * x13 + 5 * x6 * x14 + x7 * x7 + 3 * x7 * x8 +
    5 * x7 * x9 + 5 * x7 * x11 + 3 * x7 * x12 + 5 * x7 * x13 + 8 * x7 * x14 + 2 * x8 * x8 +
    4 * x8 * x9 + 2 * x8 * x10 + 4 * x8 * x11 + 4 * x8 * x12 + 6 * x8 * x13 + 5 * x8 * x14 +
    x9 * x9 + 4 * x9 * x11 + 7 * x9 * x12 + 7 * x9 * x13 + 3 * x9 * x14 + x10 * x11 + x10 * x13 +
    2 * x11 * x11 + 4 * x11 * x12 + 2 * x11 * x13 + 3 * x11 * x14 + x12 * x12 + 3 * x12 * x13 +
    5 * x12 * x14 + 2 * x13 * x13 + 4 * x13 * x14 + x14 * x14

def n2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 * x7 + x0 * x14 + x1 * x6 + x1 * x7 + 2 * x1 * x8 + 3 * x1 * x9 + x1 * x11 + 2 * x1 * x12 +
    3 * x1 * x13 + x1 * x14 + 2 * x2 * x6 + 2 * x2 * x7 + 3 * x2 * x8 + x2 * x10 + x2 * x11 +
    2 * x2 * x12 + x2 * x13 + 2 * x2 * x14 + 3 * x3 * x6 + x3 * x7 + x3 * x8 + 2 * x3 * x9 +
    2 * x3 * x11 + 3 * x3 * x12 + x3 * x13 + x3 * x14 + x4 * x5 + x4 * x6 + 2 * x4 * x7 + x4 * x8 +
    2 * x4 * x9 + 3 * x4 * x11 + 2 * x4 * x13 + 2 * x4 * x14 + x5 * x7 + x5 * x9 + 2 * x5 * x12 +
    x5 * x14 + x6 * x6 + 3 * x6 * x7 + 5 * x6 * x8 + 4 * x6 * x9 + 3 * x6 * x11 + 4 * x6 * x12 +
    7 * x6 * x13 + 7 * x6 * x14 + 2 * x7 * x7 + 4 * x7 * x8 + 2 * x7 * x9 + x7 * x10 +
    5 * x7 * x11 + 6 * x7 * x12 + 7 * x7 * x13 + 2 * x7 * x14 + x8 * x8 + 3 * x8 * x9 +
    8 * x8 * x11 + 5 * x8 * x12 + 3 * x8 * x13 + 5 * x8 * x14 + 2 * x9 * x9 + 2 * x9 * x10 +
    5 * x9 * x11 + 4 * x9 * x12 + 4 * x9 * x13 + 6 * x9 * x14 + x10 * x12 + x10 * x14 + x11 * x11 +
    3 * x11 * x12 + 5 * x11 * x13 + 4 * x11 * x14 + 2 * x12 * x12 + 4 * x12 * x13 + 2 * x12 * x14 +
    x13 * x13 + 3 * x13 * x14 + 2 * x14 * x14

def m1 (a0 a1 a2 a3 a4 : Nat) : Nat :=
  a0 * a1 + a0 * a3 + 2 * a1 * a1 + 4 * a1 * a2 + 2 * a1 * a3 + 3 * a1 * a4 + a2 * a2 +
    3 * a2 * a3 + 5 * a2 * a4 + 2 * a3 * a3 + 4 * a3 * a4 + a4 * a4

/-- The image in ℤ/7 on the orbit of `i` (`i = 0, 1, 2` for `0, 1, 3`). -/
def brow (x : Nat → Nat) (i : Nat) : Nat :=
  x (5 * i) + 7 * (x (5 * i + 1) + x (5 * i + 2) + x (5 * i + 3) + x (5 * i + 4))

/-- The image in ℤ/29 on orbit `j`. -/
def acol (x : Nat → Nat) (j : Nat) : Nat := x j + 3 * x (5 + j) + 3 * x (10 + j)

-- Each statement below is proved by writing out all of its terms.
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem sum_cells (x : Nat → Nat) :
    sumTo 203 (fun y => x (cls y)) =
      x 0 + 7 * (x 1 + x 2 + x 3 + x 4) + 3 * x 5 + 21 * (x 6 + x 7 + x 8 + x 9) + 3 * x 10 +
        21 * (x 11 + x 12 + x 13 + x 14) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceShiftRight,
    Nat.reduceMod]
  omega

theorem corr_cells0 (x : Nat → Nat) :
    sumTo 203 (fun y => x (cls y) * x (cls ((y + 0) % 203))) =
      n0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  unfold n0
  grind

theorem corr_cells175 (x : Nat → Nat) :
    sumTo 203 (fun y => x (cls y) * x (cls ((y + 175) % 203))) =
      n175 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  unfold n175
  grind

theorem corr_cells1 (x : Nat → Nat) :
    sumTo 203 (fun y => x (cls y) * x (cls ((y + 1) % 203))) =
      n1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  unfold n1
  grind

theorem corr_cells2 (x : Nat → Nat) :
    sumTo 203 (fun y => x (cls y) * x (cls ((y + 2) % 203))) =
      n2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  unfold n2
  grind

theorem row0 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (0 + 7 * i))) = brow x 0 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row1 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (1 + 7 * i))) = brow x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row2 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (2 + 7 * i))) = brow x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row3 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (3 + 7 * i))) = brow x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row4 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (4 + 7 * i))) = brow x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row5 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (5 + 7 * i))) = brow x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row6 (x : Nat → Nat) : sumTo 29 (fun i => x (cls (6 + 7 * i))) = brow x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, brow, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col0 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (0 + 29 * i))) = acol x 0 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col1 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (1 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col2 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (2 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col3 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (3 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col4 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (4 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col5 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (5 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col6 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (6 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col7 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (7 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col8 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (8 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col9 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (9 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col10 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (10 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col11 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (11 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col12 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (12 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col13 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (13 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col14 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (14 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col15 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (15 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col16 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (16 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col17 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (17 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col18 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (18 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col19 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (19 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col20 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (20 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col21 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (21 + 29 * i))) = acol x 2 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col22 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (22 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col23 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (23 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col24 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (24 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col25 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (25 + 29 * i))) = acol x 1 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col26 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (26 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col27 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (27 + 29 * i))) = acol x 4 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem col28 (x : Nat → Nat) : sumTo 7 (fun i => x (cls (28 + 29 * i))) = acol x 3 := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, acol, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

end CyclicHadamard.V9135
