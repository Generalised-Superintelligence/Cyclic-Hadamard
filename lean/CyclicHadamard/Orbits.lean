import CyclicHadamard.Fibre
import CyclicHadamard.Polys

/-!
# Orbits of `y ↦ 2y` on ℤ/485

There are 12 orbits. `cls y` is the index of the orbit of `y` and `reps` lists the least element
of each orbit. Both tables are packed into one number each, 4 bits per entry for `cls` and 6 bits
per entry for `expo`. Nothing about them is assumed: `orbit_cert` checks that
`y = 2 ^ expo y * reps[cls y]` in ℤ/485 for every `y`, which is all the proof uses.
-/

namespace CyclicHadamard

-- The sums below are expanded into 485 explicit terms.
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def reps : List Nat := [0, 1, 5, 7, 11, 13, 17, 25, 29, 47, 53, 97]

def clsPack : Nat :=
  0xaaaa2a8aa29a682a5a82895a76a8329a957a38628899254a47561a288352a98a7955576a93786642a868793942a5947ab4971546713a9238487365121a89285a976945258567463a79433718562634121aa826a89789532954623aa57984879a4b741987519574566731632a69924358744817633625413211aa28a96258857a3997368924451285a875569764a6734a97b91473934761182596428643743152311a2a9852563a78894718597563626945741632431a2a658739382418a7596a749b1794612948473531295537841576664713412683321a56791962443325381764142831571643231612351421131211110

def expPack : Nat :=
  0x239069581e19996692088ab9e869a684aa225826c8cfb25a0ca676c66db6cc150ace8c728c64b28db6392d42db43997a64348a85a2171c1eb71671c70f364184462b283df9082202c235f69a3212ca38ab83919951bae46eba4bae11f9e9620aa3959385261ad519fa5a8a075e75f217b2275e5df75e76075e4123869541d71504968c8b50a6742d81695524926a8593250c73ab8126db6d435289830f2e53c42cabd212f95669298e4abbc8be94a8bd2bef96fbd2be2157818a07aa7643857ace90b98568b3cd18b28c8acb025a31c481ba956ce8c38677877c1799809242610b6d8ed7a87e26048147997dd79685d79d7dd4454d63d51cf9ac5542296241aa45a4d15ce903251b9544da87a2746eb918565c698258d28428c28bac18836943429860182013ecb278434d871571c7045543ab4e88e96503424143069ad4151413032ca0024c115702b9825d46c34ea9e83c14c5b14002241016a814c2a670044c10150019830140024c1000

def cls (y : Nat) : Nat := (clsPack >>> (4 * y)) % 16

def expo (y : Nat) : Nat := (expPack >>> (6 * y)) % 64

def rep (i : Nat) : Nat := reps.getD i 0

theorem orbit_cert : ∀ y, y < 485 → (2 ^ expo y * rep (cls y)) % 485 = y := by
  decide +kernel

theorem rep_lt (i : Nat) (hi : i < 16) : rep i < 485 := by
  have h : ∀ i, i < 16 → rep i < 485 := by decide
  exact h i hi

/-- The value of the image on orbit `i`. -/
def val (E : Nat → Bool) (i : Nat) : Nat := image E (rep i)

/-- The image `b` is determined by its 12 orbit values. -/
theorem image_eq {E : Nat → Bool} (h2 : ∀ x, E ((2 * x) % 9215) = E x) (y : Nat)
    (hy : y < 485) : image E y = val E (cls y) := by
  have h := image_pow h2 (expo y) (rep (cls y)) (rep_lt _ (Nat.mod_lt _ (by decide)))
  rw [orbit_cert y hy] at h
  exact h

theorem sum_lin (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y)) =
      v 0 + 4 * v 11 + 48 * (v 7 + v 2 + v 1 + v 4 + v 9 + v 10 + v 3 + v 5 + v 6 + v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, Nat.reduceMul, Nat.reduceShiftRight,
    Nat.reduceMod]
  omega

theorem sum_corr0 (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y) * v (cls ((y + 0) % 485))) =
      corr0 (v 0) (v 11) (v 7) (v 2) (v 1) (v 4) (v 9) (v 10) (v 3) (v 5) (v 6) (v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, corr0, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  grind

theorem sum_corr1 (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y) * v (cls ((y + 1) % 485))) =
      corr1 (v 0) (v 11) (v 7) (v 2) (v 1) (v 4) (v 9) (v 10) (v 3) (v 5) (v 6) (v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, corr1, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  grind

theorem sum_corr5 (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y) * v (cls ((y + 5) % 485))) =
      corr5 (v 0) (v 11) (v 7) (v 2) (v 1) (v 4) (v 9) (v 10) (v 3) (v 5) (v 6) (v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, corr5, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  grind

theorem sum_corr25 (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y) * v (cls ((y + 25) % 485))) =
      corr25 (v 0) (v 11) (v 7) (v 2) (v 1) (v 4) (v 9) (v 10) (v 3) (v 5) (v 6) (v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, corr25, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  grind

theorem sum_corr97 (v : Nat → Nat) :
    sumTo 485 (fun y => v (cls y) * v (cls ((y + 97) % 485))) =
      corr97 (v 0) (v 11) (v 7) (v 2) (v 1) (v 4) (v 9) (v 10) (v 3) (v 5) (v 6) (v 8) := by
  simp only [sumTo_succ, sumTo_zero, cls, clsPack, corr97, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  grind

end CyclicHadamard
