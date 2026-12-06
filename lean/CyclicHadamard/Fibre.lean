import CyclicHadamard.Contract

/-!
# Two properties of the image

Let `E ⊆ ℤ/9215` satisfy `E (2x) = E x`, and let `b` be its image in ℤ/485.

* `b (2y) = b y`.
* `b y ≢ 2 (mod 3)`. Since `2^48 ≡ 1 (mod 485)` and `2^48 ≡ 11 (mod 19)`, multiplication by
  `2^48` maps the fibre `{y + 485 j}` to itself, sending `j` to `11 j + y (mod 19)`. That map has
  order 3 and one fixed point, so the fibre splits into one fixed point and six 3-cycles, and
  `E` is constant on each cycle.
-/

namespace CyclicHadamard

variable {E : Nat → Bool}

theorem fixed_pow (hper : ∀ x, E (x % 9215) = E x) (h2 : ∀ x, E ((2 * x) % 9215) = E x) :
    ∀ n x, E ((2 ^ n * x) % 9215) = E x
  | 0, x => by rw [Nat.pow_zero, Nat.one_mul, hper]
  | n + 1, x => by
    rw [← fixed_pow hper h2 n x, ← h2 ((2 ^ n * x) % 9215), Nat.pow_succ,
      Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    congr 1
    generalize 2 ^ n * x = w
    omega

theorem fixed_486 (hper : ∀ x, E (x % 9215) = E x) (h2 : ∀ x, E ((2 * x) % 9215) = E x)
    (x : Nat) : E ((486 * x) % 9215) = E x := by
  rw [← fixed_pow hper h2 48 x, Nat.mul_mod (2 ^ 48), show 2 ^ 48 % 9215 = 486 by decide]
  congr 1
  omega

/-- A 0/1 sequence of length 19 that is invariant under `j ↦ 11 j + c (mod 19)` has sum
`≢ 2 (mod 3)`. -/
theorem cycle_sum (c : Nat) (hc : c < 19) (w : Nat → Nat) (hw : ∀ j, j < 19 → w j ≤ 1)
    (he : ∀ j, j < 19 → w ((11 * j + c) % 19) = w j) : sumTo 19 w % 3 ≠ 2 := by
  have := hw 0 (by omega); have := hw 1 (by omega); have := hw 2 (by omega)
  have := hw 3 (by omega); have := hw 4 (by omega); have := hw 5 (by omega)
  have := hw 6 (by omega); have := hw 7 (by omega); have := hw 8 (by omega)
  have := hw 9 (by omega); have := hw 10 (by omega); have := hw 11 (by omega)
  have := hw 12 (by omega); have := hw 13 (by omega); have := hw 14 (by omega)
  have := hw 15 (by omega); have := hw 16 (by omega); have := hw 17 (by omega)
  have := hw 18 (by omega)
  have e0 := he 0 (by omega); have e1 := he 1 (by omega); have e2 := he 2 (by omega)
  have e3 := he 3 (by omega); have e4 := he 4 (by omega); have e5 := he 5 (by omega)
  have e6 := he 6 (by omega); have e7 := he 7 (by omega); have e8 := he 8 (by omega)
  have e9 := he 9 (by omega); have e10 := he 10 (by omega); have e11 := he 11 (by omega)
  have e12 := he 12 (by omega); have e13 := he 13 (by omega); have e14 := he 14 (by omega)
  have e15 := he 15 (by omega); have e16 := he 16 (by omega); have e17 := he 17 (by omega)
  have e18 := he 18 (by omega)
  clear hw he
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨
      c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨
      c = 18 := by
    omega
  simp only [sumTo_succ, sumTo_zero]
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] at * <;>
  omega

theorem image_le (y : Nat) : image E y ≤ 19 :=
  sumTo_le 19 1 _ (fun _ _ => toNat_le_one _)

theorem image_mod3 (hper : ∀ x, E (x % 9215) = E x) (h2 : ∀ x, E ((2 * x) % 9215) = E x)
    (y : Nat) (hy : y < 485) : image E y % 3 ≠ 2 := by
  refine cycle_sum (y % 19) (Nat.mod_lt _ (by decide)) _ (fun j _ => toNat_le_one _) ?_
  intro j hj
  show (E (y + 485 * ((11 * j + y % 19) % 19))).toNat = (E (y + 485 * j)).toNat
  rw [← fixed_486 hper h2 (y + 485 * j)]
  congr 2
  omega

/-- Reindexing a sum over ℤ/19 by `j ↦ 2 j + e`. -/
theorem sum_double (h : Nat → Nat) (e : Nat) (he : e < 2) :
    sumTo 19 (fun j => h ((2 * j + e) % 19)) = sumTo 19 h := by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
  simp only [sumTo_succ, sumTo_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod] <;>
  omega

theorem image_double (h2 : ∀ x, E ((2 * x) % 9215) = E x) (y : Nat) (hy : y < 485) :
    image E ((2 * y) % 485) = image E y := by
  unfold image
  have e : ∀ j, j < 19 → (E (y + 485 * j)).toNat =
      (E ((2 * y) % 485 + 485 * ((2 * j + (2 * y) / 485) % 19))).toNat := by
    intro j hj
    rw [← h2 (y + 485 * j)]
    congr 2
    omega
  rw [sumTo_congr e]
  exact (sum_double (fun j => (E ((2 * y) % 485 + 485 * j)).toNat) _ (by omega)).symm

theorem image_pow (h2 : ∀ x, E ((2 * x) % 9215) = E x) :
    ∀ n y, y < 485 → image E ((2 ^ n * y) % 485) = image E y
  | 0, y, hy => by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hy]
  | n + 1, y, hy => by
    rw [← image_pow h2 n y hy, ← image_double h2 ((2 ^ n * y) % 485) (Nat.mod_lt _ (by decide)),
      Nat.pow_succ,
      Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
    congr 1
    generalize 2 ^ n * y = w
    omega

end CyclicHadamard
