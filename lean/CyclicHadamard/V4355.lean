import CyclicHadamard.V4355Alg

/-!
# `v = 4355`

`4355 = 5 · 13 · 67` and `n = 1089 = 3² · 11²`. The Second Multiplier Theorem makes 131 a
multiplier, since `131 ≡ 3¹² ≡ 11⁸⁴ (mod 4355)`. Also `131 ≡ 1 (mod 65)`, and mod 67 it generates
the subgroup `H` of order 11 of `(ℤ/67)ˣ`.

1. `shift_dvd`: the multiplier `x ↦ 131 x + s` shifts the image of `D` in ℤ/65 by `s`, so `65 ∣ s`
   and a translate `E` of `D` is fixed by `x ↦ 131 x`.
2. The image `c` of `E` in ℤ/67 is constant on the cosets of `H`. Mod 11 and minus `c(0)`, it is an
   element of the field of `V4355Alg`, and the correlations of `c` say that its product with its
   reflection is 0. So `c ≡ c(0) (mod 11)` everywhere, and `∑ c = 2177` with `c(0) ≤ 65` gives
   `c(0) = 65`: `E` contains the subgroup of order 65.
3. The image of `E` in ℤ/5 is `13 + 11 m(z)`, and its correlations give `μ₃ μ₄ ≡ 9 (mod 11)` for
   `μ_r = ∑ r^z m(z)`.
4. With `a` the image of `E` in ℤ/335 = ℤ/5 × ℤ/67, the functions `u_r(y) = ∑_z r^z a(z, y)` on ℤ/67
   (`r = 3, 4`; `3 · 4 ≡ 1 (mod 11)`) are constant on the cosets of `H` and `≡ 0` at 0. The
   correlations of `a` make the product of `u₃` with the reflection of `u₄` vanish mod 11, so by the
   field property `u₃ ≡ 0` or `u₄ ≡ 0`. Summing over the cosets gives `μ₃ ≡ 0` or `μ₄ ≡ 0`,
   against step 3.
-/

namespace CyclicHadamard
namespace V4355

variable {D E : Nat → Bool}

theorem multiplier (hMT : SecondMultiplierTheorem) (hD : IsCyclicDifferenceSet 4355 2177 1088 D) :
    IsMultiplier 4355 131 D := by
  refine hMT 4355 2177 1088 1089 131 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 1090 → p ∣ 1089 → 2 ≤ p → p % 3 = 0 ∨ p % 11 = 0 := by decide +kernel
  rcases key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2 with h | h
  · rcases hp 3 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨12, by decide⟩
  · rcases hp 11 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨84, by decide +kernel⟩

theorem img_shift (s : Nat) (hs : ∀ x, x < 4355 → D ((131 * x + s) % 4355) = D x)
    (z : Nat) (hz : z < 65) : img 67 65 D ((z + s) % 65) = img 67 65 D z := by
  have h1 : ∀ j, j < 67 → (D (z + 65 * j)).toNat =
      (fun J => (D ((z + s) % 65 + 65 * J)).toNat) (((131 * z + s) / 65 + 131 * j) % 67) := by
    intro j hj
    show _ = (D ((z + s) % 65 + 65 * (((131 * z + s) / 65 + 131 * j) % 67))).toNat
    rw [← hs (z + 65 * j) (by omega)]
    congr 2
    omega
  unfold img
  rw [sumTo_congr h1]
  exact (sumTo_affine 67 131 22 _ _ (by decide) (by decide)).symm

theorem shift_dvd (hD : IsCyclicDifferenceSet 4355 2177 1088 D) (s : Nat)
    (hs : ∀ x, x < 4355 → D ((131 * x + s) % 4355) = D x) : s % 65 = 0 := by
  have hD' : IsCyclicDifferenceSet (65 * 67) 2177 1088 D := hD
  by_cases h0 : s % 65 = 0
  · exact h0
  exfalso
  have c0 := img_corr_value (by decide) (by decide) hD' 0 (by decide)
  have cs := img_corr_value (by decide) (by decide) hD' (s % 65) (Nat.mod_lt _ (by decide))
  simp only [↓reduceIte] at c0
  simp only [h0, ↓reduceIte] at cs
  have e : ∀ y, y < 65 → img 67 65 D y * img 67 65 D ((y + s % 65) % 65) =
      img 67 65 D y * img 67 65 D ((y + 0) % 65) := by
    intro y hy
    rw [show (y + s % 65) % 65 = (y + s) % 65 by omega, img_shift s hs y hy,
      show (y + 0) % 65 = y by omega]
  rw [sumTo_congr e, c0] at cs
  omega

/-- `2 · 34 ≡ 1 (mod 67)`, so `130 g + s ≡ 0 (mod 4355)` when `65 ∣ s`. -/
def shiftOf (s : Nat) : Nat := (67 - s / 65 % 67) * 34 % 67

theorem shiftOf_spec (s : Nat) (h : s % 65 = 0) :
    (131 * shiftOf s + s) % 4355 = shiftOf s % 4355 := by
  unfold shiftOf; omega

/-! ### Weighted images and sums mod 11 -/

/-- `wimg m w g y = ∑_{j < m} g (y + w j)`. -/
def wimg (m w : Nat) (g : Nat → Nat) (y : Nat) : Nat := sumTo m (fun j => g (y + w * j))

theorem wimg_mul {w m : Nat} (hw : 0 < w) (hm : 0 < m) (t u : Nat) (htu : t * u % m = 1)
    (g : Nat → Nat) (hg : ∀ x, x < w * m → g ((t * x) % (w * m)) = g x) (y : Nat) (hy : y < w) :
    wimg m w g ((t * y) % w) = wimg m w g y := by
  have h1 : ∀ j, j < m → g (y + w * j) =
      (fun J => g ((t * y) % w + w * J)) ((t * y / w + t * j) % m) := by
    intro j hj
    show _ = g ((t * y) % w + w * ((t * y / w + t * j) % m))
    have hlt : y + w * j < w * m := by
      have : w * j + w ≤ w * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      omega
    rw [← hg (y + w * j) hlt]
    congr 1
    have e : t * (y + w * j) = t * y + w * (t * j) := by rw [Nat.mul_add, Nat.mul_left_comm]
    rw [e, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hw]
  unfold wimg
  rw [sumTo_congr h1]
  exact (sumTo_affine m t u (t * y / w) _ hm htu).symm

theorem wimg_corr {w m : Nat} (hw : 0 < w) (g h : Nat → Nat) (s : Nat) :
    sumTo w (fun y => wimg m w g y * wimg m w h ((y + s) % w)) =
      sumTo m (fun l => sumTo (w * m) (fun x => g x * h ((x + (s + w * l)) % (w * m)))) := by
  have step : ∀ y, y < w → wimg m w g y * wimg m w h ((y + s) % w) =
      sumTo m (fun j => sumTo m (fun l =>
        g (y + w * j) * h ((y + w * j + (s + w * l)) % (w * m)))) := by
    intro y _
    unfold wimg
    rw [sumTo_mul_sumTo]
    apply sumTo_congr
    intro j _
    rw [← sumTo_rotate m (j + (y + s) / w)]
    apply sumTo_congr
    intro l _
    congr 2
    have e : y + w * j + (s + w * l) = (y + s) + w * (j + l) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hw,
      show l + (j + (y + s) / w) = (y + s) / w + (j + l) by omega]
  rw [sumTo_congr step]
  exact fibres_comm w m (fun x l => g x * h ((x + (s + w * l)) % (w * m)))

theorem sumTo_mod (n p : Nat) (f : Nat → Nat) :
    sumTo n f % p = sumTo n (fun i => f i % p) % p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, Nat.add_mod, ih, Nat.mod_add_mod]

theorem sumTo_mod_congr {n p : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i % p = g i % p) :
    sumTo n f % p = sumTo n g % p := by
  rw [sumTo_mod, sumTo_congr h, ← sumTo_mod]

theorem mod_rearr (a b p q c : Nat) (h : p * q % 11 = c % 11) :
    a * p * (b * q) % 11 = c * (a * b) % 11 := by
  rw [show a * p * (b * q) = (p * q) * (a * b) by grind, Nat.mul_mod, h, ← Nat.mul_mod]

theorem psi_pair : ∀ z, z < 5 → ∀ t, t < 5 → 3 ^ z * 4 ^ ((z + t) % 5) % 11 = 3 ^ ((5 - t) % 5) % 11 := by
  decide

theorem twist_sum : ∀ S, S < 67 → sumTo 5 (fun l => 3 ^ ((5 - (S + 67 * l) % 5) % 5) * 14144) % 11 = 0 := by
  decide

theorem expand13 (a b : Nat) : (13 + 11 * a) * (13 + 11 * b) = 169 + 143 * a + 143 * b + 121 * (a * b) := by
  grind

theorem fin_sub_zero {a b : Nat} (h : f11 a - f11 b = 0) : a % 11 = b % 11 := by
  rw [← f11_eq_iff]; grind

/-! ### ℤ/335 = ℤ/5 × ℤ/67 -/

/-- The `x < 335` with `x ≡ z (mod 5)` and `x ≡ y (mod 67)`. -/
def crt (z y : Nat) : Nat := y + 67 * ((z + 335 - y) * 3 % 5)

/-- The orbits of `x ↦ 131 x` on ℤ/335: `5 i + z` for `x ≡ z (mod 5)` in the coset `i` mod 67. -/
def cls335 (x : Nat) : Nat := 5 * cls67 (x % 67) + x % 5
def rep335 (c : Nat) : Nat := crt (c % 5) (rep67 (c / 5))
def expo335 (x : Nat) : Nat := expo67 (x % 67)

theorem orbit335 : ∀ x, x < 335 →
    cls335 x < 35 ∧ rep335 (cls335 x) < 335 ∧ 131 ^ expo335 x * rep335 (cls335 x) % 335 = x := by
  decide +kernel

theorem rep67_lt : ∀ c, c < 7 → rep67 c < 67 := by decide

set_option maxRecDepth 10000

theorem row_0 (A : Nat → Nat) : sumTo 67 (fun i => A (cls335 (0 + 5 * i))) =
    A 30 + 11 * (A 0 + A 5 + A 10 + A 15 + A 20 + A 25) := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row_1 (A : Nat → Nat) : sumTo 67 (fun i => A (cls335 (1 + 5 * i))) =
    A 31 + 11 * (A 1 + A 6 + A 11 + A 16 + A 21 + A 26) := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row_2 (A : Nat → Nat) : sumTo 67 (fun i => A (cls335 (2 + 5 * i))) =
    A 32 + 11 * (A 2 + A 7 + A 12 + A 17 + A 22 + A 27) := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row_3 (A : Nat → Nat) : sumTo 67 (fun i => A (cls335 (3 + 5 * i))) =
    A 33 + 11 * (A 3 + A 8 + A 13 + A 18 + A 23 + A 28) := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem row_4 (A : Nat → Nat) : sumTo 67 (fun i => A (cls335 (4 + 5 * i))) =
    A 34 + 11 * (A 4 + A 9 + A 14 + A 19 + A 24 + A 29) := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod]
  omega

theorem uc3_0 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (1 + 67 * j)) * 3 ^ ((1 + 67 * j) % 5)) = A 0 + 3 * A 1 + 9 * A 2 + 27 * A 3 + 81 * A 4 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_1 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (11 + 67 * j)) * 3 ^ ((11 + 67 * j) % 5)) = A 5 + 3 * A 6 + 9 * A 7 + 27 * A 8 + 81 * A 9 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_2 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (54 + 67 * j)) * 3 ^ ((54 + 67 * j) % 5)) = A 10 + 3 * A 11 + 9 * A 12 + 27 * A 13 + 81 * A 14 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_3 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (58 + 67 * j)) * 3 ^ ((58 + 67 * j) % 5)) = A 15 + 3 * A 16 + 9 * A 17 + 27 * A 18 + 81 * A 19 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_4 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (35 + 67 * j)) * 3 ^ ((35 + 67 * j) % 5)) = A 20 + 3 * A 21 + 9 * A 22 + 27 * A 23 + 81 * A 24 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_5 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (50 + 67 * j)) * 3 ^ ((50 + 67 * j) % 5)) = A 25 + 3 * A 26 + 9 * A 27 + 27 * A 28 + 81 * A 29 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc3_6 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (0 + 67 * j)) * 3 ^ ((0 + 67 * j) % 5)) = A 30 + 3 * A 31 + 9 * A 32 + 27 * A 33 + 81 * A 34 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_0 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (1 + 67 * j)) * 4 ^ ((1 + 67 * j) % 5)) = A 0 + 4 * A 1 + 16 * A 2 + 64 * A 3 + 256 * A 4 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_1 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (11 + 67 * j)) * 4 ^ ((11 + 67 * j) % 5)) = A 5 + 4 * A 6 + 16 * A 7 + 64 * A 8 + 256 * A 9 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_2 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (54 + 67 * j)) * 4 ^ ((54 + 67 * j) % 5)) = A 10 + 4 * A 11 + 16 * A 12 + 64 * A 13 + 256 * A 14 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_3 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (58 + 67 * j)) * 4 ^ ((58 + 67 * j) % 5)) = A 15 + 4 * A 16 + 16 * A 17 + 64 * A 18 + 256 * A 19 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_4 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (35 + 67 * j)) * 4 ^ ((35 + 67 * j) % 5)) = A 20 + 4 * A 21 + 16 * A 22 + 64 * A 23 + 256 * A 24 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_5 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (50 + 67 * j)) * 4 ^ ((50 + 67 * j) % 5)) = A 25 + 4 * A 26 + 16 * A 27 + 64 * A 28 + 256 * A 29 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega

theorem uc4_6 (A : Nat → Nat) :
    sumTo 5 (fun j => A (cls335 (0 + 67 * j)) * 4 ^ ((0 + 67 * j) % 5)) = A 30 + 4 * A 31 + 16 * A 32 + 64 * A 33 + 256 * A 34 := by
  simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceShiftRight, Nat.reduceMod, Nat.reducePow]
  omega


/-! ### The result -/

set_option maxHeartbeats 4000000 in
theorem no_fixed (hE : IsCyclicDifferenceSet 4355 2177 1088 E)
    (hfix : ∀ x, E (131 * x % 4355) = E x) : False := by
  have hE67 : IsCyclicDifferenceSet (67 * 65) 2177 1088 E := hE
  have hE5 : IsCyclicDifferenceSet (5 * 871) 2177 1088 E := hE
  have hE335 : IsCyclicDifferenceSet (335 * 13) 2177 1088 E := hE
  /- Step 2: the image in ℤ/67 contains the fibre of order 65 over 0. -/
  have hinv67 : ∀ y, img 65 67 E (131 * y % 67) = img 65 67 E y :=
    img_mul (by decide) (by decide) 131 1 (by decide) hfix
  obtain ⟨X, hX⟩ : ∃ X : Nat → Nat, X = fun c => img 65 67 E (rep67 c) := ⟨_, rfl⟩
  have hc : ∀ y, y < 67 → img 65 67 E y = X (cls67 y) := by
    intro y hy
    obtain ⟨_, hrep, hcert⟩ := orbit67 y hy
    rw [hX]
    show img 65 67 E y = img 65 67 E (rep67 (cls67 y))
    conv => lhs; rw [← hcert]
    exact inv_pow 67 131 (img 65 67 E) (by decide) (fun r _ => hinv67 r) _ _ hrep
  have sX : X 6 + 11 * (X 0 + X 1 + X 2 + X 3 + X 4 + X 5) = 2177 := by
    rw [← sum67, ← img_sum hE67]
    exact (sumTo_congr hc).symm
  have cX : ∀ S, S < 67 → S ≠ 0 → corr67 X X S = 70720 := by
    intro S hS hS0
    have h := img_corr_value (by decide) (by decide) hE67 S hS
    simp only [hS0, ↓reduceIte, Nat.reduceMul] at h
    rw [← h]
    unfold corr67
    exact (sumTo_congr (fun y hy => by rw [hc y hy, hc _ (Nat.mod_lt _ (by decide))])).symm
  have f6 : f11 (X 6) = 10 := by
    rw [show (10 : Fin 11) = f11 10 from rfl, f11_eq_iff]; omega
  have hmX : mul (neg (dif X)) (dif X) = zero := by
    have e0 := corr67_0 X X
    have e1 := corr67_1 X X
    have e2 := corr67_2 X X
    have e3 := corr67_3 X X
    have e4 := corr67_4 X X
    have e5 := corr67_5 X X
    rw [cX _ (by decide) (by decide), f6, f11_ofNat] at e0 e1 e2 e3 e4 e5
    generalize mul (neg (dif X)) (dif X) = P at *
    obtain ⟨P0, P1, P2, P3, P4, P5⟩ := P
    simp only [zero, R6.mk.injEq] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hdX : dif X = zero := by
    rcases domain _ _ hmX with h | h
    · exact neg_eq_zero _ h
    · exact h
  have X6 : X 6 = 65 := by
    have hX6 : X 6 = img 65 67 E 0 := by rw [hX]; rfl
    have := img_le 65 67 E 0
    simp only [dif, zero, R6.mk.injEq] at hdX
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := hdX
    have := fin_sub_zero d0
    have := fin_sub_zero d1
    have := fin_sub_zero d2
    have := fin_sub_zero d3
    have := fin_sub_zero d4
    have := fin_sub_zero d5
    omega
  /- The image in ℤ/335, and in ℤ/5. -/
  have hinv335 : ∀ y, img 13 335 E (131 * y % 335) = img 13 335 E y :=
    img_mul (by decide) (by decide) 131 1 (by decide) hfix
  obtain ⟨A, hA⟩ : ∃ A : Nat → Nat, A = fun c => img 13 335 E (rep335 c) := ⟨_, rfl⟩
  have ha : ∀ x, x < 335 → img 13 335 E x = A (cls335 x) := by
    intro x hx
    obtain ⟨_, hrep, hcert⟩ := orbit335 x hx
    rw [hA]
    show img 13 335 E x = img 13 335 E (rep335 (cls335 x))
    conv => lhs; rw [← hcert]
    exact inv_pow 335 131 (img 13 335 E) (by decide) (fun r _ => hinv335 r) _ _ hrep
  have hAle : ∀ c, A c ≤ 13 := fun c => by rw [hA]; exact img_le 13 335 E _
  have h0fib : X 6 = A 30 + A 32 + A 34 + A 31 + A 33 := by
    have h := img_img 5 13 67 E 0
    simp only [Nat.reduceMul] at h
    rw [show X 6 = img 65 67 E 0 by rw [hX]; rfl, h,
      sumTo_congr (fun i hi => ha (0 + 67 * i) (by omega))]
    simp only [sumTo_succ, sumTo_zero, cls335, cls67, clsPack, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceShiftRight, Nat.reduceMod]
    omega
  have A30 : A 30 = 13 := by have := hAle 30; have := hAle 31; have := hAle 32; have := hAle 33; have := hAle 34; omega
  have A31 : A 31 = 13 := by have := hAle 30; have := hAle 31; have := hAle 32; have := hAle 33; have := hAle 34; omega
  have A32 : A 32 = 13 := by have := hAle 30; have := hAle 31; have := hAle 32; have := hAle 33; have := hAle 34; omega
  have A33 : A 33 = 13 := by have := hAle 30; have := hAle 31; have := hAle 32; have := hAle 33; have := hAle 34; omega
  have A34 : A 34 = 13 := by have := hAle 30; have := hAle 31; have := hAle 32; have := hAle 33; have := hAle 34; omega
  obtain ⟨m, hm⟩ : ∃ m : Nat → Nat,
      m = fun z => A z + A (5 + z) + A (10 + z) + A (15 + z) + A (20 + z) + A (25 + z) := ⟨_, rfl⟩
  have hb : ∀ z, z < 5 → img 871 5 E z = sumTo 67 (fun i => A (cls335 (z + 5 * i))) := by
    intro z hz
    have h := img_img 67 13 5 E z
    simp only [Nat.reduceMul] at h
    rw [h]
    exact sumTo_congr (fun i hi => ha _ (by omega))
  have b0 : img 871 5 E 0 = 13 + 11 * m 0 := by rw [hb 0 (by decide), row_0, A30, hm]
  have b1 : img 871 5 E 1 = 13 + 11 * m 1 := by rw [hb 1 (by decide), row_1, A31, hm]
  have b2 : img 871 5 E 2 = 13 + 11 * m 2 := by rw [hb 2 (by decide), row_2, A32, hm]
  have b3 : img 871 5 E 3 = 13 + 11 * m 3 := by rw [hb 3 (by decide), row_3, A33, hm]
  have b4 : img 871 5 E 4 = 13 + 11 * m 4 := by rw [hb 4 (by decide), row_4, A34, hm]
  /- Step 3. -/
  have mu : f11 (m 0 + 3 * m 1 + 9 * m 2 + 27 * m 3 + 81 * m 4) *
      f11 (m 0 + 4 * m 1 + 16 * m 2 + 64 * m 3 + 256 * m 4) = 9 := by
    have s0 := img_corr_value (by decide) (by decide) hE5 0 (by decide)
    have s1 := img_corr_value (by decide) (by decide) hE5 1 (by decide)
    have s2 := img_corr_value (by decide) (by decide) hE5 2 (by decide)
    simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceMul, Nat.reduceEqDiff, b0, b1, b2, b3, b4, expand13] at s0 s1 s2
    have C01 : m 0 * m 0 + m 1 * m 1 + m 2 * m 2 + m 3 * m 3 + m 4 * m 4 =
        m 0 * m 1 + m 1 * m 2 + m 2 * m 3 + m 3 * m 4 + m 4 * m 0 + 9 := by omega
    have C12 : m 0 * m 1 + m 1 * m 2 + m 2 * m 3 + m 3 * m 4 + m 4 * m 0 =
        m 0 * m 2 + m 1 * m 3 + m 2 * m 4 + m 3 * m 0 + m 4 * m 1 := by omega
    have e0 := congrArg f11 C01
    have e1 := congrArg f11 C12
    simp only [f11_add, f11_mul, f11_ofNat] at e0 e1 ⊢
    grind
  /- Step 4. -/
  have hg : ∀ r x, x < 67 * 5 → (fun x => img 13 335 E x * r ^ (x % 5)) ((131 * x) % (67 * 5)) =
      (fun x => img 13 335 E x * r ^ (x % 5)) x := by
    intro r x _
    show img 13 335 E (131 * x % 335) * r ^ (131 * x % 335 % 5) = img 13 335 E x * r ^ (x % 5)
    rw [hinv335, show 131 * x % 335 % 5 = x % 5 by omega]
  have hu : ∀ r y, y < 67 → wimg 5 67 (fun x => img 13 335 E x * r ^ (x % 5)) y =
      wimg 5 67 (fun x => img 13 335 E x * r ^ (x % 5)) (rep67 (cls67 y)) := by
    intro r y hy
    obtain ⟨_, hrep, hcert⟩ := orbit67 y hy
    conv => lhs; rw [← hcert]
    exact inv_pow 67 131 _ (by decide)
      (fun t ht => wimg_mul (by decide) (by decide) 131 1 (by decide) _ (hg r) t ht) _ _ hrep
  have hcell : ∀ r c, c < 7 → wimg 5 67 (fun x => img 13 335 E x * r ^ (x % 5)) (rep67 c) =
      sumTo 5 (fun j => A (cls335 (rep67 c + 67 * j)) * r ^ ((rep67 c + 67 * j) % 5)) := by
    intro r c hc
    unfold wimg
    have := rep67_lt c hc
    exact sumTo_congr (fun j hj => by dsimp only; rw [ha _ (by omega)])
  obtain ⟨U3, hU3⟩ : ∃ U : Nat → Nat,
      U = fun c => wimg 5 67 (fun x => img 13 335 E x * 3 ^ (x % 5)) (rep67 c) := ⟨_, rfl⟩
  obtain ⟨U4, hU4⟩ : ∃ U : Nat → Nat,
      U = fun c => wimg 5 67 (fun x => img 13 335 E x * 4 ^ (x % 5)) (rep67 c) := ⟨_, rfl⟩
  have u3c : ∀ c, c < 7 → U3 c =
      sumTo 5 (fun j => A (cls335 (rep67 c + 67 * j)) * 3 ^ ((rep67 c + 67 * j) % 5)) :=
    fun c hc => by rw [hU3]; exact hcell 3 c hc
  have u4c : ∀ c, c < 7 → U4 c =
      sumTo 5 (fun j => A (cls335 (rep67 c + 67 * j)) * 4 ^ ((rep67 c + 67 * j) % 5)) :=
    fun c hc => by rw [hU4]; exact hcell 4 c hc
  have tw : ∀ S, 0 < S → S < 67 → corr67 U3 U4 S % 11 = 0 := by
    intro S hS0 hS
    have h := wimg_corr (m := 5) (by decide : 0 < 67) (fun x => img 13 335 E x * 3 ^ (x % 5))
      (fun x => img 13 335 E x * 4 ^ (x % 5)) S
    have lhs : corr67 U3 U4 S = sumTo 67 (fun y =>
        wimg 5 67 (fun x => img 13 335 E x * 3 ^ (x % 5)) y *
          wimg 5 67 (fun x => img 13 335 E x * 4 ^ (x % 5)) ((y + S) % 67)) := by
      unfold corr67
      refine sumTo_congr (fun y hy => ?_)
      rw [hu 3 y hy, hu 4 _ (Nat.mod_lt _ (by decide)), hU3, hU4]
    rw [lhs, h]
    have inner : ∀ l, l < 5 → sumTo (67 * 5) (fun x => img 13 335 E x * 3 ^ (x % 5) *
        (img 13 335 E ((x + (S + 67 * l)) % (67 * 5)) * 4 ^ ((x + (S + 67 * l)) % (67 * 5) % 5))) % 11 =
        3 ^ ((5 - (S + 67 * l) % 5) % 5) * 14144 % 11 := by
      intro l hl
      have hcor := img_corr_value (by decide) (by decide) hE335 (S + 67 * l) (by omega)
      simp only [show S + 67 * l ≠ 0 by omega, ↓reduceIte, Nat.reduceMul] at hcor
      simp only [Nat.reduceMul]
      rw [sumTo_mod_congr (g := fun x => 3 ^ ((5 - (S + 67 * l) % 5) % 5) *
          (img 13 335 E x * img 13 335 E ((x + (S + 67 * l)) % 335))), sumTo_mul_left, hcor]
      intro x _
      have hp := psi_pair (x % 5) (Nat.mod_lt _ (by decide)) ((S + 67 * l) % 5)
        (Nat.mod_lt _ (by decide))
      rw [show (x + (S + 67 * l)) % 335 % 5 = (x % 5 + (S + 67 * l) % 5) % 5 by omega]
      exact mod_rearr _ _ _ _ _ hp
    rw [sumTo_mod_congr inner]
    exact twist_sum S hS
  have hm34 : mul (neg (dif U3)) (dif U4) = zero := by
    have z : ∀ S, 0 < S → S < 67 → f11 (corr67 U3 U4 S) = 0 := fun S h1 h2 => by
      rw [show (0 : Fin 11) = f11 0 from rfl, f11_eq_iff]; exact tw S h1 h2
    have u36 : f11 (U3 6) = 0 := by
      rw [u3c 6 (by decide), show rep67 6 = 0 from rfl, uc3_6, A30, A31, A32, A33, A34]; rfl
    have e0 := corr67_0 U3 U4
    have e1 := corr67_1 U3 U4
    have e2 := corr67_2 U3 U4
    have e3 := corr67_3 U3 U4
    have e4 := corr67_4 U3 U4
    have e5 := corr67_5 U3 U4
    rw [z _ (by decide) (by decide), u36] at e0 e1 e2 e3 e4 e5
    generalize mul (neg (dif U3)) (dif U4) = P at *
    obtain ⟨P0, P1, P2, P3, P4, P5⟩ := P
    simp only [zero, R6.mk.injEq] at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have tr3 : U3 0 + U3 1 + U3 2 + U3 3 + U3 4 + U3 5 =
      m 0 + 3 * m 1 + 9 * m 2 + 27 * m 3 + 81 * m 4 := by
    rw [u3c 0 (by decide), u3c 1 (by decide), u3c 2 (by decide), u3c 3 (by decide),
      u3c 4 (by decide), u3c 5 (by decide)]
    simp only [show rep67 0 = 1 from rfl, show rep67 1 = 11 from rfl, show rep67 2 = 54 from rfl,
      show rep67 3 = 58 from rfl, show rep67 4 = 35 from rfl, show rep67 5 = 50 from rfl,
      uc3_0, uc3_1, uc3_2, uc3_3, uc3_4, uc3_5, hm, Nat.reduceAdd]
    omega
  have tr4 : U4 0 + U4 1 + U4 2 + U4 3 + U4 4 + U4 5 =
      m 0 + 4 * m 1 + 16 * m 2 + 64 * m 3 + 256 * m 4 := by
    rw [u4c 0 (by decide), u4c 1 (by decide), u4c 2 (by decide), u4c 3 (by decide),
      u4c 4 (by decide), u4c 5 (by decide)]
    simp only [show rep67 0 = 1 from rfl, show rep67 1 = 11 from rfl, show rep67 2 = 54 from rfl,
      show rep67 3 = 58 from rfl, show rep67 4 = 35 from rfl, show rep67 5 = 50 from rfl,
      uc4_0, uc4_1, uc4_2, uc4_3, uc4_4, uc4_5, hm, Nat.reduceAdd]
    omega
  have u46 : f11 (U4 6) = 0 := by
    rw [u4c 6 (by decide), show rep67 6 = 0 from rfl, uc4_6, A30, A31, A32, A33, A34]; rfl
  rcases domain _ _ hm34 with h | h
  · have h' := neg_eq_zero _ h
    have u36 : f11 (U3 6) = 0 := by
      rw [u3c 6 (by decide), show rep67 6 = 0 from rfl, uc3_6, A30, A31, A32, A33, A34]; rfl
    simp only [dif, zero, R6.mk.injEq, u36] at h'
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := h'
    have t := congrArg f11 tr3
    rw [← t] at mu
    simp only [f11_add] at mu
    grind
  · simp only [dif, zero, R6.mk.injEq, u46] at h
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := h
    have t := congrArg f11 tr4
    rw [← t] at mu
    simp only [f11_add] at mu
    grind

/-- **`v = 4355`.** Assuming the Second Multiplier Theorem, there is no cyclic
`(4355, 2177, 1088)` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 4355 2177 1088 D := by
  rintro ⟨D, hD⟩
  obtain ⟨s, hs⟩ := multiplier hMT hD
  have h65 := shift_dvd hD s hs
  exact no_fixed (hD.translate' (shiftOf s))
    (fun x => fixed_translate (by decide) 131 s (shiftOf s) hs (shiftOf_spec s h65) x)

end V4355
end CyclicHadamard
