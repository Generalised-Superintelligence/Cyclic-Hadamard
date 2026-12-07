import CyclicHadamard.Image

/-!
# `v = 9423`

`9423 = 27 · 349` and `n = 2356 = 2² · 19 · 31`. The Second Multiplier Theorem makes `1135` a
multiplier, since `1135 ≡ 2^720 ≡ 19^39 ≡ 31^18 (mod 9423)`. Also `1135 ≡ 1 (mod 27)` and `1135` has
order 29 mod 349, so multiplication by 1135 fixes the subgroup of order 27 pointwise and moves every
other point in a cycle of length 29.

1. `shift_dvd`: the multiplier `x ↦ 1135 x + s` shifts the image of `D` in ℤ/27 by `s`. That image
   is not periodic, so `27 ∣ s`.
2. Hence a translate `E` of `D` is fixed by `x ↦ 1135 x`.
3. `img_mod29`: each class mod 27 is one fixed point and twelve 29-cycles, so every value of the
   image `b` of `E` in ℤ/27 is `≡ 0` or `1 (mod 29)`.
4. `no_fixed`: `∑ b = 4711` and `∑ b² = 824251` give `∑ (b - 174)(b - 175) = 2262`. For
   `b ≡ 0, 1 (mod 29)` with `b ≤ 349` each term is 0, 812, 870 or more than 2262, and
   `812 A + 870 B = 2262` has no solution.
-/

namespace CyclicHadamard
namespace V9423

variable {D E : Nat → Bool}

theorem multiplier (hMT : SecondMultiplierTheorem) (hD : IsCyclicDifferenceSet 9423 4711 2355 D) :
    IsMultiplier 9423 1135 D := by
  refine hMT 9423 4711 2355 2356 1135 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 2357 → p ∣ 2356 → 2 ≤ p → p % 2 = 0 ∨ p % 19 = 0 ∨ p % 31 = 0 := by
    decide +kernel
  rcases key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2 with h | h | h
  · rcases hp 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨720, by decide +kernel⟩
  · rcases hp 19 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨39, by decide +kernel⟩
  · rcases hp 31 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨18, by decide +kernel⟩

theorem img_shift (s : Nat) (hs : ∀ x, x < 9423 → D ((1135 * x + s) % 9423) = D x)
    (z : Nat) (hz : z < 27) : img 349 27 D ((z + s) % 27) = img 349 27 D z := by
  have h1 : ∀ j, j < 349 → (D (z + 27 * j)).toNat =
      (fun J => (D ((z + s) % 27 + 27 * J)).toNat) (((1135 * z + s) / 27 + 1135 * j) % 349) := by
    intro j hj
    show _ = (D ((z + s) % 27 + 27 * (((1135 * z + s) / 27 + 1135 * j) % 349))).toNat
    rw [← hs (z + 27 * j) (by omega)]
    congr 2
    omega
  unfold img
  rw [sumTo_congr h1]
  exact (sumTo_affine 349 1135 234 _ _ (by decide) (by decide)).symm

theorem shift_dvd (hD : IsCyclicDifferenceSet 9423 4711 2355 D) (s : Nat)
    (hs : ∀ x, x < 9423 → D ((1135 * x + s) % 9423) = D x) : s % 27 = 0 := by
  have hD' : IsCyclicDifferenceSet (27 * 349) 4711 2355 D := hD
  by_cases h0 : s % 27 = 0
  · exact h0
  exfalso
  have c0 := img_corr_value (by decide) (by decide) hD' 0 (by decide)
  have cs := img_corr_value (by decide) (by decide) hD' (s % 27) (Nat.mod_lt _ (by decide))
  simp only [↓reduceIte] at c0
  simp only [h0, ↓reduceIte] at cs
  have e : ∀ y, y < 27 → img 349 27 D y * img 349 27 D ((y + s % 27) % 27) =
      img 349 27 D y * img 349 27 D ((y + 0) % 27) := by
    intro y hy
    rw [show (y + s % 27) % 27 = (y + s) % 27 by omega, img_shift s hs y hy,
      show (y + 0) % 27 = y by omega]
  rw [sumTo_congr e, c0] at cs
  omega

def shiftOf (s : Nat) : Nat := (349 - s / 27 % 349) * 241 % 349

theorem shiftOf_spec (s : Nat) (h : s % 27 = 0) :
    (1135 * shiftOf s + s) % 9423 = shiftOf s % 9423 := by
  unfold shiftOf; omega

/-! ### The fibres of ℤ/9423 → ℤ/27 -/

/-- In the fibre over `z`, the point `fib z 0` is fixed by `x ↦ 1135 x`, and the map acts as
`r ↦ 88 r` on the coordinate `r`. -/
def jstar (z : Nat) : Nat := (349 - 42 * z % 349) * 345 % 349

def fib (z r : Nat) : Nat := z + 27 * ((jstar z + r) % 349)

theorem fib_mul : ∀ z, z < 27 → ∀ r, r < 349 → 1135 * fib z r % 9423 = fib z (88 * r % 349) := by
  decide +kernel

def reps : List Nat := [0, 1, 2, 3, 6, 7, 9, 11, 14, 17, 18, 22, 33]

def clsPack : Nat :=
  0x95888727b74b23bb1c3b46bcb3148c9ca241144c96ca1c718c3472a667a175a1499316528216b671356a31b9c2818b6227514446ab53893a2a1ba9521b88197226457534a21ac8b3b7b3523a6c8a8bc2a4485a4984922ca5517317c2377c5a63c3abc8528646863ac95c782427b554193369521c69c5c813826cb77792455b63935a1698cb2894b6b95352b981179c249c4bbc5478a394a9cab1a779975ca1a37986a6b768a966856746454333210

def expPack : Nat :=
  0xb9d263b2ab729ec449ab2b38aa33ab21e53928e8795b1b710964acc86e2ea8c873ccd0edc4f05aad06a230a9f06dd1aa184d90dd216f188411ecc6ae565a7492c569f31aced0c77364bc8e980963852ce79ab182239846b8392eb43749a09b24e06d0ccc1cd425bb5fb0d5a1d968355ce4341ea74af9d1ed924186b2a719be2e5404ee1a4ae6b02e248cd95d45da9ae334451c41938cf4e5f922da11cf0da06ba6ede12e2a28ae1146a07145ee8bf68d09241d6f25150263f594e2651527c90d6bd1d267a01bab0a23df1ca006b2801b602fc0301c0019c00000

def cls (r : Nat) : Nat := (clsPack >>> (4 * r)) % 16
def expo (r : Nat) : Nat := (expPack >>> (5 * r)) % 32
def rep (c : Nat) : Nat := reps.getD c 0
def cnts : List Nat := [1, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29]

theorem orbit_cert : ∀ r, r < 349 →
    cls r < 13 ∧ rep (cls r) < 349 ∧ 88 ^ expo r * rep (cls r) % 349 = r := by
  decide +kernel

theorem counts : ∀ c, c < 13 → sumTo 349 (fun r => (c == cls r).toNat) = cnts.getD c 0 := by
  decide +kernel

theorem sum13 (g : Nat → Nat) : sumTo 13 (fun c => cnts.getD c 0 * g c) % 29 = g 0 % 29 := by
  simp only [sumTo_succ, sumTo_zero, cnts, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem img_mod29 (hE : ∀ x, E (1135 * x % 9423) = E x) (z : Nat) (hz : z < 27) :
    img 349 27 E z % 29 ≤ 1 := by
  have hrot : img 349 27 E z = sumTo 349 (fun r => (E (fib z r)).toNat) := by
    unfold img fib
    rw [← sumTo_rotate 349 (jstar z) (fun j => (E (z + 27 * j)).toNat)]
    apply sumTo_congr; intro r _
    rw [Nat.add_comm r]
  have hf : ∀ r, r < 349 → (fun r => (E (fib z r)).toNat) (88 * r % 349) =
      (fun r => (E (fib z r)).toNat) r := by
    intro r hr
    show (E (fib z (88 * r % 349))).toNat = (E (fib z r)).toNat
    rw [← fib_mul z hz r hr, hE]
  rw [hrot, sumTo_orbit_classes 349 13 88 cls expo rep _ (by decide) hf orbit_cert,
    sumTo_congr (fun c hc => by rw [counts c hc]), sum13]
  have := toNat_le_one (E (fib z (rep 0)))
  omega

/-! ### Arithmetic -/

def q (b : Nat) : Nat := b * b + 30450 - 349 * b

theorem q_table : ∀ b, b < 350 → b % 29 ≤ 1 →
    b * b + 30450 = 349 * b + q b ∧ (q b = 0 ∨ q b = 812 ∨ q b = 870 ∨ 2262 < q b) := by
  decide +kernel

theorem no_fixed (hE : IsCyclicDifferenceSet 9423 4711 2355 E)
    (hfix : ∀ x, E (1135 * x % 9423) = E x) : False := by
  have hE' : IsCyclicDifferenceSet (27 * 349) 4711 2355 E := hE
  have hsum := img_sum hE'
  have hsq := img_corr_value (by decide) (by decide) hE' 0 (by decide)
  simp only [↓reduceIte] at hsq
  have hsq' : sumTo 27 (fun y => img 349 27 E y * img 349 27 E y) = 824251 := by
    rw [← sumTo_congr (fun y hy => by rw [Nat.add_zero, Nat.mod_eq_of_lt hy])] at hsq
    exact hsq
  have hb : ∀ y, y < 27 → img 349 27 E y < 350 ∧ img 349 27 E y % 29 ≤ 1 :=
    fun y hy => ⟨by have := img_le 349 27 E y; omega, img_mod29 hfix y hy⟩
  have hq : sumTo 27 (fun y => q (img 349 27 E y)) = 2262 := by
    have e : sumTo 27 (fun y => img 349 27 E y * img 349 27 E y + 30450) =
        sumTo 27 (fun y => 349 * img 349 27 E y + q (img 349 27 E y)) :=
      sumTo_congr (fun y hy => (q_table _ (hb y hy).1 (hb y hy).2).1)
    rw [sumTo_add, sumTo_add, sumTo_const, sumTo_mul_left, hsq', hsum] at e
    omega
  have hvals : ∀ y, y < 27 → q (img 349 27 E y) = 0 ∨ q (img 349 27 E y) = 812 ∨
      q (img 349 27 E y) = 870 := by
    intro y hy
    have h1 : q (img 349 27 E y) ≤ sumTo 27 (fun y => q (img 349 27 E y)) :=
      le_sumTo 27 (fun y => q (img 349 27 E y)) y hy
    rcases (q_table _ (hb y hy).1 (hb y hy).2).2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · omega
  obtain ⟨A, B, hAB⟩ := sumTo_three_values 27 812 870 _ hvals
  omega

/-- **`v = 9423`.** Assuming the Second Multiplier Theorem, there is no cyclic
`(9423, 4711, 2355)` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 9423 4711 2355 D := by
  rintro ⟨D, hD⟩
  obtain ⟨s, hs⟩ := multiplier hMT hD
  have h27 := shift_dvd hD s hs
  exact no_fixed (hD.translate' (shiftOf s))
    (fun x => fixed_translate (by decide) 1135 s (shiftOf s) hs (shiftOf_spec s h27) x)

end V9423
end CyclicHadamard
