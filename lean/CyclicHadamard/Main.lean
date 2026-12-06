import CyclicHadamard.Orbits
import CyclicHadamard.Search

/-!
# There is no cyclic (9215, 4607, 2303) difference set

`no_difference_set_of_two_multiplier` assumes that 2 is a multiplier and uses nothing else.
`no_cyclic_difference_set` derives that assumption from the Second Multiplier Theorem, which
enters as a hypothesis (`SecondMultiplierTheorem`, in `Basic.lean`).

Outline. Translate `D` so that it is fixed by `x ↦ 2x` (`Contract.lean`) and pass to its image
`b` in ℤ/485. `b` is constant on the 12 orbits of `y ↦ 2y`, each value lies in `{0, …, 19}`
and is `≢ 2 (mod 3)` (`Fibre.lean`), and `∑ b` and the autocorrelations of `b` are quadratic forms in
the orbit values (`Orbits.lean`). Two sums of squares (`id97`, `id5`) fix the two small orbits at
19 and leave ten unknowns, which `search_eq_true` rules out (`Search.lean`).
-/

namespace CyclicHadamard

theorem id97 (x y u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat) :
    corr0 x y u t a1 a2 a3 a4 c1 c2 c3 c4 + 4 * corr97 x y u t a1 a2 a3 a4 c1 c2 c3 c4 =
      (x + 4 * y) * (x + 4 * y) + 48 * ((u + a1 + a2 + a3 + a4) * (u + a1 + a2 + a3 + a4)) +
        48 * ((t + c1 + c2 + c3 + c4) * (t + c1 + c2 + c3 + c4)) := by
  unfold corr0 corr97
  grind

theorem id5 (x y u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat) :
    corr0 x y u t a1 a2 a3 a4 c1 c2 c3 c4 + 48 * corr5 x y u t a1 a2 a3 a4 c1 c2 c3 c4 +
      48 * corr25 x y u t a1 a2 a3 a4 c1 c2 c3 c4 =
      (x + 48 * (u + t)) * (x + 48 * (u + t)) +
        4 * ((y + 12 * (a1 + a2 + a3 + a4 + c1 + c2 + c3 + c4)) *
          (y + 12 * (a1 + a2 + a3 + a4 + c1 + c2 + c3 + c4))) := by
  unfold corr0 corr5 corr25
  grind

/-- `X = x + 4y`, `Y = u + a1 + ⋯ + a4`, `Z = t + c1 + ⋯ + c4`. -/
theorem step_XYZ {X Y Z : Nat} (hX : X ≤ 95) (hl : X + 48 * (Y + Z) = 4607)
    (hq : X * X + 48 * (Y * Y) + 48 * (Z * Z) = 221089) : X = 95 ∧ Y = 47 ∧ Z = 47 := by
  have k47 : ∀ Y, Y < 96 → Y * Y + (95 - Y) * (95 - Y) ≠ 4560 := by decide
  have k95 : ∀ Y, Y < 95 → Y * Y + (94 - Y) * (94 - Y) = 4418 → Y = 47 := by decide
  rcases (by omega : X = 47 ∨ X = 95) with rfl | rfl
  · obtain rfl : Z = 95 - Y := by omega
    exfalso
    apply k47 Y (by omega)
    generalize Y * Y = A at hq ⊢
    generalize (95 - Y) * (95 - Y) = B at hq ⊢
    omega
  · obtain rfl : Z = 94 - Y := by omega
    obtain rfl : Y = 47 := k95 Y (by omega) (by
      generalize Y * Y = A at hq ⊢
      generalize (94 - Y) * (94 - Y) = B at hq ⊢
      omega)
    exact ⟨rfl, rfl, rfl⟩

/-- `m = u + t`. -/
theorem step_m : ∀ m, m < 39 →
    (19 + 48 * m) * (19 + 48 * m) + 4 * ((19 + 12 * (94 - m)) * (19 + 12 * (94 - m))) =
      4246733 → m = 18 := by
  decide

theorem reduction {x y u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat}
    (hx : x ≤ 19) (hy : y ≤ 19) (hu : u ≤ 19) (ht : t ≤ 19)
    (hsum : x + 4 * y + 48 * (u + t + a1 + a2 + a3 + a4 + c1 + c2 + c3 + c4) = 4607)
    (h0 : corr0 x y u t a1 a2 a3 a4 c1 c2 c3 c4 = 46061)
    (h97 : corr97 x y u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757)
    (h5 : corr5 x y u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757)
    (h25 : corr25 x y u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757) :
    x = 19 ∧ y = 19 ∧ u + t = 18 ∧
      u + a1 + a2 + a3 + a4 = 47 ∧ t + c1 + c2 + c3 + c4 = 47 ∧
      u * u + t * t + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 +
        c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 = 922 := by
  have q1 := id97 x y u t a1 a2 a3 a4 c1 c2 c3 c4
  rw [h0, h97] at q1
  obtain ⟨hX, hY, hZ⟩ := step_XYZ (X := x + 4 * y) (Y := u + a1 + a2 + a3 + a4)
    (Z := t + c1 + c2 + c3 + c4) (by omega) (by omega) (q1.symm.trans (by decide))
  obtain rfl : x = 19 := by omega
  obtain rfl : y = 19 := by omega
  have q2 := id5 19 19 u t a1 a2 a3 a4 c1 c2 c3 c4
  rw [h0, h5, h25, show a1 + a2 + a3 + a4 + c1 + c2 + c3 + c4 = 94 - (u + t) by omega] at q2
  refine ⟨rfl, rfl, step_m (u + t) (by omega) (q2.symm.trans (by decide)), hY, hZ, ?_⟩
  unfold corr0 at h0
  simp only [Nat.mul_assoc] at h0
  generalize u * u = U at *
  generalize t * t = T at *
  generalize a1 * a1 = A1 at *
  generalize a2 * a2 = A2 at *
  generalize a3 * a3 = A3 at *
  generalize a4 * a4 = A4 at *
  generalize c1 * c1 = C1 at *
  generalize c2 * c2 = C2 at *
  generalize c3 * c3 = C3 at *
  generalize c4 * c4 = C4 at *
  omega

/-- If 2 is a multiplier of a cyclic `(9215, 4607, 2303)` difference set, we reach a
contradiction. No other assumption is used. -/
theorem no_difference_set_of_two_multiplier {D : Nat → Bool}
    (hD : IsCyclicDifferenceSet 9215 4607 2303 D) (h2 : IsMultiplier 9215 2 D) : False := by
  obtain ⟨E, hE, hper, hfix⟩ := exists_fixed_translate hD h2
  have hb : ∀ y, y < 485 → image E y = val E (cls y) := fun y hy => image_eq hfix y hy
  have hlin : sumTo 485 (fun y => val E (cls y)) = 4607 := by
    rw [← image_sum hE]
    exact (sumTo_congr hb).symm
  have hcorr : ∀ s, s < 485 → sumTo 485 (fun y => val E (cls y) * val E (cls ((y + s) % 485))) =
      if s = 0 then 46061 else 43757 := by
    intro s hs
    rw [← image_corr_value hE s hs]
    exact sumTo_congr (fun y hy => by
      rw [hb y hy, hb ((y + s) % 485) (Nat.mod_lt _ (by decide))])
  rw [sum_lin] at hlin
  have h0 := (sum_corr0 (val E)).symm.trans (hcorr 0 (by decide))
  have h1 := (sum_corr1 (val E)).symm.trans (hcorr 1 (by decide))
  have h5 := (sum_corr5 (val E)).symm.trans (hcorr 5 (by decide))
  have h25 := (sum_corr25 (val E)).symm.trans (hcorr 25 (by decide))
  have h97 := (sum_corr97 (val E)).symm.trans (hcorr 97 (by decide))
  simp only [↓reduceIte, Nat.reduceEqDiff] at h0 h1 h5 h25 h97
  have le : ∀ i, val E i ≤ 19 := fun i => image_le _
  have m3 : ∀ i, i < 12 → val E i % 3 ≠ 2 :=
    fun i hi => image_mod3 hper hfix _ (rep_lt i (by omega))
  obtain ⟨ex, ey, hut, ha, hc, hsq⟩ :=
    reduction (le 0) (le 11) (le 7) (le 2) hlin h0 h97 h5 h25
  rw [ex, ey] at h1 h5
  exact no_solution (le 7) (le 1) (le 4) (le 9) (le 10) (le 3) (le 5) (le 6) (le 8)
    (m3 7 (by decide)) (m3 2 (by decide)) (m3 1 (by decide)) (m3 4 (by decide))
    (m3 9 (by decide)) (m3 10 (by decide)) (m3 3 (by decide)) (m3 5 (by decide))
    (m3 6 (by decide)) (m3 8 (by decide)) hut ha hc hsq h1 h5

/-- The Second Multiplier Theorem, with `n₁ = n = 2304`, makes 2 a multiplier:
`2304 > λ = 2303`, the primes dividing 2304 are 2 and 3, and `2 ≡ 3^43 (mod 9215)`. -/
theorem two_is_multiplier (hMT : SecondMultiplierTheorem) {D : Nat → Bool}
    (hD : IsCyclicDifferenceSet 9215 4607 2303 D) : IsMultiplier 9215 2 D := by
  refine hMT 9215 4607 2303 2304 2 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 2305 → p ∣ 2304 → 2 ≤ p → p % 2 = 0 ∨ p % 3 = 0 := by
    decide +kernel
  rcases key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2 with h | h
  · rcases hp 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨1, rfl⟩
  · rcases hp 3 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨43, by decide⟩

/-- **Main theorem.** Assuming the Second Multiplier Theorem, there is no cyclic
`(9215, 4607, 2303)` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 9215 4607 2303 D := by
  rintro ⟨D, hD⟩
  exact no_difference_set_of_two_multiplier hD (two_is_multiplier hMT hD)

end CyclicHadamard

#print axioms CyclicHadamard.no_difference_set_of_two_multiplier
#print axioms CyclicHadamard.no_cyclic_difference_set
