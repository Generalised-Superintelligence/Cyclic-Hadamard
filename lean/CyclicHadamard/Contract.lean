import CyclicHadamard.Basic

/-!
# From ℤ/9215 to ℤ/485

`9215 = 485 · 19`. If 2 is a multiplier of a `(9215, 4607, 2303)` difference set, some translate
`E` of it satisfies `E (2x) = E x`. Its image `b y = #{j < 19 : y + 485 j ∈ E}` in ℤ/485 has
`∑ b = 4607` and `∑ b(y) b(y + s) = 19 · 2303 + [s = 0] · 2304`.
-/

namespace CyclicHadamard

theorem IsCyclicDifferenceSet.translate {D : Nat → Bool}
    (hD : IsCyclicDifferenceSet 9215 4607 2303 D) (a : Nat) :
    IsCyclicDifferenceSet 9215 4607 2303 (fun x => D ((x + a) % 9215)) where
  card := (sumTo_rotate 9215 a (fun z => (D z).toNat)).trans hD.card
  diff g hg0 hg := by
    have e : ∀ x, ((x + g) % 9215 + a) % 9215 = ((x + a) % 9215 + g) % 9215 := by
      intro x; omega
    simp only [e]
    exact (sumTo_rotate 9215 a (fun z => (D z && D ((z + g) % 9215)).toNat)).trans
      (hD.diff g hg0 hg)

/-- If 2 is a multiplier, a translate `E` of `D` is fixed by `x ↦ 2x`. -/
theorem exists_fixed_translate {D : Nat → Bool} (hD : IsCyclicDifferenceSet 9215 4607 2303 D)
    (h2 : IsMultiplier 9215 2 D) :
    ∃ E : Nat → Bool, IsCyclicDifferenceSet 9215 4607 2303 E ∧
      (∀ x, E (x % 9215) = E x) ∧ (∀ x, E ((2 * x) % 9215) = E x) := by
  obtain ⟨s, hs⟩ := h2
  refine ⟨fun x => D ((x + (9215 - s % 9215)) % 9215), hD.translate _, ?_, ?_⟩
  · intro x
    show D ((x % 9215 + (9215 - s % 9215)) % 9215) = D ((x + (9215 - s % 9215)) % 9215)
    congr 1; omega
  · intro x
    show D (((2 * x) % 9215 + (9215 - s % 9215)) % 9215) = D ((x + (9215 - s % 9215)) % 9215)
    rw [← hs ((x + (9215 - s % 9215)) % 9215) (Nat.mod_lt _ (by decide))]
    congr 1; omega

/-- The image of `E` in ℤ/485. -/
def image (E : Nat → Bool) (y : Nat) : Nat := sumTo 19 (fun j => (E (y + 485 * j)).toNat)

theorem image_sum {E : Nat → Bool} (hE : IsCyclicDifferenceSet 9215 4607 2303 E) :
    sumTo 485 (image E) = 4607 := by
  rw [← hE.card]
  exact (sumTo_fibres 485 19 (fun x => (E x).toNat)).symm

theorem sum_fibres_comm (F : Nat → Nat → Nat) :
    sumTo 485 (fun y => sumTo 19 (fun j => sumTo 19 (fun l => F (y + 485 * j) l))) =
      sumTo 19 (fun l => sumTo 9215 (fun x => F x l)) := by
  rw [sumTo_congr (fun y _ => sumTo_comm 19 19 (fun j l => F (y + 485 * j) l)),
    sumTo_comm 485 19]
  apply sumTo_congr
  intro l _
  exact (sumTo_fibres 485 19 (fun x => F x l)).symm

theorem image_corr {E : Nat → Bool} (s : Nat) :
    sumTo 485 (fun y => image E y * image E ((y + s) % 485)) =
      sumTo 19 (fun l => sumTo 9215 (fun x => (E x && E ((x + (s + 485 * l)) % 9215)).toNat)) := by
  have step : ∀ y, y < 485 → image E y * image E ((y + s) % 485) =
      sumTo 19 (fun j => sumTo 19 (fun l =>
        (E (y + 485 * j) && E ((y + 485 * j + (s + 485 * l)) % 9215)).toNat)) := by
    intro y hy
    unfold image
    rw [sumTo_mul_sumTo]
    apply sumTo_congr
    intro j hj
    rw [← sumTo_rotate 19 (j + (y + s) / 485)]
    apply sumTo_congr
    intro l hl
    rw [toNat_and]
    congr 3
    omega
  rw [sumTo_congr step]
  exact sum_fibres_comm (fun x l => (E x && E ((x + (s + 485 * l)) % 9215)).toNat)

theorem image_corr_value {E : Nat → Bool} (hE : IsCyclicDifferenceSet 9215 4607 2303 E)
    (s : Nat) (hs : s < 485) :
    sumTo 485 (fun y => image E y * image E ((y + s) % 485)) =
      if s = 0 then 46061 else 43757 := by
  rw [image_corr s]
  by_cases h0 : s = 0
  · subst h0
    simp only [↓reduceIte]
    rw [show (19 : Nat) = 1 + 18 from rfl, sumTo_append]
    have first : sumTo 1 (fun l => sumTo 9215
        (fun x => (E x && E ((x + (0 + 485 * l)) % 9215)).toNat)) = 4607 := by
      show sumTo 0 _ + _ = _
      rw [sumTo_zero, Nat.zero_add, ← hE.card]
      apply sumTo_congr
      intro x hx
      rw [show (x + (0 + 485 * 0)) % 9215 = x by omega, Bool.and_self]
    have rest : sumTo 18 (fun i => sumTo 9215
        (fun x => (E x && E ((x + (0 + 485 * (1 + i))) % 9215)).toNat)) = 18 * 2303 := by
      rw [← sumTo_const]
      exact sumTo_congr (fun i hi => hE.diff _ (by omega) (by omega))
    rw [first, rest]
  · simp only [h0, ↓reduceIte]
    calc _ = sumTo 19 (fun _ => 2303) := sumTo_congr (fun l hl => hE.diff _ (by omega) (by omega))
      _ = 43757 := by rw [sumTo_const]

end CyclicHadamard
