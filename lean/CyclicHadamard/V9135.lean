import CyclicHadamard.V9135Search

/-!
# `v = 9135`

`9135 = 3² · 5 · 7 · 29` and `n = 2284 = 2² · 571`. The Second Multiplier Theorem makes 16 a
multiplier, since `16 = 2⁴ ≡ 571²⁰ (mod 9135)`.

1. `img16`: `gcd(15, 9135) = 15`, so a translate `E` of `D` only satisfies `E(16 x + s) = E(x)` with
   `203 ∣ s`. That is enough for the image `b` of `E` in ℤ/203 to satisfy `b(16 y) = b(y)`.
2. The orbits of `y ↦ 16 y` on ℤ/203 are 15 cells (`V9135Data`), so `b` is given by 15 values
   `x c`, and its images in ℤ/7 and ℤ/29 are `brow x` and `acol x`.
3. `level7`: the sum and sum of squares of the image in ℤ/7 leave six possibilities for
   `(B 0, B 1, B 2)`.
4. `level29`: the sum, the sum of squares and the autocorrelation at shift 1 of the image in ℤ/29
   leave the four rotations of `(157; 147, 153, 159, 171)`.
5. `V9135Search.no_cells`: no 15 values with these images have the sum of squares of `b` and its
   autocorrelations at the shifts 175, 1 and 2.
-/

namespace CyclicHadamard
namespace V9135

local infixl:65 " +ₖ " => Nat.add
local infixl:65 " -ₖ " => Nat.sub
local infixl:70 " *ₖ " => Nat.mul
local infixl:70 " /ₖ " => Nat.div

variable {D E : Nat → Bool}

theorem multiplier (hMT : SecondMultiplierTheorem) (hD : IsCyclicDifferenceSet 9135 4567 2283 D) :
    IsMultiplier 9135 16 D := by
  refine hMT 9135 4567 2283 2284 16 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 2285 → p ∣ 2284 → 2 ≤ p → p % 2 = 0 ∨ p % 571 = 0 := by decide +kernel
  rcases key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2 with h | h
  · rcases hp 2 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨4, by decide⟩
  · rcases hp 571 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨20, by decide +kernel⟩

/-- `15 · 176 ≡ 1 (mod 203)`, so `15 g + s ≡ 0 (mod 203)`. -/
def shiftOf (s : Nat) : Nat := (203 - s % 203) * 176 % 203

theorem shiftOf_spec (s : Nat) : (15 * shiftOf s + s) % 9135 % 203 = 0 := by
  unfold shiftOf; omega

theorem fix16 {s : Nat} (hs : ∀ x, x < 9135 → D ((16 * x + s) % 9135) = D x) (x : Nat) (_ : x < 9135) :
    D (((16 * x + (15 * shiftOf s + s) % 9135) % 9135 + shiftOf s) % 9135) =
      D ((x + shiftOf s) % 9135) := by
  rw [← hs ((x + shiftOf s) % 9135) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

theorem img16 {s : Nat} (hE : ∀ x, x < 9135 → E ((16 * x + s) % 9135) = E x) (hs : s % 203 = 0)
    (y : Nat) (hy : y < 203) : img 45 203 E (16 * y % 203) = img 45 203 E y := by
  have h1 : ∀ j, j < 45 → (E (y + 203 * j)).toNat =
      (fun J => (E (16 * y % 203 + 203 * J)).toNat) (((16 * y + s) / 203 + 16 * j) % 45) := by
    intro j hj
    show _ = (E (16 * y % 203 + 203 * (((16 * y + s) / 203 + 16 * j) % 45))).toNat
    rw [← hE (y + 203 * j) (by omega)]
    congr 2
    have e1 : 16 * (y + 203 * j) + s = 203 * ((16 * y + s) / 203 + 16 * j) + 16 * y % 203 := by
      omega
    rw [e1]
    generalize (16 * y + s) / 203 + 16 * j = Q
    have : 16 * y % 203 < 203 := Nat.mod_lt _ (by decide)
    generalize 16 * y % 203 = r at *
    omega
  unfold img
  rw [sumTo_congr h1]
  exact (sumTo_affine 45 16 31 _ _ (by decide) (by decide)).symm

theorem orbit_cert : ∀ y, y < 203 →
    cls y < 15 ∧ rep (cls y) < 203 ∧ 16 ^ expo y * rep (cls y) % 203 = y := by
  decide +kernel

/-! ### The image in ℤ/7 -/

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1000 in
theorem level7_key : ∀ i, i < 51 → ∀ j, j < 51 →
    (4567 - 3 * (627 + i) - 3 * (627 + j)) * (4567 - 3 * (627 + i) - 3 * (627 + j)) +
      3 * ((627 + i) * (627 + i)) + 3 * ((627 + j) * (627 + j)) = 2981599 →
    (627 + i = 642 ∧ 627 + j = 671) ∨ (627 + i = 671 ∧ 627 + j = 642) ∨
      (627 + i = 635 ∧ 627 + j = 671) ∨ (627 + i = 671 ∧ 627 + j = 635) ∨
      (627 + i = 635 ∧ 627 + j = 660) ∨ (627 + i = 660 ∧ 627 + j = 635) := by
  decide +kernel

theorem level7 {B0 B1 B2 : Nat} (hs : B0 + 3 * B1 + 3 * B2 = 4567)
    (hq : B0 * B0 + 3 * (B1 * B1) + 3 * (B2 * B2) = 2981599) :
    (B1, B2) ∈ [(642, 671), (671, 642), (635, 671), (671, 635), (635, 660), (660, 635)] := by
  have h1 : (B0 : Int) + 3 * B1 + 3 * B2 = 4567 := by omega
  have h2 : (B0 : Int) * B0 + 3 * ((B1 : Int) * B1) + 3 * ((B2 : Int) * B2) = 2981599 := by
    have := Int.natCast_mul B0 B0
    have := Int.natCast_mul B1 B1
    have := Int.natCast_mul B2 B2
    omega
  have hI : ((B0 : Int) - 652) * ((B0 : Int) - 652) + 3 * (((B1 : Int) - 652) * ((B1 : Int) - 652)) +
      3 * (((B2 : Int) - 652) * ((B2 : Int) - 652)) = 1959 := by grind
  have q0 := sq_nonneg' ((B0 : Int) - 652)
  have q1 := sq_nonneg' ((B1 : Int) - 652)
  have q2 := sq_nonneg' ((B2 : Int) - 652)
  have b1 := sq_bound 25 (by omega)
    (show ((B1 : Int) - 652) * ((B1 : Int) - 652) < (25 + 1) * (25 + 1) by omega)
  have b2 := sq_bound 25 (by omega)
    (show ((B2 : Int) - 652) * ((B2 : Int) - 652) < (25 + 1) * (25 + 1) by omega)
  have k := level7_key (B1 - 627) (by omega) (B2 - 627) (by omega)
  rw [show 627 + (B1 - 627) = B1 by omega, show 627 + (B2 - 627) = B2 by omega,
    show 4567 - 3 * B1 - 3 * B2 = B0 by omega] at k
  have k' := k hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
  omega

/-! ### The image in ℤ/29 -/

def isqStep (e d n : Nat) : Nat := bif Nat.ble ((e +ₖ d) *ₖ (e +ₖ d)) n then e +ₖ d else e

/-- The square root of a square below `64²`. -/
def isq (n : Nat) : Nat :=
  isqStep (isqStep (isqStep (isqStep (isqStep (isqStep 0 32 n) 16 n) 8 n) 4 n) 2 n) 1 n

theorem isq_sq : ∀ t, t < 64 → isq (t * t) = t := by decide +kernel

def inA29 (a0 a1 a2 a3 a4 : Nat) : Bool :=
  (Nat.beq a0 157 && Nat.beq a1 147 && Nat.beq a2 153 && Nat.beq a3 159 && Nat.beq a4 171) ||
  (Nat.beq a0 157 && Nat.beq a1 153 && Nat.beq a2 159 && Nat.beq a3 171 && Nat.beq a4 147) ||
  (Nat.beq a0 157 && Nat.beq a1 159 && Nat.beq a2 171 && Nat.beq a3 147 && Nat.beq a4 153) ||
  (Nat.beq a0 157 && Nat.beq a1 171 && Nat.beq a2 147 && Nat.beq a3 153 && Nat.beq a4 159)

/-- `(a0; a1, a2, c3, c4)` fails one of the three equations, or is one of the four rotations. -/
def cand (a0 a1 a2 c3 c4 : Nat) : Bool :=
  !(Nat.beq (a0 +ₖ 7 *ₖ (a1 +ₖ a2 +ₖ c3 +ₖ c4)) 4567 &&
    Nat.beq (a0 *ₖ a0 +ₖ 7 *ₖ (a1 *ₖ a1 +ₖ a2 *ₖ a2 +ₖ c3 *ₖ c3 +ₖ c4 *ₖ c4)) 721429 &&
    Nat.beq (m1 a0 a1 a2 c3 c4) 719145) || inA29 a0 a1 a2 c3 c4

/-- The two candidates with `c3 + c4 = T` and `|c3 - c4| = e`. -/
def chk2 (a0 a1 a2 T e : Nat) : Bool :=
  cand a0 a1 a2 ((T +ₖ e) /ₖ 2) (T -ₖ (T +ₖ e) /ₖ 2) &&
  cand a0 a1 a2 ((T -ₖ e) /ₖ 2) (T -ₖ (T -ₖ e) /ₖ 2)

/-- `a3 + a4` and `a3² + a4²`, from the sum and the sum of squares. -/
def t29 (a0 a1 a2 : Nat) : Nat := (4567 -ₖ a0) /ₖ 7 -ₖ a1 -ₖ a2
def r29 (a0 a1 a2 : Nat) : Nat := (721429 -ₖ a0 *ₖ a0) /ₖ 7 -ₖ a1 *ₖ a1 -ₖ a2 *ₖ a2

noncomputable def chk29 : Bool :=
  allBelow 13 fun i => allBelow 35 fun j => allBelow 35 fun k =>
    chk2 (115 +ₖ 7 *ₖ i) (140 +ₖ j) (140 +ₖ k) (t29 (115 +ₖ 7 *ₖ i) (140 +ₖ j) (140 +ₖ k))
      (isq (2 *ₖ r29 (115 +ₖ 7 *ₖ i) (140 +ₖ j) (140 +ₖ k) -ₖ
        t29 (115 +ₖ 7 *ₖ i) (140 +ₖ j) (140 +ₖ k) *ₖ t29 (115 +ₖ 7 *ₖ i) (140 +ₖ j) (140 +ₖ k)))

theorem chk29_true : chk29 = true := by decide +kernel

theorem inA29_spec {a0 a1 a2 a3 a4 : Nat} (h : inA29 a0 a1 a2 a3 a4 = true) :
    (⟨a0, a1, a2, a3, a4⟩ : Q5) ∈ A29 := by
  unfold inA29 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ((h | h) | h) | h <;> obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h <;>
    simp [A29]

theorem cand_spec {a0 a1 a2 a3 a4 : Nat} (h : cand a0 a1 a2 a3 a4 = true)
    (hs : a0 + 7 * (a1 + a2 + a3 + a4) = 4567)
    (hq : a0 * a0 + 7 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) = 721429)
    (hm : m1 a0 a1 a2 a3 a4 = 719145) : (⟨a0, a1, a2, a3, a4⟩ : Q5) ∈ A29 := by
  unfold cand at h
  have e : (Nat.beq (a0 +ₖ 7 *ₖ (a1 +ₖ a2 +ₖ a3 +ₖ a4)) 4567 &&
      Nat.beq (a0 *ₖ a0 +ₖ 7 *ₖ (a1 *ₖ a1 +ₖ a2 *ₖ a2 +ₖ a3 *ₖ a3 +ₖ a4 *ₖ a4)) 721429 &&
      Nat.beq (m1 a0 a1 a2 a3 a4) 719145) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq]
    exact ⟨⟨hs, hq⟩, hm⟩
  rw [e] at h
  exact inA29_spec (by simpa using h)

theorem level29 {a0 a1 a2 a3 a4 : Nat} (hs : a0 + 7 * (a1 + a2 + a3 + a4) = 4567)
    (hq : a0 * a0 + 7 * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) = 721429)
    (hm : m1 a0 a1 a2 a3 a4 = 719145) : (⟨a0, a1, a2, a3, a4⟩ : Q5) ∈ A29 := by
  have h1 : (a0 : Int) + 7 * (a1 + a2 + a3 + a4) = 4567 := by omega
  have h2 : (a0 : Int) * a0 + 7 * ((a1 : Int) * a1 + (a2 : Int) * a2 + (a3 : Int) * a3 +
      (a4 : Int) * a4) = 721429 := by
    have := Int.natCast_mul a0 a0
    have := Int.natCast_mul a1 a1
    have := Int.natCast_mul a2 a2
    have := Int.natCast_mul a3 a3
    have := Int.natCast_mul a4 a4
    omega
  have hI : ((a0 : Int) - 157) * ((a0 : Int) - 157) +
      7 * (((a1 : Int) - 157) * ((a1 : Int) - 157) + ((a2 : Int) - 157) * ((a2 : Int) - 157) +
        ((a3 : Int) - 157) * ((a3 : Int) - 157) + ((a4 : Int) - 157) * ((a4 : Int) - 157)) =
      2212 := by grind
  have q0 := sq_nonneg' ((a0 : Int) - 157)
  have q1 := sq_nonneg' ((a1 : Int) - 157)
  have q2 := sq_nonneg' ((a2 : Int) - 157)
  have q3 := sq_nonneg' ((a3 : Int) - 157)
  have q4 := sq_nonneg' ((a4 : Int) - 157)
  have b0 := sq_bound 47 (by omega)
    (show ((a0 : Int) - 157) * ((a0 : Int) - 157) < (47 + 1) * (47 + 1) by omega)
  have b1 := sq_bound 17 (by omega)
    (show ((a1 : Int) - 157) * ((a1 : Int) - 157) < (17 + 1) * (17 + 1) by omega)
  have b2 := sq_bound 17 (by omega)
    (show ((a2 : Int) - 157) * ((a2 : Int) - 157) < (17 + 1) * (17 + 1) by omega)
  have b3 := sq_bound 17 (by omega)
    (show ((a3 : Int) - 157) * ((a3 : Int) - 157) < (17 + 1) * (17 + 1) by omega)
  have b4 := sq_bound 17 (by omega)
    (show ((a4 : Int) - 157) * ((a4 : Int) - 157) < (17 + 1) * (17 + 1) by omega)
  have h := allBelow_spec (allBelow_spec (allBelow_spec chk29_true ((a0 - 115) / 7) (by omega))
    (a1 - 140) (by omega)) (a2 - 140) (by omega)
  have e0 : 115 +ₖ 7 *ₖ ((a0 - 115) / 7) = a0 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have e1 : 140 +ₖ (a1 - 140) = a1 := by simp only [Nat.add_eq]; omega
  have e2 : 140 +ₖ (a2 - 140) = a2 := by simp only [Nat.add_eq]; omega
  have hT : t29 a0 a1 a2 = a3 + a4 := by
    simp only [t29, Nat.sub_eq, div_eq']; omega
  have hR : r29 a0 a1 a2 = a3 * a3 + a4 * a4 := by
    simp only [r29, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
  have hsq : 2 *ₖ (a3 * a3 + a4 * a4) -ₖ (a3 + a4) *ₖ (a3 + a4) = ad a3 a4 * ad a3 a4 := by
    simp only [ad, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rcases Nat.le_total a3 a4 with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [show a3 - (a3 + d) + (a3 + d - a3) = d by omega]
      have : (a3 + (a3 + d)) * (a3 + (a3 + d)) + d * d = 2 * (a3 * a3 + (a3 + d) * (a3 + d)) := by
        grind
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [show a4 + d - a4 + (a4 - (a4 + d)) = d by omega]
      have : (a4 + d + a4) * (a4 + d + a4) + d * d = 2 * ((a4 + d) * (a4 + d) + a4 * a4) := by
        grind
      omega
  have hiq : isq (ad a3 a4 * ad a3 a4) = ad a3 a4 :=
    isq_sq _ (by simp only [ad, Nat.add_eq, Nat.sub_eq]; omega)
  rw [e0, e1, e2, hT, hR, hsq, hiq] at h
  unfold chk2 at h
  rw [Bool.and_eq_true] at h
  rcases Nat.le_total a4 a3 with hle | hle
  · have ead : ad a3 a4 = a3 - a4 := by simp only [ad, Nat.add_eq, Nat.sub_eq]; omega
    rw [ead, show (a3 + a4 +ₖ (a3 - a4)) /ₖ 2 = a3 by simp only [Nat.add_eq, div_eq']; omega,
      show a3 + a4 -ₖ a3 = a4 by simp only [Nat.sub_eq]; omega] at h
    exact cand_spec h.1 hs hq hm
  · have ead : ad a3 a4 = a4 - a3 := by simp only [ad, Nat.add_eq, Nat.sub_eq]; omega
    rw [ead, show (a3 + a4 -ₖ (a4 - a3)) /ₖ 2 = a3 by simp only [Nat.sub_eq, div_eq']; omega,
      show a3 + a4 -ₖ a3 = a4 by simp only [Nat.sub_eq]; omega] at h
    exact cand_spec h.2 hs hq hm

/-! ### The result -/

theorem no_fixed {s : Nat} (hE : IsCyclicDifferenceSet 9135 4567 2283 E)
    (hfix : ∀ x, x < 9135 → E ((16 * x + s) % 9135) = E x) (hs : s % 203 = 0) : False := by
  have hE203 : IsCyclicDifferenceSet (203 * 45) 4567 2283 E := hE
  have hE7 : IsCyclicDifferenceSet (7 * 1305) 4567 2283 E := hE
  have hE29 : IsCyclicDifferenceSet (29 * 315) 4567 2283 E := hE
  obtain ⟨x, hx⟩ : ∃ x : Nat → Nat, x = fun c => img 45 203 E (rep c) := ⟨_, rfl⟩
  have hb : ∀ y, y < 203 → img 45 203 E y = x (cls y) := by
    intro y hy
    obtain ⟨_, hrep, hcert⟩ := orbit_cert y hy
    rw [hx]
    show img 45 203 E y = img 45 203 E (rep (cls y))
    conv => lhs; rw [← hcert]
    exact inv_pow 203 16 (img 45 203 E) (by decide) (img16 hfix hs) (expo y) (rep (cls y)) hrep
  -- the image in ℤ/203
  have hcorr : ∀ S, S < 203 →
      sumTo 203 (fun y => img 45 203 E y * img 45 203 E ((y + S) % 203)) =
        sumTo 203 (fun y => x (cls y) * x (cls ((y + S) % 203))) := fun S _ =>
    sumTo_congr (fun y hy => by rw [hb y hy, hb _ (Nat.mod_lt _ (by decide))])
  have c0 := img_corr_value (by decide) (by decide) hE203 0 (by decide)
  have c175 := img_corr_value (by decide) (by decide) hE203 175 (by decide)
  have c1 := img_corr_value (by decide) (by decide) hE203 1 (by decide)
  have c2 := img_corr_value (by decide) (by decide) hE203 2 (by decide)
  rw [hcorr 0 (by decide), corr_cells0] at c0
  rw [hcorr 175 (by decide), corr_cells175] at c175
  rw [hcorr 1 (by decide), corr_cells1] at c1
  rw [hcorr 2 (by decide), corr_cells2] at c2
  simp only [↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff] at c0 c175 c1 c2
  -- the image in ℤ/7
  have r7 : ∀ z, z < 7 → img 1305 7 E z = sumTo 29 (fun i => x (cls (z + 7 * i))) := by
    intro z hz
    have h := img_img 29 45 7 E z
    simp only [Nat.reduceMul] at h
    rw [h]
    exact sumTo_congr (fun i hi => hb _ (by omega))
  have w0 : img 1305 7 E 0 = brow x 0 := (r7 0 (by decide)).trans (row0 x)
  have w1 : img 1305 7 E 1 = brow x 1 := (r7 1 (by decide)).trans (row1 x)
  have w2 : img 1305 7 E 2 = brow x 1 := (r7 2 (by decide)).trans (row2 x)
  have w3 : img 1305 7 E 3 = brow x 2 := (r7 3 (by decide)).trans (row3 x)
  have w4 : img 1305 7 E 4 = brow x 1 := (r7 4 (by decide)).trans (row4 x)
  have w5 : img 1305 7 E 5 = brow x 2 := (r7 5 (by decide)).trans (row5 x)
  have w6 : img 1305 7 E 6 = brow x 2 := (r7 6 (by decide)).trans (row6 x)
  have s7 := img_sum hE7
  have q7 := img_corr_value (by decide) (by decide) hE7 0 (by decide)
  simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.zero_add, Nat.add_zero, Nat.reduceMod,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, w0, w1, w2, w3, w4, w5, w6] at s7 q7
  have hB := level7 (B0 := brow x 0) (B1 := brow x 1) (B2 := brow x 2) (by omega) (by omega)
  -- the image in ℤ/29
  have r29 : ∀ z, z < 29 → img 315 29 E z = sumTo 7 (fun i => x (cls (z + 29 * i))) := by
    intro z hz
    have h := img_img 7 45 29 E z
    simp only [Nat.reduceMul] at h
    rw [h]
    exact sumTo_congr (fun i hi => hb _ (by omega))
  have v0 : img 315 29 E 0 = acol x 0 := (r29 0 (by decide)).trans (col0 x)
  have v1 : img 315 29 E 1 = acol x 1 := (r29 1 (by decide)).trans (col1 x)
  have v2 : img 315 29 E 2 = acol x 2 := (r29 2 (by decide)).trans (col2 x)
  have v3 : img 315 29 E 3 = acol x 2 := (r29 3 (by decide)).trans (col3 x)
  have v4 : img 315 29 E 4 = acol x 3 := (r29 4 (by decide)).trans (col4 x)
  have v5 : img 315 29 E 5 = acol x 3 := (r29 5 (by decide)).trans (col5 x)
  have v6 : img 315 29 E 6 = acol x 3 := (r29 6 (by decide)).trans (col6 x)
  have v7 : img 315 29 E 7 = acol x 1 := (r29 7 (by decide)).trans (col7 x)
  have v8 : img 315 29 E 8 = acol x 4 := (r29 8 (by decide)).trans (col8 x)
  have v9 : img 315 29 E 9 = acol x 3 := (r29 9 (by decide)).trans (col9 x)
  have v10 : img 315 29 E 10 = acol x 4 := (r29 10 (by decide)).trans (col10 x)
  have v11 : img 315 29 E 11 = acol x 2 := (r29 11 (by decide)).trans (col11 x)
  have v12 : img 315 29 E 12 = acol x 4 := (r29 12 (by decide)).trans (col12 x)
  have v13 : img 315 29 E 13 = acol x 3 := (r29 13 (by decide)).trans (col13 x)
  have v14 : img 315 29 E 14 = acol x 2 := (r29 14 (by decide)).trans (col14 x)
  have v15 : img 315 29 E 15 = acol x 4 := (r29 15 (by decide)).trans (col15 x)
  have v16 : img 315 29 E 16 = acol x 1 := (r29 16 (by decide)).trans (col16 x)
  have v17 : img 315 29 E 17 = acol x 2 := (r29 17 (by decide)).trans (col17 x)
  have v18 : img 315 29 E 18 = acol x 4 := (r29 18 (by decide)).trans (col18 x)
  have v19 : img 315 29 E 19 = acol x 2 := (r29 19 (by decide)).trans (col19 x)
  have v20 : img 315 29 E 20 = acol x 1 := (r29 20 (by decide)).trans (col20 x)
  have v21 : img 315 29 E 21 = acol x 2 := (r29 21 (by decide)).trans (col21 x)
  have v22 : img 315 29 E 22 = acol x 3 := (r29 22 (by decide)).trans (col22 x)
  have v23 : img 315 29 E 23 = acol x 1 := (r29 23 (by decide)).trans (col23 x)
  have v24 : img 315 29 E 24 = acol x 1 := (r29 24 (by decide)).trans (col24 x)
  have v25 : img 315 29 E 25 = acol x 1 := (r29 25 (by decide)).trans (col25 x)
  have v26 : img 315 29 E 26 = acol x 4 := (r29 26 (by decide)).trans (col26 x)
  have v27 : img 315 29 E 27 = acol x 4 := (r29 27 (by decide)).trans (col27 x)
  have v28 : img 315 29 E 28 = acol x 3 := (r29 28 (by decide)).trans (col28 x)
  have s29 := img_sum hE29
  have q29 := img_corr_value (by decide) (by decide) hE29 0 (by decide)
  have m29 := img_corr_value (by decide) (by decide) hE29 1 (by decide)
  simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.zero_add, Nat.add_zero, Nat.reduceMod,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28] at s29 q29 m29
  have hA := level29 (a0 := acol x 0) (a1 := acol x 1) (a2 := acol x 2) (a3 := acol x 3)
    (a4 := acol x 4) (by omega) (by omega) (by
      generalize acol x 0 = A0 at m29 ⊢
      generalize acol x 1 = A1 at m29 ⊢
      generalize acol x 2 = A2 at m29 ⊢
      generalize acol x 3 = A3 at m29 ⊢
      generalize acol x 4 = A4 at m29 ⊢
      unfold m1; grind)
  exact no_cells x hA hB c0 c175 c1 c2

/-- **`v = 9135`.** Assuming the Second Multiplier Theorem, there is no cyclic
`(9135, 4567, 2283)` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 9135 4567 2283 D := by
  rintro ⟨D, hD⟩
  obtain ⟨s, hs⟩ := multiplier hMT hD
  exact no_fixed (hD.translate' (shiftOf s)) (fix16 hs) (shiftOf_spec s)

end V9135
end CyclicHadamard
