import CyclicHadamard.V8591Data
import CyclicHadamard.Image

/-!
# v = 8591

No cyclic (8591, 4295, 2147) difference set exists. The proof uses no multiplier theorem; it is
the argument of `docs/proof-8591.md`. Let `b` be the image of `D` in ℤ/121 and `A r ∈ ℤ[ℤ/11]`
its restriction to the coset `r + 11ℤ/121`.

1. Modulo 2, `b b̄ = T` in the field `e' F₂[ℤ/121]` forces `b ≡ b x¹¹`, so each `A r` is constant
   modulo 2 (`two_part`).
2. Modulo 179, `b b̄ = 108 T` in the field `e₁ F₁₇₉[ℤ/121]` gives `b e₁ = 0` or `b e₂ = 0`; hence
   `A r ρ` is constant modulo 179 for all `r`, with `ρ = π` or `ρ = π̄` (`p179_part`).
3. Write `q(x) = 11 Σ xᵢ² - (Σ xᵢ)²`. Steps 1 and 2 give `x = 2γ ρ̄ + const` up to the factor
   179, so `q(A r) = 716 q(γ)` and `q(A r) ≥ 7160` unless `A r` is constant (`coset_bound`).
4. `Σ_r q(A r) = 11 · 154585 - 1678955 = 21480`, so one, two or three cosets are not constant.
5. With two or three, some difference `t` occurs once among the non-constant cosets, and the
   autocorrelation of `b` at the shifts `t + 11u` makes the cross-correlation of two non-constant
   cosets constant. That is impossible (`const_corr`, by 2-adic descent in the field
   `e₀ F₂[ℤ/11]`).
6. With one, ten entries of the image of `D` in ℤ/11 are divisible by 11, and the sum, the sum
   of squares and Cauchy–Schwarz leave no value for the eleventh (`final_arith`).
-/

namespace CyclicHadamard

open Lean.Grind

namespace V8591

open GR

set_option linter.unusedSectionVars false

/-! ### Sums of integers -/

theorem rsum_const (n : Nat) (c : Int) : rsum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [rsum_succ, ih]; grind

theorem rsum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ rsum n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rsum_succ]; have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem single_le_rsum {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) (k : Nat)
    (hk : k < n) : f k ≤ rsum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ]
    by_cases hkn : k = n
    · subst hkn; have := rsum_nonneg (n := k) (fun i hi => h i (by omega)); omega
    · have := ih (fun i hi => h i (by omega)) (by omega); have := h n (by omega); omega

theorem rsum_natCast (n : Nat) (f : Nat → Nat) :
    rsum n (fun i => (f i : Int)) = (sumTo n f : Int) :=
  (rsum_map (fun k : Nat => (k : Int)) rfl (fun a b => Int.natCast_add a b) n f).symm

/-- `Σⱼ (a - f j)² = n a² - 2 a Σ f + Σ f²`. -/
theorem rsum_sq_expand (n : Nat) (a : Int) (f : Nat → Int) :
    rsum n (fun j => (a - f j) * (a - f j)) =
      n * (a * a) - 2 * a * rsum n f + rsum n (fun j => f j * f j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_outer (n : Nat) (f : Nat → Int) (a b c : Int) :
    rsum n (fun i => a * (f i * f i) - b * f i + c) =
      a * rsum n (fun i => f i * f i) - b * rsum n f + n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

/-- `Σᵢ Σⱼ (f i - f j)² = 2 (n Σ f² - (Σ f)²)`. -/
theorem dsum (n : Nat) (f : Nat → Int) :
    rsum n (fun i => rsum n (fun j => (f i - f j) * (f i - f j))) =
      2 * (n * rsum n (fun i => f i * f i) - rsum n f * rsum n f) := by
  rw [rsum_congr (fun i _ => rsum_sq_expand n (f i) f), rsum_congr (fun i _ =>
    show (n : Int) * (f i * f i) - 2 * f i * rsum n f + rsum n (fun j => f j * f j) =
      n * (f i * f i) - (2 * rsum n f) * f i + rsum n (fun j => f j * f j) by grind),
    rsum_outer]
  grind

theorem mul_self_nn (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self', ← Int.natCast_mul]; omega

theorem mul_self_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

theorem one_le_mul_self {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  rw [← Int.natAbs_mul_self', ← Int.natCast_mul]
  have : 1 ≤ a.natAbs := by omega
  have := Nat.mul_le_mul this this
  omega

/-! ### The quadratic form `q(x) = 11 Σ xᵢ² - (Σ xᵢ)²` on `ℤ[ℤ/11]` -/

/-- `x̄ = x(z⁻¹)`. -/
abbrev rev {R : Type} [CommRing R] {m : Nat} [NeZero m] (u : GR R m) : GR R m := pull (-1) u

def sq (u : GR Int 11) : Int := fsum (fun i => u.val i * u.val i)

def q (u : GR Int 11) : Int := 11 * sq u - aug u * aug u

theorem neg_one_sq {m : Nat} [NeZero m] : ((-1 : Fin m) * -1) = 1 := by grind

theorem rev_mul {R : Type} [CommRing R] {m : Nat} [NeZero m] (u w : GR R m) :
    rev (u * w) = rev u * rev w := pull_mul (-1) (-1) neg_one_sq u w

theorem rev_rev {R : Type} [CommRing R] {m : Nat} [NeZero m] (u : GR R m) : rev (rev u) = u := by
  show pull (-1) (pull (-1) u) = u
  rw [pull_pull, neg_one_sq, pull_id]

theorem aug_rev {R : Type} [CommRing R] {m : Nat} [NeZero m] (u : GR R m) : aug (rev u) = aug u :=
  aug_pull (-1) (-1) neg_one_sq u

theorem rev_inj {R : Type} [CommRing R] {m : Nat} [NeZero m] (u : GR R m) (h : rev u = 0) :
    u = 0 := pull_inj (-1) (-1) neg_one_sq u h

theorem T_val {R : Type} [CommRing R] {m : Nat} [NeZero m] (z : Fin m) : (T : GR R m).val z = 1 :=
  rfl

theorem aug_add {R : Type} [CommRing R] {m : Nat} [NeZero m] (u w : GR R m) :
    aug (u + w) = aug u + aug w := fsum_add u.val w.val

theorem aug_C_mul {R : Type} [CommRing R] {m : Nat} [NeZero m] (c : R) (u : GR R m) :
    aug (C c * u) = c * aug u := by
  unfold aug
  exact (fsum_congr (C_mul_val c u)).trans (fsum_mul_left c u.val)

theorem aug_T11 (c : Int) : aug (C c * (T : GR Int 11)) = 11 * c := by
  rw [aug_C_mul]; show c * rsum 11 (fun _ => 1) = 11 * c; rw [rsum_const]; grind

theorem sq_nonneg (u : GR Int 11) : 0 ≤ sq u :=
  rsum_nonneg (fun _ _ => mul_self_nn _)

theorem sq_eq_zero (u : GR Int 11) (h : sq u = 0) : u = 0 := by
  ext z
  have hz := single_le_rsum (f := fun i => u.val (Fin.ofNat 11 i) * u.val (Fin.ofNat 11 i))
    (fun i _ => mul_self_nn _) z.val z.isLt
  have h0 : u.val z * u.val z = 0 := by
    rw [ofNat_val] at hz
    have := mul_self_nn (u.val z)
    simp only [sq, fsum] at h; omega
  rw [zero_val]; exact mul_self_zero h0

theorem sq_C_mul (c : Int) (u : GR Int 11) : sq (C c * u) = c * c * sq u := by
  unfold sq
  rw [← fsum_mul_left]; apply fsum_congr; intro i; rw [C_mul_val]; grind

theorem q_C_mul (c : Int) (u : GR Int 11) : q (C c * u) = c * c * q u := by
  unfold q; rw [sq_C_mul, aug_C_mul]; grind

theorem q_add_T (u : GR Int 11) (c : Int) : q (u + C c * T) = q u := by
  have hv : ∀ z, (u + C c * T).val z = u.val z + c := by
    intro z; rw [add_val, C_mul_val, T_val]; grind
  have hs : sq (u + C c * T) = sq u + 2 * c * aug u + 11 * (c * c) := by
    unfold sq aug fsum
    rw [rsum_congr (fun i _ => show (u + C c * T).val (Fin.ofNat 11 i) *
        (u + C c * T).val (Fin.ofNat 11 i) = 1 * (u.val (Fin.ofNat 11 i) * u.val (Fin.ofNat 11 i))
        - (-2 * c) * u.val (Fin.ofNat 11 i) + c * c by rw [hv]; grind), rsum_outer]
    grind
  unfold q; rw [hs, aug_add, aug_T11]; grind

theorem q_const (u : GR Int 11) (h : ∀ j, u.val j = u.val 0) : q u = 0 := by
  have : u = 0 + C (u.val 0) * T := by
    ext z; rw [add_val, zero_val, C_mul_val, T_val, h z]; grind
  rw [this, q_add_T]; decide

/-- A non-constant `x ∈ ℤ¹¹` has `q(x) ≥ 10`: with `δᵢ = [xᵢ ≠ x₀]` and `s = Σ δ`,
`2 q(x) = Σᵢⱼ (xᵢ - xⱼ)² ≥ Σᵢⱼ (δᵢ - δⱼ)² = 2 s (11 - s) ≥ 20`. -/
theorem q_lb (u : GR Int 11) (hu : ∃ j, u.val j ≠ u.val 0) : 10 ≤ q u := by
  obtain ⟨j, hj⟩ := hu
  let f : Nat → Int := fun i => u.val (Fin.ofNat 11 i)
  let δ : Nat → Int := fun i => if f i = f 0 then 0 else 1
  have hpt : ∀ i k, (δ i - δ k) * (δ i - δ k) ≤ (f i - f k) * (f i - f k) := by
    intro i k
    have := mul_self_nn (f i - f k)
    by_cases hi : f i = f 0 <;> by_cases hk : f k = f 0 <;>
      simp only [δ, hi, hk, ↓reduceIte, Int.sub_self, Int.mul_zero]
    · first | exact this | exact Int.le_refl 0
    · exact one_le_mul_self (by omega)
    · exact one_le_mul_self (by omega)
    · first | exact this | exact Int.le_refl 0
  have hle := rsum_le_rsum (n := 11) (fun i _ => rsum_le_rsum (n := 11) (fun k _ => hpt i k))
  rw [dsum, dsum] at hle
  have hδ2 : rsum 11 (fun i => δ i * δ i) = rsum 11 δ := by
    apply rsum_congr; intro i _; simp only [δ]; split <;> decide
  rw [hδ2] at hle
  have hs1 : 1 ≤ rsum 11 δ := by
    have := single_le_rsum (f := δ) (fun i _ => by simp only [δ]; split <;> decide) j.val j.isLt
    have hδj : δ j.val = 1 := by
      have h00 : Fin.ofNat 11 0 = (0 : Fin 11) := by decide
      simp only [δ, f, ofNat_val, h00, hj, ↓reduceIte]
    omega
  have hs2 : rsum 11 δ ≤ 10 := by
    have := rsum_le_rsum (n := 11) (f := δ) (g := fun i => if i = 0 then 0 else 1) (by
      intro i _; simp only [δ]
      by_cases hi : i = 0
      · subst hi; simp
      · simp only [hi, ↓reduceIte]; split <;> decide)
    have h10 : rsum 11 (fun i => if i = 0 then (0 : Int) else 1) = 10 := by decide
    omega
  have hq : q u = 11 * rsum 11 (fun i => f i * f i) - rsum 11 f * rsum 11 f := rfl
  have key : (rsum 11 δ - 1) * (10 - rsum 11 δ) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  generalize rsum 11 δ = s at hle key hs1 hs2
  have e1 : (s - 1) * (10 - s) = 11 * s - s * s - 10 := by grind
  rw [e1] at key
  push_cast at hle
  rw [hq]
  generalize rsum 11 (fun i => f i * f i) = Q at hle ⊢
  generalize rsum 11 f = S at hle ⊢
  generalize s * s = s2 at hle key
  generalize S * S = S2 at hle ⊢
  omega

/-- If `ρ ρ̄ = 179 + 115 T` and `aug ρ ² = 1444`, then `q(β ρ̄) = 179 q(β)`. -/
theorem q_mul_rev (β ρ : GR Int 11) (hρ : ρ * rev ρ = C 179 + C 115 * T)
    (haug : aug ρ * aug ρ = 1444) : q (β * rev ρ) = 179 * q β := by
  have h1 : β * rev ρ * rev (β * rev ρ) = β * rev β * (C 179 + C 115 * T) := by
    rw [rev_mul, rev_rev, ← hρ]; grind
  have h2 : (β * rev ρ * rev (β * rev ρ)).val 0 = 179 * sq β + 115 * (aug β * aug β) := by
    rw [h1, left_distrib', add_val, mul_C_val, ← mul_assoc', mul_comm' _ (C 115), mul_assoc',
      C_mul_val, mul_T_val, aug_mul, aug_rev, corr_zero]
    unfold sq; grind
  unfold q
  rw [show sq (β * rev ρ) = (β * rev ρ * rev (β * rev ρ)).val 0 from (corr_zero _).symm, h2,
    aug_mul, aug_rev]
  have : aug β * aug ρ * (aug β * aug ρ) = aug β * aug β * 1444 := by rw [← haug]; grind
  rw [this]; grind

/-- **Step 3.** Let `x ∈ ℤ[ℤ/11]` be constant modulo 2, and let `x ρ` be constant modulo 179,
where `ρ ρ̄ = 179 + 115 T` and `aug ρ ² = 1444`. If `x` is not constant, `q(x) ≥ 7160`. -/
theorem coset_bound (x ρ : GR Int 11) (hρ : ρ * rev ρ = C 179 + C 115 * T)
    (haug : aug ρ * aug ρ = 1444) (h2 : ∀ j, x.val j % 2 = x.val 0 % 2)
    (h179 : ∀ j, (x * ρ).val j % 179 = (x * ρ).val 0 % 179) (hnc : ∃ j, x.val j ≠ x.val 0) :
    7160 ≤ q x := by
  -- x ρ = c T + 179 β
  let c := (x * ρ).val 0
  let β : GR Int 11 := ⟨fun j => ((x * ρ).val j - c) / 179⟩
  have hxρ : x * ρ = C c * T + C 179 * β := by
    ext j; rw [add_val, C_mul_val, C_mul_val, T_val]; have := h179 j; show _ = _ * 1 + 179 * (_ / 179)
    omega
  -- 179 x = 179 y + K with y = β ρ̄
  let y := β * rev ρ
  have hval : ∀ j, x.val j * 179 + 115 * aug x = c * aug ρ + 179 * y.val j := by
    intro j
    have e : x * (ρ * rev ρ) = C c * (T * rev ρ) + C 179 * y := by
      rw [← mul_assoc', hxρ]; grind
    have := congrArg (fun u : GR Int 11 => u.val j) e
    rw [hρ, left_distrib', add_val, mul_C_val, ← mul_assoc', mul_comm' x (C 115), mul_assoc',
      C_mul_val, mul_T_val, add_val, C_mul_val, C_mul_val, T_mul_val, aug_rev] at this
    exact this
  have hxy : C 179 * x = C 179 * y + C (c * aug ρ - 115 * aug x) * T := by
    ext j; rw [add_val, C_mul_val, C_mul_val, C_mul_val, T_val]; have := hval j; grind
  have hq1 : q x = q y := by
    have := congrArg q hxy
    rw [q_add_T, q_C_mul, q_C_mul] at this
    exact Int.eq_of_mul_eq_mul_left (by decide) this
  have hq2 : q y = 179 * q β := q_mul_rev β ρ hρ haug
  -- β is constant modulo 2
  have hy2 : ∀ i, (y.val i - y.val 0) % 2 = 0 := by
    intro i; have a := hval i; have b := hval 0; have := h2 i; omega
  let d : GR Int 11 := ⟨fun i => (y.val i - y.val 0) / 2⟩
  have hyd : y = C (y.val 0) * T + C 2 * d := by
    ext i; rw [add_val, C_mul_val, C_mul_val, T_val]; have := hy2 i
    show _ = _ * 1 + 2 * ((y.val i - y.val 0) / 2); omega
  have hβ2 : ∀ j, (β.val j - β.val 0) % 2 = 0 := by
    have e : ∀ j, 179 * β.val j + 115 * aug β = y.val 0 * aug ρ + 2 * (d * ρ).val j := by
      intro j
      have e1 : y * ρ = β * (ρ * rev ρ) := by show β * rev ρ * ρ = _; grind
      have e2 : y * ρ = C (y.val 0) * (T * ρ) + C 2 * (d * ρ) := by
        conv => lhs; rw [hyd]
        grind
      have := congrArg (fun u : GR Int 11 => u.val j) (e1.symm.trans e2)
      rw [hρ, left_distrib', add_val, mul_C_val, ← mul_assoc', mul_comm' β (C 115), mul_assoc',
        C_mul_val, mul_T_val, add_val, C_mul_val, C_mul_val, T_mul_val] at this
      grind
    intro j; have a := e j; have b := e 0; omega
  let γ : GR Int 11 := ⟨fun j => (β.val j - β.val 0) / 2⟩
  have hβγ : β = C 2 * γ + C (β.val 0) * T := by
    ext j; rw [add_val, C_mul_val, C_mul_val, T_val]; have := hβ2 j
    show _ = 2 * ((β.val j - β.val 0) / 2) + _ * 1; omega
  have hq3 : q β = 4 * q γ := by rw [hβγ, q_add_T, q_C_mul]; rfl
  have hqx : q x = 716 * q γ := by rw [hq1, hq2, hq3]; grind
  have h10 := q_lb x hnc
  have hγ : ∃ j, γ.val j ≠ γ.val 0 := by
    apply Classical.byContradiction; intro h
    have : q γ = 0 := q_const γ (fun j => Classical.byContradiction (fun hj => h ⟨j, hj⟩))
    omega
  have := q_lb γ hγ
  omega

/-! ### No zero divisors in the augmentation ideal of `ℤ[ℤ/11]` -/

theorem rev_zero {R : Type} [CommRing R] {m : Nat} [NeZero m] : rev (0 : GR R m) = 0 := by
  ext z; rw [pull_val, zero_val, zero_val]

theorem aug_map (p : Nat) [NeZero p] (u : GR Int 11) : aug (map (red p) u) = red p (aug u) := by
  unfold aug fsum
  rw [rsum_hom (red p) (red_zero p) (red_add p)]; rfl

theorem map_red_zero (p : Nat) [NeZero p] : map (red p) (0 : GR Int 11) = 0 := by
  ext z; rw [map_val, zero_val, zero_val, red_zero]

theorem mul_eb (u : GR Int 11) (hu : aug u = 0) : map (red 2) u * eb = map (red 2) u := by
  have hT : map (red 2) u * T = 0 := by
    ext z; rw [mul_T_val, aug_map, hu, red_zero, zero_val]
  rw [eb_eq, left_distrib', mul_one', hT]; grind

theorem halve (x : GR Int 11) (hx : map (red 2) x = 0) : x = C 2 * ⟨fun i => x.val i / 2⟩ := by
  ext i
  have h := congrArg (fun u : GR (Fin 2) 11 => u.val i) hx
  simp only [map_val, zero_val] at h
  have h2 : x.val i % 2 = 0 := by
    have := (red_eq_iff 2 (x.val i) 0).mp (h.trans (red_zero 2).symm)
    simpa using this
  rw [C_mul_val]; show x.val i = 2 * (x.val i / 2); omega

theorem cancel2 (w : GR Int 11) (h : C 2 * w = 0) : w = 0 := by
  ext j
  have := congrArg (fun u : GR Int 11 => u.val j) h
  simp only [C_mul_val, zero_val] at this
  rw [zero_val]; omega

/-- In `ℤ[ℤ/11]`, a product of two elements of augmentation 0 vanishes only if a factor does.
Descent on `Σ x² + Σ y²`: modulo 2 a factor vanishes, since `e₀ F₂[ℤ/11]` is a field, and that
factor is then twice an element of augmentation 0. -/
theorem aug_domain : ∀ (N : Nat) (x y : GR Int 11), (sq x + sq y).toNat ≤ N → aug x = 0 →
    aug y = 0 → x * y = 0 → x = 0 ∨ y = 0 := by
  intro N
  induction N with
  | zero =>
    intro x y hN _ _ _
    have := sq_nonneg x; have := sq_nonneg y
    left; exact sq_eq_zero x (by omega)
  | succ N ih =>
    intro x y hN hx hy hxy
    have hsx := sq_nonneg x; have hsy := sq_nonneg y
    rcases dom2' _ _ (mul_eb x hx) (mul_eb y hy) (by rw [← map_red_mul, hxy, map_red_zero])
      with h | h
    · have hx2 := halve x h
      generalize (⟨fun i => x.val i / 2⟩ : GR Int 11) = x' at hx2
      subst hx2
      have hsq := sq_C_mul 2 x'
      by_cases h0 : sq x' = 0
      · left; rw [sq_eq_zero x' h0]; grind
      · have hx' : aug x' = 0 := by rw [aug_C_mul] at hx; omega
        have hxy' : x' * y = 0 := cancel2 _ (by rw [← mul_assoc']; exact hxy)
        have := sq_nonneg x'
        rcases ih x' y (by omega) hx' hy hxy' with h1 | h1
        · left; rw [h1]; grind
        · right; exact h1
    · have hy2 := halve y h
      generalize (⟨fun i => y.val i / 2⟩ : GR Int 11) = y' at hy2
      subst hy2
      have hsq := sq_C_mul 2 y'
      by_cases h0 : sq y' = 0
      · right; rw [sq_eq_zero y' h0]; grind
      · have hy' : aug y' = 0 := by rw [aug_C_mul] at hy; omega
        have hxy' : x * y' = 0 :=
          cancel2 _ (by rw [show C 2 * (x * y') = x * (C 2 * y') by grind]; exact hxy)
        have := sq_nonneg y'
        rcases ih x y' (by omega) hx hy' hxy' with h1 | h1
        · left; exact h1
        · right; rw [h1]; grind

def w11 : GR Int 11 := C 11 - T

theorem w11_rev : rev w11 = w11 := by decide +kernel
theorem w11_T : T * w11 = 0 := by decide +kernel
theorem w11_aug : aug w11 = 0 := by decide +kernel

theorem mul_w11_val (x : GR Int 11) (j : Fin 11) : (x * w11).val j = x.val j * 11 - aug x := by
  rw [show x * w11 = x * C 11 - x * T by unfold w11; grind, sub_val, mul_C_val, mul_T_val]

theorem const_of_w11 (x : GR Int 11) (h : x * w11 = 0) (j : Fin 11) : x.val j = x.val 0 := by
  have a := mul_w11_val x j; have b := mul_w11_val x 0
  rw [h, zero_val] at a b; omega

/-- **Lemma D.** If the cross-correlation `x̄ y` of `x, y ∈ ℤ[ℤ/11]` is constant, `x` or `y` is
constant. -/
theorem const_corr (x y : GR Int 11) (h : ∀ v, (rev x * y).val v = (rev x * y).val 0) :
    (∀ j, x.val j = x.val 0) ∨ (∀ j, y.val j = y.val 0) := by
  have hc : rev x * y = C ((rev x * y).val 0) * T := by
    ext v; rw [C_mul_val, T_val, h v]; grind
  have hz : rev (x * w11) * (y * w11) = 0 := by
    rw [rev_mul, w11_rev]
    have : rev x * w11 * (y * w11) = C ((rev x * y).val 0) * (T * w11) * w11 := by
      rw [show C ((rev x * y).val 0) * (T * w11) * w11 = C ((rev x * y).val 0) * T * (w11 * w11)
        by grind, ← hc]; grind
    rw [this, w11_T]; grind
  have hax : aug (rev (x * w11)) = 0 := by rw [aug_rev, aug_mul, w11_aug]; grind
  have hay : aug (y * w11) = 0 := by rw [aug_mul, w11_aug]; grind
  rcases aug_domain _ _ _ (Nat.le_refl _) hax hay hz with h1 | h1
  · left; exact const_of_w11 x (rev_inj _ h1)
  · right; exact const_of_w11 y h1

/-! ### The images of `D` in ℤ/121 and ℤ/11 -/

section DS

variable (D : Nat → Bool)

/-- The image of `D` in ℤ/121. -/
def b (y : Nat) : Nat := img 71 121 D y

def bZ : GR Int 121 := ⟨fun z => (b D z.val : Int)⟩

/-- The restriction of the image to the coset `r + 11ℤ/121`. -/
def A (r : Nat) : GR Int 11 := cosOf (bZ D) r

theorem A_val (r : Nat) (hr : r < 11) (k : Fin 11) : (A D r).val k = (b D (r + 11 * k.val) : Int) := by
  show (b D (Fin.ofNat 121 (r + 11 * k.val)).val : Int) = _
  have := k.isLt
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem A_val' (r : Nat) (hr : r < 11) (j : Nat) (hj : j < 11) :
    (A D r).val (Fin.ofNat 11 j) = (b D (r + 11 * j) : Int) := by
  rw [A_val D r hr, Fin.val_ofNat, Nat.mod_eq_of_lt hj]

theorem c_eq (r : Nat) : img 781 11 D r = sumTo 11 (fun i => b D (r + 11 * i)) :=
  img_img 11 71 11 D r

variable (hD : IsCyclicDifferenceSet 8591 4295 2147 D)
include hD

theorem corr_b (s : Nat) (hs : s < 121) :
    sumTo 121 (fun y => b D y * b D ((y + s) % 121)) = if s = 0 then 154585 else 152437 := by
  unfold b
  rw [img_corr_value (w := 121) (m := 71) (by decide) (by decide) hD s hs]

theorem sum_c : sumTo 11 (img 781 11 D) = 4295 := img_sum (w := 11) (m := 781) hD

theorem sum_c_sq : sumTo 11 (fun r => img 781 11 D r * img 781 11 D r) = 1678955 := by
  have := img_corr_value (w := 11) (m := 781) (by decide) (by decide) hD 0 (by decide)
  rw [show (1678955 : Nat) = 4295 + (781 - 1) * 2147 from rfl]
  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at this
  rw [← this]; apply sumTo_congr; intro y hy; rw [Nat.add_zero, Nat.mod_eq_of_lt hy]

theorem corr_bZ : bZ D * rev (bZ D) = ⟨fun z => if z = 0 then 154585 else 152437⟩ := by
  ext z
  rw [mul_val]
  have key : ∀ i : Fin 121, (bZ D).val i * (rev (bZ D)).val (z - i) =
      ((b D i.val * b D ((i.val + (121 - z.val) % 121) % 121) : Nat) : Int) := by
    intro i
    show (b D i.val : Int) * (b D ((-1) * (z - i)).val : Int) = _
    rw [Int.natCast_mul, show (-1 : Fin 121) * (z - i) = i - z by grind, Fin.val_sub]
    congr 3; have := z.isLt; omega
  rw [fsum_congr key]
  unfold fsum
  rw [show rsum 121 (fun i => ((b D (Fin.ofNat 121 i).val *
      b D (((Fin.ofNat 121 i).val + (121 - z.val) % 121) % 121) : Nat) : Int)) =
      ((sumTo 121 (fun y => b D y * b D ((y + (121 - z.val) % 121) % 121)) : Nat) : Int) by
    rw [← rsum_natCast]; apply rsum_congr; intro i hi; rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi]]
  rw [corr_b D hD _ (Nat.mod_lt _ (by decide))]
  show _ = if z = 0 then (154585 : Int) else 152437
  by_cases hz : z = 0
  · subst hz; rfl
  · have : (121 - z.val) % 121 ≠ 0 := by
      have := z.isLt; have : z.val ≠ 0 := fun h => hz (Fin.ext h); omega
    simp [hz, this]

/-- **Step 1.** Each coset is constant modulo 2. -/
theorem two_part (r : Nat) (j : Fin 11) : (A D r).val j % 2 = (A D r).val 0 % 2 := by
  let G := map (red 2) (bZ D)
  have hGG : G * rev G = T := by
    show map (red 2) (bZ D) * rev (map (red 2) (bZ D)) = T
    rw [show rev (map (red 2) (bZ D)) = map (red 2) (rev (bZ D)) from rfl, ← map_red_mul,
      corr_bZ D hD]; ext z; simp only [map_val, T_val]; split <;> decide
  have hTe : (T : GR (Fin 2) 121) * ep = 0 := by ext z; rw [T_mul_val, ep_aug, zero_val]
  have huw : G * ep * (rev G * ep) = 0 := by
    calc G * ep * (rev G * ep) = G * rev G * (ep * ep) := by grind
      _ = 0 := by rw [hGG, ep_idem, hTe]
  have h0 : G * ep = 0 := by
    rcases dom2 _ _ (by rw [mul_assoc', ep_idem]) (by rw [mul_assoc', ep_idem]) huw with h | h
    · exact h
    · have hr : rev ep = ep := ep_rev
      apply rev_inj; rw [rev_mul, hr]; exact h
  have hG : G = G * iota T := by rw [← ep_compl]; grind
  have hc := coset G T r j
  have hc0 := coset G T r 0
  rw [← hG, mul_T_val] at hc hc0
  have e : red 2 ((A D r).val j) = red 2 ((A D r).val 0) := by
    show G.val _ = G.val _
    rw [hc, hc0]
  exact (red_eq_iff 2 _ _).mp e

/-- **Step 2.** For `ρ = π` or `ρ = π̄`, every `A r ρ` is constant modulo 179. -/
theorem p179_part : ∃ ρ : GR Int 11, ρ * rev ρ = C 179 + C 115 * T ∧ aug ρ * aug ρ = 1444 ∧
    ∀ r (j : Fin 11), (A D r * ρ).val j % 179 = (A D r * ρ).val 0 % 179 := by
  let B := map (red 179) (bZ D)
  have hBB : B * rev B = C 108 * T := by
    show map (red 179) (bZ D) * rev (map (red 179) (bZ D)) = _
    rw [show rev (map (red 179) (bZ D)) = map (red 179) (rev (bZ D)) from rfl, ← map_red_mul,
      corr_bZ D hD]; ext z; simp only [map_val, C_mul_val, T_val]; split <;> decide
  have hTe : (T : GR (Fin 179) 121) * e1 = 0 := by ext z; rw [T_mul_val, e1_aug, zero_val]
  have huw : B * e1 * (rev B * e1) = 0 := by
    calc B * e1 * (rev B * e1) = C 108 * T * (e1 * e1) := by rw [← hBB]; grind
      _ = 0 := by rw [e1_idem, mul_assoc', hTe]; grind
  have conclude : ∀ (ε : GR (Fin 179) 11) (ρ : GR Int 11), B * iota ε = 0 →
      map (red 179) ρ * e0 = map (red 179) ρ * ε →
      ∀ r (j : Fin 11), (A D r * ρ).val j % 179 = (A D r * ρ).val 0 % 179 := by
    intro ε ρ hB hρ r j
    have hXε : cosOf B r * ε = 0 := by
      ext j'; rw [← coset B ε r j', hB, zero_val, zero_val]
    have hX0 : cosOf B r * map (red 179) ρ * e0 = 0 := by
      rw [mul_assoc', hρ, show cosOf B r * (map (red 179) ρ * ε) = map (red 179) ρ * (cosOf B r * ε)
        by grind, hXε]; grind
    have hX : ∀ j', (cosOf B r * map (red 179) ρ).val j' =
        114 * aug (cosOf B r * map (red 179) ρ) := by
      intro j'
      have e : cosOf B r * map (red 179) ρ = C 114 * (cosOf B r * map (red 179) ρ * T) := by
        unfold e0 at hX0; grind
      have := congrArg (fun u : GR (Fin 179) 11 => u.val j') e
      simp only [C_mul_val, mul_T_val] at this
      exact this
    have hmap : map (red 179) (A D r * ρ) = cosOf B r * map (red 179) ρ := map_red_mul 179 _ _
    have e : red 179 ((A D r * ρ).val j) = red 179 ((A D r * ρ).val 0) := by
      show (map (red 179) (A D r * ρ)).val j = (map (red 179) (A D r * ρ)).val 0
      rw [hmap, hX j, hX 0]
    exact (red_eq_iff 179 _ _).mp e
  rcases dom179 _ _ (by rw [mul_assoc', e1_idem]) (by rw [mul_assoc', e1_idem]) huw with h | h
  · refine ⟨rev pi, ?_, ?_, conclude eps1 (rev pi) h pi_e0'⟩
    · rw [rev_rev, mul_comm']; exact pi_norm
    · rw [aug_rev, pi_aug]; decide
  · have h2 : B * iota eps2 = 0 := by
      have := congrArg rev h
      have hr : rev e1 = e2 := e1_rev
      rw [rev_mul, rev_rev, hr, rev_zero] at this
      exact this
    exact ⟨pi, pi_norm, by rw [pi_aug]; decide, conclude eps2 pi h2 pi_e0⟩

/-- **Step 4.** `Σ_r q(A r) = 11 Σ b² - Σ c² = 21480`. -/
theorem q_A (r : Nat) (hr : r < 11) : q (A D r) =
    11 * (sumTo 11 (fun j => b D (r + 11 * j) * b D (r + 11 * j)) : Int) -
      (img 781 11 D r : Int) * (img 781 11 D r : Int) := by
  have hs : sq (A D r) = (sumTo 11 (fun j => b D (r + 11 * j) * b D (r + 11 * j)) : Int) := by
    unfold sq fsum; rw [← rsum_natCast]; apply rsum_congr; intro j hj
    dsimp only; rw [A_val' D r hr j hj, Int.natCast_mul]
  have ha : aug (A D r) = (img 781 11 D r : Int) := by
    unfold aug fsum; rw [c_eq, ← rsum_natCast]; apply rsum_congr; intro j hj
    rw [A_val' D r hr j hj]
  unfold q; rw [hs, ha]

theorem q_sum : rsum 11 (fun r => q (A D r)) = 21480 := by
  rw [rsum_congr (fun r hr => q_A D hD r hr), rsum_sub, rsum_mul_left, rsum_natCast,
    show rsum 11 (fun r => (img 781 11 D r : Int) * (img 781 11 D r : Int)) =
      ((sumTo 11 (fun r => img 781 11 D r * img 781 11 D r) : Nat) : Int) by
      rw [← rsum_natCast]; apply rsum_congr; intro r _; rw [Int.natCast_mul],
    sum_c_sq D hD]
  have h1 : sumTo 11 (fun r => sumTo 11 (fun j => b D (r + 11 * j) * b D (r + 11 * j))) = 154585 := by
    refine (sumTo_fibres 11 11 (fun y => b D y * b D y)).symm.trans ?_
    have := corr_b D hD 0 (by decide)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at this
    rw [← this]; apply sumTo_congr; intro y hy; rw [Nat.add_zero, Nat.mod_eq_of_lt hy]
  rw [h1]; decide

end DS

/-! ### Steps 5 and 6 -/

theorem sumTo_zero_bool {n : Nat} {g : Nat → Bool} (h : sumTo n (fun r => (g r).toNat) = 0) :
    ∀ r, r < n → g r = false := by
  intro r hr
  have := le_sumTo n (fun r => (g r).toNat) r hr
  cases hg : g r
  · rfl
  · rw [hg] at this; simp at this; omega

theorem sumTo_eq_one {n : Nat} {g : Nat → Bool} (h : sumTo n (fun r => (g r).toNat) = 1) :
    ∃ r0, r0 < n ∧ g r0 = true ∧ ∀ r, r < n → r ≠ r0 → g r = false := by
  induction n with
  | zero => simp [sumTo] at h
  | succ n ih =>
    rw [sumTo_succ] at h
    cases hg : g n
    · rw [hg] at h; simp at h
      obtain ⟨r0, hr0, h1, h2⟩ := ih h
      refine ⟨r0, by omega, h1, fun r hr hne => ?_⟩
      by_cases hrn : r = n
      · subst hrn; exact hg
      · exact h2 r (by omega) hne
    · rw [hg] at h; simp at h
      exact ⟨n, by omega, hg, fun r hr hne => sumTo_zero_bool h r (by omega)⟩

theorem sumTo_except {n r0 : Nat} {F G : Nat → Nat} (h : ∀ r, r < n → r ≠ r0 → F r = G r)
    (hr0 : r0 < n) (hs : sumTo n F = sumTo n G) : F r0 = G r0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ] at hs
    by_cases hn : r0 = n
    · subst hn
      have : sumTo r0 F = sumTo r0 G := sumTo_congr (fun r hr => h r (by omega) (by omega))
      omega
    · have := h n (by omega) (Ne.symm hn)
      exact ih (fun r hr hne => h r (by omega) hne) (by omega) (by omega)

/-- The number of elements of `f` in ℤ/11, and the number of pairs in `f` with difference `t`. -/
def cnt (f : Nat → Bool) : Nat := sumTo 11 (fun r => (f r).toNat)
def pairs (f : Nat → Bool) (t : Nat) : Nat := sumTo 11 (fun r => (f r && f ((r + t) % 11)).toNat)

def udb (f : Nat → Bool) : Bool :=
  !(decide (2 ≤ cnt f) && decide (cnt f ≤ 3)) || (List.range 10).any (fun t => pairs f (t + 1) == 1)

def mk11 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) (r : Nat) : Bool :=
  [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10].getD r false

/-- In a subset of ℤ/11 with two or three elements, some difference occurs exactly once. -/
theorem udb_all : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool,
    udb (mk11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) = true := by decide +kernel

theorem udb_congr (f g : Nat → Bool) (h : ∀ r, r < 11 → f r = g r) : udb f = udb g := by
  have h1 : cnt f = cnt g := sumTo_congr (fun r hr => by rw [h r hr])
  have h2 : ∀ t, pairs f t = pairs g t := fun t =>
    sumTo_congr (fun r hr => by rw [h r hr, h _ (Nat.mod_lt _ (by decide))])
  unfold udb; rw [h1]; simp only [h2]

theorem mk11_eq (f : Nat → Bool) : ∀ r, r < 11 →
    mk11 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) r = f r := by
  intro r hr
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl

theorem unique_pair (f : Nat → Bool) (h2 : 2 ≤ cnt f) (h3 : cnt f ≤ 3) :
    ∃ t, 1 ≤ t ∧ t ≤ 10 ∧ pairs f t = 1 := by
  have hu : udb f = true := by
    rw [udb_congr f _ (fun r hr => (mk11_eq f r hr).symm)]; exact udb_all _ _ _ _ _ _ _ _ _ _ _
  unfold udb at hu
  simp only [h2, h3, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, beq_iff_eq] at hu
  obtain ⟨t, ht, hp⟩ := hu
  exact ⟨t + 1, by omega, by omega, hp⟩

/-- **Step 6**, the arithmetic: no value `X ≤ 781` of the exceptional entry is compatible with the
sum, the sum of squares and Cauchy–Schwarz for the other ten entries. -/
theorem final_arith : ∀ X, X < 782 → (4295 - X) % 11 = 0 → (1678955 - X * X) % 121 = 0 →
    10 * ((1678955 - X * X) / 121) < ((4295 - X) / 11) * ((4295 - X) / 11) := by
  decide +kernel

section DS2

variable (D : Nat → Bool)

/-- The cross-correlation of the cosets `r` and `r'` at the shift `v`. -/
def X (r r' v : Nat) : Nat := sumTo 11 (fun j => b D (r + 11 * j) * b D (r' + 11 * ((j + v) % 11)))

/-- `ν r`: the coset `r` is not constant. -/
def ν (r : Nat) : Bool := !(decide (∀ j : Fin 11, (A D r).val j = (A D r).val 0))

theorem nu_false (r : Nat) (h : ν D r = false) : ∀ j, (A D r).val j = (A D r).val 0 := by
  simpa [ν] using h

theorem nu_true (r : Nat) (h : ν D r = true) : ∃ j, (A D r).val j ≠ (A D r).val 0 := by
  simpa [ν] using h

theorem const_b (r : Nat) (hr : r < 11) (h : ∀ j, (A D r).val j = (A D r).val 0) (j : Nat)
    (hj : j < 11) : b D (r + 11 * j) = b D r := by
  have := h (Fin.ofNat 11 j)
  rw [A_val' D r hr j hj, show (0 : Fin 11) = Fin.ofNat 11 0 from rfl, A_val' D r hr 0 (by decide)]
    at this
  simp only [Nat.mul_zero, Nat.add_zero] at this
  omega

theorem X_left (r r' : Nat) (hr : r < 11) (h : ∀ j, (A D r).val j = (A D r).val 0) (v : Nat) :
    X D r r' v = X D r r' 0 := by
  have e : ∀ v, X D r r' v = b D r * sumTo 11 (fun j => b D (r' + 11 * j)) := by
    intro v; unfold X
    rw [sumTo_congr (fun j hj => by rw [const_b D r hr h j hj]), sumTo_mul_left]
    rw [sumTo_rotate 11 v (fun j => b D (r' + 11 * j))]
  rw [e, e]

theorem X_right (r r' : Nat) (hr' : r' < 11) (h : ∀ j, (A D r').val j = (A D r').val 0) (v : Nat) :
    X D r r' v = X D r r' 0 := by
  have e : ∀ v, X D r r' v = sumTo 11 (fun j => b D (r + 11 * j) * b D r') := by
    intro v; unfold X
    exact sumTo_congr (fun j _ => by rw [const_b D r' hr' h _ (Nat.mod_lt _ (by decide))])
  rw [e, e]

theorem corr_X (r r' : Nat) (hr : r < 11) (hr' : r' < 11) (v : Fin 11) :
    (rev (A D r) * A D r').val v = (X D r r' v.val : Int) := by
  rw [mul_val]
  have e : ∀ i, (rev (A D r)).val i * (A D r').val (v - i) =
      (fun j => (A D r).val j * (A D r').val (v + j)) (0 - i) := by
    intro i
    show (A D r).val (-1 * i) * _ = (A D r).val (0 - i) * (A D r').val (v + (0 - i))
    rw [show (-1 : Fin 11) * i = 0 - i by grind, show v + (0 - i) = v - i by grind]
  refine (fsum_congr e).trans ((fsum_reflect 0 (fun j => (A D r).val j * (A D r').val (v + j))).trans ?_)
  unfold fsum X; rw [← rsum_natCast]; apply rsum_congr; intro j hj
  dsimp only
  rw [A_val' D r hr j hj, A_val D r' hr', Int.natCast_mul, Fin.val_add, Fin.val_ofNat,
    Nat.mod_eq_of_lt hj]
  congr 4; omega

variable (hD : IsCyclicDifferenceSet 8591 4295 2147 D)
include hD

/-- The autocorrelation of `b` at the shift `t + 11 u`, split by cosets. -/
theorem corr_split (t : Nat) (ht1 : 1 ≤ t) (ht : t ≤ 10) (u : Nat) (hu : u < 11) :
    sumTo 11 (fun r => X D r ((r + t) % 11) ((u + (r + t) / 11) % 11)) = 152437 := by
  have := corr_b D hD (t + 11 * u) (by omega)
  simp only [show ¬(t + 11 * u = 0) by omega, ↓reduceIte] at this
  rw [← this]
  refine Eq.trans ?_ (sumTo_fibres 11 11 _).symm
  apply sumTo_congr; intro r hr; unfold X
  apply sumTo_congr; intro j hj
  congr 2; omega

/-- **Step 5.** Two or three non-constant cosets are impossible. -/
theorem not_two_three (h2 : 2 ≤ cnt (ν D)) (h3 : cnt (ν D) ≤ 3) : False := by
  obtain ⟨t, ht1, ht10, hp⟩ := unique_pair (ν D) h2 h3
  obtain ⟨r0, hr0, hpair, hrest⟩ := sumTo_eq_one (g := fun r => ν D r && ν D ((r + t) % 11)) hp
  simp only [Bool.and_eq_true] at hpair
  have hr1 : (r0 + t) % 11 < 11 := Nat.mod_lt _ (by decide)
  have hF : ∀ u, u < 11 → X D r0 ((r0 + t) % 11) ((u + (r0 + t) / 11) % 11) =
      X D r0 ((r0 + t) % 11) ((0 + (r0 + t) / 11) % 11) := by
    intro u hu
    refine sumTo_except (n := 11) (F := fun r => X D r ((r + t) % 11) ((u + (r + t) / 11) % 11))
      (G := fun r => X D r ((r + t) % 11) ((0 + (r + t) / 11) % 11)) ?_ hr0 ?_
    · intro r hr hne
      have := hrest r hr hne
      simp only [Bool.and_eq_false_iff] at this
      rcases this with h | h
      · show X D r _ _ = X D r _ _
        rw [X_left D r _ hr (nu_false D r h), X_left D r _ hr (nu_false D r h) ((0 + _) % 11)]
      · show X D r _ _ = X D r _ _
        rw [X_right D r _ (Nat.mod_lt _ (by decide)) (nu_false D _ h),
          X_right D r _ (Nat.mod_lt _ (by decide)) (nu_false D _ h) ((0 + _) % 11)]
    · rw [corr_split D hD t ht1 ht10 u hu, corr_split D hD t ht1 ht10 0 (by decide)]
  have hv : ∀ v, v < 11 → X D r0 ((r0 + t) % 11) v = X D r0 ((r0 + t) % 11) ((0 + (r0 + t) / 11) % 11) := by
    intro v hv
    have := hF ((v + 11 - (r0 + t) / 11 % 11) % 11) (Nat.mod_lt _ (by decide))
    rwa [show ((v + 11 - (r0 + t) / 11 % 11) % 11 + (r0 + t) / 11) % 11 = v by omega] at this
  have hc := const_corr (A D r0) (A D ((r0 + t) % 11)) (fun v => by
    rw [corr_X D r0 _ hr0 hr1 v, corr_X D r0 _ hr0 hr1 0, hv v.val v.isLt,
      show ((0 : Fin 11) : Nat) = 0 from rfl, hv 0 (by decide)])
  rcases hc with h | h
  · obtain ⟨j, hj⟩ := nu_true D r0 hpair.1; exact hj (h j)
  · obtain ⟨j, hj⟩ := nu_true D _ hpair.2; exact hj (h j)

/-- **Step 6.** One non-constant coset is impossible. -/
theorem not_one (r0 : Nat) (hr0 : r0 < 11)
    (hc : ∀ r, r < 11 → r ≠ r0 → ∀ j, (A D r).val j = (A D r).val 0) : False := by
  let h : Nat → Nat := fun r => if r = r0 then 0 else b D r
  let Xv := img 781 11 D r0
  have hcr : ∀ r, r < 11 → img 781 11 D r = 11 * h r + (r == r0).toNat * Xv := by
    intro r hr
    by_cases hrr : r = r0
    · subst hrr; simp [h, Xv]
    · have : (r == r0) = false := by simpa using hrr
      rw [this, c_eq, sumTo_congr (fun j hj => const_b D r hr (hc r hr hrr) j hj), sumTo_const]
      simp [h, hrr]
  have hcr2 : ∀ r, r < 11 → img 781 11 D r * img 781 11 D r =
      121 * (h r * h r) + (r == r0).toNat * (Xv * Xv) := by
    intro r hr
    rw [hcr r hr]
    by_cases hrr : r = r0
    · subst hrr; simp [h]
    · have : (r == r0) = false := by simpa using hrr
      rw [this]; simp only [Bool.toNat_false]; grind
  have hS : 11 * sumTo 11 h + Xv = 4295 := by
    rw [← sum_c D hD, sumTo_congr hcr, sumTo_add, sumTo_mul_left,
      sumTo_delta 11 r0 (fun _ => Xv) hr0]
  have hQ : 121 * sumTo 11 (fun r => h r * h r) + Xv * Xv = 1678955 := by
    rw [← sum_c_sq D hD, sumTo_congr hcr2, sumTo_add, sumTo_mul_left,
      sumTo_delta 11 r0 (fun _ => Xv * Xv) hr0]
  -- Cauchy–Schwarz for the ten entries other than r0
  have hCS : sumTo 11 h * sumTo 11 h ≤ 10 * sumTo 11 (fun r => h r * h r) := by
    let S : Int := sumTo 11 h
    let Q : Int := sumTo 11 (fun r => h r * h r)
    have e := rsum_sq_expand 11 S (fun r => 10 * (h r : Int))
    have e1 : rsum 11 (fun r => 10 * (h r : Int)) = 10 * S := by
      rw [rsum_mul_left, rsum_natCast]
    have e2 : rsum 11 (fun r => 10 * (h r : Int) * (10 * (h r : Int))) = 100 * Q := by
      rw [rsum_congr (fun r _ => show 10 * (h r : Int) * (10 * (h r : Int)) =
        100 * ((h r * h r : Nat) : Int) by rw [Int.natCast_mul]; grind), rsum_mul_left,
        rsum_natCast]
    rw [e1, e2] at e
    have hle := single_le_rsum (f := fun r => (S - 10 * (h r : Int)) * (S - 10 * (h r : Int)))
      (fun r _ => mul_self_nn _) r0 hr0
    rw [e] at hle
    have h0 : h r0 = 0 := by simp [h]
    simp only [h0, Int.natCast_zero, Int.mul_zero, Int.sub_zero] at hle
    have : (S * S : Int) ≤ 10 * Q := by grind
    have : ((sumTo 11 h * sumTo 11 h : Nat) : Int) ≤ ((10 * sumTo 11 (fun r => h r * h r) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; exact this
    omega
  have hX : Xv < 782 := Nat.lt_succ_of_le (img_le 781 11 D r0)
  have := final_arith Xv hX (by omega) (by
    generalize Xv * Xv = Y at hQ ⊢; omega)
  have hS' : (4295 - Xv) / 11 = sumTo 11 h := by omega
  have hQ' : (1678955 - Xv * Xv) / 121 = sumTo 11 (fun r => h r * h r) := by
    generalize Xv * Xv = Y at hQ ⊢; omega
  rw [hS', hQ'] at this
  omega

/-- **Theorem.** No cyclic (8591, 4295, 2147) difference set exists. -/
theorem main : False := by
  obtain ⟨ρ, hρ, haug, h179⟩ := p179_part D hD
  have hq1 : ∀ r, r < 11 → ν D r = true → 7160 ≤ q (A D r) := fun r _ h =>
    coset_bound (A D r) ρ hρ haug (two_part D hD r) (h179 r) (nu_true D r h)
  have hq0 : ∀ r, ν D r = false → q (A D r) = 0 := fun r h => q_const _ (nu_false D r h)
  have hsum := q_sum D hD
  have hle : rsum 11 (fun r => 7160 * (((ν D r).toNat : Nat) : Int)) ≤ rsum 11 (fun r => q (A D r)) := by
    apply rsum_le_rsum; intro r hr
    cases h : ν D r
    · rw [hq0 r h]; decide
    · have := hq1 r hr h; simpa using this
  rw [rsum_mul_left, rsum_natCast, hsum] at hle
  have hc3 : cnt (ν D) ≤ 3 := by unfold cnt; omega
  have hc1 : 1 ≤ cnt (ν D) := by
    apply Classical.byContradiction; intro h0
    have hall := sumTo_zero_bool (g := ν D) (n := 11) (by unfold cnt at h0; omega)
    have : rsum 11 (fun r => q (A D r)) = 0 := by
      rw [rsum_congr (fun r hr => hq0 r (hall r hr))]; exact rsum_const_zero 11
    omega
  by_cases h2 : 2 ≤ cnt (ν D)
  · exact not_two_three D hD h2 hc3
  · obtain ⟨r0, hr0, _, hrest⟩ := sumTo_eq_one (g := ν D) (n := 11) (by unfold cnt at *; omega)
    exact not_one D hD r0 hr0 (fun r hr hne => nu_false D r (hrest r hr hne))

end DS2

theorem no_cyclic_difference_set : ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 8591 4295 2147 D :=
  fun ⟨D, hD⟩ => main D hD

end V8591

end CyclicHadamard
