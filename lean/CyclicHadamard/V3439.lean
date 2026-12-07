import CyclicHadamard.V3439F5
import CyclicHadamard.V3439F43
import CyclicHadamard.V3439Arith
import CyclicHadamard.Image

/-!
# v = 3439

No cyclic (3439, 1719, 859) difference set exists. The proof uses no multiplier theorem; it is
the argument of `docs/proof-3439.md`. Let `b ∈ ℤ[ℤ/181]` be the image of `D` (fibres of size 19),
so that `b b̄ = 860 + 16321 T`, where `T` is the sum of all group elements.

1. Modulo 2, `e₂ = 1 + T` cuts out a field, so `b ≡ T` and `b = T + 2Y` with
   `Y Ȳ = 215 + 3266 T` (`Y_norm`).
2. Let `H = ⟨34⟩`, the subgroup of order 45 of `(ℤ/181)ˣ`, and `Z = Π_{i < 45} Y^(34^i)`. `Z` is
   fixed by `H`, so `Z = c T + Σ_k α_k O_k` with `α ∈ OM`, the ring of integers of the quartic
   subfield `M` of `ℚ(ζ₁₈₁)`, and `α ᾱ = 215⁴⁵` (`norm_alpha`).
3. Modulo 5 and 43, `e₅` and `e₄₃` cut out fields, and `Y Ȳ ≡ c T` there. So for every conjugate
   `e_j` of `e₅`, `Y e_j ≡ 0` or `Y e_(j+6) ≡ 0`, and similarly for `e₄₃` with `j + 10`
   (`kap_split`). The lifts `E₅`, `E₄₃` turn this into `5^(15 a_r) ∣ φ_r(α)` and
   `43^(9 b_r) ∣ ψ_r(α)` (`bound`).
4. `om_contra` (`V3439Arith`) shows that no such `α` exists.
-/

namespace CyclicHadamard

open Lean.Grind

namespace V3439

open GR

set_option linter.unusedSectionVars false

/-! ### Generalities on `R[ℤ/181]` -/

/-- `x̄ = x(z⁻¹)`. -/
abbrev rev {R : Type} [CommRing R] (u : GR R 181) : GR R 181 := pull (-1) u

theorem neg_one_sq : ((-1 : Fin 181) * -1) = 1 := by decide

theorem rev_mul {R : Type} [CommRing R] (u w : GR R 181) : rev (u * w) = rev u * rev w :=
  pull_mul (-1) (-1) neg_one_sq u w

theorem rev_add {R : Type} [CommRing R] (u w : GR R 181) : rev (u + w) = rev u + rev w := rfl

theorem rev_inj {R : Type} [CommRing R] (u : GR R 181) (h : rev u = 0) : u = 0 :=
  pull_inj (-1) (-1) neg_one_sq u h

theorem T_val {R : Type} [CommRing R] (z : Fin 181) : (T : GR R 181).val z = 1 := rfl

theorem pull_T {R : Type} [CommRing R] (s : Fin 181) : pull s (T : GR R 181) = T := rfl

theorem pull_sub (s : Fin 181) (u w : GR Int 181) : pull s (u - w) = pull s u - pull s w := rfl

theorem pull_zero {R : Type} [CommRing R] (s : Fin 181) : pull s (0 : GR R 181) = 0 := by
  ext z; rw [pull_val, zero_val, zero_val]

theorem pull_C {R : Type} [CommRing R] (s s' : Fin 181) (h : s' * s = 1) (c : R) :
    pull s (C c : GR R 181) = C c := by
  ext z
  simp only [pull_val, C_val]
  by_cases hz : z = 0
  · subst hz; simp [show s * (0 : Fin 181) = 0 by grind]
  · have : ¬ s * z = 0 := fun e => hz (by grind)
    simp [hz, this]

theorem rev_C_mul (c : Int) (u : GR Int 181) : rev (C c * u) = C c * rev u := by
  rw [rev_mul, show rev (C c : GR Int 181) = C c from pull_C (-1) (-1) neg_one_sq c]

/-- `b a = 1` gives `bⁿ aⁿ = 1`. -/
theorem pow_inv (a b : Fin 181) (h : b * a = 1) : ∀ n : Nat, b ^ n * a ^ n = 1
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; decide
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ]; have := pow_inv a b h n; grind

/-- `2⁴ · 34 = 1` in `ℤ/181`. -/
theorem two_pow_34 (r i : Nat) : (2 : Fin 181) ^ (r + 4 * i) * 34 ^ i = 2 ^ r := by
  induction i with
  | zero => rw [Semiring.pow_zero, Nat.mul_zero, Nat.add_zero]; grind
  | succ i ih =>
    rw [show r + 4 * (i + 1) = (r + 4 * i) + 4 by omega, Semiring.pow_add, Semiring.pow_succ]
    have : (2 : Fin 181) ^ 4 * 34 = 1 := by decide
    grind

theorem aug_add {R : Type} [CommRing R] (u w : GR R 181) : aug (u + w) = aug u + aug w :=
  fsum_add u.val w.val

theorem aug_C {R : Type} [CommRing R] (c : R) : aug (C c : GR R 181) = c := by
  unfold aug; exact fsum_delta 0 (fun _ => c)

theorem aug_C_mul {R : Type} [CommRing R] (c : R) (u : GR R 181) : aug (C c * u) = c * aug u := by
  unfold aug
  exact (fsum_congr (C_mul_val c u)).trans (fsum_mul_left c u.val)

theorem aug_rev {R : Type} [CommRing R] (u : GR R 181) : aug (rev u) = aug u :=
  aug_pull (-1) (-1) neg_one_sq u

theorem aug_map (p : Nat) [NeZero p] (u : GR Int 181) : aug (map (red p) u) = red p (aug u) := by
  unfold aug fsum
  rw [rsum_hom (red p) (red_zero p) (red_add p)]; rfl

/-! ### Divisibility of all coefficients -/

/-- `c` divides every coefficient of `u`. -/
def AllDvd (c : Int) (u : GR Int 181) : Prop := ∀ z, c ∣ u.val z

theorem rsum_dvd {c : Int} : ∀ (n : Nat) (f : Nat → Int), (∀ i, i < n → c ∣ f i) → c ∣ rsum n f
  | 0, _, _ => Int.dvd_zero c
  | n + 1, f, h => by
    rw [rsum_succ]
    exact Int.dvd_add (rsum_dvd n f (fun i hi => h i (by omega))) (h n (by omega))

theorem AllDvd.of_emod {q : Int} {u : GR Int 181} (h : ∀ z, u.val z % q = 0) : AllDvd q u :=
  fun z => Int.dvd_of_emod_eq_zero (h z)

theorem AllDvd.add {c : Int} {u w : GR Int 181} (hu : AllDvd c u) (hw : AllDvd c w) :
    AllDvd c (u + w) :=
  fun z => by rw [add_val]; exact Int.dvd_add (hu z) (hw z)

theorem AllDvd.sub {c : Int} {u w : GR Int 181} (hu : AllDvd c u) (hw : AllDvd c w) :
    AllDvd c (u - w) :=
  fun z => by rw [sub_val]; exact Int.dvd_sub (hu z) (hw z)

theorem AllDvd.mul {c d : Int} {u w : GR Int 181} (hu : AllDvd c u) (hw : AllDvd d w) :
    AllDvd (c * d) (u * w) :=
  fun z => by
    rw [mul_val]
    exact rsum_dvd 181 _ (fun i _ => Int.mul_dvd_mul (hu _) (hw _))

theorem AllDvd.mul_right {c : Int} {u : GR Int 181} (hu : AllDvd c u) (w : GR Int 181) :
    AllDvd c (u * w) := by
  have := hu.mul (d := 1) (w := w) (fun _ => Int.one_dvd _)
  rwa [Int.mul_one] at this

theorem AllDvd.mul_left {c : Int} {u : GR Int 181} (hu : AllDvd c u) (w : GR Int 181) :
    AllDvd c (w * u) := by
  rw [mul_comm']; exact hu.mul_right w

theorem AllDvd.pull {c : Int} {u : GR Int 181} (hu : AllDvd c u) (s : Fin 181) :
    AllDvd c (GR.pull s u) :=
  fun z => hu (s * z)

theorem AllDvd.trans {c d : Int} {u : GR Int 181} (h : c ∣ d) (hu : AllDvd d u) : AllDvd c u :=
  fun z => Int.dvd_trans h (hu z)

/-- An idempotent modulo `q` stays one under powers. -/
theorem idem_pow {q : Int} {E : GR Int 181} (h : AllDvd q (E * E - E)) :
    ∀ n : Nat, AllDvd q (E ^ (n + 1) - E)
  | 0 => by
    have : E ^ (0 + 1) - E = 0 := by rw [pow_succ', pow_zero']; grind
    rw [this]; intro z; rw [zero_val]; exact Int.dvd_zero q
  | n + 1 => by
    have e : E ^ (n + 1 + 1) - E = (E ^ (n + 1) - E) * E + (E * E - E) := by
      rw [pow_succ' E (n + 1)]; grind
    rw [e]; exact ((idem_pow h n).mul_right E).add h

/-! ### Finite products -/

/-- `prodN n f = f 0 * ⋯ * f (n - 1)`. -/
def prodN : Nat → (Nat → GR Int 181) → GR Int 181
  | 0, _ => 1
  | n + 1, f => prodN n f * f n

theorem prodN_mul (n : Nat) (f g : Nat → GR Int 181) :
    prodN n f * prodN n g = prodN n (fun i => f i * g i) := by
  induction n with
  | zero => show (1 : GR Int 181) * 1 = 1; grind
  | succ n ih =>
    show prodN n f * f n * (prodN n g * g n) = prodN n (fun i => f i * g i) * (f n * g n)
    rw [← ih]; grind

theorem prodN_mul_pow (n : Nat) (f : Nat → GR Int 181) (u : GR Int 181) :
    prodN n f * u ^ n = prodN n (fun i => f i * u) := by
  induction n with
  | zero => show (1 : GR Int 181) * u ^ 0 = 1; rw [pow_zero']; grind
  | succ n ih =>
    show prodN n f * f n * u ^ (n + 1) = prodN n (fun i => f i * u) * (f n * u)
    rw [pow_succ', ← ih]; grind

theorem prodN_const (n : Nat) (u : GR Int 181) : prodN n (fun _ => u) = u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => show prodN n (fun _ => u) * u = u ^ (n + 1); rw [ih, pow_succ']

theorem pull_prodN (s s' : Fin 181) (h : s' * s = 1) (n : Nat) (f : Nat → GR Int 181) :
    pull s (prodN n f) = prodN n (fun i => pull s (f i)) := by
  induction n with
  | zero => exact pull_one s s' h
  | succ n ih =>
    show pull s (prodN n f * f n) = prodN n (fun i => pull s (f i)) * pull s (f n)
    rw [pull_mul s s' h, ih]

theorem prodN_shift (n : Nat) (f : Nat → GR Int 181) :
    prodN (n + 1) f = f 0 * prodN n (fun i => f (i + 1)) := by
  induction n with
  | zero => show (1 : GR Int 181) * f 0 = f 0 * 1; grind
  | succ n ih =>
    show prodN (n + 1) f * f (n + 1) = f 0 * (prodN n (fun i => f (i + 1)) * f (n + 1))
    rw [ih]; grind

theorem prodN_dvd (P : Int) (κ : Nat → Nat) (n : Nat) (f : Nat → GR Int 181)
    (h : ∀ i, i < n → AllDvd (P ^ κ i) (f i)) : AllDvd (P ^ sumTo n κ) (prodN n f) := by
  induction n with
  | zero => intro z; rw [sumTo_zero, Semiring.pow_zero]; exact Int.one_dvd _
  | succ n ih =>
    rw [sumTo_succ, Semiring.pow_add]
    exact (ih (fun i hi => h i (by omega))).mul (h n (by omega))

/-! ### A copy of `OM` in `ℤ[ℤ/181]` -/

/-- `x ↦ x₀ O₀ + x₁ O₁ + x₂ O₂ + x₃ O₃`, with `O k` the indicator of `2ᵏ H`. -/
def emb (x : OM) : GR Int 181 := C x.v0 * O 0 + C x.v1 * O 1 + C x.v2 * O 2 + C x.v3 * O 3

theorem emb_val (x : OM) (z : Fin 181) : (emb x).val z =
    x.v0 * (O 0).val z + x.v1 * (O 1).val z + x.v2 * (O 2).val z + x.v3 * (O 3).val z := by
  simp only [emb, add_val, C_mul_val]

/-- The multiple of `T` in `emb x * emb y`: `O i O j` contains `45 T` when `O j = -O i`. -/
def dk (x y : OM) : Int := 45 * (x.v0 * y.v2 + x.v2 * y.v0 + x.v1 * y.v3 + x.v3 * y.v1)

theorem emb_mul (x y : OM) : emb x * emb y = emb (x * y) + C (dk x y) * T := by
  have e : emb x * emb y =
      C x.v0 * (C y.v0 * (O 0 * O 0)) + C x.v1 * (C y.v1 * (O 1 * O 1)) +
      C x.v2 * (C y.v2 * (O 2 * O 2)) + C x.v3 * (C y.v3 * (O 3 * O 3)) +
      (C x.v0 * (C y.v1 * (O 0 * O 1)) + C x.v1 * (C y.v0 * (O 0 * O 1))) +
      (C x.v0 * (C y.v2 * (O 0 * O 2)) + C x.v2 * (C y.v0 * (O 0 * O 2))) +
      (C x.v0 * (C y.v3 * (O 0 * O 3)) + C x.v3 * (C y.v0 * (O 0 * O 3))) +
      (C x.v1 * (C y.v2 * (O 1 * O 2)) + C x.v2 * (C y.v1 * (O 1 * O 2))) +
      (C x.v1 * (C y.v3 * (O 1 * O 3)) + C x.v3 * (C y.v1 * (O 1 * O 3))) +
      (C x.v2 * (C y.v3 * (O 2 * O 3)) + C x.v3 * (C y.v2 * (O 2 * O 3))) := by
    unfold emb; grind
  rw [e]; ext z
  simp only [add_val, C_mul_val, emb_val, T_val, tab00_val, tab01_val, tab02_val, tab03_val,
    tab11_val, tab12_val, tab13_val, tab22_val, tab23_val, tab33_val, OM.mul_def, dk]
  grind

theorem O_rev : rev (O 0) = O 2 ∧ rev (O 1) = O 3 ∧ rev (O 2) = O 0 ∧ rev (O 3) = O 1 := by
  decide +kernel

theorem emb_rev (x : OM) : rev (emb x) = emb (OM.conj x) := by
  obtain ⟨h0, h1, h2, h3⟩ := O_rev
  unfold emb
  rw [rev_add, rev_add, rev_add, rev_C_mul, rev_C_mul, rev_C_mul, rev_C_mul, h0, h1, h2, h3]
  simp only [OM.conj]; grind

/-- An element of the form `emb x + a T` determines `x`: evaluate at `0, 1, 2, 4, 8`. -/
theorem emb_inj (x y : OM) (a b : Int) (h : emb x + C a * T = emb y + C b * T) : x = y := by
  have hv : ∀ z, x.v0 * (O 0).val z + x.v1 * (O 1).val z + x.v2 * (O 2).val z +
      x.v3 * (O 3).val z + a = y.v0 * (O 0).val z + y.v1 * (O 1).val z + y.v2 * (O 2).val z +
      y.v3 * (O 3).val z + b := by
    intro z
    have := congrArg (fun u : GR Int 181 => u.val z) h
    simp only [add_val, C_mul_val, emb_val, T_val, Int.mul_one] at this
    exact this
  obtain ⟨a00, a01, a02, a04, a08, a10, a11, a12, a14, a18, a20, a21, a22, a24, a28,
    a30, a31, a32, a34, a38⟩ := O_vals
  have e0 := hv 0; have e1 := hv 1; have e2 := hv 2; have e4 := hv 4; have e8 := hv 8
  rw [a00, a10, a20, a30] at e0
  rw [a01, a11, a21, a31] at e1
  rw [a02, a12, a22, a32] at e2
  rw [a04, a14, a24, a34] at e4
  rw [a08, a18, a28, a38] at e8
  ext <;> omega

/-- `n + c T = emb n + (n + c) T`, since `1 = T - Σ O k`. -/
theorem CT_eq (n c : Int) : (C n + C c * T : GR Int 181) = emb (n : OM) + C (n + c) * T := by
  ext z
  have h1 := congrArg (fun u : GR Int 181 => u.val z)
    (show (C 1 : GR Int 181) = T - O 0 - O 1 - O 2 - O 3 by rw [C_one]; exact one_eq)
  simp only [C_val, sub_val, T_val] at h1
  simp only [add_val, C_val, C_mul_val, T_val, emb_val, OM.intCast_v0, OM.intCast_v1,
    OM.intCast_v2, OM.intCast_v3]
  by_cases hz : z = 0
  · subst hz; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1 ⊢; grind
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h1 ⊢; grind

/-- An element fixed by `H = ⟨34⟩` is `c T + emb α`. -/
theorem expand (W : GR Int 181) (hW : pull 34 W = W) : ∃ c α, W = C c * T + emb α := by
  refine ⟨W.val 0, ⟨W.val 1 - W.val 0, W.val 2 - W.val 0, W.val 4 - W.val 0, W.val 8 - W.val 0⟩,
    ?_⟩
  ext z
  have hz := congrArg (fun u : GR Int 181 => u.val z) (orbit_expand 34 5 clsH repH exH certH W hW)
  have o0 : (orb clsH 0 : GR Int 181) = T - O 0 - O 1 - O 2 - O 3 := by rw [orb_zero]; exact one_eq
  have o1 : (orb clsH 1 : GR Int 181) = O 0 := rfl
  have o2 : (orb clsH 2 : GR Int 181) = O 1 := rfl
  have o3 : (orb clsH 3 : GR Int 181) = O 2 := rfl
  have o4 : (orb clsH 4 : GR Int 181) = O 3 := rfl
  have r0 : repH 0 = 0 := by decide
  have r1 : repH 1 = 1 := by decide
  have r2 : repH 2 = 2 := by decide
  have r3 : repH 3 = 4 := by decide
  have r4 : repH 4 = 8 := by decide
  simp only [rsum_succ, rsum_zero, o0, o1, o2, o3, o4, r0, r1, r2, r3, r4] at hz
  simp only [add_val, zero_val, C_mul_val, sub_val, T_val] at hz
  simp only [add_val, C_mul_val, T_val, emb_val]
  rw [hz]; grind

/-- `(a + b T)ⁿ = aⁿ + c T`. -/
theorem pow_CT (a b : Int) : ∀ n : Nat, ∃ c : Int, (C a + C b * T : GR Int 181) ^ n = C (a ^ n) + C c * T
  | 0 => ⟨0, by rw [pow_zero', Semiring.pow_zero, C_one, C_zero]; grind⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := pow_CT a b n
    refine ⟨a ^ n * b + c * a + 181 * c * b, ?_⟩
    rw [pow_succ', hc, Semiring.pow_succ]
    have e : (C (a ^ n) + C c * T) * (C a + C b * T : GR Int 181) =
        C (a ^ n) * (C a + C b * T) + C c * (T * (C a + C b * T)) := by grind
    have ha : aug (C a + C b * T : GR Int 181) = a + b * 181 := by
      rw [aug_add, aug_C, aug_C_mul, aug_T]
    rw [e]; ext z
    simp only [add_val, C_mul_val, T_mul_val, ha, C_val, T_val]
    by_cases hz : z = 0
    · subst hz; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]; grind
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz), ite_eq_right_of_eq_false _ _ (eq_false hz)]; grind

/-- `(c T + emb α)(c T + emb β) = emb (α β) + K T`. -/
theorem sq_form (c : Int) (α β : OM) : (C c * T + emb α) * (C c * T + emb β) =
    emb (α * β) + C (c * c * 181 + c * aug (emb β) + c * aug (emb α) + dk α β) * T := by
  have e : (C c * T + emb α) * (C c * T + emb β) =
      C c * (C c * (T * T)) + C c * (T * emb β) + C c * (T * emb α) + emb α * emb β := by grind
  rw [e, emb_mul]; ext z
  simp only [add_val, C_mul_val, T_mul_val, T_val, aug_T]; grind

/-! ### The norm `Z` of `Y` to the fixed field of `H` -/

section Norm

variable (Y : GR Int 181)

/-- The conjugate `Y^(34^i)`. -/
def Yc (i : Nat) : GR Int 181 := pull ((34 : Fin 181) ^ i) Y

/-- `Z = Π_{i < 45} Y^(34^i)`. -/
def Z : GR Int 181 := prodN 45 (Yc Y)

theorem Z_fix : pull 34 (Z Y) = Z Y := by
  have h1 : pull 34 (Z Y) = prodN 44 (fun i => Yc Y (i + 1)) * Yc Y 45 := by
    show pull 34 (prodN 45 (Yc Y)) = _
    rw [pull_prodN 34 16 (by decide)]
    have e : ∀ i, pull 34 (Yc Y i) = Yc Y (i + 1) := fun i => by
      show pull 34 (pull ((34 : Fin 181) ^ i) Y) = pull ((34 : Fin 181) ^ (i + 1)) Y
      rw [pull_pull, Semiring.pow_succ]
    simp only [e]; rfl
  have h3 : Yc Y 45 = Yc Y 0 := by
    show pull ((34 : Fin 181) ^ 45) Y = pull ((34 : Fin 181) ^ 0) Y
    rw [show (34 : Fin 181) ^ 45 = 34 ^ 0 by decide]
  rw [h1, h3, mul_comm']
  exact (prodN_shift 44 (Yc Y)).symm

variable (hY : Y * rev Y = C 215 + C 3266 * T)
include hY

theorem Z_norm : Z Y * rev (Z Y) = (C 215 + C 3266 * T : GR Int 181) ^ 45 := by
  show prodN 45 (Yc Y) * pull (-1) (prodN 45 (Yc Y)) = _
  rw [pull_prodN (-1) (-1) neg_one_sq, prodN_mul, ← prodN_const]
  apply congrArg (prodN 45); funext i
  have hi := pow_inv 34 16 (by decide) i
  show pull ((34 : Fin 181) ^ i) Y * pull (-1) (pull ((34 : Fin 181) ^ i) Y) = _
  rw [pull_pull, show (34 : Fin 181) ^ i * -1 = -1 * 34 ^ i by grind, ← pull_pull,
    ← pull_mul _ _ hi, hY, pull_add, pull_mul _ _ hi, pull_C _ _ hi, pull_C _ _ hi, pull_T]

/-- `α ᾱ = 215⁴⁵` for `Z = c T + emb α`. -/
theorem norm_alpha (c : Int) (α : OM) (hZ : Z Y = C c * T + emb α) :
    α * OM.conj α = ((q5 * q43 : Int) : OM) := by
  have hr : rev (Z Y) = C c * T + emb (OM.conj α) := by
    rw [hZ, rev_add, rev_C_mul, emb_rev, show rev (T : GR Int 181) = T from rfl]
  have h1 := Z_norm Y hY
  rw [hr, hZ, sq_form] at h1
  obtain ⟨c', hc'⟩ := pow_CT 215 3266 45
  rw [hc', CT_eq] at h1
  rw [emb_inj _ _ _ _ h1, show (215 : Int) ^ 45 = q5 * q43 by unfold q5 q43; decide]

end Norm

/-! ### The primes 5 and 43 -/

/-- The coefficients of an embedding, as a function of `k < 4`. -/
def lk (L : Emb) : Nat → Int
  | 0 => L.l0
  | 1 => L.l1
  | 2 => L.l2
  | _ => L.l3

/-- `1` if `Y e_j ≡ 0`, where `e_j = e^(2^j)`, and `0` otherwise. -/
def kap (p : Nat) [NeZero p] (e : GR (Fin p) 181) (Y : GR Int 181) (j : Nat) : Nat :=
  if map (red p) Y * pull ((2 : Fin 181) ^ j) e = 0 then 1 else 0

theorem kap_le {p : Nat} [NeZero p] (e : GR (Fin p) 181) (Y : GR Int 181) (j : Nat) :
    kap p e Y j ≤ 1 := by
  unfold kap; split <;> omega

theorem kap_per {p : Nat} [NeZero p] (e : GR (Fin p) 181) (P0 : Nat)
    (hper : pull ((2 : Fin 181) ^ P0) e = e) (Y : GR Int 181) (j : Nat) :
    kap p e Y (j + P0) = kap p e Y j := by
  have : pull ((2 : Fin 181) ^ (j + P0)) e = pull ((2 : Fin 181) ^ j) e := by
    calc pull ((2 : Fin 181) ^ (j + P0)) e = pull ((2 : Fin 181) ^ P0 * 2 ^ j) e := by
          rw [Semiring.pow_add]; congr 1; grind
      _ = pull ((2 : Fin 181) ^ j) (pull ((2 : Fin 181) ^ P0) e) := (pull_pull _ _ _).symm
      _ = pull ((2 : Fin 181) ^ j) e := by rw [hper]
  unfold kap; rw [this]

/-- If `e` cuts out a field and `V V̄ = c T`, then `V e^(2^j) = 0` or `V e^(h 2^j) = 0`, where
`ē = e^h`. -/
theorem split_field {p : Nat} [NeZero p] (e : GR (Fin p) 181) (he : e * e = e) (haug : aug e = 0)
    (h : Fin 181) (hconj : pull (-1) e = pull h e)
    (dom : ∀ u w : GR (Fin p) 181, u * e = u → w * e = w → u * w = 0 → u = 0 ∨ w = 0)
    (V : GR (Fin p) 181) (c : Fin p) (hV : V * pull (-1) V = C c * T) (j : Nat) :
    V * pull ((2 : Fin 181) ^ j) e = 0 ∨ V * pull (h * 2 ^ j) e = 0 := by
  have hs : (91 : Fin 181) ^ j * 2 ^ j = 1 := pow_inv 2 91 (by decide) j
  have hs' : (2 : Fin 181) ^ j * 91 ^ j = 1 := pow_inv 91 2 (by decide) j
  have hback : pull ((2 : Fin 181) ^ j) (pull ((91 : Fin 181) ^ j) V) = V := by
    rw [pull_pull, hs, pull_id]
  have hu : pull ((91 : Fin 181) ^ j) V * pull (-1) (pull ((91 : Fin 181) ^ j) V) = C c * T := by
    rw [pull_pull, show (91 : Fin 181) ^ j * -1 = -1 * 91 ^ j by grind, ← pull_pull,
      ← pull_mul _ _ hs', hV, pull_mul _ _ hs', pull_C _ _ hs', pull_T]
  have hTe : (T : GR (Fin p) 181) * e = 0 := by ext z; rw [T_mul_val, haug, zero_val]
  have h0 : pull ((91 : Fin 181) ^ j) V * e * (pull (-1) (pull ((91 : Fin 181) ^ j) V) * e) = 0 := by
    calc _ = pull ((91 : Fin 181) ^ j) V * pull (-1) (pull ((91 : Fin 181) ^ j) V) * (e * e) := by
          grind
      _ = C c * (T * e) := by rw [hu, he]; grind
      _ = 0 := by rw [hTe]; grind
  rcases dom _ _ (by rw [mul_assoc', he]) (by rw [mul_assoc', he]) h0 with h1 | h1
  · left
    have := congrArg (pull ((2 : Fin 181) ^ j)) h1
    rwa [pull_mul _ _ hs, hback, pull_zero] at this
  · right
    have h2 := congrArg (pull (-1)) h1
    rw [pull_mul _ _ neg_one_sq, pull_pull (-1) (-1) (pull ((91 : Fin 181) ^ j) V), neg_one_sq,
      pull_id, hconj, pull_zero] at h2
    have := congrArg (pull ((2 : Fin 181) ^ j)) h2
    rwa [pull_mul _ _ hs, hback, pull_pull, pull_zero] at this

theorem kap_split {p : Nat} [NeZero p] (e : GR (Fin p) 181) (he : e * e = e) (haug : aug e = 0)
    (d : Nat) (hconj : pull (-1) e = pull ((2 : Fin 181) ^ d) e)
    (dom : ∀ u w : GR (Fin p) 181, u * e = u → w * e = w → u * w = 0 → u = 0 ∨ w = 0)
    (Y : GR Int 181) (c : Fin p) (hY : map (red p) Y * pull (-1) (map (red p) Y) = C c * T)
    (j : Nat) : 1 ≤ kap p e Y j + kap p e Y (j + d) := by
  rcases split_field e he haug _ hconj dom _ c hY j with h | h
  · have : kap p e Y j = 1 := by unfold kap; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    omega
  · have hc : map (red p) Y * pull ((2 : Fin 181) ^ (j + d)) e = 0 := by
      rw [show (2 : Fin 181) ^ (j + d) = 2 ^ d * 2 ^ j by rw [Semiring.pow_add]; grind]; exact h
    have : kap p e Y (j + d) = 1 := by unfold kap; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    omega

theorem sumTo_period (P : Nat) (g : Nat → Nat) (hg : ∀ i, g (i + P) = g i) :
    ∀ k, sumTo (k * P) g = k * sumTo P g := by
  have shift : ∀ k i, g (k * P + i) = g i := by
    intro k; induction k with
    | zero => intro i; rw [Nat.zero_mul, Nat.zero_add]
    | succ k ih => intro i; rw [show (k + 1) * P + i = (k * P + i) + P by grind, hg, ih]
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * P = k * P + P by grind, sumTo_append, ih,
      sumTo_congr (fun i _ => shift k i)]
    grind

/-- The valuation bound at one embedding: if `Z = c T + emb α`, then `P ^ N ∣ L(α)`, where `N`
counts the factors `Y^(34^i)` divisible by `P` on the component `E^(2^r)`. -/
theorem bound {p : Nat} [NeZero p] (P q : Int) (hq : q = P ^ 45)
    (hdvd : ∀ x : Int, red p x = 0 → P ∣ x)
    (E : GR Int 181) (e : GR (Fin p) 181) (hE : map (red p) E = e)
    (hidem : ∀ z, ((E * E).val z - E.val z) % q = 0) (haug : aug E % q = 0) (L0 : Emb)
    (h0 : ∀ z, ((O 0 * E).val z - L0.l0 * E.val z) % q = 0)
    (h1 : ∀ z, ((O 1 * E).val z - L0.l1 * E.val z) % q = 0)
    (h2 : ∀ z, ((O 2 * E).val z - L0.l2 * E.val z) % q = 0)
    (h3 : ∀ z, ((O 3 * E).val z - L0.l3 * E.val z) % q = 0)
    {z0 : Fin 181} {u0 : Int} (hunit : (E.val z0 * u0 - 1) % q = 0)
    (Y : GR Int 181) (c : Int) (α : OM) (hZ : Z Y = C c * T + emb α)
    (r : Nat) (hr : r < 4) (L : Emb) (hL : ∀ k, k < 4 → lk L k = lk L0 ((k + r) % 4))
    (N : Nat) (hN : sumTo 45 (fun i => kap p e Y (r + 4 * i)) = N) (hN45 : N ≤ 45) :
    P ^ N ∣ L.ev α := by
  have hs : (91 : Fin 181) ^ r * 2 ^ r = 1 := pow_inv 2 91 (by decide) r
  have hs' : (2 : Fin 181) ^ r * 91 ^ r = 1 := pow_inv 91 2 (by decide) r
  have hPq : P ^ N ∣ q := ⟨P ^ (45 - N), by rw [hq, ← Semiring.pow_add, Nat.add_sub_cancel' hN45]⟩
  -- The component `F = E^(2^r)`.
  have base : ∀ j, j < 4 → AllDvd q (O j * E - C (lk L0 j) * E) := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact AllDvd.of_emod (fun z => by rw [sub_val, C_mul_val]; exact h0 z)
    · exact AllDvd.of_emod (fun z => by rw [sub_val, C_mul_val]; exact h1 z)
    · exact AllDvd.of_emod (fun z => by rw [sub_val, C_mul_val]; exact h2 z)
    · exact AllDvd.of_emod (fun z => by rw [sub_val, C_mul_val]; exact h3 z)
  have hO : ∀ k, k < 4 → AllDvd q (O k * pull ((2 : Fin 181) ^ r) E -
      C (lk L k) * pull ((2 : Fin 181) ^ r) E) := by
    intro k hk
    rw [hL k hk, ← O_pull r hr k hk,
      ← pull_C ((2 : Fin 181) ^ r) _ hs (lk L0 ((k + r) % 4)), ← pull_mul _ _ hs,
      ← pull_mul _ _ hs, ← pull_sub]
    exact (base _ (Nat.mod_lt _ (by decide))).pull _
  have hidem' : AllDvd q (pull ((2 : Fin 181) ^ r) E * pull ((2 : Fin 181) ^ r) E -
      pull ((2 : Fin 181) ^ r) E) := by
    rw [← pull_mul _ _ hs, ← pull_sub]
    exact (AllDvd.of_emod (fun z => by rw [sub_val]; exact hidem z)).pull _
  have haug' : q ∣ aug (pull ((2 : Fin 181) ^ r) E) := by
    rw [aug_pull _ _ hs]; exact Int.dvd_of_emod_eq_zero haug
  have hunit' : q ∣ (pull ((2 : Fin 181) ^ r) E).val ((91 : Fin 181) ^ r * z0) * u0 - 1 := by
    rw [pull_val, show (2 : Fin 181) ^ r * (91 ^ r * z0) = z0 by grind]
    exact Int.dvd_of_emod_eq_zero hunit
  -- `Z F⁴⁵ = Π_i (Y F^(34^-i))^(34^i)`, and each factor is divisible by `P` if `κ = 1`.
  have hprod : AllDvd (P ^ N) (Z Y * pull ((2 : Fin 181) ^ r) E ^ 45) := by
    rw [← hN]
    show AllDvd _ (prodN 45 (Yc Y) * _)
    rw [prodN_mul_pow]
    have e' : (fun i => Yc Y i * pull ((2 : Fin 181) ^ r) E) =
        fun i => pull ((34 : Fin 181) ^ i) (Y * pull ((2 : Fin 181) ^ (r + 4 * i)) E) := by
      funext i
      rw [pull_mul _ _ (pow_inv 34 16 (by decide) i), pull_pull, two_pow_34 r i]; rfl
    rw [e']
    apply prodN_dvd; intro i _
    apply AllDvd.pull
    unfold kap
    split
    · rename_i hk
      intro z
      rw [Semiring.pow_succ, Semiring.pow_zero, Int.one_mul]
      apply hdvd
      have hm : map (red p) (Y * pull ((2 : Fin 181) ^ (r + 4 * i)) E) = 0 := by
        rw [map_red_mul, show map (red p) (pull ((2 : Fin 181) ^ (r + 4 * i)) E) =
          pull ((2 : Fin 181) ^ (r + 4 * i)) (map (red p) E) from rfl, hE, hk]
      have := congrArg (fun u : GR (Fin p) 181 => u.val z) hm
      simpa only [map_val, zero_val] using this
    · intro z; rw [Semiring.pow_zero]; exact Int.one_dvd _
  -- `Z F ≡ L(α) F`, `Z F⁴⁵ ≡ Z F`, and `F` has a unit coefficient.
  generalize pull ((2 : Fin 181) ^ r) E = F at hO hidem' haug' hunit' hprod
  have hZF : AllDvd q (Z Y * F - C (L.ev α) * F) := by
    rw [hZ]; intro z
    have e' : (C c * T + emb α) * F = C c * (T * F) + C α.v0 * (O 0 * F) +
        C α.v1 * (O 1 * F) + C α.v2 * (O 2 * F) + C α.v3 * (O 3 * F) := by unfold emb; grind
    obtain ⟨t, ht⟩ := haug'
    obtain ⟨t0, ht0⟩ := hO 0 (by decide) z
    obtain ⟨t1, ht1⟩ := hO 1 (by decide) z
    obtain ⟨t2, ht2⟩ := hO 2 (by decide) z
    obtain ⟨t3, ht3⟩ := hO 3 (by decide) z
    have l0 : lk L 0 = L.l0 := rfl
    have l1 : lk L 1 = L.l1 := rfl
    have l2 : lk L 2 = L.l2 := rfl
    have l3 : lk L 3 = L.l3 := rfl
    simp only [sub_val, C_mul_val, l0, l1, l2, l3] at ht0 ht1 ht2 ht3
    rw [sub_val, e']
    simp only [add_val, C_mul_val, T_mul_val]
    refine ⟨c * t + α.v0 * t0 + α.v1 * t1 + α.v2 * t2 + α.v3 * t3, ?_⟩
    unfold Emb.ev; grind
  have hpow : AllDvd q (Z Y * F ^ 45 - Z Y * F) := by
    have e' : Z Y * F ^ 45 - Z Y * F = Z Y * (F ^ 45 - F) := by grind
    rw [e']; exact (idem_pow hidem' 44).mul_left _
  have hC : AllDvd (P ^ N) (C (L.ev α) * F) := by
    have e' : C (L.ev α) * F =
        Z Y * F ^ 45 - (Z Y * F ^ 45 - Z Y * F) - (Z Y * F - C (L.ev α) * F) := by grind
    rw [e']
    exact (hprod.sub (hpow.trans hPq)).sub (hZF.trans hPq)
  have hw := hC ((91 : Fin 181) ^ r * z0)
  rw [C_mul_val] at hw
  obtain ⟨s1, hs1⟩ := hw
  obtain ⟨s2, hs2⟩ := Int.dvd_trans hPq hunit'
  exact ⟨s1 * u0 - L.ev α * s2, by grind⟩

/-! ### The data at 5 and 43 -/

theorem phi_lk : ∀ r, r < 4 → ∀ k, k < 4 → lk (phi r) k = lk phi0 ((k + r) % 4) := by
  decide +kernel

theorem psi_lk : ∀ r, r < 4 → ∀ k, k < 4 → lk (psi r) k = lk psi0 ((k + r) % 4) := by
  decide +kernel

theorem dvd5 (x : Int) (h : red 5 x = 0) : (5 : Int) ∣ x := by
  have := (red_eq_iff 5 x 0).mp (h.trans (red_zero 5).symm); omega

theorem dvd43 (x : Int) (h : red 43 x = 0) : (43 : Int) ∣ x := by
  have := (red_eq_iff 43 x 0).mp (h.trans (red_zero 43).symm); omega

theorem per5 : pull ((2 : Fin 181) ^ 12) e5 = e5 := by
  rw [show (2 : Fin 181) ^ 12 = 114 by decide]; exact e5_per

theorem per43 : pull ((2 : Fin 181) ^ 20) e43 = e43 := by
  rw [show (2 : Fin 181) ^ 20 = 43 by decide]; exact e43_per

theorem conj5 : pull (-1) e5 = pull ((2 : Fin 181) ^ 6) e5 := by
  rw [show (2 : Fin 181) ^ 6 = 64 by decide]; exact e5_conj

theorem conj43 : pull (-1) e43 = pull ((2 : Fin 181) ^ 10) e43 := by
  rw [show (2 : Fin 181) ^ 10 = 119 by decide]; exact e43_conj

section Counts

variable (Y : GR Int 181)

/-- `a_r = κ(r) + κ(r + 4) + κ(r + 8)` for the components of `e₅`. -/
def a5 (r : Nat) : Nat := kap 5 e5 Y r + kap 5 e5 Y (r + 4) + kap 5 e5 Y (r + 8)

/-- `b_r = κ(r) + κ(r + 4) + ⋯ + κ(r + 16)` for the components of `e₄₃`. -/
def b43 (r : Nat) : Nat := kap 43 e43 Y r + kap 43 e43 Y (r + 4) + kap 43 e43 Y (r + 8) +
  kap 43 e43 Y (r + 12) + kap 43 e43 Y (r + 16)

theorem count5 (r : Nat) : sumTo 45 (fun i => kap 5 e5 Y (r + 4 * i)) = 15 * a5 Y r := by
  have hg : ∀ i, kap 5 e5 Y (r + 4 * (i + 3)) = kap 5 e5 Y (r + 4 * i) := fun i => by
    rw [show r + 4 * (i + 3) = r + 4 * i + 12 by omega]; exact kap_per e5 12 per5 Y _
  rw [show (45 : Nat) = 15 * 3 from rfl, sumTo_period 3 (fun i => kap 5 e5 Y (r + 4 * i)) hg]
  simp only [sumTo_succ, sumTo_zero, a5, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]

theorem count43 (r : Nat) : sumTo 45 (fun i => kap 43 e43 Y (r + 4 * i)) = 9 * b43 Y r := by
  have hg : ∀ i, kap 43 e43 Y (r + 4 * (i + 5)) = kap 43 e43 Y (r + 4 * i) := fun i => by
    rw [show r + 4 * (i + 5) = r + 4 * i + 20 by omega]; exact kap_per e43 20 per43 Y _
  rw [show (45 : Nat) = 9 * 5 from rfl, sumTo_period 5 (fun i => kap 43 e43 Y (r + 4 * i)) hg]
  simp only [sumTo_succ, sumTo_zero, b43, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]

variable (hY : Y * rev Y = C 215 + C 3266 * T)
include hY

theorem norm5 : map (red 5) Y * pull (-1) (map (red 5) Y) = C 1 * T := by
  rw [show pull (-1) (map (red 5) Y) = map (red 5) (rev Y) from rfl, ← map_red_mul, hY]
  ext z; simp only [map_val, add_val, C_mul_val, C_val, T_val]; split <;> decide

theorem norm43 : map (red 43) Y * pull (-1) (map (red 43) Y) = C 41 * T := by
  rw [show pull (-1) (map (red 43) Y) = map (red 43) (rev Y) from rfl, ← map_red_mul, hY]
  ext z; simp only [map_val, add_val, C_mul_val, C_val, T_val]; split <;> decide

theorem a5_pairs : 3 ≤ a5 Y 0 + a5 Y 2 ∧ 3 ≤ a5 Y 1 + a5 Y 3 := by
  have s := kap_split e5 e5_idem e5_aug 6 conj5 dom5 Y 1 (norm5 Y hY)
  have hp := kap_per e5 12 per5 Y
  have s0 : 1 ≤ kap 5 e5 Y 0 + kap 5 e5 Y 6 := s 0
  have s4 : 1 ≤ kap 5 e5 Y 4 + kap 5 e5 Y 10 := s 4
  have s8 : 1 ≤ kap 5 e5 Y 8 + kap 5 e5 Y 14 := s 8
  have s1 : 1 ≤ kap 5 e5 Y 1 + kap 5 e5 Y 7 := s 1
  have s5 : 1 ≤ kap 5 e5 Y 5 + kap 5 e5 Y 11 := s 5
  have s9 : 1 ≤ kap 5 e5 Y 9 + kap 5 e5 Y 15 := s 9
  have p2 : kap 5 e5 Y 14 = kap 5 e5 Y 2 := hp 2
  have p3 : kap 5 e5 Y 15 = kap 5 e5 Y 3 := hp 3
  simp only [a5, Nat.reduceAdd]; constructor <;> omega

theorem b43_pairs : 5 ≤ b43 Y 0 + b43 Y 2 ∧ 5 ≤ b43 Y 1 + b43 Y 3 := by
  have s := kap_split e43 e43_idem e43_aug 10 conj43 dom43 Y 41 (norm43 Y hY)
  have hp := kap_per e43 20 per43 Y
  have s0 : 1 ≤ kap 43 e43 Y 0 + kap 43 e43 Y 10 := s 0
  have s4 : 1 ≤ kap 43 e43 Y 4 + kap 43 e43 Y 14 := s 4
  have s8 : 1 ≤ kap 43 e43 Y 8 + kap 43 e43 Y 18 := s 8
  have s12 : 1 ≤ kap 43 e43 Y 12 + kap 43 e43 Y 22 := s 12
  have s16 : 1 ≤ kap 43 e43 Y 16 + kap 43 e43 Y 26 := s 16
  have s1 : 1 ≤ kap 43 e43 Y 1 + kap 43 e43 Y 11 := s 1
  have s5 : 1 ≤ kap 43 e43 Y 5 + kap 43 e43 Y 15 := s 5
  have s9 : 1 ≤ kap 43 e43 Y 9 + kap 43 e43 Y 19 := s 9
  have s13 : 1 ≤ kap 43 e43 Y 13 + kap 43 e43 Y 23 := s 13
  have s17 : 1 ≤ kap 43 e43 Y 17 + kap 43 e43 Y 27 := s 17
  have p2 : kap 43 e43 Y 22 = kap 43 e43 Y 2 := hp 2
  have p6 : kap 43 e43 Y 26 = kap 43 e43 Y 6 := hp 6
  have p3 : kap 43 e43 Y 23 = kap 43 e43 Y 3 := hp 3
  have p7 : kap 43 e43 Y 27 = kap 43 e43 Y 7 := hp 7
  simp only [b43, Nat.reduceAdd]; constructor <;> omega

/-- No `Y ∈ ℤ[ℤ/181]` has `Y Ȳ = 215 + 3266 T`. -/
theorem no_Y : False := by
  obtain ⟨c, α, hZ⟩ := expand (Z Y) (Z_fix Y)
  have b5 : ∀ r, r < 4 → (5 : Int) ^ (15 * a5 Y r) ∣ (phi r).ev α := fun r hr =>
    bound 5 q5 rfl dvd5 E5 e5 E5_red E5_idem E5_aug phi0 E5_O0 E5_O1 E5_O2 E5_O3 E5_unit Y c α
      hZ r hr (phi r) (phi_lk r hr) _ (count5 Y r)
      (by have := kap_le e5 Y r; have := kap_le e5 Y (r + 4); have := kap_le e5 Y (r + 8)
          simp only [a5]; omega)
  have b43' : ∀ r, r < 4 → (43 : Int) ^ (9 * b43 Y r) ∣ (psi r).ev α := fun r hr =>
    bound 43 q43 rfl dvd43 E43 e43 E43_red E43_idem E43_aug psi0 E43_O0 E43_O1 E43_O2 E43_O3
      E43_unit Y c α hZ r hr (psi r) (psi_lk r hr) _ (count43 Y r)
      (by have := kap_le e43 Y r; have := kap_le e43 Y (r + 4); have := kap_le e43 Y (r + 8)
          have := kap_le e43 Y (r + 12); have := kap_le e43 Y (r + 16)
          simp only [b43]; omega)
  have la : ∀ r, a5 Y r ≤ 3 := fun r => by
    have := kap_le e5 Y r; have := kap_le e5 Y (r + 4); have := kap_le e5 Y (r + 8)
    simp only [a5]; omega
  have lb : ∀ r, b43 Y r ≤ 5 := fun r => by
    have := kap_le e43 Y r; have := kap_le e43 Y (r + 4); have := kap_le e43 Y (r + 8)
    have := kap_le e43 Y (r + 12); have := kap_le e43 Y (r + 16)
    simp only [b43]; omega
  obtain ⟨pa, pa'⟩ := a5_pairs Y hY
  obtain ⟨pb, pb'⟩ := b43_pairs Y hY
  exact om_contra α (a5 Y 0) (a5 Y 1) (a5 Y 2) (a5 Y 3) (b43 Y 0) (b43 Y 1) (b43 Y 2) (b43 Y 3)
    (norm_alpha Y hY c α hZ) (b5 0 (by decide)) (b5 1 (by decide)) (b5 2 (by decide))
    (b5 3 (by decide)) (b43' 0 (by decide)) (b43' 1 (by decide)) (b43' 2 (by decide))
    (b43' 3 (by decide)) (la 0) (la 1) pa pa' (lb 0) (lb 1) pb pb'

end Counts

/-! ### The image of `D` in `ℤ/181` -/

theorem rsum_natCast (n : Nat) (f : Nat → Nat) :
    rsum n (fun i => (f i : Int)) = (sumTo n f : Int) :=
  (rsum_map (fun k : Nat => (k : Int)) rfl (fun a b => Int.natCast_add a b) n f).symm

section DS

variable (D : Nat → Bool)

/-- The image of `D` in ℤ/181. -/
def bZ : GR Int 181 := ⟨fun z => (img 19 181 D z.val : Int)⟩

/-- `b = T + 2Y`. -/
def Yb : GR Int 181 := ⟨fun z => ((bZ D).val z - 1) / 2⟩

variable (hD : IsCyclicDifferenceSet 3439 1719 859 D)
include hD

theorem corr_bZ : bZ D * rev (bZ D) = ⟨fun z => if z = 0 then 17181 else 16321⟩ := by
  ext z
  rw [mul_val]
  have key : ∀ i : Fin 181, (bZ D).val i * (rev (bZ D)).val (z - i) =
      ((img 19 181 D i.val * img 19 181 D ((i.val + (181 - z.val) % 181) % 181) : Nat) : Int) := by
    intro i
    show (img 19 181 D i.val : Int) * (img 19 181 D ((-1) * (z - i)).val : Int) = _
    rw [Int.natCast_mul, show (-1 : Fin 181) * (z - i) = i - z by grind, Fin.val_sub]
    congr 3; have := z.isLt; omega
  rw [fsum_congr key]
  unfold fsum
  rw [show rsum 181 (fun i => ((img 19 181 D (Fin.ofNat 181 i).val *
      img 19 181 D (((Fin.ofNat 181 i).val + (181 - z.val) % 181) % 181) : Nat) : Int)) =
      ((sumTo 181 (fun y => img 19 181 D y * img 19 181 D ((y + (181 - z.val) % 181) % 181)) :
        Nat) : Int) by
    rw [← rsum_natCast]; apply rsum_congr; intro i hi; rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi]]
  rw [img_corr_value (w := 181) (m := 19) (by decide) (by decide) hD _ (Nat.mod_lt _ (by decide))]
  show _ = if z = 0 then (17181 : Int) else 16321
  by_cases hz : z = 0
  · subst hz; rfl
  · have : (181 - z.val) % 181 ≠ 0 := by
      have := z.isLt; have : z.val ≠ 0 := fun h => hz (Fin.ext h); omega
    simp [hz, this]

theorem aug_bZ : aug (bZ D) = 1719 := by
  have h := img_sum (w := 181) (m := 19) hD
  unfold aug fsum
  rw [show rsum 181 (fun i => (bZ D).val (Fin.ofNat 181 i)) =
      ((sumTo 181 (img 19 181 D) : Nat) : Int) by
    rw [← rsum_natCast]; apply rsum_congr; intro i hi
    show ((img 19 181 D (Fin.ofNat 181 i).val : Nat) : Int) = _
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi]]
  omega

/-- **Step 1.** Modulo 2, every coefficient of `b` is odd. -/
theorem two_odd (z : Fin 181) : (bZ D).val z % 2 = 1 := by
  have hGG : map (red 2) (bZ D) * rev (map (red 2) (bZ D)) = T := by
    rw [show rev (map (red 2) (bZ D)) = map (red 2) (rev (bZ D)) from rfl, ← map_red_mul,
      corr_bZ D hD]; ext z; simp only [map_val, T_val]; split <;> decide
  generalize hG : map (red 2) (bZ D) = G at hGG
  have e2_aug : aug e2 = 0 := by decide +kernel
  have e2_rev : rev e2 = e2 := by decide +kernel
  have hTe : (T : GR (Fin 2) 181) * e2 = 0 := by ext z; rw [T_mul_val, e2_aug, zero_val]
  have huw : G * e2 * (rev G * e2) = 0 := by
    calc G * e2 * (rev G * e2) = G * rev G * (e2 * e2) := by grind
      _ = 0 := by rw [hGG, e2_idem, hTe]
  have h0 : G * e2 = 0 := by
    rcases dom2 _ _ (by rw [mul_assoc', e2_idem]) (by rw [mul_assoc', e2_idem]) huw with h | h
    · exact h
    · apply rev_inj; rw [rev_mul, e2_rev]; exact h
  have hGT : G = G * T := by rw [e2_eq] at h0; grind
  have hz := congrArg (fun u : GR (Fin 2) 181 => u.val z) hGT
  simp only [mul_T_val] at hz
  rw [← hG, aug_map, aug_bZ D hD] at hz
  simp only [map_val] at hz
  have := (red_eq_iff 2 _ _).mp hz
  omega

theorem b_eq : bZ D = T + C 2 * Yb D := by
  ext z; rw [add_val, C_mul_val, T_val]
  show (bZ D).val z = 1 + 2 * (((bZ D).val z - 1) / 2)
  have := two_odd D hD z; omega

theorem aug_Y : aug (Yb D) = 769 := by
  have h := aug_bZ D hD
  rw [b_eq D hD, aug_add, aug_C_mul, aug_T] at h; omega

/-- `Y Ȳ = 215 + 3266 T`. -/
theorem Y_norm : Yb D * rev (Yb D) = C 215 + C 3266 * T := by
  have hb := b_eq D hD
  have hr : rev (bZ D) = T + C 2 * rev (Yb D) := by
    rw [hb, rev_add, rev_C_mul, show rev (T : GR Int 181) = T from rfl]
  have e : bZ D * rev (bZ D) = T * T + C 2 * (T * rev (Yb D)) + C 2 * (Yb D * T) +
      C 2 * (C 2 * (Yb D * rev (Yb D))) := by
    rw [hr]; conv => lhs; rw [hb]
    grind
  rw [corr_bZ D hD] at e
  ext z
  have ez := congrArg (fun u : GR Int 181 => u.val z) e
  simp only [add_val, C_mul_val, T_mul_val, mul_T_val, aug_T, aug_rev, aug_Y D hD] at ez
  simp only [add_val, C_mul_val, C_val, T_val]
  by_cases hz : z = 0
  · subst hz; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at ez ⊢; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at ez ⊢; omega

/-- **Theorem.** No cyclic (3439, 1719, 859) difference set exists. -/
theorem main : False := no_Y (Yb D) (Y_norm D hD)

end DS

theorem no_cyclic_difference_set : ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 3439 1719 859 D :=
  fun ⟨D, hD⟩ => main D hD

end V3439

end CyclicHadamard
