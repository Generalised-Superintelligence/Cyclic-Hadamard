import CyclicHadamard.GroupRing

/-!
# Data for v = 8591

Explicit elements of group rings of ℤ/11 and ℤ/121 over `Fin 2`, `Fin 179` and `Int`, and the
identities among them that the proof uses, each checked by the kernel.

* `ε₁, ε₂ ∈ F₁₇₉[ℤ/11]` are the idempotents of the two factors of degree 5 of `x¹¹ - 1`
  (179 has order 5 modulo 11), exchanged by `x ↦ x⁻¹`.
* `e₁ = ι ε₁ ∈ F₁₇₉[ℤ/121]`, where `ι` sends `x` to `x¹¹`. Since 179 has order 55 modulo 121,
  `e₁ F₁₇₉[ℤ/121]` is a field with 179⁵⁵ elements (`dom179`).
* `e' = 1 + ι(T) ∈ F₂[ℤ/121]` and `e₀ = 1 + T ∈ F₂[ℤ/11]`; 2 has order 110 modulo 121 and 10
  modulo 11, so `e' F₂[ℤ/121]` and `e₀ F₂[ℤ/11]` are fields (`dom2`, `dom2'`).
* `π = 13 + 5 Σ_{q ∈ Q} x^q ∈ ℤ[ℤ/11]`, `Q` the squares modulo 11, satisfies
  `π π̄ = 179 + 115 T`, so `|χ(π)|² = 179` for every nontrivial character `χ`, and `π ε₁ ≡ 0`
  modulo 179.
-/

namespace CyclicHadamard

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

namespace V8591

open GR

set_option linter.unusedSectionVars false

/-! ### Reduction modulo `p`, cosets of `11ℤ/121`, and the map `x ↦ x¹¹` -/

section Generic

variable {R : Type} [CommRing R]

/-- Reduction modulo `p`. -/
def red (p : Nat) [NeZero p] (a : Int) : Fin p := (a : Fin p)

theorem red_zero (p : Nat) [NeZero p] : red p 0 = 0 := Ring.intCast_zero
theorem red_add (p : Nat) [NeZero p] (a b : Int) : red p (a + b) = red p a + red p b :=
  Ring.intCast_add a b
theorem red_mul (p : Nat) [NeZero p] (a b : Int) : red p (a * b) = red p a * red p b :=
  Ring.intCast_mul a b

theorem red_eq_iff (p : Nat) [NeZero p] [IsCharP (Fin p) p] (a b : Int) :
    red p a = red p b ↔ a % p = b % p := IsCharP.intCast_ext_iff p

theorem map_red_mul (p : Nat) [NeZero p] {m : Nat} [NeZero m] (u w : GR Int m) :
    map (red p) (u * w) = map (red p) u * map (red p) w :=
  map_mul (red p) (red_zero p) (red_add p) (red_mul p) u w

/-- `ι y`: the element `x ↦ x¹¹` sends `y ∈ R[ℤ/11]` to, in `R[ℤ/121]`. -/
def iota (y : GR R 11) : GR R 121 :=
  ⟨fun z => if z.val % 11 = 0 then y.val (Fin.ofNat 11 (z.val / 11)) else 0⟩

/-- The restriction of `u ∈ R[ℤ/121]` to the coset `r + 11ℤ/121`, read as an element of
`R[ℤ/11]`. -/
def cosOf (u : GR R 121) (r : Nat) : GR R 11 := ⟨fun j => u.val (Fin.ofNat 121 (r + 11 * j.val))⟩

theorem iota_val_mul (y : GR R 11) (l : Nat) (hl : l < 11) :
    (iota y).val (Fin.ofNat 121 (0 + 11 * l)) = y.val (Fin.ofNat 11 l) := by
  have h1 : (Fin.ofNat 121 (0 + 11 * l)).val = 11 * l := by simp only [Fin.val_ofNat]; omega
  have h2 : 11 * l % 11 = 0 := by omega
  have h3 : 11 * l / 11 = l := by omega
  show (if (Fin.ofNat 121 (0 + 11 * l)).val % 11 = 0 then
    y.val (Fin.ofNat 11 ((Fin.ofNat 121 (0 + 11 * l)).val / 11)) else 0) = _
  rw [h1, h3, ite_eq_left_of_eq_true _ _ (eq_true h2)]

theorem iota_val_off (y : GR R 11) (y0 l : Nat) (h0 : 0 < y0) (h1 : y0 < 11) (hl : l < 11) :
    (iota y).val (Fin.ofNat 121 (y0 + 11 * l)) = 0 := by
  have h1 : (Fin.ofNat 121 (y0 + 11 * l)).val = y0 + 11 * l := by simp only [Fin.val_ofNat]; omega
  have h2 : (y0 + 11 * l) % 11 ≠ 0 := by omega
  show (if (Fin.ofNat 121 (y0 + 11 * l)).val % 11 = 0 then
    y.val (Fin.ofNat 11 ((Fin.ofNat 121 (y0 + 11 * l)).val / 11)) else 0) = _
  rw [h1, ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Multiplying by `ι y` acts on each coset of `11ℤ/121` as multiplication by `y`. -/
theorem coset (u : GR R 121) (y : GR R 11) (r : Nat) (j : Fin 11) :
    (u * iota y).val (Fin.ofNat 121 (r + 11 * j.val)) = (cosOf u r * y).val j := by
  rw [mul_comm' u, mul_comm' (cosOf u r), mul_val, mul_val]
  unfold fsum
  refine (rsum_fibres 11 11 _).trans ?_
  have hz : ∀ y0, y0 < 11 → rsum 11 (fun l => (iota y).val (Fin.ofNat 121 (y0 + 11 * l)) *
      u.val (Fin.ofNat 121 (r + 11 * j.val) - Fin.ofNat 121 (y0 + 11 * l))) =
      if y0 = 0 then rsum 11 (fun l => y.val (Fin.ofNat 11 l) *
        (cosOf u r).val (j - Fin.ofNat 11 l)) else 0 := by
    intro y0 hy0
    by_cases h : y0 = 0
    · subst h; simp only [↓reduceIte]
      apply rsum_congr; intro l hl
      rw [iota_val_mul y l hl]
      congr 2
      apply Fin.ext
      simp only [Fin.val_sub, Fin.val_ofNat]
      omega
    · simp only [h, ↓reduceIte]; rw [← rsum_const_zero 11]
      apply rsum_congr; intro l hl
      rw [iota_val_off y y0 l (by omega) hy0 hl]; grind
  rw [rsum_congr hz, rsum_delta 11 0 _ (by omega)]

end Generic

/-! ### The field `e₁ F₁₇₉[ℤ/121]` -/

def eps1 : GR (Fin 179) 11 :=
  ⟨fun z => Fin.ofNat 179 ([33, 75, 169, 75, 75, 75, 169, 169, 169, 75, 169].getD z.val 0)⟩
def eps2 : GR (Fin 179) 11 :=
  ⟨fun z => Fin.ofNat 179 ([33, 169, 75, 169, 169, 169, 75, 75, 75, 169, 75].getD z.val 0)⟩
def e1 : GR (Fin 179) 121 := iota eps1
def e2 : GR (Fin 179) 121 := iota eps2

/-- `1 - ε₀`, where `ε₀ = T / 11 = 114 T` is the idempotent of the trivial character. -/
def e0 : GR (Fin 179) 11 := 1 - C 114 * T

def isSq (r : Nat) : Bool := r == 1 || r == 3 || r == 4 || r == 5 || r == 9

/-- The orbits of `z ↦ 179 z` on ℤ/121: `0`, the squares and the non-squares among the units, and
`11` times those. -/
def cls179 (z : Fin 121) : Nat :=
  if z.val = 0 then 0 else if z.val % 11 ≠ 0 then (if isSq (z.val % 11) then 1 else 2)
  else (if isSq (z.val / 11) then 3 else 4)
def rep179 (k : Nat) : Fin 121 := Fin.ofNat 121 ([0, 1, 2, 11, 22].getD k 0)
def ex179 (z : Fin 121) : Nat :=
  [0, 0, 0, 44, 6, 2, 44, 18, 6, 33, 2, 0, 50, 25, 24, 46, 12, 34, 33, 26, 8, 7, 0, 45, 50, 4, 31, 22, 24, 48, 46, 38, 12, 4, 40, 20, 39, 16, 32, 14, 8, 11, 13, 17, 1, 35, 45, 19, 1, 42, 4, 23, 31, 43, 22, 2, 30, 15, 54, 41, 52, 49, 38, 51, 18, 27, 4, 25, 40, 34, 26, 7, 39, 53, 16, 48, 32, 3, 20, 10, 14, 11, 17, 29, 13, 36, 23, 37, 1, 15, 35, 49, 51, 27, 19, 28, 1, 53, 42, 3, 10, 5, 29, 36, 37, 9, 43, 21, 28, 47, 2, 5, 30, 9, 21, 47, 54, 3, 41, 3, 52].getD z.val 0
def lam179 (k : Nat) : Fin 179 := Fin.ofNat 179 ([1, 0, 0, 69, 109].getD k 0)

theorem e1_idem : e1 * e1 = e1 := by decide +kernel
theorem e1_aug : aug e1 = 0 := by decide +kernel
theorem e1_rev : pull (-1) e1 = e2 := by decide +kernel
theorem e1_orb : ∀ k, k < 5 → orb cls179 k * e1 = C (lam179 k) * e1 := by decide +kernel
theorem cert179 : ∀ z : Fin 121, cls179 z < 5 ∧ (48 : Fin 121) ^ ex179 z * rep179 (cls179 z) = z := by
  decide +kernel

/-! ### The fields `e' F₂[ℤ/121]` and `e₀ F₂[ℤ/11]` -/

def ep : GR (Fin 2) 121 := ⟨fun z => if z.val % 11 = 0 ∧ z.val ≠ 0 then 1 else 0⟩
def cls2 (z : Fin 121) : Nat := if z.val = 0 then 0 else if z.val % 11 ≠ 0 then 1 else 2
def rep2 (k : Nat) : Fin 121 := Fin.ofNat 121 ([0, 1, 11].getD k 0)
def ex2 (z : Fin 121) : Nat :=
  [0, 0, 109, 22, 108, 36, 21, 103, 107, 44, 35, 0, 20, 9, 102, 58, 106, 61, 43, 27, 34, 15, 9, 40, 19, 72, 8, 66, 101, 93, 57, 24, 105, 2, 60, 29, 42, 68, 26, 31, 33, 87, 14, 85, 8, 80, 39, 12, 18, 96, 71, 83, 7, 4, 65, 6, 100, 49, 92, 78, 56, 1, 23, 37, 104, 45, 1, 10, 59, 62, 28, 16, 41, 73, 67, 94, 25, 3, 30, 69, 32, 88, 86, 81, 13, 97, 84, 5, 7, 50, 79, 2, 38, 46, 11, 63, 17, 74, 95, 4, 70, 89, 82, 98, 6, 51, 3, 47, 64, 75, 5, 90, 99, 52, 48, 76, 91, 53, 77, 54, 55].getD z.val 0
def lam2 (k : Nat) : Fin 2 := Fin.ofNat 2 ([1, 0, 1].getD k 0)

theorem ep_idem : ep * ep = ep := by decide +kernel
theorem ep_aug : aug ep = 0 := by decide +kernel
theorem ep_rev : pull (-1) ep = ep := by decide +kernel
theorem ep_compl : (1 : GR (Fin 2) 121) - ep = iota T := by decide +kernel
theorem ep_orb : ∀ k, k < 3 → orb cls2 k * ep = C (lam2 k) * ep := by decide +kernel
theorem cert2 : ∀ z : Fin 121, cls2 z < 3 ∧ (61 : Fin 121) ^ ex2 z * rep2 (cls2 z) = z := by
  decide +kernel

def eb : GR (Fin 2) 11 := ⟨fun z => if z.val = 0 then 0 else 1⟩
def clsb (z : Fin 11) : Nat := if z.val = 0 then 0 else 1
def repb (k : Nat) : Fin 11 := Fin.ofNat 11 k
def exb (z : Fin 11) : Nat := [0, 0, 9, 2, 8, 6, 1, 3, 7, 4, 5].getD z.val 0

theorem eb_idem : eb * eb = eb := by decide +kernel
theorem eb_eq : eb = 1 + T := by decide +kernel
theorem eb_orb : ∀ k, k < 2 → orb clsb k * eb = C 1 * eb := by decide +kernel
theorem certb : ∀ z : Fin 11, clsb z < 2 ∧ (6 : Fin 11) ^ exb z * repb (clsb z) = z := by
  decide +kernel

/-! ### The element `π` -/

def pi : GR Int 11 := ⟨fun z => [13, 5, 0, 5, 5, 5, 0, 0, 0, 5, 0].getD z.val 0⟩

theorem pi_norm : pi * pull (-1) pi = C 179 + C 115 * T := by decide +kernel
theorem pi_aug : aug pi = 38 := by decide +kernel
theorem pi_e0 : map (red 179) pi * e0 = map (red 179) pi * eps2 := by decide +kernel
theorem pi_e0' : pull (-1) (map (red 179) pi) * e0 = pull (-1) (map (red 179) pi) * eps1 := by
  decide +kernel

/-! ### The three fields -/

theorem dom179 (u w : GR (Fin 179) 121) (hu : u * e1 = u) (hw : w * e1 = w) (huw : u * w = 0) :
    u = 0 ∨ w = 0 :=
  domain_of_fix (p := 179) (by decide) (48 : Fin 121) 55 (by decide) (by decide +kernel)
    (frob (by decide) 48 (by decide +kernel) (fun a b => by grind) (by decide +kernel)) e1
    (fix_of_orbits 48 5 cls179 rep179 ex179 cert179 e1 e1_idem lam179 e1_orb 0 38
      (by decide +kernel) (by decide +kernel))
    u w hu hw huw

theorem dom2 (u w : GR (Fin 2) 121) (hu : u * ep = u) (hw : w * ep = w) (huw : u * w = 0) :
    u = 0 ∨ w = 0 :=
  domain_of_fix (p := 2) (by decide) (61 : Fin 121) 110 (by decide) (by decide +kernel)
    (frob (by decide) 61 (by decide +kernel) (fun a b => by grind) (by decide +kernel)) ep
    (fix_of_orbits 61 3 cls2 rep2 ex2 cert2 ep ep_idem lam2 ep_orb 11 1
      (by decide +kernel) (by decide +kernel))
    u w hu hw huw

theorem dom2' (u w : GR (Fin 2) 11) (hu : u * eb = u) (hw : w * eb = w) (huw : u * w = 0) :
    u = 0 ∨ w = 0 :=
  domain_of_fix (p := 2) (by decide) (6 : Fin 11) 10 (by decide) (by decide +kernel)
    (frob (by decide) 6 (by decide +kernel) (fun a b => by grind) (by decide +kernel)) eb
    (fix_of_orbits 6 2 clsb repb exb certb eb eb_idem (fun _ => 1) eb_orb 1 1
      (by decide +kernel) (by decide +kernel))
    u w hu hw huw

end V8591

end CyclicHadamard
