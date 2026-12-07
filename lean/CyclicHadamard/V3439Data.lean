import CyclicHadamard.V3439Mod

/-!
# Data for v = 3439: the group ring `ℤ[ℤ/181]`

* `clsH` sorts `ℤ/181` into `0` and the four cosets `2ᵏ H` of `H = ⟨34⟩ = ⟨16⟩`, the subgroup of
  order 45 of `(ℤ/181)ˣ`; `O k` is the indicator of `2ᵏ H`, the element whose image under a
  character of order 181 is the period `η_k`.
* `tab00_val` … `tab33_val`: `O i * O j = Σ_k m_ijk O k + d_ij T`, the multiplication table of
  `OM` with the term `d_ij (1 + O 0 + O 1 + O 2 + O 3)` folded into `T`.
* `e2 = 1 + T ∈ F₂[ℤ/181]`; 2 is a primitive root modulo 181, so `e2 F₂[ℤ/181]` is the field with
  `2¹⁸⁰` elements (`dom2`).
-/

namespace CyclicHadamard

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

namespace V3439

open GR

set_option linter.unusedSectionVars false

/-! ### Reduction modulo `p` -/

/-- Reduction modulo `p`. -/
def red (p : Nat) [NeZero p] (a : Int) : Fin p := (a : Fin p)

theorem red_zero (p : Nat) [NeZero p] : red p 0 = 0 := Ring.intCast_zero
theorem red_add (p : Nat) [NeZero p] (a b : Int) : red p (a + b) = red p a + red p b :=
  Ring.intCast_add a b
theorem red_mul (p : Nat) [NeZero p] (a b : Int) : red p (a * b) = red p a * red p b :=
  Ring.intCast_mul a b

theorem red_eq_iff (p : Nat) [NeZero p] [IsCharP (Fin p) p] (a b : Int) :
    red p a = red p b ↔ a % p = b % p := IsCharP.intCast_ext_iff p

theorem map_red_mul (p : Nat) [NeZero p] (u w : GR Int 181) :
    map (red p) (u * w) = map (red p) u * map (red p) w :=
  map_mul (red p) (red_zero p) (red_add p) (red_mul p) u w

/-! ### Sums over explicit lists of group elements -/

/-- `Σ_{a ∈ l} a`. -/
def lsum {R : Type} [CommRing R] (l : List (Fin 181)) : GR R 181 :=
  l.foldr (fun a acc => mono 1 a + acc) 0

/-- `Σ_{a ∈ l} u (z - a)`, the coefficient of `z` in `lsum l * u`. -/
def shiftSum {R : Type} [CommRing R] (l : List (Fin 181)) (u : GR R 181) (z : Fin 181) : R :=
  l.foldr (fun a acc => u.val (z - a) + acc) 0

theorem mono_mul_val {R : Type} [CommRing R] (c : R) (a : Fin 181) (u : GR R 181) (z : Fin 181) :
    (mono c a * u).val z = c * u.val (z - a) := by
  rw [mul_val, fsum_congr (fun i => show (mono c a).val i * u.val (z - i) =
    if i = a then c * u.val (z - i) else 0 by rw [mono_val]; split <;> grind)]
  exact fsum_delta a (fun i => c * u.val (z - i))

theorem lsum_mul_val {R : Type} [CommRing R] (l : List (Fin 181)) (u : GR R 181) (z : Fin 181) :
    (lsum l * u).val z = shiftSum l u z := by
  induction l with
  | nil => show ((0 : GR R 181) * u).val z = 0; rw [zero_mul', zero_val]
  | cons a l ih =>
    show ((mono 1 a + lsum l) * u).val z = u.val (z - a) + shiftSum l u z
    rw [show (mono 1 a + lsum l) * u = mono 1 a * u + lsum l * u by grind, add_val, mono_mul_val, ih]
    grind

/-! ### The cosets of `H` -/

/-- `0` for `0`, and `k + 1` on `2ᵏ H`. -/
def clsH (z : Fin 181) : Nat := [0, 1, 2, 1, 3, 1, 2, 4, 4, 1, 2, 3, 3, 1, 1, 1, 1, 4, 2, 4, 3, 4, 4, 2, 4, 1, 2, 1, 2, 1, 2, 4, 2, 3, 1, 4, 3, 3, 1, 1, 4, 4, 1, 1, 1, 1, 3, 2, 1, 3, 2, 4, 3, 2, 2, 3, 3, 4, 2, 1, 3, 2, 1, 4, 3, 1, 4, 3, 2, 2, 1, 2, 4, 1, 4, 1, 2, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 1, 2, 2, 2, 4, 4, 4, 3, 4, 2, 4, 4, 3, 3, 3, 1, 4, 4, 4, 3, 2, 3, 2, 4, 3, 4, 4, 1, 2, 3, 1, 2, 3, 4, 1, 3, 4, 2, 1, 1, 4, 4, 1, 2, 4, 1, 3, 4, 1, 3, 3, 3, 3, 2, 2, 3, 3, 1, 1, 2, 3, 1, 4, 2, 4, 3, 4, 3, 4, 3, 2, 4, 2, 2, 1, 2, 4, 2, 3, 3, 3, 3, 1, 1, 4, 3, 2, 2, 4, 3, 1, 3, 4, 3].getD z.val 0
def repH (k : Nat) : Fin 181 := Fin.ofNat 181 ([0, 1, 2, 4, 8].getD k 0)
def exH (z : Fin 181) : Nat := [0, 0, 0, 31, 0, 6, 31, 42, 0, 17, 6, 30, 31, 4, 41, 37, 44, 2, 17, 12, 6, 28, 30, 32, 31, 12, 4, 3, 41, 33, 37, 21, 44, 16, 1, 3, 17, 39, 11, 35, 6, 25, 27, 40, 29, 23, 32, 42, 30, 38, 12, 33, 4, 21, 3, 36, 41, 43, 33, 36, 37, 14, 20, 14, 44, 10, 16, 20, 1, 18, 2, 13, 17, 25, 39, 43, 11, 26, 35, 10, 5, 34, 24, 15, 27, 8, 40, 19, 29, 9, 23, 1, 32, 7, 42, 18, 30, 5, 38, 2, 12, 28, 32, 13, 4, 34, 21, 16, 3, 39, 36, 25, 41, 24, 42, 38, 33, 21, 36, 43, 37, 14, 14, 11, 20, 18, 13, 26, 44, 26, 10, 35, 15, 8, 20, 9, 1, 7, 18, 5, 2, 28, 13, 34, 16, 39, 25, 24, 38, 22, 43, 15, 11, 19, 26, 27, 35, 8, 10, 7, 5, 28, 34, 40, 24, 22, 15, 19, 27, 8, 7, 29, 40, 22, 19, 9, 29, 22, 9, 23, 23].getD z.val 0

theorem certH : ∀ z : Fin 181, clsH z < 5 ∧ (34 : Fin 181) ^ exH z * repH (clsH z) = z := by
  decide +kernel

/-- The indicator of `2ᵏ H`. -/
def O (k : Nat) : GR Int 181 := orb clsH (k + 1)

theorem orb_zero : (orb clsH 0 : GR Int 181) = 1 := by decide +kernel

/-- The elements of `2ᵏ H`. -/
def cosH (k : Nat) : List (Fin 181) := [[1, 3, 5, 9, 13, 14, 15, 16, 25, 27, 29, 34, 38, 39, 42, 43, 44, 45, 48, 59, 62, 65, 70, 73, 75, 80, 81, 82, 87, 102, 114, 117, 121, 125, 126, 129, 132, 135, 144, 145, 148, 161, 169, 170, 177], [2, 6, 10, 18, 23, 26, 28, 30, 32, 47, 50, 53, 54, 58, 61, 68, 69, 71, 76, 77, 78, 83, 84, 86, 88, 89, 90, 96, 107, 109, 115, 118, 124, 130, 140, 141, 146, 150, 157, 159, 160, 162, 164, 173, 174], [4, 11, 12, 20, 33, 36, 37, 46, 49, 52, 55, 56, 60, 64, 67, 79, 94, 99, 100, 101, 106, 108, 111, 116, 119, 122, 133, 136, 137, 138, 139, 142, 143, 147, 152, 154, 156, 165, 166, 167, 168, 172, 176, 178, 180], [7, 8, 17, 19, 21, 22, 24, 31, 35, 40, 41, 51, 57, 63, 66, 72, 74, 85, 91, 92, 93, 95, 97, 98, 103, 104, 105, 110, 112, 113, 120, 123, 127, 128, 131, 134, 149, 151, 153, 155, 158, 163, 171, 175, 179]].getD k []

theorem O_eq : ∀ k, k < 4 → (O k : GR Int 181) = lsum (cosH k) := by decide +kernel

theorem one_eq : (1 : GR Int 181) = T - O 0 - O 1 - O 2 - O 3 := by decide +kernel

/-- The values of `O k` at `0, 1, 2, 4, 8`. -/
theorem O_vals :
    (O 0).val 0 = 0 ∧ (O 0).val 1 = 1 ∧ (O 0).val 2 = 0 ∧ (O 0).val 4 = 0 ∧ (O 0).val 8 = 0 ∧
    (O 1).val 0 = 0 ∧ (O 1).val 1 = 0 ∧ (O 1).val 2 = 1 ∧ (O 1).val 4 = 0 ∧ (O 1).val 8 = 0 ∧
    (O 2).val 0 = 0 ∧ (O 2).val 1 = 0 ∧ (O 2).val 2 = 0 ∧ (O 2).val 4 = 1 ∧ (O 2).val 8 = 0 ∧
    (O 3).val 0 = 0 ∧ (O 3).val 1 = 0 ∧ (O 3).val 2 = 0 ∧ (O 3).val 4 = 0 ∧ (O 3).val 8 = 1 := by
  decide +kernel

/-- The values at `-1, -2, -4, -8`: `-1 = 2⁹⁰` lies in `2² H`. -/
theorem O_vals_neg :
    (O 0).val (-1) = 0 ∧ (O 0).val (-2) = 0 ∧ (O 0).val (-4) = 1 ∧ (O 0).val (-8) = 0 ∧
    (O 1).val (-1) = 0 ∧ (O 1).val (-2) = 0 ∧ (O 1).val (-4) = 0 ∧ (O 1).val (-8) = 1 ∧
    (O 2).val (-1) = 1 ∧ (O 2).val (-2) = 0 ∧ (O 2).val (-4) = 0 ∧ (O 2).val (-8) = 0 ∧
    (O 3).val (-1) = 0 ∧ (O 3).val (-2) = 1 ∧ (O 3).val (-4) = 0 ∧ (O 3).val (-8) = 0 := by
  decide +kernel

/-- `x ↦ 2ʳ x` maps `2ᵏ H` onto `2^(k+r) H`. -/
theorem O_pull : ∀ r, r < 4 → ∀ k, k < 4 → pull ((2 : Fin 181) ^ r) (O ((k + r) % 4)) = O k := by
  decide +kernel

theorem aug_T : aug (T : GR Int 181) = 181 := by decide +kernel

/-! ### The multiplication table -/

theorem tab00_val : ∀ z : Fin 181, (O 0 * O 0).val z = 12 * (O 0).val z + 15 * (O 1).val z + 8 * (O 2).val z + 10 * (O 3).val z := by
  decide +kernel
theorem tab01_val : ∀ z : Fin 181, (O 0 * O 1).val z = 10 * (O 0).val z + 10 * (O 1).val z + 10 * (O 2).val z + 15 * (O 3).val z := by
  decide +kernel
theorem tab02_val : ∀ z : Fin 181, (O 0 * O 2).val z = -33 * (O 0).val z - 35 * (O 1).val z - 33 * (O 2).val z - 35 * (O 3).val z + 45 := by
  decide +kernel
theorem tab03_val : ∀ z : Fin 181, (O 0 * O 3).val z = 10 * (O 0).val z + 10 * (O 1).val z + 15 * (O 2).val z + 10 * (O 3).val z := by
  decide +kernel
theorem tab11_val : ∀ z : Fin 181, (O 1 * O 1).val z = 10 * (O 0).val z + 12 * (O 1).val z + 15 * (O 2).val z + 8 * (O 3).val z := by
  decide +kernel
theorem tab12_val : ∀ z : Fin 181, (O 1 * O 2).val z = 15 * (O 0).val z + 10 * (O 1).val z + 10 * (O 2).val z + 10 * (O 3).val z := by
  decide +kernel
theorem tab13_val : ∀ z : Fin 181, (O 1 * O 3).val z = -35 * (O 0).val z - 33 * (O 1).val z - 35 * (O 2).val z - 33 * (O 3).val z + 45 := by
  decide +kernel
theorem tab22_val : ∀ z : Fin 181, (O 2 * O 2).val z = 8 * (O 0).val z + 10 * (O 1).val z + 12 * (O 2).val z + 15 * (O 3).val z := by
  decide +kernel
theorem tab23_val : ∀ z : Fin 181, (O 2 * O 3).val z = 10 * (O 0).val z + 15 * (O 1).val z + 10 * (O 2).val z + 10 * (O 3).val z := by
  decide +kernel
theorem tab33_val : ∀ z : Fin 181, (O 3 * O 3).val z = 15 * (O 0).val z + 8 * (O 1).val z + 10 * (O 2).val z + 12 * (O 3).val z := by
  decide +kernel

/-! ### The field `e2 F₂[ℤ/181]` -/

def e2 : GR (Fin 2) 181 := ⟨fun z => if z = 0 then 0 else 1⟩
def cls2 (z : Fin 181) : Nat := if z = 0 then 0 else 1
def rep2 (k : Nat) : Fin 181 := Fin.ofNat 181 k
def ex2 (z : Fin 181) : Nat := [0, 0, 179, 124, 178, 24, 123, 165, 177, 68, 23, 118, 122, 16, 164, 148, 176, 5, 67, 45, 22, 109, 117, 127, 121, 48, 15, 12, 163, 132, 147, 81, 175, 62, 4, 9, 66, 154, 44, 140, 21, 97, 108, 160, 116, 92, 126, 167, 120, 150, 47, 129, 14, 83, 11, 142, 162, 169, 131, 144, 146, 55, 80, 53, 174, 40, 61, 78, 3, 71, 8, 51, 65, 100, 153, 172, 43, 103, 139, 38, 20, 136, 96, 59, 107, 29, 159, 76, 115, 35, 91, 1, 125, 25, 166, 69, 119, 17, 149, 6, 46, 110, 128, 49, 13, 133, 82, 63, 10, 155, 141, 98, 161, 93, 168, 151, 130, 84, 143, 170, 145, 56, 54, 41, 79, 72, 52, 101, 173, 104, 39, 137, 60, 30, 77, 36, 2, 26, 70, 18, 7, 111, 50, 134, 64, 156, 99, 94, 152, 85, 171, 57, 42, 73, 102, 105, 138, 31, 37, 27, 19, 112, 135, 157, 95, 86, 58, 74, 106, 32, 28, 113, 158, 87, 75, 33, 114, 88, 34, 89, 90].getD z.val 0

theorem e2_idem : e2 * e2 = e2 := by decide +kernel
theorem e2_eq : e2 = 1 + T := by decide +kernel
theorem e2_orb_val : ∀ k, k < 2 → ∀ z, (orb cls2 k * e2).val z = e2.val z := by decide +kernel
theorem cert2 : ∀ z : Fin 181, cls2 z < 2 ∧ (91 : Fin 181) ^ ex2 z * rep2 (cls2 z) = z := by
  decide +kernel

theorem e2_orb : ∀ k, k < 2 → orb cls2 k * e2 = C 1 * e2 := by
  intro k hk; ext z; rw [e2_orb_val k hk z, C_mul_val]; grind

/-- `e2 F₂[ℤ/181]` is a field: 2 has order 180 modulo 181. -/
theorem dom2 (u w : GR (Fin 2) 181) (hu : u * e2 = u) (hw : w * e2 = w) (huw : u * w = 0) :
    u = 0 ∨ w = 0 :=
  domain_of_fix (p := 2) (by decide) (91 : Fin 181) 180 (by decide) (by decide +kernel)
    (frob (by decide) 91 (by decide +kernel) (fun a b => by grind) (by decide +kernel)) e2
    (fix_of_orbits 91 2 cls2 rep2 ex2 cert2 e2 e2_idem (fun _ => 1) e2_orb 1 1
      (by decide +kernel) (by decide +kernel))
    u w hu hw huw

end V3439

end CyclicHadamard
