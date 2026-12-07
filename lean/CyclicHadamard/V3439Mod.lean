import CyclicHadamard.GroupRing

/-!
# The ring of integers of the quartic subfield of ℚ(ζ₁₈₁)

Let `H = ⟨16⟩`, the subgroup of order 45 of `(ℤ/181)ˣ`, and let `M` be the fixed field of `H` in
`ℚ(ζ₁₈₁)`: the cyclic quartic field of conductor 181, with class group of order 25. Its ring of
integers has the ℤ-basis of Gaussian periods `η_k = Σ_{h ∈ H} ζ^(2ᵏ h)`, `k = 0, 1, 2, 3`, with
`η₀ + η₁ + η₂ + η₃ = -1`. `OM` is `ℤ⁴` with the multiplication of the periods. The generator `2`
of `(ℤ/181)ˣ` acts by `η_k ↦ η_(k+1)`, complex conjugation (`-1 = 2⁹⁰`) by `η_k ↦ η_(k+2)`.

Nothing here uses that `OM` is a ring of integers: `V3439Data` checks the multiplication table
against the group ring `ℤ[ℤ/181]`, and every later fact about `OM` is an identity in `ℤ⁴`.

* `Emb`: a map `OM → ℤ/q`, given by the images of the periods; `Emb.IsHom q` says it respects
  the multiplication table modulo `q`, and then `ev_mul` holds.
* `recover`: if four such maps are jointly invertible modulo `q`, an element whose four images
  are divisible by `q` has all its coordinates divisible by `q`.
-/

namespace CyclicHadamard

open Lean.Grind

namespace V3439

/-- The element `v0 η₀ + v1 η₁ + v2 η₂ + v3 η₃`. -/
structure OM where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
deriving DecidableEq

namespace OM

@[ext] theorem ext {x y : OM} (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2)
    (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; simp_all

instance : Add OM := ⟨fun x y => ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3⟩⟩
instance : Neg OM := ⟨fun x => ⟨-x.v0, -x.v1, -x.v2, -x.v3⟩⟩
instance : Sub OM := ⟨fun x y => ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2, x.v3 - y.v3⟩⟩
instance : Mul OM := ⟨fun x y =>
  ⟨12 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 33 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 10 * (x.v1 * y.v1) + 15 * (x.v1 * y.v2 + x.v2 * y.v1) - 35 * (x.v1 * y.v3 + x.v3 * y.v1) + 8 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 15 * (x.v3 * y.v3),
   15 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 35 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 12 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 33 * (x.v1 * y.v3 + x.v3 * y.v1) + 10 * (x.v2 * y.v2) + 15 * (x.v2 * y.v3 + x.v3 * y.v2) + 8 * (x.v3 * y.v3),
   8 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 33 * (x.v0 * y.v2 + x.v2 * y.v0) + 15 * (x.v0 * y.v3 + x.v3 * y.v0) + 15 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 35 * (x.v1 * y.v3 + x.v3 * y.v1) + 12 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 10 * (x.v3 * y.v3),
   10 * (x.v0 * y.v0) + 15 * (x.v0 * y.v1 + x.v1 * y.v0) - 35 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 8 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 33 * (x.v1 * y.v3 + x.v3 * y.v1) + 15 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 12 * (x.v3 * y.v3)⟩⟩
/-- The integer `n` is `-n (η₀ + η₁ + η₂ + η₃)`. -/
instance : IntCast OM := ⟨fun n => ⟨-n, -n, -n, -n⟩⟩
instance : NatCast OM := ⟨fun n => ((n : Int) : OM)⟩
instance (n : Nat) : OfNat OM n := ⟨((n : Int) : OM)⟩
instance : SMul Nat OM := ⟨fun n x => (n : OM) * x⟩
instance : SMul Int OM := ⟨fun n x => (n : OM) * x⟩

def npow (x : OM) : Nat → OM
  | 0 => 1
  | n + 1 => npow x n * x

instance : HPow OM Nat OM := ⟨npow⟩

@[simp] theorem add_v0 (x y : OM) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] theorem add_v1 (x y : OM) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] theorem add_v2 (x y : OM) : (x + y).v2 = x.v2 + y.v2 := rfl
@[simp] theorem add_v3 (x y : OM) : (x + y).v3 = x.v3 + y.v3 := rfl
@[simp] theorem neg_v0 (x : OM) : (-x).v0 = -x.v0 := rfl
@[simp] theorem neg_v1 (x : OM) : (-x).v1 = -x.v1 := rfl
@[simp] theorem neg_v2 (x : OM) : (-x).v2 = -x.v2 := rfl
@[simp] theorem neg_v3 (x : OM) : (-x).v3 = -x.v3 := rfl
@[simp] theorem sub_v0 (x y : OM) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] theorem sub_v1 (x y : OM) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] theorem sub_v2 (x y : OM) : (x - y).v2 = x.v2 - y.v2 := rfl
@[simp] theorem sub_v3 (x y : OM) : (x - y).v3 = x.v3 - y.v3 := rfl
@[simp] theorem intCast_v0 (n : Int) : (n : OM).v0 = -n := rfl
@[simp] theorem intCast_v1 (n : Int) : (n : OM).v1 = -n := rfl
@[simp] theorem intCast_v2 (n : Int) : (n : OM).v2 = -n := rfl
@[simp] theorem intCast_v3 (n : Int) : (n : OM).v3 = -n := rfl
theorem natCast_def (n : Nat) : ((n : Nat) : OM) = ((n : Int) : OM) := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : OM) = ((n : Int) : OM) := rfl

theorem mul_def (x y : OM) : x * y =
  ⟨12 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 33 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 10 * (x.v1 * y.v1) + 15 * (x.v1 * y.v2 + x.v2 * y.v1) - 35 * (x.v1 * y.v3 + x.v3 * y.v1) + 8 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 15 * (x.v3 * y.v3),
   15 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 35 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 12 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 33 * (x.v1 * y.v3 + x.v3 * y.v1) + 10 * (x.v2 * y.v2) + 15 * (x.v2 * y.v3 + x.v3 * y.v2) + 8 * (x.v3 * y.v3),
   8 * (x.v0 * y.v0) + 10 * (x.v0 * y.v1 + x.v1 * y.v0) - 33 * (x.v0 * y.v2 + x.v2 * y.v0) + 15 * (x.v0 * y.v3 + x.v3 * y.v0) + 15 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 35 * (x.v1 * y.v3 + x.v3 * y.v1) + 12 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 10 * (x.v3 * y.v3),
   10 * (x.v0 * y.v0) + 15 * (x.v0 * y.v1 + x.v1 * y.v0) - 35 * (x.v0 * y.v2 + x.v2 * y.v0) + 10 * (x.v0 * y.v3 + x.v3 * y.v0) + 8 * (x.v1 * y.v1) + 10 * (x.v1 * y.v2 + x.v2 * y.v1) - 33 * (x.v1 * y.v3 + x.v3 * y.v1) + 15 * (x.v2 * y.v2) + 10 * (x.v2 * y.v3 + x.v3 * y.v2) + 12 * (x.v3 * y.v3)⟩ := rfl

theorem mul_comm' (x y : OM) : x * y = y * x := by
  rw [mul_def, mul_def]; ext <;> dsimp only <;> grind

theorem mul_assoc' (x y z : OM) : x * y * z = x * (y * z) := by
  rw [mul_def x y, mul_def y z, mul_def, mul_def]; ext <;> dsimp only <;> grind

theorem mul_one' (x : OM) : x * 1 = x := by
  rw [mul_def]; ext <;> simp only [ofNat_def, intCast_v0, intCast_v1, intCast_v2, intCast_v3] <;>
    grind

theorem left_distrib' (x y z : OM) : x * (y + z) = x * y + x * z := by
  rw [mul_def, mul_def x y, mul_def x z]; ext <;> simp only [add_v0, add_v1, add_v2, add_v3] <;>
    grind

theorem zero_mul' (x : OM) : 0 * x = 0 := by
  rw [mul_def]; ext <;> simp only [ofNat_def, intCast_v0, intCast_v1, intCast_v2, intCast_v3] <;>
    grind

/-- `n x` for an integer `n`. -/
theorem intCast_mul (n : Int) (x : OM) : (n : OM) * x = ⟨n * x.v0, n * x.v1, n * x.v2, n * x.v3⟩ := by
  rw [mul_def]; ext <;> simp only [intCast_v0, intCast_v1, intCast_v2, intCast_v3] <;> grind

instance instCommRing : CommRing OM where
  add_zero x := by ext <;> simp [ofNat_def]
  add_comm x y := by ext <;> simp <;> omega
  add_assoc x y z := by ext <;> simp <;> omega
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul x := by rw [mul_comm', mul_one']
  right_distrib x y z := by rw [mul_comm', left_distrib', mul_comm' x, mul_comm' y]
  mul_zero x := by rw [mul_comm', zero_mul']
  left_distrib := left_distrib'
  zero_mul := zero_mul'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by ext <;> simp [ofNat_def] <;> omega
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel x := by ext <;> simp [ofNat_def] <;> omega
  sub_eq_add_neg x y := by ext <;> simp <;> omega
  neg_zsmul i x := by
    show ((-i : Int) : OM) * x = -(((i : Int) : OM) * x)
    rw [intCast_mul, intCast_mul]; ext <;> simp <;> grind
  zsmul_natCast_eq_nsmul n x := rfl
  intCast_ofNat n := rfl
  intCast_neg i := by ext <;> simp
  mul_comm := mul_comm'

/-- Complex conjugation, `η_k ↦ η_(k+2)`. -/
def conj (x : OM) : OM := ⟨x.v2, x.v3, x.v0, x.v1⟩

theorem conj_mul (x y : OM) : conj (x * y) = conj x * conj y := by
  rw [mul_def, mul_def]; ext <;> simp only [conj] <;> grind

theorem conj_conj (x : OM) : conj (conj x) = x := rfl

theorem conj_intCast (n : Int) : conj (n : OM) = n := rfl

/-- The trace from `M` to `ℚ`: each period has trace `-1`. -/
def tr (x : OM) : Int := -(x.v0 + x.v1 + x.v2 + x.v3)

/-- Integers cancel. -/
theorem intCast_mul_cancel (n : Int) (hn : n ≠ 0) (x y : OM) (h : (n : OM) * x = (n : OM) * y) :
    x = y := by
  rw [intCast_mul, intCast_mul] at h
  have h0 := congrArg OM.v0 h; have h1 := congrArg OM.v1 h
  have h2 := congrArg OM.v2 h; have h3 := congrArg OM.v3 h
  simp only at h0 h1 h2 h3
  ext
  · exact Int.eq_of_mul_eq_mul_left hn h0
  · exact Int.eq_of_mul_eq_mul_left hn h1
  · exact Int.eq_of_mul_eq_mul_left hn h2
  · exact Int.eq_of_mul_eq_mul_left hn h3

end OM

open OM

/-! ### Maps to `ℤ/q` -/

/-- The additive map `OM → ℤ` sending `η_k` to `l_k`. -/
structure Emb where
  l0 : Int
  l1 : Int
  l2 : Int
  l3 : Int

namespace Emb

def ev (L : Emb) (x : OM) : Int := x.v0 * L.l0 + x.v1 * L.l1 + x.v2 * L.l2 + x.v3 * L.l3

/-- `L` composed with `η_k ↦ η_(k+1)`. -/
def rot (L : Emb) : Emb := ⟨L.l1, L.l2, L.l3, L.l0⟩

/-- `L` respects the multiplication table, and sends `1` to `1`, modulo `q`. -/
def IsHom (q : Int) (L : Emb) : Prop :=
  (L.l0 * L.l0 - (12 * L.l0 + 15 * L.l1 + 8 * L.l2 + 10 * L.l3)) % q = 0 ∧
  (L.l0 * L.l1 - (10 * L.l0 + 10 * L.l1 + 10 * L.l2 + 15 * L.l3)) % q = 0 ∧
  (L.l0 * L.l2 - (-33 * L.l0 - 35 * L.l1 - 33 * L.l2 - 35 * L.l3)) % q = 0 ∧
  (L.l0 * L.l3 - (10 * L.l0 + 10 * L.l1 + 15 * L.l2 + 10 * L.l3)) % q = 0 ∧
  (L.l1 * L.l1 - (10 * L.l0 + 12 * L.l1 + 15 * L.l2 + 8 * L.l3)) % q = 0 ∧
  (L.l1 * L.l2 - (15 * L.l0 + 10 * L.l1 + 10 * L.l2 + 10 * L.l3)) % q = 0 ∧
  (L.l1 * L.l3 - (-35 * L.l0 - 33 * L.l1 - 35 * L.l2 - 33 * L.l3)) % q = 0 ∧
  (L.l2 * L.l2 - (8 * L.l0 + 10 * L.l1 + 12 * L.l2 + 15 * L.l3)) % q = 0 ∧
  (L.l2 * L.l3 - (10 * L.l0 + 15 * L.l1 + 10 * L.l2 + 10 * L.l3)) % q = 0 ∧
  (L.l3 * L.l3 - (15 * L.l0 + 8 * L.l1 + 10 * L.l2 + 12 * L.l3)) % q = 0 ∧
  (L.l0 + L.l1 + L.l2 + L.l3 + 1) % q = 0

instance (q : Int) (L : Emb) : Decidable (IsHom q L) := by unfold IsHom; infer_instance

theorem dvd_of_emod {a q : Int} (h : a % q = 0) : q ∣ a := Int.dvd_of_emod_eq_zero h

theorem dvd_mul_l {q a : Int} (h : q ∣ a) (b : Int) : q ∣ b * a :=
  Int.dvd_trans h (Int.dvd_mul_left b a)

theorem dvd_mul_r {q a : Int} (h : q ∣ a) (b : Int) : q ∣ a * b :=
  Int.dvd_trans h (Int.dvd_mul_right a b)

theorem ev_mul {q : Int} {L : Emb} (h : IsHom q L) (x y : OM) :
    q ∣ L.ev (x * y) - L.ev x * L.ev y := by
  obtain ⟨h00, h01, h02, h03, h11, h12, h13, h22, h23, h33, -⟩ := h
  have key : L.ev (x * y) - L.ev x * L.ev y = -(
        (x.v0 * y.v0) * (L.l0 * L.l0 - (12 * L.l0 + 15 * L.l1 + 8 * L.l2 + 10 * L.l3)) +
        ((x.v0 * y.v1 + x.v1 * y.v0)) * (L.l0 * L.l1 - (10 * L.l0 + 10 * L.l1 + 10 * L.l2 + 15 * L.l3)) +
        ((x.v0 * y.v2 + x.v2 * y.v0)) * (L.l0 * L.l2 - (-33 * L.l0 - 35 * L.l1 - 33 * L.l2 - 35 * L.l3)) +
        ((x.v0 * y.v3 + x.v3 * y.v0)) * (L.l0 * L.l3 - (10 * L.l0 + 10 * L.l1 + 15 * L.l2 + 10 * L.l3)) +
        (x.v1 * y.v1) * (L.l1 * L.l1 - (10 * L.l0 + 12 * L.l1 + 15 * L.l2 + 8 * L.l3)) +
        ((x.v1 * y.v2 + x.v2 * y.v1)) * (L.l1 * L.l2 - (15 * L.l0 + 10 * L.l1 + 10 * L.l2 + 10 * L.l3)) +
        ((x.v1 * y.v3 + x.v3 * y.v1)) * (L.l1 * L.l3 - (-35 * L.l0 - 33 * L.l1 - 35 * L.l2 - 33 * L.l3)) +
        (x.v2 * y.v2) * (L.l2 * L.l2 - (8 * L.l0 + 10 * L.l1 + 12 * L.l2 + 15 * L.l3)) +
        ((x.v2 * y.v3 + x.v3 * y.v2)) * (L.l2 * L.l3 - (10 * L.l0 + 15 * L.l1 + 10 * L.l2 + 10 * L.l3)) +
        (x.v3 * y.v3) * (L.l3 * L.l3 - (15 * L.l0 + 8 * L.l1 + 10 * L.l2 + 12 * L.l3))) := by
    rw [mul_def]; simp only [ev]; grind
  rw [key]
  refine Int.dvd_neg.mpr ?_
  repeat' apply Int.dvd_add
  all_goals first
    | exact Int.dvd_trans (dvd_of_emod h00) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h01) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h02) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h03) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h11) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h12) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h13) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h22) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h23) (Int.dvd_mul_left _ _)
    | exact Int.dvd_trans (dvd_of_emod h33) (Int.dvd_mul_left _ _)

theorem ev_add (L : Emb) (x y : OM) : L.ev (x + y) = L.ev x + L.ev y := by
  simp only [ev, add_v0, add_v1, add_v2, add_v3]; grind

/-- `L (A B C) ≡ L A · L B · L C (mod q)`. -/
theorem ev_mul3 {q : Int} {L : Emb} (h : IsHom q L) (A B C : OM) :
    q ∣ L.ev (A * B * C) - L.ev A * L.ev B * L.ev C := by
  have h1 := ev_mul h (A * B) C
  have h2 := dvd_mul_r (ev_mul h A B) (L.ev C)
  have : L.ev (A * B * C) - L.ev A * L.ev B * L.ev C =
      (L.ev (A * B * C) - L.ev (A * B) * L.ev C) +
        (L.ev (A * B) - L.ev A * L.ev B) * L.ev C := by grind
  rw [this]; exact Int.dvd_add h1 h2

/-- If `Σᵣ wᵣ Lᵣ ≡ d (mod q)` coefficientwise and `q` divides every `Lᵣ x`, then `q` divides
`d · x`. -/
theorem recover_row (q : Int) (L0 L1 L2 L3 w : Emb) (d0 d1 d2 d3 : Int)
    (c0 : (w.l0 * L0.l0 + w.l1 * L1.l0 + w.l2 * L2.l0 + w.l3 * L3.l0 - d0) % q = 0)
    (c1 : (w.l0 * L0.l1 + w.l1 * L1.l1 + w.l2 * L2.l1 + w.l3 * L3.l1 - d1) % q = 0)
    (c2 : (w.l0 * L0.l2 + w.l1 * L1.l2 + w.l2 * L2.l2 + w.l3 * L3.l2 - d2) % q = 0)
    (c3 : (w.l0 * L0.l3 + w.l1 * L1.l3 + w.l2 * L2.l3 + w.l3 * L3.l3 - d3) % q = 0)
    (x : OM) (h0 : q ∣ L0.ev x) (h1 : q ∣ L1.ev x) (h2 : q ∣ L2.ev x) (h3 : q ∣ L3.ev x) :
    q ∣ x.v0 * d0 + x.v1 * d1 + x.v2 * d2 + x.v3 * d3 := by
  have key : x.v0 * d0 + x.v1 * d1 + x.v2 * d2 + x.v3 * d3 =
      (w.l0 * L0.ev x + w.l1 * L1.ev x + w.l2 * L2.ev x + w.l3 * L3.ev x) -
      (x.v0 * (w.l0 * L0.l0 + w.l1 * L1.l0 + w.l2 * L2.l0 + w.l3 * L3.l0 - d0) +
       x.v1 * (w.l0 * L0.l1 + w.l1 * L1.l1 + w.l2 * L2.l1 + w.l3 * L3.l1 - d1) +
       x.v2 * (w.l0 * L0.l2 + w.l1 * L1.l2 + w.l2 * L2.l2 + w.l3 * L3.l2 - d2) +
       x.v3 * (w.l0 * L0.l3 + w.l1 * L1.l3 + w.l2 * L2.l3 + w.l3 * L3.l3 - d3)) := by
    simp only [ev]; grind
  rw [key]
  refine Int.dvd_sub (Int.dvd_add (Int.dvd_add (Int.dvd_add ?_ ?_) ?_) ?_)
    (Int.dvd_add (Int.dvd_add (Int.dvd_add ?_ ?_) ?_) ?_)
  · exact dvd_mul_l h0 _
  · exact dvd_mul_l h1 _
  · exact dvd_mul_l h2 _
  · exact dvd_mul_l h3 _
  · exact dvd_mul_l (dvd_of_emod c0) _
  · exact dvd_mul_l (dvd_of_emod c1) _
  · exact dvd_mul_l (dvd_of_emod c2) _
  · exact dvd_mul_l (dvd_of_emod c3) _

end Emb

/-! ### Integer facts -/

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem le_of_sq_lt (l B : Int) (hB : 0 ≤ B) (h : l * l < (B + 1) * (B + 1)) : -B ≤ l ∧ l ≤ B := by
  constructor
  · apply Int.not_lt.mp; intro hc
    have h1 : B + 1 ≤ -l := by omega
    have := Int.mul_le_mul h1 h1 (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; omega
  · apply Int.not_lt.mp; intro hc
    have h1 : B + 1 ≤ l := by omega
    have := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega

theorem pow_dvd_mul (p : Int) (m n k : Nat) (a b : Int) (ha : p ^ m ∣ a) (hb : p ^ n ∣ b)
    (hk : k ≤ m + n) : p ^ k ∣ a * b := by
  have h1 : p ^ (m + n) ∣ a * b := by rw [Int.pow_add]; exact Int.mul_dvd_mul ha hb
  have h2 : p ^ k ∣ p ^ (m + n) := ⟨p ^ (m + n - k), by rw [← Int.pow_add]; congr 1; omega⟩
  exact Int.dvd_trans h2 h1

end V3439

end CyclicHadamard
