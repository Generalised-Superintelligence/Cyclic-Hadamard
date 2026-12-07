import CyclicHadamard.Sum

/-!
# Group rings of ℤ/m

`GR R m` is the group ring of `ℤ/m` over a commutative ring `R`: functions `Fin m → R`, added
pointwise and multiplied by convolution, `(u * w) z = ∑ᵢ u i * w (z - i)`. It is a
`Lean.Grind.CommRing`, so `grind` can reason in it.

* `pull s u` is `z ↦ u (s z)`; for a unit `s` it is a ring automorphism.
* `frob`: if `R` has characteristic `p` and `c ^ p = c` for all `c : R`, then `u ^ p = pull s u`
  where `s p = 1`.
* `domain_of_fix`: let `e` be idempotent and `p ^ K ≡ 1 (mod m)`. If every idempotent of
  `e · R[ℤ/m]` fixed by `pull s` is `0` or `e`, then `e · R[ℤ/m]` has no zero divisors.
-/

namespace CyclicHadamard

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-! ### Finite sums in a commutative ring -/

section Sums

variable {R : Type} [CommRing R]

/-- `rsum n f = f 0 + ⋯ + f (n - 1)`. -/
def rsum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => rsum n f + f n

@[simp] theorem rsum_zero (f : Nat → R) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → R) : rsum (n + 1) f = rsum n f + f n := rfl

theorem rsum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rsum_add (n : Nat) (f g : Nat → R) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_sub (n : Nat) (f g : Nat → R) :
    rsum n (fun i => f i - g i) = rsum n f - rsum n g := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    rsum n (fun i => c * f i) = c * rsum n f := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_right (n : Nat) (c : R) (f : Nat → R) :
    rsum n (fun i => f i * c) = rsum n f * c := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_const_zero (n : Nat) : rsum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; grind

theorem rsum_comm (m n : Nat) (f : Nat → Nat → R) :
    rsum m (fun i => rsum n (fun j => f i j)) = rsum n (fun j => rsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [rsum_zero]; exact (rsum_const_zero n).symm
  | succ m ih => rw [rsum_succ, ih, ← rsum_add]; rfl

theorem rsum_append (m n : Nat) (f : Nat → R) :
    rsum (m + n) f = rsum m f + rsum n (fun i => f (m + i)) := by
  induction n with
  | zero => simp only [rsum_zero, Nat.add_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, rsum_succ, ih, rsum_succ]; grind

/-- Split `0, …, w m - 1` into the classes mod `w`. -/
theorem rsum_fibres (w m : Nat) (f : Nat → R) :
    rsum (w * m) f = rsum w (fun y => rsum m (fun j => f (y + w * j))) := by
  have h : rsum (w * m) f = rsum m (fun j => rsum w (fun y => f (y + w * j))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, rsum_append, ih, rsum_succ]
      congr 1
      apply rsum_congr
      intro i _
      congr 1
      omega
  rw [h, rsum_comm]

theorem rsum_delta (m a : Nat) (h : Nat → R) (ha : a < m) :
    rsum m (fun i => if i = a then h i else 0) = h a := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rsum_succ]
    by_cases hm : a = m
    · subst hm
      have : rsum a (fun i => if i = a then h i else 0) = 0 :=
        (rsum_congr (fun i hi => by simp only [show i ≠ a by omega, ↓reduceIte])).trans
          (rsum_const_zero a)
      rw [this]; simp only [↓reduceIte]; grind
    · rw [ih (by omega)]
      simp only [show m ≠ a by omega, ↓reduceIte]; grind

theorem rsum_perm (m : Nat) (σ τ : Nat → Nat) (f : Nat → R)
    (hσ : ∀ i, i < m → σ i < m) (hτ : ∀ j, j < m → τ j < m)
    (hστ : ∀ j, j < m → σ (τ j) = j) (hτσ : ∀ i, i < m → τ (σ i) = i) :
    rsum m (fun i => f (σ i)) = rsum m f := by
  have h1 : ∀ i, i < m → f (σ i) = rsum m (fun j => if j = σ i then f j else 0) :=
    fun i hi => (rsum_delta m (σ i) f (hσ i hi)).symm
  rw [rsum_congr h1, rsum_comm m m (fun i j => if j = σ i then f j else 0)]
  apply rsum_congr
  intro j hj
  have h2 : ∀ i, i < m → (if j = σ i then f j else 0) = (if i = τ j then f j else 0) := by
    intro i hi
    by_cases h : i = τ j
    · subst h; rw [hστ j hj]; simp
    · have h' : j ≠ σ i := fun e => h (by rw [e, hτσ i hi])
      simp [h, h']
  rw [rsum_congr h2]
  exact rsum_delta m (τ j) (fun _ => f j) (hτ j hj)

end Sums

/-- Sums of natural numbers map to sums in any commutative ring. -/
theorem rsum_map {R : Type} [CommRing R] (φ : Nat → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (n : Nat) (f : Nat → Nat) :
    φ (sumTo n f) = rsum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [sumTo_succ, rsum_succ, hadd, ih]

/-! ### Sums in `ℤ` -/

theorem rsum_le_rsum {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    rsum n f ≤ rsum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [rsum_succ, rsum_succ]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

theorem rsum_int_const (n : Nat) (c : Int) : rsum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [rsum_succ, ih]; grind

/-! ### Sums over ℤ/m -/

section FinSums

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

/-- The sum of `f` over ℤ/m. -/
def fsum (f : Fin m → R) : R := rsum m (fun i => f (Fin.ofNat m i))

theorem ofNat_val (x : Fin m) : Fin.ofNat m x.val = x := by
  ext; simp [Fin.ofNat, Nat.mod_eq_of_lt x.isLt]

theorem fsum_congr {f g : Fin m → R} (h : ∀ z, f z = g z) : fsum f = fsum g := by
  unfold fsum; exact rsum_congr (fun i _ => h _)

theorem fsum_add (f g : Fin m → R) : fsum (fun i => f i + g i) = fsum f + fsum g :=
  rsum_add m _ _

theorem fsum_sub (f g : Fin m → R) : fsum (fun i => f i - g i) = fsum f - fsum g :=
  rsum_sub m _ _

theorem fsum_mul_left (c : R) (f : Fin m → R) : fsum (fun i => c * f i) = c * fsum f :=
  rsum_mul_left m c _

theorem fsum_mul_right (c : R) (f : Fin m → R) : fsum (fun i => f i * c) = fsum f * c :=
  rsum_mul_right m c _

theorem fsum_zero : fsum (fun _ : Fin m => (0 : R)) = 0 := rsum_const_zero m

theorem fsum_comm (f : Fin m → Fin m → R) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) :=
  rsum_comm m m _

theorem fsum_delta (a : Fin m) (h : Fin m → R) : fsum (fun i => if i = a then h i else 0) = h a := by
  unfold fsum
  have e : ∀ i, i < m → (if Fin.ofNat m i = a then h (Fin.ofNat m i) else 0) =
      (if i = a.val then h (Fin.ofNat m i) else 0) := by
    intro i hi
    have : (Fin.ofNat m i = a) ↔ i = a.val := by
      constructor
      · intro e; rw [← e]; simp [Fin.ofNat, Nat.mod_eq_of_lt hi]
      · intro e; subst e; exact ofNat_val a
    by_cases h' : i = a.val <;> simp [h', this]
  rw [rsum_congr e, rsum_delta m a.val (fun i => h (Fin.ofNat m i)) a.isLt, ofNat_val]

/-- A sum over ℤ/m is unchanged by a permutation. -/
theorem fsum_perm (σ τ : Fin m → Fin m) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ j, σ (τ j) = j)
    (f : Fin m → R) : fsum (fun i => f (σ i)) = fsum f := by
  unfold fsum
  have e : ∀ i, i < m → f (σ (Fin.ofNat m i)) =
      (fun j => f (Fin.ofNat m j)) ((σ (Fin.ofNat m i)).val) := by
    intro i _; simp only [ofNat_val]
  rw [rsum_congr e]
  refine rsum_perm m (fun i => (σ (Fin.ofNat m i)).val) (fun j => (τ (Fin.ofNat m j)).val)
    (fun j => f (Fin.ofNat m j)) ?_ ?_ ?_ ?_
  · intro i _; exact (σ _).isLt
  · intro j _; exact (τ _).isLt
  · intro j hj
    show (σ (Fin.ofNat m (τ (Fin.ofNat m j)).val)).val = j
    rw [ofNat_val, h2]; simp [Fin.ofNat, Nat.mod_eq_of_lt hj]
  · intro i hi
    show (τ (Fin.ofNat m (σ (Fin.ofNat m i)).val)).val = i
    rw [ofNat_val, h1]; simp [Fin.ofNat, Nat.mod_eq_of_lt hi]

theorem fsum_shift (a : Fin m) (f : Fin m → R) : fsum (fun i => f (i + a)) = fsum f :=
  fsum_perm (fun i => i + a) (fun j => j - a) (by intro i; grind) (by intro j; grind) f

theorem fsum_reflect (a : Fin m) (f : Fin m → R) : fsum (fun i => f (a - i)) = fsum f :=
  fsum_perm (fun i => a - i) (fun j => a - j) (by intro i; grind) (by intro j; grind) f

theorem fsum_unit (s s' : Fin m) (h : s' * s = 1) (f : Fin m → R) :
    fsum (fun i => f (s * i)) = fsum f :=
  fsum_perm (fun i => s * i) (fun j => s' * j) (by intro i; grind) (by intro j; grind) f

end FinSums

/-! ### The group ring -/

/-- The group ring of ℤ/m over `R`. -/
structure GR (R : Type) (m : Nat) where
  val : Fin m → R

namespace GR

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

omit [CommRing R] [NeZero m] in
@[ext] theorem ext {u w : GR R m} (h : ∀ z, u.val z = w.val z) : u = w := by
  cases u; cases w; congr; funext z; exact h z

/-- The constant `c`, that is `c` times the identity element. -/
def C (c : R) : GR R m := ⟨fun z => if z = 0 then c else 0⟩

/-- `c` times the group element `a`. -/
def mono (c : R) (a : Fin m) : GR R m := ⟨fun z => if z = a then c else 0⟩

instance : Add (GR R m) := ⟨fun u w => ⟨fun z => u.val z + w.val z⟩⟩
instance : Neg (GR R m) := ⟨fun u => ⟨fun z => -u.val z⟩⟩
instance : Sub (GR R m) := ⟨fun u w => ⟨fun z => u.val z - w.val z⟩⟩
instance : Mul (GR R m) := ⟨fun u w => ⟨fun z => fsum (fun i => u.val i * w.val (z - i))⟩⟩
instance : NatCast (GR R m) := ⟨fun n => C (n : R)⟩
instance : IntCast (GR R m) := ⟨fun n => C (n : R)⟩
instance (n : Nat) : OfNat (GR R m) n := ⟨C (OfNat.ofNat n)⟩
instance : SMul Nat (GR R m) := ⟨fun n u => (n : GR R m) * u⟩
instance : SMul Int (GR R m) := ⟨fun n u => (n : GR R m) * u⟩

def npow (u : GR R m) : Nat → GR R m
  | 0 => 1
  | n + 1 => npow u n * u

instance : HPow (GR R m) Nat (GR R m) := ⟨npow⟩

@[simp] theorem add_val (u w : GR R m) (z : Fin m) : (u + w).val z = u.val z + w.val z := rfl
@[simp] theorem neg_val (u : GR R m) (z : Fin m) : (-u).val z = -u.val z := rfl
@[simp] theorem sub_val (u w : GR R m) (z : Fin m) : (u - w).val z = u.val z - w.val z := rfl
theorem mul_val (u w : GR R m) (z : Fin m) :
    (u * w).val z = fsum (fun i => u.val i * w.val (z - i)) := rfl
@[simp] theorem C_val (c : R) (z : Fin m) : (C c : GR R m).val z = if z = 0 then c else 0 := rfl
@[simp] theorem mono_val (c : R) (a z : Fin m) :
    (mono c a : GR R m).val z = if z = a then c else 0 := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : GR R m) = C (OfNat.ofNat n) := rfl
theorem natCast_def (n : Nat) : ((n : Nat) : GR R m) = C (n : R) := rfl
theorem intCast_def (n : Int) : ((n : Int) : GR R m) = C (n : R) := rfl
theorem pow_zero' (u : GR R m) : u ^ 0 = 1 := rfl
theorem pow_succ' (u : GR R m) (n : Nat) : u ^ (n + 1) = u ^ n * u := rfl

/-- Multiplying by a constant is pointwise. -/
theorem C_mul_val (c : R) (u : GR R m) (z : Fin m) : (C c * u).val z = c * u.val z := by
  rw [mul_val]
  have : ∀ i, (C c : GR R m).val i * u.val (z - i) = if i = 0 then c * u.val z else 0 := by
    intro i; by_cases h : i = 0
    · subst h; simp; grind
    · simp [h]; grind
  rw [fsum_congr this, fsum_delta]

theorem mul_C_val (u : GR R m) (c : R) (z : Fin m) : (u * C c).val z = u.val z * c := by
  rw [mul_val]
  have : ∀ i, u.val i * (C c : GR R m).val (z - i) = if i = z then u.val z * c else 0 := by
    intro i; by_cases h : i = z
    · subst h; simp
    · have : z - i ≠ 0 := by intro e; apply h; grind
      simp [h, this]; grind
  rw [fsum_congr this, fsum_delta]

theorem mul_comm' (u w : GR R m) : u * w = w * u := by
  ext z
  rw [mul_val, mul_val, ← fsum_reflect z (fun i => w.val i * u.val (z - i))]
  apply fsum_congr; intro i
  have : z - (z - i) = i := by grind
  rw [this]; grind

theorem mul_assoc' (u w x : GR R m) : u * w * x = u * (w * x) := by
  ext z
  simp only [mul_val]
  -- ∑ᵢ (∑ⱼ u j w (i - j)) x (z - i) = ∑ⱼ u j ∑ᵢ w (i - j) x (z - i)
  rw [fsum_congr (fun i => (fsum_mul_right (x.val (z - i)) (fun j => u.val j * w.val (i - j))).symm),
    fsum_comm]
  apply fsum_congr; intro j
  rw [← fsum_mul_left]
  rw [← fsum_shift j]
  apply fsum_congr; intro l
  have e1 : l + j - j = l := by grind
  have e2 : z - (l + j) = z - j - l := by grind
  rw [e1, e2]; grind

theorem left_distrib' (u w x : GR R m) : u * (w + x) = u * w + u * x := by
  ext z
  simp only [mul_val, add_val]
  rw [← fsum_add]; apply fsum_congr; intro i; grind

theorem zero_mul' (u : GR R m) : 0 * u = 0 := by
  ext z
  rw [ofNat_def, C_mul_val]; simp; grind

theorem mul_one' (u : GR R m) : u * 1 = u := by
  ext z; rw [ofNat_def, mul_C_val]; grind

instance instCommRing : CommRing (GR R m) where
  add_zero u := by ext z; simp [ofNat_def]; grind
  add_comm u w := by ext z; simp; grind
  add_assoc u w x := by ext z; simp; grind
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul u := by rw [mul_comm', mul_one']
  right_distrib u w x := by rw [mul_comm', left_distrib', mul_comm' x, mul_comm' x]
  mul_zero u := by rw [mul_comm', zero_mul']
  left_distrib := left_distrib'
  zero_mul := zero_mul'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    ext z; simp [ofNat_def]; split
    · exact Semiring.ofNat_succ n
    · grind
  ofNat_eq_natCast n := by
    rw [ofNat_def, natCast_def]; congr 1; exact Semiring.ofNat_eq_natCast n
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel u := by ext z; simp [ofNat_def]; grind
  sub_eq_add_neg u w := by ext z; simp; grind
  neg_zsmul i u := by
    show ((-i : Int) : GR R m) * u = -(((i : Int) : GR R m) * u)
    ext z; rw [intCast_def, intCast_def, C_mul_val]; simp [C_mul_val]; grind
  zsmul_natCast_eq_nsmul n u := by
    show (((n : Int) : Int) : GR R m) * u = ((n : Nat) : GR R m) * u
    rw [intCast_def, natCast_def]; congr 2; exact Ring.intCast_natCast n
  intCast_ofNat n := by
    rw [intCast_def, ofNat_def]; congr 1; exact Ring.intCast_ofNat n
  intCast_neg i := by
    ext z; rw [intCast_def, intCast_def]; simp; split
    · exact Ring.intCast_neg i
    · grind
  mul_comm := mul_comm'

instance instIsCharP {p : Nat} [IsCharP R p] : IsCharP (GR R m) p :=
  IsCharP.mk' p (GR R m) (by
    intro x
    rw [ofNat_def, show (0 : GR R m) = C (OfNat.ofNat 0) from rfl]
    constructor
    · intro h
      have := congrArg (fun u : GR R m => u.val 0) h
      simp at this
      exact (IsCharP.ofNat_eq_zero_iff p x).mp this
    · intro h
      have : (OfNat.ofNat x : R) = OfNat.ofNat 0 := (IsCharP.ofNat_ext_iff p).mpr (by simp [h])
      rw [this])

/-! ### Scaling the indices, and Frobenius -/

section Frobenius

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

/-- `pull s u = (z ↦ u (s z))`. -/
def pull (s : Fin m) (u : GR R m) : GR R m := ⟨fun z => u.val (s * z)⟩

@[simp] theorem pull_val (s : Fin m) (u : GR R m) (z : Fin m) : (pull s u).val z = u.val (s * z) :=
  rfl

theorem pull_add (s : Fin m) (u w : GR R m) : pull s (u + w) = pull s u + pull s w := rfl

theorem pull_mul (s s' : Fin m) (h : s' * s = 1) (u w : GR R m) :
    pull s (u * w) = pull s u * pull s w := by
  ext z
  simp only [pull_val, mul_val]
  rw [← fsum_unit s s' h (fun i => u.val i * w.val (s * z - i))]
  apply fsum_congr; intro i
  have : s * z - s * i = s * (z - i) := by grind
  simp only [this]

theorem pull_one (s s' : Fin m) (h : s' * s = 1) : pull s (1 : GR R m) = 1 := by
  ext z
  simp only [pull_val, ofNat_def, C_val]
  by_cases hz : z = 0
  · subst hz; simp [show s * (0 : Fin m) = 0 by grind]
  · have : ¬ s * z = 0 := fun e => hz (by grind)
    simp [hz, this]

theorem pull_pull (s t : Fin m) (u : GR R m) : pull s (pull t u) = pull (t * s) u := by
  ext z; simp only [pull_val]; congr 1; grind

theorem pull_id (u : GR R m) : pull 1 u = u := by
  ext z; simp only [pull_val]; congr 1; grind

theorem pull_pow (s s' : Fin m) (h : s' * s = 1) (u : GR R m) (n : Nat) :
    pull s (u ^ n) = pull s u ^ n := by
  induction n with
  | zero => exact pull_one s s' h
  | succ n ih => rw [pow_succ', pow_succ', pull_mul s s' h, ih]

theorem pull_inj (s s' : Fin m) (h : s' * s = 1) (u : GR R m) (hu : pull s u = 0) : u = 0 := by
  have := congrArg (pull s') hu
  rw [pull_pull, show s * s' = 1 by grind, pull_id] at this
  rw [this]; ext z; simp [ofNat_def]

theorem mono_mul_mono (c d : R) (a b : Fin m) : mono c a * mono d b = mono (c * d) (a + b) := by
  ext z
  rw [mul_val]
  have : ∀ i, (mono c a : GR R m).val i * (mono d b : GR R m).val (z - i) =
      if i = a then (if z = a + b then c * d else 0) else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      have e : (z - i = b) ↔ (z = i + b) := by constructor <;> intro e <;> grind
      by_cases hz : z = i + b
      · subst hz; simp [show i + b - i = b by grind]
      · simp [hz, e]; grind
    · simp [hi]; grind
  rw [fsum_congr this, fsum_delta]; simp

theorem mono_zero_eq_C (c : R) : (mono c 0 : GR R m) = C c := rfl

theorem pow_mul' (u : GR R m) (a b : Nat) : u ^ (a * b) = (u ^ a) ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, Semiring.pow_add, ih, pow_succ']

theorem ofNat_succ_fin (n : Nat) : Fin.ofNat m (n + 1) = Fin.ofNat m n + 1 := by
  apply Fin.ext
  show (n + 1) % m = (n % m + 1 % m) % m
  rw [Nat.add_mod]

theorem mono_pow (c : R) (a : Fin m) (n : Nat) :
    (mono c a : GR R m) ^ n = mono (c ^ n) (Fin.ofNat m n * a) := by
  induction n with
  | zero =>
    rw [pow_zero']; ext z
    simp only [ofNat_def, C_val, mono_val]
    have : Fin.ofNat m 0 * a = 0 := by
      have : Fin.ofNat m 0 = 0 := by ext; simp [Fin.ofNat]
      rw [this]; grind
    rw [this, Semiring.pow_zero]
  | succ n ih =>
    rw [pow_succ', ih, mono_mul_mono, ofNat_succ_fin, Semiring.pow_succ]
    congr 1; grind

/-- Truncation to the indices below `k`. -/
def trunc (k : Nat) (u : GR R m) : GR R m := ⟨fun z => if z.val < k then u.val z else 0⟩

theorem trunc_zero (u : GR R m) : trunc 0 u = 0 := by
  ext z; simp [trunc, ofNat_def]

theorem trunc_succ (k : Nat) (hk : k < m) (u : GR R m) :
    trunc (k + 1) u = trunc k u + mono (u.val (Fin.ofNat m k)) (Fin.ofNat m k) := by
  ext z
  simp only [trunc, add_val, mono_val]
  have e : (z = Fin.ofNat m k) ↔ z.val = k := by
    constructor
    · intro e; subst e; simp [Fin.ofNat, Nat.mod_eq_of_lt hk]
    · intro e; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hk, e]
  by_cases h1 : z.val < k
  · have : ¬ z.val = k := by omega
    simp [h1, show z.val < k + 1 by omega, e, this]; grind
  · by_cases h2 : z.val = k
    · have hz : z = Fin.ofNat m k := e.mpr h2
      simp [h2, e]; rw [← hz]; grind
    · simp [h1, h2, e, show ¬ z.val < k + 1 by omega]; grind

theorem trunc_all (u : GR R m) : trunc m u = u := by
  ext z; simp [trunc]

/-- Frobenius: if `(a + b) ^ p = a ^ p + b ^ p` and `c ^ p = c` on `R`, then `u ^ p` is `u` with
its indices multiplied by `p`. -/
theorem frob {p : Nat} (hp : 1 ≤ p) (s : Fin m) (hs : s * Fin.ofNat m p = 1)
    (hadd : ∀ a b : GR R m, (a + b) ^ p = a ^ p + b ^ p) (hc : ∀ c : R, c ^ p = c)
    (u : GR R m) : u ^ p = pull s u := by
  have h0 : (0 : GR R m) ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ']; grind
  have hmono : ∀ (c : R) (a : Fin m), (mono c a : GR R m) ^ p = pull s (mono c a) := by
    intro c a
    rw [mono_pow, hc]
    ext z
    simp only [mono_val, pull_val]
    have : (z = Fin.ofNat m p * a) ↔ (s * z = a) := by
      constructor
      · intro e; subst e; grind
      · intro e; subst e; grind
    by_cases hz : z = Fin.ofNat m p * a <;> simp [hz] <;> grind
  have key : ∀ k, k ≤ m → trunc k u ^ p = pull s (trunc k u) := by
    intro k
    induction k with
    | zero => intro _; rw [trunc_zero, h0]; ext z; simp [ofNat_def]
    | succ k ih =>
      intro hk
      rw [trunc_succ k (by omega), hadd, ih (by omega), hmono, pull_add]
  rw [← trunc_all u]
  exact key m (Nat.le_refl m)

theorem frob_iter {p : Nat} (s : Fin m) (hfrob : ∀ u : GR R m, u ^ p = pull s u) (u : GR R m) :
    ∀ j : Nat, u ^ (p ^ j) = pull (s ^ j) u
  | 0 => by
    rw [Nat.pow_zero, Semiring.pow_zero, pull_id]
    show u ^ (0 + 1) = u
    rw [pow_succ', pow_zero']; grind
  | j + 1 => by
    rw [Nat.pow_succ, pow_mul', frob_iter s hfrob u j, hfrob, pull_pull, Semiring.pow_succ]

/-- Let `e` be idempotent, `p ≥ 2`, `u ^ p = pull s u` for all `u`, and `s ^ K = 1` with
`K ≥ 1`. If every idempotent `f` of `e · R[ℤ/m]` with `pull s f = f` is `0` or `e`, then
`e · R[ℤ/m]` has no zero divisors. -/
theorem domain_of_fix {p : Nat} (hp : 2 ≤ p) (s : Fin m) (K : Nat) (hK : 1 ≤ K)
    (hsK : s ^ K = 1) (hfrob : ∀ u : GR R m, u ^ p = pull s u) (e : GR R m)
    (hfix : ∀ f : GR R m, f * e = f → pull s f = f → f * f = f → f = 0 ∨ f = e)
    (u w : GR R m) (hu : u * e = u) (hw : w * e = w) (huw : u * w = 0) : u = 0 ∨ w = 0 := by
  have hQ : ∀ x : GR R m, x ^ (p ^ K) = x := by
    intro x; rw [frob_iter s hfrob x K, hsK, pull_id]
  obtain ⟨N, hN⟩ : ∃ N, p ^ K = N + 2 := by
    have : 2 ≤ p ^ K := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (Nat.pow_one p).symm
        _ ≤ p ^ K := Nat.pow_le_pow_right (by omega) hK
    exact ⟨p ^ K - 2, by omega⟩
  have hu2 : u ^ (N + 2) = u := by rw [← hN]; exact hQ u
  let f := u ^ (N + 1)
  have hf1 : f * e = f := by
    show u ^ (N + 1) * e = u ^ (N + 1)
    rw [pow_succ']; grind
  have hfu : f * u = u := by
    show u ^ (N + 1) * u = u
    rw [← pow_succ']; exact hu2
  have hf2 : f * f = f := by
    show u ^ (N + 1) * u ^ (N + 1) = u ^ (N + 1)
    rw [show u ^ (N + 1) * u ^ (N + 1) = (u ^ (N + 1) * u) * u ^ N by rw [pow_succ']; grind,
      hfu, pow_succ']; grind
  have hfp : ∀ n, f ^ (n + 1) = f := by
    intro n; induction n with
    | zero => rw [pow_succ', pow_zero']; grind
    | succ n ih => rw [pow_succ', ih, hf2]
  have hf3 : pull s f = f := by
    rw [← hfrob f]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq, hfp]
  rcases hfix f hf1 hf3 hf2 with h | h
  · left
    rw [← hfu, h]; grind
  · right
    have : w = w * f := by rw [h, hw]
    rw [this]
    show w * u ^ (N + 1) = 0
    rw [pow_succ']
    grind

end Frobenius

/-! ### Coefficient maps, the sum of the coefficients, and the all-ones element -/

section Maps

set_option linter.unusedSectionVars false

variable {R S : Type} [CommRing R] [CommRing S] {m : Nat} [NeZero m]

theorem rsum_hom (φ : R → S) (h0 : φ 0 = 0) (hadd : ∀ a b, φ (a + b) = φ a + φ b) (n : Nat)
    (f : Nat → R) : φ (rsum n f) = rsum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [rsum_succ, rsum_succ, hadd, ih]

/-- Apply `φ` to every coefficient. -/
def map (φ : R → S) (u : GR R m) : GR S m := ⟨fun z => φ (u.val z)⟩

@[simp] theorem map_val (φ : R → S) (u : GR R m) (z : Fin m) : (map φ u).val z = φ (u.val z) := rfl

theorem map_mul (φ : R → S) (h0 : φ 0 = 0) (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (u w : GR R m) :
    map φ (u * w) = map φ u * map φ w := by
  ext z
  simp only [map_val, mul_val, fsum]
  rw [rsum_hom φ h0 hadd]
  exact rsum_congr (fun i _ => hmul _ _)

/-- The sum of the coefficients. -/
def aug (u : GR R m) : R := fsum u.val

/-- The element whose coefficients are all `1`. -/
def T : GR R m := ⟨fun _ => 1⟩

theorem T_mul_val (u : GR R m) (z : Fin m) : (T * u).val z = aug u := by
  rw [mul_val]; unfold aug
  rw [← fsum_reflect z u.val]
  apply fsum_congr; intro i; simp [T]; grind

theorem aug_mul (u w : GR R m) : aug (u * w) = aug u * aug w := by
  unfold aug
  rw [show (u * w).val = fun z => fsum (fun i => u.val i * w.val (z - i)) from rfl, fsum_comm,
    ← fsum_mul_right]
  apply fsum_congr; intro i
  rw [← fsum_mul_left, ← fsum_shift i (fun z => u.val i * w.val (z - i))]
  apply fsum_congr; intro z
  simp only [show z + i - i = z by grind]

theorem aug_pull (s s' : Fin m) (h : s' * s = 1) (u : GR R m) : aug (pull s u) = aug u := by
  unfold aug; exact fsum_unit s s' h u.val

/-- The coefficient of the identity in `u * pull (-1) u` is the sum of the squares. -/
theorem corr_zero (u : GR R m) : (u * pull (-1) u).val 0 = fsum (fun i => u.val i * u.val i) := by
  rw [mul_val]; apply fsum_congr; intro i
  show u.val i * u.val ((-1) * (0 - i)) = u.val i * u.val i
  congr 2; grind

end Maps

/-! ### Deciding equalities; idempotents fixed by Frobenius -/

section Fields

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

instance [DecidableEq R] : DecidableEq (GR R m) := fun u w =>
  decidable_of_iff (∀ z, u.val z = w.val z) ⟨fun h => GR.ext h, fun h _ => h ▸ rfl⟩

theorem zero_val (z : Fin m) : (0 : GR R m).val z = 0 := by
  simp [ofNat_def]

theorem rsum_val (n : Nat) (F : Nat → GR R m) (z : Fin m) :
    (rsum n F).val z = rsum n (fun k => (F k).val z) := by
  induction n with
  | zero => exact zero_val z
  | succ n ih => rw [rsum_succ, rsum_succ, add_val, ih]

theorem C_add (a b : R) : (C (a + b) : GR R m) = C a + C b := by
  ext z; simp only [C_val, add_val]; split <;> grind

theorem C_mul (a b : R) : (C (a * b) : GR R m) = C a * C b := by
  ext z; rw [C_mul_val]; simp only [C_val]; split <;> grind

theorem C_zero : (C 0 : GR R m) = 0 := by
  ext z; rw [zero_val]; simp

theorem C_one : (C 1 : GR R m) = 1 := rfl

theorem C_rsum (n : Nat) (f : Nat → R) :
    (C (rsum n f) : GR R m) = rsum n (fun k => C (f k)) := by
  induction n with
  | zero => exact C_zero
  | succ n ih => rw [rsum_succ, rsum_succ, C_add, ih]

theorem mul_T_val (u : GR R m) (z : Fin m) : (u * T).val z = aug u := by
  rw [mul_comm', T_mul_val]

/-- The indicator function of the class `k` of `cls`. -/
def orb (cls : Fin m → Nat) (k : Nat) : GR R m := ⟨fun z => if cls z = k then 1 else 0⟩

theorem pull_inv_pow (s : Fin m) (f : GR R m) (hf : pull s f = f) :
    ∀ (n : Nat) (z : Fin m), f.val (s ^ n * z) = f.val z
  | 0, z => by rw [Semiring.pow_zero, show (1 : Fin m) * z = z by grind]
  | n + 1, z => by
    rw [Semiring.pow_succ, show s ^ n * s * z = s ^ n * (s * z) by grind, pull_inv_pow s f hf n]
    exact congrArg (fun u : GR R m => u.val z) hf

/-- If every `z` is `s ^ ex z * rep (cls z)`, an element fixed by `pull s` is constant on the
classes of `cls`. -/
theorem orbit_expand (s : Fin m) (nO : Nat) (cls : Fin m → Nat) (rep : Nat → Fin m)
    (ex : Fin m → Nat) (hcert : ∀ z, cls z < nO ∧ s ^ ex z * rep (cls z) = z) (f : GR R m)
    (hf : pull s f = f) : f = rsum nO (fun k => C (f.val (rep k)) * orb cls k) := by
  ext z
  rw [rsum_val]
  have : ∀ k, k < nO → (C (f.val (rep k)) * orb cls k).val z =
      if k = cls z then f.val (rep k) else 0 := by
    intro k _; rw [C_mul_val]; simp only [orb]
    by_cases h : cls z = k
    · subst h; simp; grind
    · simp [h, Ne.symm h]; grind
  rw [rsum_congr this, rsum_delta nO (cls z) _ (hcert z).1]
  have := pull_inv_pow s f hf (ex z) (rep (cls z))
  rw [(hcert z).2] at this; exact this

/-- Let `e` be idempotent and let `orb k * e = λ k * e` for every class `k` of `pull s`. If
`R` has only the idempotents `0` and `1` and `e` has an invertible coefficient, then the only
idempotents of `e · R[ℤ/m]` fixed by `pull s` are `0` and `e`. -/
theorem fix_of_orbits (s : Fin m) (nO : Nat) (cls : Fin m → Nat) (rep : Nat → Fin m)
    (ex : Fin m → Nat) (hcert : ∀ z, cls z < nO ∧ s ^ ex z * rep (cls z) = z)
    (e : GR R m) (he : e * e = e) (lam : Nat → R)
    (horb : ∀ k, k < nO → orb cls k * e = C (lam k) * e)
    (z0 : Fin m) (inv : R) (hinv : e.val z0 * inv = 1)
    (hidem : ∀ μ : R, μ * μ = μ → μ = 0 ∨ μ = 1)
    (f : GR R m) (hfe : f * e = f) (hfs : pull s f = f) (hff : f * f = f) : f = 0 ∨ f = e := by
  have hexp := orbit_expand s nO cls rep ex hcert f hfs
  obtain ⟨μ, hμ⟩ : ∃ μ : R, f = C μ * e := by
    refine ⟨rsum nO (fun k => f.val (rep k) * lam k), ?_⟩
    calc f = rsum nO (fun k => C (f.val (rep k)) * orb cls k) * e :=
          hfe.symm.trans (congrArg (· * e) hexp)
      _ = C (rsum nO (fun k => f.val (rep k) * lam k)) * e := by
        rw [← rsum_mul_right, C_rsum, ← rsum_mul_right]
        apply rsum_congr; intro k hk
        rw [C_mul, mul_assoc', horb k hk]; grind
  have h2 : C (μ * μ) * e = C μ * e := by
    rw [C_mul, ← hμ]
    calc C μ * C μ * e = C μ * e * (C μ * e) := by rw [← he]; grind
      _ = f := by rw [← hμ, hff]
  have h3 := congrArg (fun u : GR R m => u.val z0) h2
  simp only [C_mul_val] at h3
  have h4 : μ * μ = μ := by
    calc μ * μ = μ * μ * (e.val z0 * inv) := by rw [hinv]; grind
      _ = μ * (e.val z0 * inv) := by grind
      _ = μ := by rw [hinv]; grind
  rcases hidem μ h4 with h | h
  · left; rw [hμ, h, C_zero]; grind
  · right; rw [hμ, h, C_one]; grind

end Fields

end GR

end CyclicHadamard
