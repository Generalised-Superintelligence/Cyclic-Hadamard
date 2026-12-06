import CyclicHadamard.Sum

/-!
# Definitions

A subset of `ℤ/v` is a function `D : Nat → Bool`; only its values on `0, …, v - 1` matter.
-/

namespace CyclicHadamard

/-- `D ⊆ ℤ/v` is a cyclic `(v, k, λ)` difference set: `D` has `k` elements, and every nonzero
`g ∈ ℤ/v` equals `d₁ - d₂` for exactly `λ` pairs `(d₁, d₂)` of elements of `D`. -/
structure IsCyclicDifferenceSet (v k lam : Nat) (D : Nat → Bool) : Prop where
  card : sumTo v (fun x => (D x).toNat) = k
  diff : ∀ g, 0 < g → g < v → sumTo v (fun x => (D x && D ((x + g) % v)).toNat) = lam

/-- `t` is a multiplier of `D ⊆ ℤ/v`: `t D = D + g` for some `g`. Written with `s = -g`:
`t x + s ∈ D` exactly when `x ∈ D`. -/
def IsMultiplier (v t : Nat) (D : Nat → Bool) : Prop :=
  ∃ s, ∀ x, x < v → D ((t * x + s) % v) = D x

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The Second Multiplier Theorem, stated for cyclic groups, where the exponent is `v`:
M. Hall, *A survey of difference sets*, Proc. Amer. Math. Soc. 7 (1956) 975–986;
P. K. Menon, *Difference sets in Abelian groups*, Proc. Amer. Math. Soc. 11 (1960) 368–376.
It is Result 1.3 in D. M. Gordon and B. Schmidt, *A survey of the multiplier conjecture* (2015).

It is not proved here. The main theorem takes it as a hypothesis, so it is the only published
result the proof relies on. The conditions `0 < λ < k < v` and `gcd(t, v) = 1`, and taking `f`
in ℕ, can only make this version weaker than the published one. -/
def SecondMultiplierTheorem : Prop :=
  ∀ (v k lam n₁ t : Nat) (D : Nat → Bool), IsCyclicDifferenceSet v k lam D →
    0 < lam → lam < k → k < v →
    n₁ ∣ k - lam → Nat.gcd n₁ v = 1 → lam < n₁ → Nat.gcd t v = 1 →
    (∀ p, IsPrime p → p ∣ n₁ → ∃ f : Nat, t % v = p ^ f % v) →
    IsMultiplier v t D

theorem toNat_and (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

theorem toNat_le_one (a : Bool) : a.toNat ≤ 1 := by
  cases a <;> decide

end CyclicHadamard
