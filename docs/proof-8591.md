# The proof for v = 8591

(v, k, λ, n) = (8591, 4295, 2147, 2148), with v = 11² · 71 and n = 2² · 3 · 179. Lean names are in
brackets. The proof is in `lean/CyclicHadamard/V8591.lean`; the idempotents and the element π are
in `V8591Data.lean`, and the criterion that makes a component of a group ring a field is in
`GroupRing.lean`. Unlike the other values, this proof uses no multiplier theorem and has no
hypothesis.

**Setup.** Let b be the image of D in ℤ/121 (fibre size 71) and c its image in ℤ/11 (fibre size
781). For r < 11 let A_r ∈ ℤ[ℤ/11], A_r(j) = b(r + 11j), be the restriction of b to the coset
r + 11ℤ/121 [`A`]. The autocorrelation of b is 154585 at 0 and 152437 at every other shift, that
is, b b̄ = 2148 + 152437 T, where b̄(y) = b(−y) and T is the sum of all group elements [`corr_bZ`].
For x ∈ ℤ[ℤ/11] put

  q(x) = 11 Σ xⱼ² − (Σ xⱼ)² = Σ_{χ ≠ 1} |χ(x)|².

q(x) = 0 if x is constant, and q(x) ≥ 10 otherwise, since 2q(x) = Σᵢⱼ (xᵢ − xⱼ)² ≥ 2s(11 − s),
where s is the number of entries different from x₀ [`q_const`, `q_lb`].

**1. Modulo 2.** 2 has order 110 modulo 121, so e′F₂[ℤ/121] is a field, where e′ = 1 + ι(T) is
the idempotent of the characters of order 121 and ι(x) = x¹¹ [`dom2`]. Modulo 2, b b̄ = T, which
e′ annihilates. So (b e′)(b̄ e′) = 0, and b e′ = 0 because e′ is fixed by x ↦ x⁻¹. Hence
b = b · ι(T), that is, b(y) ≡ b(y + 11) (mod 2): every A_r is constant modulo 2. [`two_part`]

**2. Modulo 179.** 179 has order 5 modulo 11 and 55 modulo 121. Let ε₁, ε₂ ∈ F₁₇₉[ℤ/11] be the
idempotents of the two factors of degree 5 of x¹¹ − 1; x ↦ x⁻¹ exchanges them. Then ι(ε₁)F₁₇₉[ℤ/121]
is a field with 179⁵⁵ elements [`dom179`]. Modulo 179, b b̄ = 108 T, so b ι(ε₁) = 0 or
b ι(ε₂) = 0, and then A_r ε = 0 for every r, with ε = ε₁ or ε₂ [`coset`]. The element

  π = 13 + 5 Σ_{q ∈ Q} x^q,   Q = {1, 3, 4, 5, 9} the nonzero squares modulo 11,

satisfies π π̄ = 179 + 115 T, so |χ(π)|² = 179 for every nontrivial χ, and modulo 179 it vanishes
at the characters of ε₁ [`pi_norm`, `pi_e0`]. With ρ = π if ε = ε₂ and ρ = π̄ if ε = ε₁, every A_r ρ
is constant modulo 179. [`p179_part`]

**3. A bound for a non-constant coset.** Let x ∈ ℤ[ℤ/11] be constant modulo 2, with x ρ constant
modulo 179. Write x ρ = cT + 179β. Multiplying by ρ̄ shows that x and βρ̄ differ by a multiple of
T, so q(x) = q(βρ̄) = 179 q(β) [`q_mul_rev`]. β is again constant modulo 2, so β = 2γ + c′T and
q(x) = 716 q(γ). If x is not constant, neither is γ, and q(x) ≥ 7160. [`coset_bound`]

**4. At most three cosets are not constant.**

  Σ_r q(A_r) = 11 Σ b² − Σ c² = 11 · 154585 − 1678955 = 21480 = 3 · 7160,

so one, two or three of the A_r are not constant; not none, since the sum is positive.
[`q_sum`, `main`]

**5. Not two or three.** If the set S of non-constant cosets has two or three elements, some
nonzero difference t occurs exactly once among the pairs (r, r + t) in S; this is checked over all
subsets of ℤ/11 [`unique_pair`]. Split the autocorrelation of b at the shifts t + 11u, u < 11, as a
sum over r of cross-correlations of A_r and A_{r+t}. Every term but one involves a constant coset
and does not depend on u, and the total is 152437 for every u. So the remaining pair has a constant
cross-correlation [`corr_split`, `not_two_three`], which forces one of the two cosets to be constant:

*Lemma D.* If x̄ y = cT in ℤ[ℤ/11], then x or y is constant. With w = 11 − T, the product
(x̄w)(yw) is 0 and both factors have augmentation 0. In ℤ[ℤ/11] such a product vanishes only if a
factor does, by descent on Σ x² + Σ y²: modulo 2 one factor vanishes, because (1 + T)F₂[ℤ/11] is
the field with 2¹⁰ elements, and that factor is then twice an element of augmentation 0. Finally
xw = 0 means that x is constant. [`aug_domain`, `const_corr`]

**6. Not one.** If only A_{r₀} is not constant, then c(r) = 11b(r) for r ≠ r₀. With X = c(r₀) and
h(r) = b(r) for r ≠ r₀, h(r₀) = 0,

  11 Σ h + X = 4295,   121 Σ h² + X² = 1678955,   (Σ h)² ≤ 10 Σ h².

The congruences force X = 11c + 5 with c ≡ 6 (mod 11), and the last inequality then needs
31.2 ≤ c ≤ 38.9; no integer c ≡ 6 (mod 11) lies there. [`not_one`, `final_arith`]

## Why it works

2 and 179 stay inert from ℚ(ζ₁₁) to ℚ(ζ₁₂₁). So for a character of order 11, the values
α_r = χ(A_r) lie in 2R′, where R′ = (χ(ρ̄)) is a prime of ℚ(ζ₁₁) of norm 179⁵. Steps 1 and 2 are
that statement written in the group ring, and step 3 is its consequence for the norms: q(A_r) is
the trace of α_r ᾱ_r, and a nonzero element of 2R′ has trace at least 10 · 4 · 179. Steps 5 and 6
are the support argument of the earlier written proof.

## Relation to the paper

The paper excludes 8591 by showing that no image exists in ℤ/121, even without bounds on the
entries. The written proof added on 7 December 2026 used the inequality of the means over the ten
embeddings of ℚ(ζ₁₁); the Lean proof replaces it with the identity q(x) = 716 q(γ), which needs only
the element π. Neither uses a multiplier theorem or a class group.

## What the kernel computes

The idempotents and their orbit certificates (`e1_idem`, `e1_orb`, `cert179`, `ep_idem`,
`ep_orb`, `cert2`, `eb_orb`, `certb`), `pi_norm`, `pi_e0`, `pi_e0'`, `udb_all` (2¹¹ subsets) and
`final_arith` (782 values) are evaluated with `decide +kernel`. The field criterion
`fix_of_orbits` is ordinary proof. `V8591Data.lean` takes about 35 seconds, mostly for the products
in F₁₇₉[ℤ/121]; `V8591.lean` takes about 4 seconds.
