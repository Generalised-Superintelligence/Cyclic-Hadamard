# The proof for v = 3439

(v, k, λ, n) = (3439, 1719, 859, 860), with v = 19 · 181 and n = 2² · 5 · 43. Lean names are in
brackets. The proof is in `lean/CyclicHadamard/V3439.lean`. The group-ring data are in
`V3439Data.lean`, `V3439F5.lean` and `V3439F43.lean`, and the arithmetic of the quartic field in
`V3439Mod.lean`, `V3439Certs.lean` and `V3439Arith.lean`. Like the proof for 8591, it uses no
multiplier theorem and has no hypothesis.

**Setup.** Let b ∈ ℤ[ℤ/181] be the image of D (fibre size 19). Its autocorrelation is 17181 at 0
and 16321 at every other shift, that is, b b̄ = 860 + 16321 T, where b̄(y) = b(−y) and T is the sum
of all group elements [`corr_bZ`]; the augmentation of b is 1719 [`aug_bZ`].

Let H = ⟨34⟩, the subgroup of order 45 of (ℤ/181)ˣ, and let O_k (k < 4) be the indicator of the
coset 2ᵏH. Under a character of order 181, O_k maps to the Gaussian period η_k, and
η₀, …, η₃ is a ℤ-basis of the ring of integers O_M of the cyclic quartic field M ⊂ ℚ(ζ₁₈₁).
`OM` is ℤ⁴ with the multiplication of the periods; the multiplication table is checked against
ℤ[ℤ/181], where O_i O_j = Σ_k m_ijk O_k + d_ij T [`tab00_val` … `tab33_val`], so emb(x) = Σ x_k O_k satisfies
emb(x) emb(y) = emb(xy) + (multiple of T) [`emb_mul`]. Complex conjugation sends η_k to η_(k+2)
[`O_rev`, `emb_rev`].

**1. Modulo 2.** 2 is a primitive root modulo 181, so e₂ = 1 + T cuts out the field with 2¹⁸⁰
elements in F₂[ℤ/181] [`dom2`]. Modulo 2, b b̄ = T, which e₂ annihilates, so (b e₂)(b̄ e₂) = 0 and
b e₂ = 0, because e₂ is fixed by x ↦ x⁻¹. Hence b ≡ b T = 1719 T: every coefficient of b is odd
[`two_odd`]. Write b = T + 2Y [`b_eq`]. Then the augmentation of Y is 769 [`aug_Y`] and

  Y Ȳ = 215 + 3266 T. [`Y_norm`]

**2. The norm to M.** Let Z = Π_{i<45} Y^(34^i), where Y^(s)(z) = Y(sz) [`Z`]. Z is fixed by H
[`Z_fix`], so Z = cT + emb(α) for some c ∈ ℤ and α ∈ O_M [`expand`]. Since every Y^(34^i) has norm
215 + 3266T, Z Z̄ = (215 + 3266T)⁴⁵ = 215⁴⁵ + c′T [`Z_norm`, `pow_CT`], and comparing the two
expressions gives

  α ᾱ = 215⁴⁵ = 5⁴⁵ · 43⁴⁵ in O_M. [`norm_alpha`]

**3. Modulo 5 and 43.** 5 has order 15 modulo 181. Let e₅ ∈ F₅[ℤ/181] be a primitive idempotent of
a factor of degree 15; e₅F₅[ℤ/181] is the field with 5¹⁵ elements [`dom5`]. Its conjugates
e_j = e₅^(2^j) depend on j modulo 12 [`e5_per`], and ē_j = e_(j+6) [`e5_conj`]. Modulo 5,
Y Ȳ = T, so (Y e_j)(Ȳ e_j) = 0, and Y e_j = 0 or Y e_(j+6) = 0 [`split_field`]. Let κ(j) = 1 if
Y e_j ≡ 0 (mod 5) and κ(j) = 0 otherwise [`kap`]; then κ(j) + κ(j + 6) ≥ 1 [`kap_split`].
The same holds at 43, which has order 9 modulo 181: Y Ȳ ≡ 41 T (mod 43), the conjugates of e₄₃
have period 20, and κ′(j) + κ′(j + 10) ≥ 1. Put

  a_r = κ(r) + κ(r + 4) + κ(r + 8),   b_r = κ′(r) + κ′(r + 4) + ⋯ + κ′(r + 16).

Pairing j with j + 6, and j with j + 10, gives a_r + a_(r+2) ≥ 3 and b_r + b_(r+2) ≥ 5
[`a5_pairs`, `b43_pairs`].

**4. Valuations of α.** E₅ ∈ ℤ[ℤ/181] lifts e₅ to an idempotent modulo 5⁴⁵ [`E5_red`, `E5_idem`],
on which O_k acts as multiplication by φ₀(η_k) modulo 5⁴⁵ [`E5_O0`, …, `E5_O3`], where
φ_r : O_M → ℤ/5⁴⁵ (r < 4) are the reductions at the four primes above 5, which split completely
in M [`phi_hom`]. Fix r and let F = E₅^(2^r). Since 2⁴ · 34 = 1 in ℤ/181,

  Z F⁴⁵ = Π_{i<45} (Y E₅^(2^(r+4i)))^(34^i),

and the i-th factor is divisible by 5 when κ(r + 4i) = 1. κ has period 12, so 5^(15 a_r) divides
Z F⁴⁵ [`count5`]. F is idempotent modulo 5⁴⁵, so Z F⁴⁵ ≡ Z F ≡ φ_r(α) F, and F has a unit
coefficient [`E5_unit`]. Hence 5^(15 a_r) divides φ_r(α), and likewise 43^(9 b_r) divides ψ_r(α),
where ψ_r are the reductions at the primes above 43 [`bound`, `count43`].

**5. The arithmetic of M.** The class group of M is ℤ/25 (certified by PARI/GP in
`checks/check3439.gp`; the Lean proof does not use it). The primes above 5 have classes of
order 5, so the ideal Π 𝔭_r^(15 s_r), s = (a₀, a₁, 3 − a₀, 3 − a₁), is principal; its generator π
satisfies π π̄ = 5⁴⁵ [`pi`, `pi_norm`, `pi_val`]. The ideal Π 𝔮_r^(9 t_r) above 43,
t = (b₀, b₁, 5 − b₀, 5 − b₁), is never principal: ν generates its product with an ideal 𝔟̄ of norm
5, 43 or 215, and ν ν̄ = 43⁴⁵ γ, where γ is one of eight totally positive elements of ℚ(√181)
[`nu`, `nu_norm`, `nu_val`, `gam`]. Then every image of α π̄ ν̄ at the eight primes is divisible by
5⁴⁵ or 43⁴⁵ [`part`], so β = α π̄ ν̄ / 215⁴⁵ lies in O_M [`recover_row`, `bezout`], and β β̄ = γ.

**6. No element of norm γ.** Let γ′ be the conjugate of γ in ℚ(√181). β β̄ = γ forces
Tr(γ′ β β̄) = 4 γ γ′ ∈ {20, 172, 860}. The quadratic form x ↦ Tr(γ′ x x̄) is positive definite, and
an explicit sum-of-squares identity [`sos0`, …] confines x to a box of at most 63 points; no point
of any of the eight boxes has x x̄ = γ [`box0_ok`, …, `noSol`]. This contradiction proves the
theorem [`om_contra`, `no_Y`, `main`].

## Why it works

χ(Y) has |χ(Y)|² = 215 for every character χ of order 181, so χ(Y) generates an ideal of norm
215⁹⁰ in ℚ(ζ₁₈₁), and its norm to M is α. Steps 3 and 4 locate the primes: modulo 5, each of the
twelve primes of ℚ(ζ₁₈₁) above 5 divides χ(Y) or its conjugate, and the conjugates of e₅ in the
group ring are those primes. The class group then decides: the 5-part of (α) is always principal,
the 43-part never is, and the leftover γ is a norm from O_M only if a small positive definite form
represents a small number, which it does not.

## Relation to the paper

The paper argues with ideals: (N_{K/M}(χ(D))) is 2⁴⁵ times one of 4 · 4 · 6 · 6 = 576 products of
powers of the primes of M above 5 and 43, and none of them is principal in the class group ℤ/25,
certified by PARI/GP. The Lean proof follows the same route with elements in place of ideals.
Steps 1 to 4 derive the prime pattern inside the group ring, with lower bounds a_r, b_r in place
of exact exponents. Step 5 needs no class group: π and ν are explicit, and the 5-part is
principal while the 43-part is not, which leaves γ. Step 6 replaces the non-principality of the
576 ideals by eight bounded searches.

## What the kernel computes

`V3439Data.lean`: the coset tables `certH` and `O_eq`, the multiplication table `tab00_val` … `tab33_val`, the
mod-2 idempotent and its orbit certificate (`e2_idem`, `cert2`, `e2_orb_val`). `V3439F5.lean` and
`V3439F43.lean`: the lifts `E5`, `E43` (`E5_idem`, `E5_O0`, …, `E5_unit`), the idempotents mod 5
and 43 and their orbit certificates (`cert5`, `e5_orb_val`, …), the Frobenius checks in `dom5`
and `dom43`. `V3439Certs.lean`: `phi_hom`, `psi_hom`, `pi_norm`, `pi_val`, `nu_norm`, `nu_val`,
the inverse matrices (`w5_0_inv`, …, `w43_3_inv`) and the eight box searches. All are evaluated with
`decide +kernel`; the orbit sums are written as explicit lists, so that each product costs 15, 9 or
45 terms instead of 181. `V3439Data.lean` takes about 100 seconds on its own, `V3439F5.lean`,
`V3439F43.lean` and `V3439Certs.lean` about 30 seconds each, and `V3439.lean` about 2 seconds.
