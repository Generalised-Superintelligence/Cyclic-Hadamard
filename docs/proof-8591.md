# A short proof for v = 8591

(v, k, λ, n) = (8591, 4295, 2147, 2148), with v = 11² · 71 and n = 2² · 3 · 179. This proof is
written out but **not yet formalised in Lean**. It uses neither a multiplier theorem nor a class
group, and no bound on the entries of the image. It follows the pattern of the argument for 15851
in GSI-R-0019: a partial descent through primes that stay inert from ℚ(ζ₁₁) to ℚ(ζ₁₂₁).

**Setup.** Let b be the image of D in ℤ/121, so that |χ(b)|² = n for every nontrivial character χ
of ℤ/121. Let P = 11ℤ/121. For r ∈ {0, …, 10}, let a_r = Σ_j b(r + 11j) yʲ be the restriction of b
to the coset r + P. Let ζ be a primitive 121st root of unity, ω = ζ¹¹, K = ℚ(ω) and L = ℚ(ζ). For
χ with χ(1) = ζ,

  χ(b) = Σ_r ζʳ α_r,   α_r = a_r(ω) ∈ ℤ[ω],   and ℤ[ζ] = ⊕_{r<11} ζʳ ℤ[ω].

α_r = 0 exactly when a_r is constant on its coset.

**1. Two inert primes.** 2 has order 10 modulo 11 and 110 modulo 121, so 2 is inert in L. As 4 ∥ n,
χ(b) ∈ 2ℤ[ζ], and so every α_r ∈ 2ℤ[ω]. Next, 179 ≡ 3 (mod 11) has order 5 modulo 11 and 55
modulo 121. So 179 = R R̄ in K, with two primes of degree 5 that complex conjugation exchanges (−1
is not a square modulo 11), and each of them stays prime in L. As 179 ∥ n, χ(b) lies in exactly one
of Rℤ[ζ] and R̄ℤ[ζ]; call it R′ℤ[ζ]. Since R′ℤ[ζ] = ⊕ ζʳ R′, every α_r ∈ R′. Hence every α_r lies
in 2R′, an ideal of norm 2¹⁰ · 179⁵.

**2. At most three cosets are not constant.** The 11 characters with χ(1)¹¹ = ω give, by
orthogonality, Σ_r α_r ᾱ_r = n = 2148 in K. Taking the trace to ℚ,
Σ_r Tr(α_r ᾱ_r) = 10 · 2148 = 21480. For a nonzero α ∈ 2R′, (α) ⊆ 2R′ gives |N(α)| ≥ 2¹⁰ · 179⁵,
and by the inequality of the means

  Tr(α ᾱ) = Σ_σ |σ(α)|² ≥ 10 · |N(α)|^{1/5} ≥ 10 · 4 · 179 = 7160.

As 3 · 7160 = 21480, at most three α_r are nonzero.

**3. Exactly one is.** Since |χ(b)|² = n for all 11 characters above ω, the sequence
f(r) = ζʳ α_r on ℤ/11 has zero periodic autocorrelation at every nonzero shift. If its support has
two or three elements, some nonzero difference occurs exactly once among the ordered pairs of the
support. (With three elements the differences are ±x, ±y, ±z with x + y + z = 0; if each value
occurred twice, all six would lie in {d, −d}, forcing 3d = 0 in ℤ/11.) The autocorrelation at that
difference is then a single product of two nonzero numbers, a contradiction. The support is not
empty, because Σ_r |α_r|² = 2148. So exactly one coset, r₀ + P, carries a non-constant a_r.

**4. The image in ℤ/11.** For r ≠ r₀, a_r is constant, so the image b′ of D in ℤ/11 (fibre size
781) satisfies b′(r) = Σ_j a_r(j) ≡ 0 (mod 11) at ten of its eleven points.

**5. Arithmetic.** Σ b′ = k = 4295 ≡ 5 (mod 11) and Σ b′² = k + 780λ = 1678955. Write
b′(r) = 11c_r for r ≠ r₀ and b′(r₀) = 11c + 5. Then Σ_{r≠r₀} c_r = 390 − c, and with
Q = Σ_{r≠r₀} c_r²,

  11(Q + c²) + 10c = 152630.

Modulo 11 this gives c ≡ 6. By Cauchy–Schwarz, 10Q ≥ (390 − c)², which gives
121c² − 8480c + 146800 ≤ 0, that is 31.2 ≤ c ≤ 38.9. No integer c ≡ 6 (mod 11) lies in that
range (c = 39 misses by 121). This contradiction proves that no cyclic (8591, 4295, 2147)
difference set exists. ∎

## Checks

- Every number above is recomputed by a short script; for each c ≡ 6 (mod 11) the required Q is
  below the least possible value (c = 28: 13066 against 13106; c = 39: 12319 against 12321).
- A separate, independent check re-derived every step and found no gap. On the Singer sets (63, 31, 15)
  and (4095, 2047, 1023) the same template at p = 3 finds exactly one non-constant coset, as it
  should.
- The result agrees with the earlier computations: the images in ℤ/11 exist (4 up to translation),
  none has ten entries divisible by 11, and there is no image in ℤ/121 even without bounds on the
  entries.

## What a Lean proof needs

Steps 3 to 5 are elementary. Step 1 needs Rℤ[ζ] to be prime, that is, the ring
F_179[x]/(f(x)) to be a field, where f is a factor of degree 55 of Φ₁₂₁ modulo 179. Step 2 needs
the inequality of the means over the ten embeddings of K, or an explicit generator π of R with
ππ̄ = 179, which would make the bound a sum-of-squares identity. Neither fits in core Lean without a
library for finite fields, so this value is not yet formalised.
