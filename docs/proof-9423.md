# The proof for v = 9423

(v, k, λ, n) = (9423, 4711, 2355, 2356), with v = 3³ · 349 and n = 2² · 19 · 31. Lean names are in
brackets. The proof is in `lean/CyclicHadamard/V9423.lean`; the lemmas about images that it shares
with `V8835.lean` are in `Image.lean`.

**1. 1135 is a multiplier.** Take n₁ = n = 2356 > λ. Then gcd(n₁, v) = 1, the primes dividing n₁
are 2, 19 and 31, and 1135 ≡ 2⁷²⁰ ≡ 19³⁹ ≡ 31¹⁸ (mod 9423). By the Second Multiplier Theorem,
1135 is a multiplier: D(1135x + s) = D(x) for some s. [`multiplier`]

**2. 27 divides s.** 1135 ≡ 1 (mod 27), so the image b(z) = #{j < 349 : z + 27j ∈ D} on ℤ/27
satisfies b(z + s) = b(z). If 27 ∤ s, the autocorrelation of b at the shift s would be Σ b². But
it is 349 · 2355 = 821895 at every nonzero shift, and Σ b² = 4711 + 348 · 2355 = 824251.
[`img_shift`, `shift_dvd`, `img_corr_value`]

**3. A fixed translate.** Write s = 27s′. Then g ≡ −241s′ (mod 349) satisfies 1134g + s ≡ 0
(mod 9423), since 1134 = 27 · 42 and 42 · 241 ≡ 1 (mod 349). So E(x) = D(x + g) satisfies
E(1135x) = E(x). [`shiftOf_spec`, `fixed_translate`]

**4. The image of E in ℤ/27 is ≡ 0 or 1 (mod 29).** 1135 ≡ 1 (mod 27) and 1135 ≡ 88 (mod 349),
where 88 has order 29. So x ↦ 1135x maps each fibre {z + 27j} to itself. Its fixed point is
j ≡ −z/27 (mod 349), and it sends that point plus r to that point plus 88r. Each fibre is
therefore one fixed point and twelve 29-cycles, and E is constant on each cycle.
[`fib_mul`, `orbit_cert`, `counts`, `img_mod29`]

**5. Arithmetic.** Now Σ b = 4711 and Σ b² = 824251, so with q(b) = (b − 174)(b − 175),

  Σ q(b) = 824251 − 349 · 4711 + 27 · 30450 = 2262.

For 0 ≤ b ≤ 349 with b ≡ 0 or 1 (mod 29), q(b) is 0 (b = 174, 175), 812 (b = 146, 203),
870 (b = 145, 204) or at least 3306. A term of 3306 or more is impossible, and 812A + 870B = 2262
has no solution. [`q_table`, `no_fixed`, `no_cyclic_difference_set`]

## Relation to the paper

The paper excludes 9423 by showing that no admissible image exists in ℤ/1047. The Lean proof
takes a shorter route through ℤ/27, using the multiplier 1135 rather than the characters of order
349 and 1047. Both rest on the Second Multiplier Theorem.

## What the kernel computes

`multiplier` (the three powers and the primes dividing 2356), `fib_mul` (27 · 349 cases),
`orbit_cert` (349 cases), `counts` (13 classes) and `q_table` (350 values) are evaluated with
`decide +kernel`. Everything else is ordinary proof. The file takes about 14 seconds.
