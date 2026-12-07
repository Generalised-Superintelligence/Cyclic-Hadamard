# The proof for v = 8835

(v, k, λ, n) = (8835, 4417, 2208, 2209), with v = 3 · 5 · 19 · 31 and n = 47². Lean names are in
brackets. The proof is in `lean/CyclicHadamard/V8835.lean`; the lemmas about images that it shares
with `V9423.lean` are in `Image.lean`.

**1. 47 is a multiplier.** Take n₁ = n = 2209 > λ. The only prime dividing n₁ is 47, so by the
Second Multiplier Theorem 47 is a multiplier. [`multiplier`]

**2. A fixed translate.** gcd(46, 8835) = 1, so if D(47x + s) = D(x), then g ≡ −2881s
(mod 8835) satisfies 46g + s ≡ 0, and E(x) = D(x + g) satisfies E(47x) = E(x).
[`shiftOf_spec`, `fixed_translate`]

**3. The images in ℤ/5 and ℤ/3.** Modulo 5 and modulo 3, multiplication by 47 is multiplication
by 2, so the images are constant on {1, 2, 3, 4} and on {1, 2}. With the value P at 0 and Q
elsewhere, the sum and the sum of squares give

- in ℤ/5: P + 4Q = 4417 and P² + 4Q² = 4417 + 1766 · 2208 = 3903745, so (P, Q) = (921, 874);
- in ℤ/3: P + 2Q = 4417 and P² + 2Q² = 4417 + 2944 · 2208 = 6504769, so (P, Q) = (1441, 1488).

[`img_mul`, `img_sum`, `img_corr_value`, `level5`, `level3`]

**4. The image in ℤ/15.** Multiplication by 2 has orbits {0}, {1, 2, 4, 8}, {3, 6, 12, 9},
{5, 10} and {7, 14, 13, 11} on ℤ/15. Call the values x₀, x₁, x₃, x₅, x₇. Mapping ℤ/15 onto ℤ/5
and ℤ/3 gives

  x₀ + 2x₅ = 921,   x₁ + x₃ + x₇ = 874,   x₀ + 4x₃ = 1441,

and the sum of squares is x₀² + 4x₁² + 4x₃² + 2x₅² + 4x₇² = 4417 + 588 · 2208 = 1302721. So x₀ ≡ 1
(mod 4), x₃ and x₅ are determined by x₀, and S = x₁ + x₇ = 874 − x₃. The bound
S² ≤ 2(x₁² + x₇²) leaves x₀ ∈ {277, 281, …, 325}, and of these thirteen values only x₀ = 297 has
a solution. [`img_img`, `sq_add_le`, `range15`, `key15`, `level15`]

**5. The fibre over 0.** x₀ = #(E ∩ 15ℤ/8835), and x ↦ 47x permutes 15ℤ/8835 ≅ ℤ/589 as
r ↦ 47r. On ℤ/589 that map has one fixed point, two orbits of size 9, six of size 5 and twelve
of size 45, and E is a union of orbits. So x₀ ≡ e₀ + 9e₁ + 9e₂ (mod 5) with each eᵢ ∈ {0, 1},
which is 0, 1, 3 or 4 (mod 5). But 297 ≡ 2 (mod 5).
[`orbit_cert`, `counts`, `fibre_mod5`, `no_fixed`, `no_cyclic_difference_set`]

## Relation to the paper

The paper excludes 8835 by showing that no admissible image exists in ℤ/285. The Lean proof takes
a shorter route through ℤ/15 and the fibre of order 589. Both rest on the Second Multiplier
Theorem.

## What the kernel computes

`multiplier`, the quadratics in `level5` (1105 cases) and `level3` (2209 cases), `range15`
(590 cases), `key15` (13 · 590 cases), `orbit_cert` (589 cases) and `counts` (21 classes) are
evaluated with `decide +kernel`. Everything else is ordinary proof. The file takes about
7 seconds.
