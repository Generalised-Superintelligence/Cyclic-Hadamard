# The proof for v = 4355

(v, k, λ, n) = (4355, 2177, 1088, 1089), with v = 5 · 13 · 67 and n = 3² · 11². Lean names are in
brackets. The proof is in `lean/CyclicHadamard/V4355.lean`; the field it uses is built in
`V4355Alg.lean`, and the lemmas about images that it shares with the other values are in
`Image.lean`.

**1. 131 is a multiplier.** Take n₁ = n = 1089 > λ. The primes dividing n₁ are 3 and 11, and
131 ≡ 3¹² ≡ 11⁸⁴ (mod 4355). By the Second Multiplier Theorem, D(131x + s) = D(x) for some s.
[`multiplier`]

**2. 65 divides s.** 131 ≡ 1 (mod 65), so the image b(z) = #{j < 67 : z + 65j ∈ D} on ℤ/65
satisfies b(z + s) = b(z). If 65 ∤ s, the autocorrelation of b at the shift s would be Σ b². But it
is 67 · 1088 = 72896 at every nonzero shift, and Σ b² = 2177 + 66 · 1088 = 73985.
[`img_shift`, `shift_dvd`]

**3. A fixed translate.** Write s = 65s′. Then g ≡ −34s′ (mod 67) satisfies 130g + s ≡ 0
(mod 4355), since 130 = 65 · 2 and 2 · 34 ≡ 1 (mod 67). So E(x) = D(x + g) satisfies
E(131x) = E(x). [`shiftOf_spec`, `fixed_translate`]

**4. E contains the subgroup of order 65.** Modulo 67, 131 ≡ 64, which generates the subgroup H of
order 11 of (ℤ/67)ˣ. So the image c of E in ℤ/67 (fibre size 65) is constant on {0} and on the six
cosets of H; call its values X₆ = c(0) and X₀, …, X₅. Modulo 11, the differences Xᵢ − X₆ form an
element u of a ring R: the functions on ℤ/67 constant on the cosets of H and zero at 0, under
convolution. R is a field with 11⁶ elements, since 11 has order 6 in (ℤ/67)ˣ/H [`domain`]. The sum
X₆ + 11 ΣXᵢ = 2177 gives X₆ ≡ 10 (mod 11), and the autocorrelation of c is 65 · 1088 = 70720 ≡ 1
(mod 11) at every nonzero shift. Together they say that u times its reflection y ↦ u(−y) is 0 in R
[`corr67_0` … `corr67_5`]. So u = 0: every Xᵢ ≡ X₆ (mod 11). Then 2177 = 67X₆ + 121t for some integer t, so
X₆ ≡ 65 (mod 121), and X₆ ≤ 65 forces X₆ = 65. Every point of 67ℤ/4355 lies in E.
[`orbit67`, `sum67`, `no_fixed`]

**5. The image in ℤ/5.** Let a be the image of E in ℤ/335 = ℤ/5 × ℤ/67 (fibre size 13). By
step 4, a(z, 0) = 13 for every z. Summing over the six cosets of H gives the image in ℤ/5 as
b(z) = 13 + 11m(z), where m(z) is the sum of a over one point of each coset above z. With the sum
of squares 2177 + 870 · 1088 = 948737 and the autocorrelation 871 · 1088 = 947648, this gives
μ₃μ₄ ≡ 9 (mod 11), where μᵣ = Σ_z rᶻ m(z). Here 3 has order 5 modulo 11 and 4 ≡ 3⁻¹.
[`orbit335`, `row_0` … `row_4`, `no_fixed`]

**6. The contradiction at ℤ/335.** For r = 3, 4 let uᵣ(y) = Σ_z rᶻ a(z, y), a function on ℤ/67. It
is constant on the cosets of H [`wimg_mul`], and uᵣ(0) = 13 · Σ_z rᶻ is 13 · 121 or 13 · 341,
both ≡ 0 (mod 11). The autocorrelation of a is 13 · 1088 = 14144 at every nonzero shift. Since
3ᶻ · 4^(z+t) ≡ 3^(−t) (mod 11), the correlation Σ_y u₃(y)u₄(y + S) is ≡ 14144 · Σ_l 3^(−t_l) ≡ 0
(mod 11) for every S ≠ 0 [`wimg_corr`, `psi_pair`, `twist_sum`]. So u₃ times the reflection of u₄
is 0 in R, and u₃ ≡ 0 or u₄ ≡ 0 (mod 11) everywhere on ℤ/67. Summing over ℤ/67 gives μ₃ ≡ 0 or
μ₄ ≡ 0 (mod 11) [`uc3_0` … `uc4_6`], against step 5. [`no_fixed`, `no_cyclic_difference_set`]

## Why it works

11 divides n twice. It splits completely in ℚ(ζ₅) and is inert in the subfield of degree 6 of
ℚ(ζ₆₇) fixed by H, where complex conjugation acts on the residue field as a power of Frobenius. That
is what makes R a field on which u ↦ u · ū detects zero. Step 4 is this argument at ℤ/67. Step 6 is
the same argument for the characters of order 335, twisted by a character of order 5.

## The field

`V4355Alg.lean` gives R by its multiplication table: the structure constants are
#{y ∈ O_i : r_k − y ∈ O_j} mod 11, for the cosets O_i = 11ⁱH and representatives r_k. To show R
has no zero divisors, the file uses the even elements (p, q, r, p, q, r). They form a subfield with
11³ elements, and its inverses are checked from a table [`kinv_spec`]. For u = s + w with s even
and w odd, u · ū = s² − w². A bit mask of the squares in the subfield shows that s² = w² only
when w = 0 [`sq_mask`, `od_sq_mask`], so u · ū = 0 only when u = 0 [`aniso`]. Then
v = (ū u)⁻¹(ū(uv)) shows that uv = 0 and u ≠ 0 imply v = 0 [`domain`].

## Relation to the paper

The paper excludes 4355 by a complete enumeration of the images in ℤ/335, which finds none. The Lean
proof uses the same quotient, but the argument is arithmetic modulo 11 and needs no enumeration.
Both rest on the Second Multiplier Theorem.

## What the kernel computes

`multiplier`, `orbit67` (67 cases), `orbit335` (335 cases), `kinv_spec` (1331 cases), the square
masks, `psi_pair` (25 cases) and `twist_sum` (67 cases) are evaluated with `decide +kernel`.
Commutativity and associativity of the multiplication table are proved with `grind` over ℤ/11.
`V4355Alg.lean` takes about 60 seconds, mostly for associativity; `V4355.lean` takes about
3 seconds.
