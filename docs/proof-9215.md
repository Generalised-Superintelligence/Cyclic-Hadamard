# The proof for v = 9215

(v, k, λ, n) = (9215, 4607, 2303, 2304), with v = 5 · 19 · 97 and n = 2⁸ · 3². Lean names are in
brackets; files are under `lean/CyclicHadamard/`.

**1. 2 is a multiplier.** Take n₁ = n = 2304 > λ. Then gcd(n₁, v) = 1, the primes dividing n₁ are 2
and 3, and 2 ≡ 2¹ and 2 ≡ 3⁴³ (mod 9215). By the Second Multiplier Theorem, 2 is a multiplier.
[`two_is_multiplier`; the theorem itself is the hypothesis `SecondMultiplierTheorem`]

**2. A fixed translate.** If 2D = D + g, then E = D − g satisfies 2E = E.
[`exists_fixed_translate`]

**3. The image in ℤ/485.** Since 9215 = 485 · 19, set b(y) = #{j < 19 : y + 485j ∈ E}. Then
Σ b(y) = 4607, and Σ_y b(y) b(y + s) is 19 · 2303 = 43757 for s ≠ 0 and 43757 + 2304 = 46061
for s = 0. [`image_sum`, `image_corr_value`]

**4. Three properties of b.** [`Fibre.lean`]

- 0 ≤ b(y) ≤ 19. [`image_le`]
- b(2y) = b(y). [`image_double`]
- b(y) ≢ 2 (mod 3). 2⁴⁸ ≡ 486 (mod 9215), and 486 ≡ 1 (mod 485), 486 ≡ 11 (mod 19). So
  x ↦ 486x maps each fibre {y + 485j} to itself, sending j to 11j + y (mod 19). That map has
  order 3 and exactly one fixed point, so the fibre is one fixed point and six 3-cycles, and E is
  constant on each cycle. [`fixed_486`, `cycle_sum`, `image_mod3`]

**5. Orbits.** y ↦ 2y has 12 orbits on ℤ/485: {0}, the 4 multiples of 97 other than 0, and ten
orbits of size 48. b is constant on each. Name the values x (orbit of 0), y (97), u (25), t (5),
a₁…a₄ (1, 11, 47, 53) and c₁…c₄ (7, 13, 17, 29). Then

  x + 4y + 48(u + t + a₁ + ⋯ + a₄ + c₁ + ⋯ + c₄) = 4607,

and the autocorrelations at s = 0, 1, 5, 25, 97 are the quadratic forms `corr0`, …, `corr97`.
[`orbit_cert`, `image_eq`, `sum_lin`, `sum_corr0` … `sum_corr97`; the forms are in `Polys.lean`]

**6. Two sums of squares.** [`Main.lean`]

- corr0 + 4 · corr97 = X² + 48Y² + 48Z², where X = x + 4y, Y = u + Σaᵢ, Z = t + Σcᵢ. The left
  side is 46061 + 4 · 43757 = 221089. Also X + 48(Y + Z) = 4607 and X ≤ 95, so X ≡ 47 (mod 48)
  and X is 47 or 95. X = 47 leaves Y + Z = 95 and Y² + Z² = 4560, which has no solution. X = 95
  forces Y = Z = 47, and then x = y = 19. [`id97`, `step_XYZ`]
- corr0 + 48 · corr5 + 48 · corr25 = P² + 4R², where P = x + 48(u + t) and
  R = y + 12(Σaᵢ + Σcᵢ). The left side is 4246733. With x = y = 19 and Σaᵢ + Σcᵢ = 94 − (u + t),
  only u + t = 18 works. [`id5`, `step_m`]
- corr0 = 46061 then gives u² + t² + Σaᵢ² + Σcᵢ² = 922. [`reduction`]

**7. Search.** Ten values remain, each in {0, …, 19} and ≢ 2 (mod 3), with u + t = 18,
u + Σaᵢ = 47, t + Σcᵢ = 47, sum of squares 922, and corr1 = corr5 = 43757. There are 7 choices
of u and at most 14³ of (a₁, a₂, a₃); for each, the (c₁, …, c₄) with the right sum of squares are
read from a binary trie, and none satisfies both corr1 and corr5. [`search_eq_true`,
`no_solution_of_search`, `no_solution`]

## Relation to the paper

The paper lists the 32 functions on ℤ/485 fixed by 2 with the right autocorrelation at every
shift, and observes that each takes a value ≡ 2 (mod 3) at some y ≢ 0 (mod 97). The Lean proof
uses five shifts instead of all twelve and puts the mod-3 condition inside the search, so it
never lists the 32. `Control.lean` checks one of them: it satisfies every equation in steps 5 and
6 and fails only the mod-3 condition.

## What the kernel computes

Two steps are evaluated rather than proved by hand: `orbit_cert` (485 cases) and `search_eq_true`.
Everything else is ordinary proof. `lake build` takes about 20 seconds on a laptop, most of it in
`search_eq_true`.
