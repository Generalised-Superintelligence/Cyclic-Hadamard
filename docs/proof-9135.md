# The proof for v = 9135

(v, k, λ, n) = (9135, 4567, 2283, 2284), with v = 3² · 5 · 7 · 29 and n = 2² · 571. Lean names are
in brackets. The proof is in `lean/CyclicHadamard/V9135.lean`. The orbit tables and the
correlation polynomials are in `V9135Data.lean`, and the final search is in `V9135Search.lean`.

**1. 16 is a multiplier.** Take n₁ = n = 2284 > λ. The primes dividing n₁ are 2 and 571, and
16 = 2⁴ ≡ 571²⁰ (mod 9135). By the Second Multiplier Theorem, D(16x + s) = D(x) for some s.
[`multiplier`]

**2. Invariance in ℤ/203.** gcd(15, 9135) = 15, so no translate of D need be fixed by x ↦ 16x. But
15 · 176 ≡ 1 (mod 203). With g ≡ −176s (mod 203), the translate E(x) = D(x + g) satisfies
E(16x + s′) = E(x) with 203 | s′. That is enough for the image b of E in ℤ/203 (fibre size 45) to
satisfy b(16y) = b(y). [`shiftOf_spec`, `fix16`, `img16`]

**3. Cells.** Multiplication by 16 acts on ℤ/7 as multiplication by 2, with orbits {0}, {1, 2, 4}
and {3, 5, 6}. It acts on ℤ/29 with orbits {0} and the four cosets of the subgroup of order 7. Its
orbits on ℤ/203 are the 15 products, so b is given by 15 cell values.
[`orbit_cert`, `V9135Data`]

**4. The image in ℤ/7.** It takes values B₀ at 0, B₁ on {1, 2, 4} and B₂ on {3, 5, 6}, with
B₀ + 3B₁ + 3B₂ = 4567 and B₀² + 3B₁² + 3B₂² = 4567 + 1304 · 2283 = 2981599. There are six
solutions: (B₀; B₁, B₂) = (628; 642, 671), (649; 635, 671), (682; 635, 660), and the same three
with B₁ and B₂ exchanged. [`level7_key`, `level7`]

**5. The image in ℤ/29.** It takes the value a₀ at 0 and a₁, …, a₄ on the cosets. The sum, the sum
of squares 4567 + 314 · 2283 = 721429 and the autocorrelation 315 · 2283 = 719145 at shift 1
leave the four rotations of (157; 147, 153, 159, 171). [`chk29_true`, `level29`]

**6. The search in ℤ/203.** No 15 cell values with images of these forms in ℤ/7 and ℤ/29 have
Σ b² = 4567 + 44 · 2283 = 105019 and autocorrelation 45 · 2283 = 102735 at the shifts 175, 1
and 2. The search splits the cells into a part fixed by the image in ℤ/29 and a part that it does
not see. It lists the first part in a table and enumerates the second part against the table.
[`V9135Search.no_cells`, `no_fixed`, `no_cyclic_difference_set`]

## Relation to the paper

The paper excludes 9135 by showing that no admissible image exists in ℤ/45. The Lean proof instead
follows the route of Zhang and Huang ([arXiv:2612.03150](https://arxiv.org/abs/2612.03150),
Section VI): the images in ℤ/7 and ℤ/29, coupled in ℤ/203. Both proofs rest on the Second
Multiplier Theorem.

## What the kernel computes

`multiplier`, `orbit_cert` (203 cases), `level7_key` (51 · 51 cases), the search at level 29
(`chk29_true`) and the final search (`search_1313`, `search_1306`, `search_1295`, one for each
value of B₁ + B₂) are evaluated with `decide +kernel`. `V9135Search.lean` proves that the search
misses nothing. The three files take about 35 seconds, mostly for the final search.
