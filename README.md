# Cyclic Hadamard difference sets

Proofs and checkers for [GSI-R-0019](https://generalised.si/research/cyclic-hadamard-difference-sets):
no cyclic Hadamard difference set exists for v = 3439, 4355, 8591, 8835, 9135, 9215 or 9423, the
seven values below 10,000 left open since Song and Golomb (1994).

A cyclic Hadamard difference set is a (4n − 1, 2n − 1, n − 1) difference set in ℤ/v; equivalently,
a balanced binary sequence of period v with two-level autocorrelation. 8835, 9135 and 9215 were
also settled, independently and on the same day, by Zhang and Huang
([arXiv:2612.03150](https://arxiv.org/abs/2612.03150)).

| Path | What it checks | Command | Time |
|---|---|---|---|
| `lean/` | v = 4355, 8835, 9135, 9215 and 9423, in Lean 4 | `lake build` | 1.5 min |
| `checks/check.py` | Mann's test for all seven; v = 9215; the finite steps for 3439; every candidate and Mann certificate up to 100,000 | `python3 check.py` | 10 s |
| `checks/check3439.gp` | the class group and the 576 ideals for 3439 | `gp -q check3439.gp` | 1 s |

## The Lean proofs

For each of the five values the main theorem has the same form, for example

```lean
theorem V4355.no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 4355 2177 1088 D
```

| v | Theorem | Proof |
|---|---|---|
| 4355 | `V4355.no_cyclic_difference_set` | [`docs/proof-4355.md`](docs/proof-4355.md) |
| 8835 | `V8835.no_cyclic_difference_set` | [`docs/proof-8835.md`](docs/proof-8835.md) |
| 9135 | `V9135.no_cyclic_difference_set` | [`docs/proof-9135.md`](docs/proof-9135.md) |
| 9215 | `no_cyclic_difference_set` | [`docs/proof-9215.md`](docs/proof-9215.md) |
| 9423 | `V9423.no_cyclic_difference_set` | [`docs/proof-9423.md`](docs/proof-9423.md) |

`SecondMultiplierTheorem` is the Second Multiplier Theorem of Hall (1956) and Menon (1960), stated
in [`Basic.lean`](lean/CyclicHadamard/Basic.lean). It is the only published result the proofs take
as given. For 9215 the file also proves, without it, that no (9215, 4607, 2303) difference set has
2 as a multiplier (`no_difference_set_of_two_multiplier`).

The proofs use core Lean 4.35.0 and nothing else: no Mathlib, no `sorry`, no `native_decide`. The
finite computations (orbit certificates, small searches, tables) are run by the kernel with
`decide +kernel`. `lake build` prints

```
'CyclicHadamard.no_difference_set_of_two_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicHadamard.no_cyclic_difference_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicHadamard.V4355.no_cyclic_difference_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicHadamard.V8835.no_cyclic_difference_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicHadamard.V9135.no_cyclic_difference_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicHadamard.V9423.no_cyclic_difference_set' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| File | Content |
|---|---|
| `Basic.lean` | definitions; the Second Multiplier Theorem as a proposition |
| `Sum.lean` | finite sums |
| `Image.lean` | images of a difference set in quotients: sums, autocorrelations, invariance under a multiplier, fixed translates |
| `Contract.lean`, `Fibre.lean`, `Orbits.lean`, `Polys.lean`, `Search.lean`, `Main.lean` | v = 9215 |
| `Control.lean` | for 9215, orbit values that pass every equation used and fail only the mod-3 condition |
| `V4355Alg.lean` | a field with 11⁶ elements, used for 4355 |
| `V4355.lean` | v = 4355 |
| `V8835.lean` | v = 8835 |
| `V9135Data.lean`, `V9135Search.lean`, `V9135.lean` | v = 9135: orbit tables and polynomials, the final search, the proof |
| `V9423.lean` | v = 9423 |

To build, install [elan](https://github.com/leanprover/elan), then run `lake build` in `lean/`.
`lean-toolchain` pins the Lean version. The largest files need about 3 GB of memory each.

## The checkers

`check.py` needs only the Python 3 standard library and exits with status 0 if every check passes;
it also verifies the digests in `SHA256SUMS`. `check3439.gp` needs PARI/GP. The outputs we
obtained are in `check.out` and `check3439.out`. `data/ledger.csv` has one row per candidate with
10,000 < v < 100,000.

## Not covered

- 3439 and 8591 are not formalised. For 3439 the checkers reproduce the finite argument, given the
  correspondence between character values and ideals and the class group certified by PARI/GP; a
  Lean proof would need that class group. For 8591, [`docs/proof-8591.md`](docs/proof-8591.md)
  gives a short written proof that uses neither a multiplier theorem nor a class group; a Lean
  proof of it needs a library for finite fields.
- Beyond 10,000, only the Mann certificates are rechecked.
- The discovery engine that found these results is not published.

## Citation

Kishan Kumar, *No cyclic Hadamard difference set exists for the seven values of v below 10,000
left open since 1994*, GSI-R-0019, https://generalised.si/research/cyclic-hadamard-difference-sets,
2026.

## License

Apache License 2.0.
