import CyclicHadamard.Polys

/-!
# A control

These orbit values lie in `{0, …, 19}` and satisfy every equation `Main.lean` uses: the orbit sum
and the autocorrelations at shifts 0, 1, 5, 25 and 97. They are one of the 32 functions on ℤ/485
fixed by `y ↦ 2y` with the right autocorrelation at every shift (`check.py`, part 2). Only the
condition `b ≢ 2 (mod 3)` from `Fibre.lean` rules them out, since `t = 11`. Without that lemma
the search in `Search.lean` would not come back empty.
-/

namespace CyclicHadamard

theorem control :
    19 + 4 * 19 + 48 * (7 + 11 + 7 + 10 + 11 + 12 + 11 + 10 + 6 + 9) = 4607 ∧
    corr0 19 19 7 11 7 10 11 12 11 10 6 9 = 46061 ∧
    corr1 19 19 7 11 7 10 11 12 11 10 6 9 = 43757 ∧
    corr5 19 19 7 11 7 10 11 12 11 10 6 9 = 43757 ∧
    corr25 19 19 7 11 7 10 11 12 11 10 6 9 = 43757 ∧
    corr97 19 19 7 11 7 10 11 12 11 10 6 9 = 43757 ∧
    11 % 3 = 2 := by
  decide

end CyclicHadamard
