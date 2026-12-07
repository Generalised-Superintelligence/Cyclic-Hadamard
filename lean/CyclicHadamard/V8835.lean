import CyclicHadamard.Image

/-!
# `v = 8835`

`8835 = 3 · 5 · 19 · 31` and `n = 2209 = 47²`, so the Second Multiplier Theorem makes 47 a
multiplier. Since `gcd(46, 8835) = 1`, a translate `E` of `D` satisfies `E(47 x) = E(x)`.

1. `level5`, `level3`: modulo 5 and modulo 3, multiplication by 47 is multiplication by 2. The
   images of `E` in ℤ/5 and ℤ/3 are constant on the orbits `{0}, {1,2,3,4}` and `{0}, {1,2}`,
   and the sum and sum of squares fix them: `(921, 874⁴)` and `(1441, 1488²)`.
2. `level15`: in ℤ/15 the orbits are `{0}, {1,2,4,8}, {3,6,12,9}, {5,10}, {7,14,13,11}`. With the
   two images above and the sum of squares, the value at 0 is 297.
3. `fibre_mod5`: the value at 0 counts the elements of `E` in the subgroup of order 589, a union
   of orbits of `x ↦ 47 x`. Their sizes are 1, 9, 9, six 5s and twelve 45s, so the count is
   `≡ 0, 1, 3` or `4 (mod 5)`. But `297 ≡ 2`.
-/

namespace CyclicHadamard
namespace V8835

variable {D E : Nat → Bool}

theorem multiplier (hMT : SecondMultiplierTheorem) (hD : IsCyclicDifferenceSet 8835 4417 2208 D) :
    IsMultiplier 8835 47 D := by
  refine hMT 8835 4417 2208 2209 47 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 2210 → p ∣ 2209 → 2 ≤ p → p % 47 = 0 := by decide +kernel
  rcases hp 47 (Nat.dvd_of_mod_eq_zero
    (key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2)) with h' | h'
  · omega
  · subst h'; exact ⟨1, rfl⟩

def shiftOf (s : Nat) : Nat := (8835 - s % 8835) * 2881 % 8835

theorem shiftOf_spec (s : Nat) : (47 * shiftOf s + s) % 8835 = shiftOf s % 8835 := by
  unfold shiftOf; omega

/-! ### Quotients -/

theorem level5 (hE : IsCyclicDifferenceSet 8835 4417 2208 E) (hfix : ∀ x, E (47 * x % 8835) = E x) :
    img 1767 5 E 0 = 921 ∧ img 1767 5 E 1 = 874 := by
  have hE' : IsCyclicDifferenceSet (5 * 1767) 4417 2208 E := hE
  have hm := img_mul (w := 5) (m := 1767) (E := E) (by decide) (by decide) 47 188 (by decide) hfix
  have h2 : img 1767 5 E 2 = img 1767 5 E 1 := hm 1
  have h4 : img 1767 5 E 4 = img 1767 5 E 2 := hm 2
  have h3 : img 1767 5 E 3 = img 1767 5 E 4 := hm 4
  have hs := img_sum hE'
  have hq := img_corr_value (by decide) (by decide) hE' 0 (by decide)
  simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.zero_add, Nat.add_zero, Nat.reduceMod] at hs hq
  rw [h3, h4, h2] at hs hq
  generalize img 1767 5 E 0 = P at *
  generalize img 1767 5 E 1 = Q at *
  have key : ∀ Q, Q < 1105 → (4417 - 4 * Q) * (4417 - 4 * Q) + 4 * (Q * Q) = 3903745 → Q = 874 := by
    decide +kernel
  have hP : P = 4417 - 4 * Q := by omega
  subst hP
  have hQ := key Q (by omega) (by omega)
  omega

theorem level3 (hE : IsCyclicDifferenceSet 8835 4417 2208 E) (hfix : ∀ x, E (47 * x % 8835) = E x) :
    img 2945 3 E 0 = 1441 ∧ img 2945 3 E 1 = 1488 := by
  have hE' : IsCyclicDifferenceSet (3 * 2945) 4417 2208 E := hE
  have hm := img_mul (w := 3) (m := 2945) (E := E) (by decide) (by decide) 47 188 (by decide) hfix
  have h2 : img 2945 3 E 2 = img 2945 3 E 1 := hm 1
  have hs := img_sum hE'
  have hq := img_corr_value (by decide) (by decide) hE' 0 (by decide)
  simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.zero_add, Nat.add_zero, Nat.reduceMod] at hs hq
  rw [h2] at hs hq
  generalize img 2945 3 E 0 = P at *
  generalize img 2945 3 E 1 = Q at *
  have key : ∀ Q, Q < 2209 → (4417 - 2 * Q) * (4417 - 2 * Q) + 2 * (Q * Q) = 6504769 → Q = 1488 := by
    decide +kernel
  have hP : P = 4417 - 2 * Q := by omega
  subst hP
  have hQ := key Q (by omega) (by omega)
  omega

/-- With \`x₃ = (1441 - x₀)/4\`, \`x₅ = (921 - x₀)/2\` and \`S = x₁ + x₇ = 874 - x₃\`, the bound
\`S² ≤ 2 (x₁² + x₇²)\` leaves thirteen values of \`x₀\`. -/
theorem range15 : ∀ x0, x0 < 590 → x0 % 4 = 1 →
    2 * ((874 - (1441 - x0) / 4) * (874 - (1441 - x0) / 4)) + x0 * x0 +
      4 * ((1441 - x0) / 4 * ((1441 - x0) / 4)) + 2 * ((921 - x0) / 2 * ((921 - x0) / 2)) ≤ 1302721 →
    277 ≤ x0 ∧ x0 ≤ 325 := by
  decide +kernel

/-- For those thirteen values, \`x₀ = 277 + 4 i\` with \`i < 13\`, only \`x₀ = 297\` makes the sum of
squares come out right. -/
theorem key15 : ∀ i, i < 13 → ∀ x1, x1 < 590 → x1 + (1441 - (277 + 4 * i)) / 4 ≤ 874 →
    (277 + 4 * i) * (277 + 4 * i) + 4 * (x1 * x1) +
      4 * ((1441 - (277 + 4 * i)) / 4 * ((1441 - (277 + 4 * i)) / 4)) +
      2 * ((921 - (277 + 4 * i)) / 2 * ((921 - (277 + 4 * i)) / 2)) +
      4 * ((874 - (1441 - (277 + 4 * i)) / 4 - x1) * (874 - (1441 - (277 + 4 * i)) / 4 - x1)) =
        1302721 → i = 5 := by
  decide +kernel

theorem level15 (hE : IsCyclicDifferenceSet 8835 4417 2208 E) (hfix : ∀ x, E (47 * x % 8835) = E x) :
    img 589 15 E 0 = 297 := by
  have hE' : IsCyclicDifferenceSet (15 * 589) 4417 2208 E := hE
  have hm := img_mul (w := 15) (m := 589) (E := E) (by decide) (by decide) 47 188 (by decide) hfix
  have e2 : img 589 15 E 2 = img 589 15 E 1 := hm 1
  have e4 : img 589 15 E 4 = img 589 15 E 2 := hm 2
  have e8 : img 589 15 E 8 = img 589 15 E 4 := hm 4
  have e6 : img 589 15 E 6 = img 589 15 E 3 := hm 3
  have e12 : img 589 15 E 12 = img 589 15 E 6 := hm 6
  have e9 : img 589 15 E 9 = img 589 15 E 12 := hm 12
  have e10 : img 589 15 E 10 = img 589 15 E 5 := hm 5
  have e14 : img 589 15 E 14 = img 589 15 E 7 := hm 7
  have e13 : img 589 15 E 13 = img 589 15 E 14 := hm 14
  have e11 : img 589 15 E 11 = img 589 15 E 13 := hm 13
  have l5 := level5 hE hfix
  have l3 := level3 hE hfix
  have r50 := img_img 3 589 5 E 0
  have r51 := img_img 3 589 5 E 1
  have r30 := img_img 5 589 3 E 0
  have r31 := img_img 5 589 3 E 1
  have hs := img_sum hE'
  have hq := img_corr_value (by decide) (by decide) hE' 0 (by decide)
  have hb := img_le 589 15 E 0
  have hb1 := img_le 589 15 E 1
  simp only [↓reduceIte, sumTo_succ, sumTo_zero, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add,
    Nat.add_zero, Nat.reduceMod] at r50 r51 r30 r31 hs hq
  rw [l5.1] at r50
  rw [l5.2] at r51
  rw [l3.1] at r30
  rw [l3.2] at r31
  simp only [e8, e4, e2, e9, e12, e6, e10, e11, e13, e14] at r50 r51 r30 r31 hs hq
  generalize img 589 15 E 0 = x0 at *
  generalize img 589 15 E 1 = x1 at *
  generalize img 589 15 E 3 = x3 at *
  generalize img 589 15 E 5 = x5 at *
  generalize img 589 15 E 7 = x7 at *
  obtain rfl : x3 = (1441 - x0) / 4 := by omega
  obtain rfl : x5 = (921 - x0) / 2 := by omega
  have h4 : x0 % 4 = 1 := by omega
  have hi := sq_add_le x1 x7
  rw [show x1 + x7 = 874 - (1441 - x0) / 4 by omega] at hi
  have hr := range15 x0 (by omega) h4 (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, x0 = 277 + 4 * i := ⟨(x0 - 277) / 4, by omega⟩
  obtain rfl : x7 = 874 - (1441 - (277 + 4 * i)) / 4 - x1 := by omega
  have := key15 i (by omega) x1 (by omega) (by omega) (by omega)
  omega

/-! ### The fibre over 0 -/

def reps : List Nat := [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 19, 23, 31, 57, 62, 95, 133, 209, 285]

def clsPack : Nat :=
  0xb6996950da941cc42856a451242094338461141ad32d26a2d083a8e30acc92a084128b21142272d665a1456a107512826992349c8230c812844e6cd4d4286b4a0e63942d3246891c2619c4308a0b699a850daf490c71896649524204c3386820c16b52d0a2ad08218e30cd482a4e7118641142182d669a4c55a52731ca26990549c9151482188505b54d418ab4a24a2144b524a921c26290430c5cd6a96951568490c42896678d0438943208a20c1ad52d0c1b5093a8e5135482a08711a870944272daa6a4c56a127348616a923490e151481288509accd4a86b4248a2142d524af3902a19c45105cd699a95166941147189aa40d0420543244610b96b535261b508228e58acc81a4e70a8a70942172dac5a0c35a524510616990349242314e21882e6accd4186b43ce620c4b520683902629c4588a0d5a96930da9410c4189ac4950738945384610c1ab535ea2b5293a8830acc82a0e70b06408c42735665a0c56a52461ca15a92341c823148118820

def expPack : Nat :=
  0x1d9666e29878c67ce90b1d064f0c481830892c2e115340185634712a0cb75a61b31019e894b192608461434df39a2185c33163483ce044a900a54dd7a16d45a665328d422185982881457a866a42508117c410a0de08845474139960b22c81c7e50cc5025e12ea1a01673d8093082a0941204a8c324d7606c885a61049f5959046664cc28335e3a389a11416272104e81c91049d55ba873935e79591c34287ac3c57c49cc1291d10d07d50471a546852376ab1730a64561e24119c1ce58972654499c06432a29804d5278432e2a1d19978235b9e530158ab034c20820a7a2124538d48f01a2018d504e46c55d6d2a137221847da8856484444a57e352654f9070e65d09d246926121605b2c97a83838ea82961510b50a0d7a889138570292c3825696b2335c3dd6c7567644a2c1441214da6079458a95cc1e00943889877a6a9a3e90e47590930820820827e420d45a05562c7125a201c14a1a78e83c70c84868166c19c4b2954b30f2925e81655a379f2690011ab489aac32078b1a66a991b7431448cf71705491c2a7a004ab60b02b35956b9e57e906326b88aa2b6c410f5d47a90080eb46a96b00136b0115a900002b00046b00002b000000

def cls (r : Nat) : Nat := (clsPack >>> (5 * r)) % 32
def expo (r : Nat) : Nat := (expPack >>> (6 * r)) % 64
def rep (c : Nat) : Nat := reps.getD c 0
def cnts : List Nat := [1, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 5, 45, 9, 5, 9, 5, 5, 5, 5]

theorem orbit_cert : ∀ r, r < 589 →
    cls r < 21 ∧ rep (cls r) < 589 ∧ 47 ^ expo r * rep (cls r) % 589 = r := by
  decide +kernel

theorem counts : ∀ c, c < 21 → sumTo 589 (fun r => (c == cls r).toNat) = cnts.getD c 0 := by
  decide +kernel

theorem sum21 (g : Nat → Nat) :
    sumTo 21 (fun c => cnts.getD c 0 * g c) % 5 = (g 0 + 9 * g 14 + 9 * g 16) % 5 := by
  simp only [sumTo_succ, sumTo_zero, cnts, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem fibre_mod5 (hfix : ∀ x, E (47 * x % 8835) = E x) : img 589 15 E 0 % 5 ≠ 2 := by
  have hrot : img 589 15 E 0 = sumTo 589 (fun r => (E (15 * r)).toNat) := by
    unfold img
    exact sumTo_congr (fun r _ => by rw [Nat.zero_add])
  have hf : ∀ r, r < 589 → (fun r => (E (15 * r)).toNat) (47 * r % 589) =
      (fun r => (E (15 * r)).toNat) r := by
    intro r _
    show (E (15 * (47 * r % 589))).toNat = (E (15 * r)).toNat
    rw [show 15 * (47 * r % 589) = 47 * (15 * r) % 8835 by omega, hfix]
  rw [hrot, sumTo_orbit_classes 589 21 47 cls expo rep _ (by decide) hf orbit_cert,
    sumTo_congr (fun c hc => by rw [counts c hc]), sum21]
  cases E (15 * rep 0) <;> cases E (15 * rep 14) <;> cases E (15 * rep 16) <;> decide

theorem no_fixed (hE : IsCyclicDifferenceSet 8835 4417 2208 E)
    (hfix : ∀ x, E (47 * x % 8835) = E x) : False :=
  fibre_mod5 hfix (by rw [level15 hE hfix])

/-- **\`v = 8835\`.** Assuming the Second Multiplier Theorem, there is no cyclic
\`(8835, 4417, 2208)\` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 8835 4417 2208 D := by
  rintro ⟨D, hD⟩
  obtain ⟨s, hs⟩ := multiplier hMT hD
  exact no_fixed (hD.translate' (shiftOf s))
    (fun x => fixed_translate (by decide) 47 s (shiftOf s) hs (shiftOf_spec s) x)

end V8835
end CyclicHadamard
