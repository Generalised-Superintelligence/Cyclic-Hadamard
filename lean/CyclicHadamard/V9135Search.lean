import CyclicHadamard.V9135Data

/-!
# The finite search for `v = 9135`

The unknowns are the 15 cell values `x c ≤ 45` of the image in ℤ/203. Write
`A j = x j + 3 (x (5 + j) + x (10 + j))` (the image in ℤ/29), `u j = x (5 + j) + x (10 + j)` and
`d j = x (5 + j) - x (10 + j)`. The sum of squares and the autocorrelation at shift 175 split into
a part depending on `(A, u)` and a part depending on `d`. For each of the three possible pairs
`(B 1 + B 2, |B 1 - B 2|)` of values of the image in ℤ/7, `entries` lists every `u` allowed by the
sum of squares, for each of the four possible `A`, together with the two numbers the `d` part must
match. `probe` enumerates every `d` allowed by the sum of squares, looks up the matching `(A, u)`,
rebuilds the 15 cell values (for `d` and for `-d`) and checks the autocorrelations at shifts 1
and 2. No candidate passes. Everything is in natural numbers; `e k = d k + 13`.

The search is written for the kernel. `a +ₖ b` is `Nat.add a b`, the same number as `a + b`; the
kernel computes it at once, whereas `+` first unfolds three layers of instances, which makes the
search about ten times slower. For the same reason the loops use recursors rather than structural
recursion, and a bit mask held in one natural number screens the table lookups.
-/

namespace CyclicHadamard.V9135

local infixl:65 " +ₖ " => Nat.add
local infixl:65 " -ₖ " => Nat.sub
local infixl:70 " *ₖ " => Nat.mul
local infixl:70 " /ₖ " => Nat.div
local infixl:70 " %ₖ " => Nat.mod

theorem div_eq' (a b : Nat) : Nat.div a b = a / b := rfl
theorem mod_eq' (a b : Nat) : Nat.mod a b = a % b := rfl

/-! ### Loops -/

/-- `p (n - 1) && ⋯ && p 0`. -/
noncomputable def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => p i && ih) n

/-- `p lo && ⋯ && p (lo + n - 1)`. -/
noncomputable def allFrom (lo n : Nat) (p : Nat → Bool) : Bool := allBelow n fun i => p (lo +ₖ i)

noncomputable def allL {β : Type} (l : List β) (p : β → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => p x && ih) l

/-- `f lo ++ ⋯ ++ f (lo + n - 1)` (in reverse order). -/
noncomputable def collect {β : Type} (lo n : Nat) (f : Nat → List β) : List β :=
  Nat.rec (motive := fun _ => List β) [] (fun i ih => f (lo +ₖ i) ++ ih) n

/-! ### Tries -/

inductive Trie (α : Type) where
  | leaf : List α → Trie α
  | node : Trie α → Trie α → Trie α

namespace Trie
variable {α : Type}

noncomputable def empty (d : Nat) : Trie α :=
  Nat.rec (motive := fun _ => Trie α) (leaf []) (fun _ t => node t t) d

noncomputable def find (t : Trie α) : Nat → List α :=
  Trie.rec (motive := fun _ => Nat → List α) (fun xs _ => xs)
    (fun _ _ fl fr k => bif Nat.beq (k %ₖ 2) 0 then fl (k /ₖ 2) else fr (k /ₖ 2)) t

noncomputable def insert (t : Trie α) (q : α) : Nat → Trie α :=
  Trie.rec (motive := fun _ => Nat → Trie α) (fun xs _ => leaf (q :: xs))
    (fun l r il ir k => bif Nat.beq (k %ₖ 2) 0 then node (il (k /ₖ 2)) r else node l (ir (k /ₖ 2)))
    t

end Trie

/-! ### Polynomials in kernel form -/

def k175 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 *ₖ x1 +ₖ x0 *ₖ x3 +ₖ 2 *ₖ x1 *ₖ x1 +ₖ 4 *ₖ x1 *ₖ x2 +ₖ 2 *ₖ x1 *ₖ x3 +ₖ 3 *ₖ x1 *ₖ x4 +ₖ
    x2 *ₖ x2 +ₖ 3 *ₖ x2 *ₖ x3 +ₖ 5 *ₖ x2 *ₖ x4 +ₖ 2 *ₖ x3 *ₖ x3 +ₖ 4 *ₖ x3 *ₖ x4 +ₖ x4 *ₖ x4 +ₖ
    3 *ₖ x5 *ₖ x6 +ₖ 3 *ₖ x5 *ₖ x8 +ₖ 6 *ₖ x6 *ₖ x6 +ₖ 12 *ₖ x6 *ₖ x7 +ₖ 6 *ₖ x6 *ₖ x8 +ₖ
    9 *ₖ x6 *ₖ x9 +ₖ 3 *ₖ x7 *ₖ x7 +ₖ 9 *ₖ x7 *ₖ x8 +ₖ 15 *ₖ x7 *ₖ x9 +ₖ 6 *ₖ x8 *ₖ x8 +ₖ
    12 *ₖ x8 *ₖ x9 +ₖ 3 *ₖ x9 *ₖ x9 +ₖ 3 *ₖ x10 *ₖ x11 +ₖ 3 *ₖ x10 *ₖ x13 +ₖ 6 *ₖ x11 *ₖ x11 +ₖ
    12 *ₖ x11 *ₖ x12 +ₖ 6 *ₖ x11 *ₖ x13 +ₖ 9 *ₖ x11 *ₖ x14 +ₖ 3 *ₖ x12 *ₖ x12 +ₖ 9 *ₖ x12 *ₖ x13 +ₖ
    15 *ₖ x12 *ₖ x14 +ₖ 6 *ₖ x13 *ₖ x13 +ₖ 12 *ₖ x13 *ₖ x14 +ₖ 3 *ₖ x14 *ₖ x14

theorem k175_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : k175 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = n175 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  simp only [k175, n175, Nat.add_eq, Nat.mul_eq]

def k1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 *ₖ x6 +ₖ x0 *ₖ x13 +ₖ 2 *ₖ x1 *ₖ x6 +ₖ 3 *ₖ x1 *ₖ x7 +ₖ 2 *ₖ x1 *ₖ x9 +ₖ x1 *ₖ x10 +ₖ
    2 *ₖ x1 *ₖ x11 +ₖ x1 *ₖ x12 +ₖ 2 *ₖ x1 *ₖ x13 +ₖ x1 *ₖ x14 +ₖ x2 *ₖ x6 +ₖ x2 *ₖ x7 +ₖ
    2 *ₖ x2 *ₖ x8 +ₖ 3 *ₖ x2 *ₖ x9 +ₖ 3 *ₖ x2 *ₖ x11 +ₖ x2 *ₖ x12 +ₖ x2 *ₖ x13 +ₖ 2 *ₖ x2 *ₖ x14 +ₖ
    x3 *ₖ x5 +ₖ 2 *ₖ x3 *ₖ x6 +ₖ x3 *ₖ x7 +ₖ 2 *ₖ x3 *ₖ x8 +ₖ x3 *ₖ x9 +ₖ 2 *ₖ x3 *ₖ x12 +ₖ
    2 *ₖ x3 *ₖ x13 +ₖ 3 *ₖ x3 *ₖ x14 +ₖ x4 *ₖ x6 +ₖ 2 *ₖ x4 *ₖ x7 +ₖ 3 *ₖ x4 *ₖ x8 +ₖ x4 *ₖ x9 +ₖ
    2 *ₖ x4 *ₖ x11 +ₖ 3 *ₖ x4 *ₖ x12 +ₖ x4 *ₖ x13 +ₖ x4 *ₖ x14 +ₖ x5 *ₖ x6 +ₖ x5 *ₖ x8 +ₖ
    2 *ₖ x5 *ₖ x11 +ₖ x5 *ₖ x13 +ₖ 2 *ₖ x6 *ₖ x6 +ₖ 4 *ₖ x6 *ₖ x7 +ₖ 2 *ₖ x6 *ₖ x8 +ₖ
    3 *ₖ x6 *ₖ x9 +ₖ x6 *ₖ x10 +ₖ 6 *ₖ x6 *ₖ x11 +ₖ 7 *ₖ x6 *ₖ x12 +ₖ 2 *ₖ x6 *ₖ x13 +ₖ
    5 *ₖ x6 *ₖ x14 +ₖ x7 *ₖ x7 +ₖ 3 *ₖ x7 *ₖ x8 +ₖ 5 *ₖ x7 *ₖ x9 +ₖ 5 *ₖ x7 *ₖ x11 +ₖ
    3 *ₖ x7 *ₖ x12 +ₖ 5 *ₖ x7 *ₖ x13 +ₖ 8 *ₖ x7 *ₖ x14 +ₖ 2 *ₖ x8 *ₖ x8 +ₖ 4 *ₖ x8 *ₖ x9 +ₖ
    2 *ₖ x8 *ₖ x10 +ₖ 4 *ₖ x8 *ₖ x11 +ₖ 4 *ₖ x8 *ₖ x12 +ₖ 6 *ₖ x8 *ₖ x13 +ₖ 5 *ₖ x8 *ₖ x14 +ₖ
    x9 *ₖ x9 +ₖ 4 *ₖ x9 *ₖ x11 +ₖ 7 *ₖ x9 *ₖ x12 +ₖ 7 *ₖ x9 *ₖ x13 +ₖ 3 *ₖ x9 *ₖ x14 +ₖ
    x10 *ₖ x11 +ₖ x10 *ₖ x13 +ₖ 2 *ₖ x11 *ₖ x11 +ₖ 4 *ₖ x11 *ₖ x12 +ₖ 2 *ₖ x11 *ₖ x13 +ₖ
    3 *ₖ x11 *ₖ x14 +ₖ x12 *ₖ x12 +ₖ 3 *ₖ x12 *ₖ x13 +ₖ 5 *ₖ x12 *ₖ x14 +ₖ 2 *ₖ x13 *ₖ x13 +ₖ
    4 *ₖ x13 *ₖ x14 +ₖ x14 *ₖ x14

theorem k1_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : k1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = n1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  simp only [k1, n1, Nat.add_eq, Nat.mul_eq]

def k2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Nat :=
  x0 *ₖ x7 +ₖ x0 *ₖ x14 +ₖ x1 *ₖ x6 +ₖ x1 *ₖ x7 +ₖ 2 *ₖ x1 *ₖ x8 +ₖ 3 *ₖ x1 *ₖ x9 +ₖ x1 *ₖ x11 +ₖ
    2 *ₖ x1 *ₖ x12 +ₖ 3 *ₖ x1 *ₖ x13 +ₖ x1 *ₖ x14 +ₖ 2 *ₖ x2 *ₖ x6 +ₖ 2 *ₖ x2 *ₖ x7 +ₖ
    3 *ₖ x2 *ₖ x8 +ₖ x2 *ₖ x10 +ₖ x2 *ₖ x11 +ₖ 2 *ₖ x2 *ₖ x12 +ₖ x2 *ₖ x13 +ₖ 2 *ₖ x2 *ₖ x14 +ₖ
    3 *ₖ x3 *ₖ x6 +ₖ x3 *ₖ x7 +ₖ x3 *ₖ x8 +ₖ 2 *ₖ x3 *ₖ x9 +ₖ 2 *ₖ x3 *ₖ x11 +ₖ 3 *ₖ x3 *ₖ x12 +ₖ
    x3 *ₖ x13 +ₖ x3 *ₖ x14 +ₖ x4 *ₖ x5 +ₖ x4 *ₖ x6 +ₖ 2 *ₖ x4 *ₖ x7 +ₖ x4 *ₖ x8 +ₖ 2 *ₖ x4 *ₖ x9 +ₖ
    3 *ₖ x4 *ₖ x11 +ₖ 2 *ₖ x4 *ₖ x13 +ₖ 2 *ₖ x4 *ₖ x14 +ₖ x5 *ₖ x7 +ₖ x5 *ₖ x9 +ₖ 2 *ₖ x5 *ₖ x12 +ₖ
    x5 *ₖ x14 +ₖ x6 *ₖ x6 +ₖ 3 *ₖ x6 *ₖ x7 +ₖ 5 *ₖ x6 *ₖ x8 +ₖ 4 *ₖ x6 *ₖ x9 +ₖ 3 *ₖ x6 *ₖ x11 +ₖ
    4 *ₖ x6 *ₖ x12 +ₖ 7 *ₖ x6 *ₖ x13 +ₖ 7 *ₖ x6 *ₖ x14 +ₖ 2 *ₖ x7 *ₖ x7 +ₖ 4 *ₖ x7 *ₖ x8 +ₖ
    2 *ₖ x7 *ₖ x9 +ₖ x7 *ₖ x10 +ₖ 5 *ₖ x7 *ₖ x11 +ₖ 6 *ₖ x7 *ₖ x12 +ₖ 7 *ₖ x7 *ₖ x13 +ₖ
    2 *ₖ x7 *ₖ x14 +ₖ x8 *ₖ x8 +ₖ 3 *ₖ x8 *ₖ x9 +ₖ 8 *ₖ x8 *ₖ x11 +ₖ 5 *ₖ x8 *ₖ x12 +ₖ
    3 *ₖ x8 *ₖ x13 +ₖ 5 *ₖ x8 *ₖ x14 +ₖ 2 *ₖ x9 *ₖ x9 +ₖ 2 *ₖ x9 *ₖ x10 +ₖ 5 *ₖ x9 *ₖ x11 +ₖ
    4 *ₖ x9 *ₖ x12 +ₖ 4 *ₖ x9 *ₖ x13 +ₖ 6 *ₖ x9 *ₖ x14 +ₖ x10 *ₖ x12 +ₖ x10 *ₖ x14 +ₖ x11 *ₖ x11 +ₖ
    3 *ₖ x11 *ₖ x12 +ₖ 5 *ₖ x11 *ₖ x13 +ₖ 4 *ₖ x11 *ₖ x14 +ₖ 2 *ₖ x12 *ₖ x12 +ₖ 4 *ₖ x12 *ₖ x13 +ₖ
    2 *ₖ x12 *ₖ x14 +ₖ x13 *ₖ x13 +ₖ 3 *ₖ x13 *ₖ x14 +ₖ 2 *ₖ x14 *ₖ x14

theorem k2_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : k2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = n2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  simp only [k2, n2, Nat.add_eq, Nat.mul_eq]


/-! ### The `(A, u)` side -/

structure Q5 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat

/-- `|a - b|`. -/
def ad (a b : Nat) : Nat := (a -ₖ b) +ₖ (b -ₖ a)

def sq (t : Nat) : Nat := t *ₖ t

/-- `2 (a - 3 u)² + 3 u²`. -/
def eu1 (a u : Nat) : Nat := 2 *ₖ sq (a -ₖ 3 *ₖ u) +ₖ 3 *ₖ sq u

def eu (A u : Q5) : Nat :=
  eu1 A.a0 u.a0 +ₖ 7 *ₖ (eu1 A.a1 u.a1 +ₖ eu1 A.a2 u.a2 +ₖ eu1 A.a3 u.a3 +ₖ eu1 A.a4 u.a4)

def ku (A u : Q5) : Nat :=
  k175 (2 *ₖ A.a0 -ₖ 6 *ₖ u.a0) (2 *ₖ A.a1 -ₖ 6 *ₖ u.a1) (2 *ₖ A.a2 -ₖ 6 *ₖ u.a2)
    (2 *ₖ A.a3 -ₖ 6 *ₖ u.a3) (2 *ₖ A.a4 -ₖ 6 *ₖ u.a4) u.a0 u.a1 u.a2 u.a3 u.a4
    u.a0 u.a1 u.a2 u.a3 u.a4

/-- An `(A, u)` with the values that the `d` part must take: `e = 3 ∑ q d²` and
`r = 3 ∑ (d a - d b)²` over the steps of `sdiff`. -/
structure Ent where
  e : Nat
  r : Nat
  A : Q5
  u : Q5

def mkEnt (A u : Q5) : Ent := ⟨210038 -ₖ eu A u, ku A u +ₖ 9136 -ₖ 2 *ₖ eu A u, A, u⟩

def lo (a : Nat) : Nat := (2 *ₖ a -ₖ 30) /ₖ 7

/-- `(7 u - 2 a)²`. -/
def w (u a : Nat) : Nat := sq (ad (7 *ₖ u) (2 *ₖ a))

/-- Every `u` with `u 0 = Su - 7 (u 1 + ⋯ + u 4)`, `3 u 0 ≤ A 0` and
`∑ q j (7 u j - 2 A j)² ≤ 9136`. -/
noncomputable def uList (A : Q5) (Su : Nat) : List Ent :=
  collect (lo A.a1) 11 fun u1 => bif Nat.ble (7 *ₖ w u1 A.a1) 9136 then
  collect (lo A.a2) 11 fun u2 => bif Nat.ble (7 *ₖ (w u1 A.a1 +ₖ w u2 A.a2)) 9136 then
  collect (lo A.a3) 11 fun u3 =>
    bif Nat.ble (7 *ₖ (w u1 A.a1 +ₖ w u2 A.a2 +ₖ w u3 A.a3)) 9136 then
  collect (lo A.a4) 11 fun u4 =>
    bif Nat.ble (7 *ₖ (u1 +ₖ u2 +ₖ u3 +ₖ u4)) Su &&
        Nat.ble (3 *ₖ (Su -ₖ 7 *ₖ (u1 +ₖ u2 +ₖ u3 +ₖ u4))) A.a0 &&
        Nat.ble (w (Su -ₖ 7 *ₖ (u1 +ₖ u2 +ₖ u3 +ₖ u4)) A.a0 +ₖ
          7 *ₖ (w u1 A.a1 +ₖ w u2 A.a2 +ₖ w u3 A.a3 +ₖ w u4 A.a4)) 9136
    then [mkEnt A ⟨Su -ₖ 7 *ₖ (u1 +ₖ u2 +ₖ u3 +ₖ u4), u1, u2, u3, u4⟩] else []
  else [] else [] else []

def A29 : List Q5 :=
  [⟨157, 147, 153, 159, 171⟩, ⟨157, 153, 159, 171, 147⟩, ⟨157, 159, 171, 147, 153⟩,
    ⟨157, 171, 147, 153, 159⟩]

noncomputable def entries (Su : Nat) : List Ent :=
  (uList ⟨157, 147, 153, 159, 171⟩ Su ++ uList ⟨157, 153, 159, 171, 147⟩ Su) ++
  (uList ⟨157, 159, 171, 147, 153⟩ Su ++ uList ⟨157, 171, 147, 153, 159⟩ Su)

/-- The bit-mask key. -/
def mkey (e r : Nat) : Nat := (e /ₖ 3 +ₖ 1307 *ₖ r) %ₖ 65536

def bit (m k : Nat) : Bool := Nat.beq (Nat.shiftRight m k %ₖ 2) 1

def mask (L : List Ent) : Nat := L.foldr (fun x m => Nat.lor m (Nat.shiftLeft 1 (mkey x.e x.r))) 0

noncomputable def table (L : List Ent) : Trie Ent :=
  L.foldr (fun x t => t.insert x (x.e /ₖ 3)) (Trie.empty 11)

/-! ### The `d` side -/

/-- `21 (e - 13)²`. -/
def s21 (e : Nat) : Nat := 21 *ₖ sq (ad e 13)

/-- `∑ (d a - d b)²` over the 23 steps `z → z + 1` of ℤ/29 that change orbit. -/
def sdiff (Sd e1 e2 e3 e4 : Nat) : Nat :=
  sq (ad (Sd +ₖ 377) (7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4) +ₖ e1)) +ₖ
  sq (ad (Sd +ₖ 377) (7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4) +ₖ e3)) +ₖ
  4 *ₖ sq (ad e1 e2) +ₖ 2 *ₖ sq (ad e1 e3) +ₖ 3 *ₖ sq (ad e1 e4) +ₖ
  3 *ₖ sq (ad e2 e3) +ₖ 5 *ₖ sq (ad e2 e4) +ₖ 4 *ₖ sq (ad e3 e4)

def good (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) : Bool :=
  Nat.beq (k1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) 102735 &&
  Nat.beq (k2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) 102735

/-- Rebuild the cell values from `(A, u)` and `d` (and `-d`) and test shifts 1 and 2. -/
def hit (A u : Q5) (Sd e1 e2 e3 e4 : Nat) : Bool :=
  Nat.beq ((u.a1 +ₖ e1 +ₖ 1) %ₖ 2) 0 && Nat.beq ((u.a2 +ₖ e2 +ₖ 1) %ₖ 2) 0 &&
  Nat.beq ((u.a3 +ₖ e3 +ₖ 1) %ₖ 2) 0 && Nat.beq ((u.a4 +ₖ e4 +ₖ 1) %ₖ 2) 0 &&
  (good (A.a0 -ₖ 3 *ₖ u.a0) (A.a1 -ₖ 3 *ₖ u.a1) (A.a2 -ₖ 3 *ₖ u.a2) (A.a3 -ₖ 3 *ₖ u.a3)
      (A.a4 -ₖ 3 *ₖ u.a4)
      ((u.a0 +ₖ Sd +ₖ 364 -ₖ 7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4)) /ₖ 2) ((u.a1 +ₖ e1 -ₖ 13) /ₖ 2)
      ((u.a2 +ₖ e2 -ₖ 13) /ₖ 2) ((u.a3 +ₖ e3 -ₖ 13) /ₖ 2) ((u.a4 +ₖ e4 -ₖ 13) /ₖ 2)
      ((u.a0 +ₖ 7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4) -ₖ (Sd +ₖ 364)) /ₖ 2) ((u.a1 +ₖ 13 -ₖ e1) /ₖ 2)
      ((u.a2 +ₖ 13 -ₖ e2) /ₖ 2) ((u.a3 +ₖ 13 -ₖ e3) /ₖ 2) ((u.a4 +ₖ 13 -ₖ e4) /ₖ 2) ||
    good (A.a0 -ₖ 3 *ₖ u.a0) (A.a1 -ₖ 3 *ₖ u.a1) (A.a2 -ₖ 3 *ₖ u.a2) (A.a3 -ₖ 3 *ₖ u.a3)
      (A.a4 -ₖ 3 *ₖ u.a4)
      ((u.a0 +ₖ 7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4) -ₖ (Sd +ₖ 364)) /ₖ 2) ((u.a1 +ₖ 13 -ₖ e1) /ₖ 2)
      ((u.a2 +ₖ 13 -ₖ e2) /ₖ 2) ((u.a3 +ₖ 13 -ₖ e3) /ₖ 2) ((u.a4 +ₖ 13 -ₖ e4) /ₖ 2)
      ((u.a0 +ₖ Sd +ₖ 364 -ₖ 7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4)) /ₖ 2) ((u.a1 +ₖ e1 -ₖ 13) /ₖ 2)
      ((u.a2 +ₖ e2 -ₖ 13) /ₖ 2) ((u.a3 +ₖ e3 -ₖ 13) /ₖ 2) ((u.a4 +ₖ e4 -ₖ 13) /ₖ 2))

/-- No entry matches `d`, or none that matches gives a solution. -/
noncomputable def check (m : Nat) (tr : Trie Ent) (Sd e1 e2 e3 e4 ed : Nat) : Bool :=
  bif Nat.ble ed 3915 && bit m (mkey ed (3 *ₖ sdiff Sd e1 e2 e3 e4)) then
    allL (tr.find (ed /ₖ 3)) fun x =>
      !(Nat.beq x.e ed && Nat.beq x.r (3 *ₖ sdiff Sd e1 e2 e3 e4) && hit x.A x.u Sd e1 e2 e3 e4)
  else true

noncomputable def probe (m : Nat) (tr : Trie Ent) (Sd : Nat) : Bool :=
  allBelow 27 fun e1 => bif Nat.ble (s21 e1) 3915 then
  allBelow 27 fun e2 => bif Nat.ble (s21 e1 +ₖ s21 e2) 3915 then
  allBelow 27 fun e3 =>
    bif Nat.ble (s21 e1 +ₖ s21 e2 +ₖ s21 e3) 3915 &&
        Nat.ble (3 *ₖ sq (ad (Sd +ₖ 273) (7 *ₖ (e1 +ₖ e2 +ₖ e3))))
          (8 *ₖ (3915 -ₖ (s21 e1 +ₖ s21 e2 +ₖ s21 e3)))
    then allFrom ((Sd +ₖ 577 -ₖ 7 *ₖ (e1 +ₖ e2 +ₖ e3)) /ₖ 8 -ₖ 29) 10 fun e4 =>
      check m tr Sd e1 e2 e3 e4 (s21 e1 +ₖ s21 e2 +ₖ s21 e3 +ₖ s21 e4 +ₖ
        3 *ₖ sq (ad (Sd +ₖ 364) (7 *ₖ (e1 +ₖ e2 +ₖ e3 +ₖ e4))))
    else true
  else true else true

/-- The search for one pair `(Su, Sd)`. -/
noncomputable def search (Su Sd : Nat) : Bool := probe (mask (entries Su)) (table (entries Su)) Sd


/-! ### Soundness of the loops, the trie and the mask -/

theorem allBelow_spec {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : (p n && allBelow n p) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · exact hi ▸ h'.1

theorem allFrom_spec {lo n : Nat} {p : Nat → Bool} (h : allFrom lo n p = true) {i : Nat}
    (h1 : lo ≤ i) (h2 : i < lo + n) : p i = true := by
  have := allBelow_spec h (i - lo) (by omega)
  simpa [Nat.add_eq, Nat.add_sub_cancel' h1] using this

theorem allL_spec {β : Type} {l : List β} {p : β → Bool} (h : allL l p = true) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y l ih =>
    have h' : (p y && allL l p) = true := h
    rw [Bool.and_eq_true] at h'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact ih h'.2 x hx

theorem mem_collect {β : Type} {lo n i : Nat} {f : Nat → List β} {x : β} (h1 : lo ≤ i)
    (h2 : i < lo + n) (hx : x ∈ f i) : x ∈ collect lo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    show x ∈ f (Nat.add lo n) ++ collect lo n f
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show i - lo < n + 1 by omega) with h | h
    · exact List.mem_append_right _ (ih (by omega))
    · have : Nat.add lo n = i := by simp only [Nat.add_eq]; omega
      exact List.mem_append_left _ (this ▸ hx)

namespace Trie
variable {α : Type}

theorem find_leaf (xs : List α) (k : Nat) : (leaf xs).find k = xs := rfl
theorem find_node (l r : Trie α) (k : Nat) :
    (node l r).find k = bif Nat.beq (k % 2) 0 then l.find (k / 2) else r.find (k / 2) := rfl
theorem insert_leaf (xs : List α) (q : α) (k : Nat) : (leaf xs).insert q k = leaf (q :: xs) := rfl
theorem insert_node (l r : Trie α) (q : α) (k : Nat) :
    (node l r).insert q k =
      bif Nat.beq (k % 2) 0 then node (l.insert q (k / 2)) r else node l (r.insert q (k / 2)) :=
  rfl

theorem mem_find_insert (t : Trie α) (q : α) (k : Nat) : q ∈ (t.insert q k).find k := by
  induction t generalizing k with
  | leaf xs => rw [insert_leaf, find_leaf]; exact List.mem_cons_self
  | node l r ihl ihr =>
    rw [insert_node]
    cases h : Nat.beq (k % 2) 0
    · simp only [Bool.cond_false, find_node, h]; exact ihr _
    · simp only [Bool.cond_true, find_node, h]; exact ihl _

theorem mem_find_insert_of_mem (t : Trie α) (q x : α) (k k' : Nat) (hx : x ∈ t.find k') :
    x ∈ (t.insert q k).find k' := by
  induction t generalizing k k' with
  | leaf xs =>
    rw [find_leaf] at hx
    rw [insert_leaf, find_leaf]
    exact List.mem_cons_of_mem _ hx
  | node l r ihl ihr =>
    rw [find_node] at hx
    rw [insert_node]
    cases h : Nat.beq (k % 2) 0 <;> cases h' : Nat.beq (k' % 2) 0 <;>
      simp only [h', Bool.cond_true, Bool.cond_false, find_node] at hx ⊢
    · exact ihr _ _ hx
    · exact hx
    · exact hx
    · exact ihl _ _ hx

end Trie

theorem mem_table {L : List Ent} {x : Ent} (hx : x ∈ L) : x ∈ (table L).find (x.e / 3) := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    show x ∈ ((table L).insert y (Nat.div y.e 3)).find (x.e / 3)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Trie.mem_find_insert _ _ _
    · exact Trie.mem_find_insert_of_mem _ _ _ _ _ (ih hx)

theorem bit_mask {L : List Ent} {x : Ent} (hx : x ∈ L) : bit (mask L) (mkey x.e x.r) = true := by
  have key : ∀ L : List Ent, x ∈ L → (mask L).testBit (mkey x.e x.r) = true := by
    intro L hx
    induction L with
    | nil => cases hx
    | cons y L ih =>
      show (Nat.lor (mask L) (Nat.shiftLeft 1 (mkey y.e y.r))).testBit (mkey x.e x.r) = true
      have hl : Nat.lor (mask L) (Nat.shiftLeft 1 (mkey y.e y.r)) =
          mask L ||| 2 ^ mkey y.e y.r := by
        rw [← Nat.one_shiftLeft]; rfl
      rw [hl, Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr Nat.testBit_two_pow_self
      · exact Or.inl (ih hx)
  have h := key L hx
  unfold bit
  rw [Nat.beq_eq]
  have : (mask L).testBit (mkey x.e x.r) = (Nat.shiftRight (mask L) (mkey x.e x.r) % 2 == 1) := by
    rw [Nat.testBit, Nat.one_and_eq_mod_two]; simp
  rw [this] at h
  simpa [mod_eq'] using h

/-! ### Soundness of the search -/

/-! ### Arithmetic facts -/

theorem ad_cases (a b : Nat) : ((ad a b : Nat) : Int) = a - b ∨ ((ad a b : Nat) : Int) = b - a := by
  unfold ad; simp only [Nat.add_eq, Nat.sub_eq]; omega

theorem sq_ad_eq {a b : Nat} {t : Int} (h : (a : Int) - b = t) :
    ((sq (ad a b) : Nat) : Int) = t * t := by
  unfold sq; simp only [Nat.mul_eq]; push_cast
  subst h
  rcases ad_cases a b with h' | h' <;> rw [h'] <;> grind

theorem sq_bound {t : Int} (r : Int) (hr : 0 ≤ r) (h : t * t < (r + 1) * (r + 1)) :
    -r ≤ t ∧ t ≤ r := by
  constructor
  · apply Int.not_lt.mp; intro hc
    have h1 : r + 1 ≤ -t := by omega
    have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
    rw [Int.neg_mul_neg] at h2; omega
  · apply Int.not_lt.mp; intro hc
    have h1 : r + 1 ≤ t := by omega
    have h2 := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega

theorem cond_true_of {c x : Bool} (h : (bif c then x else true) = true) (hc : c = true) :
    x = true := by
  rw [hc, Bool.cond_true] at h; exact h

/-- `u` and `A` in terms of the three rows `a`, `p`, `m`. -/
def uu (p m : Q5) : Q5 := ⟨p.a0 + m.a0, p.a1 + m.a1, p.a2 + m.a2, p.a3 + m.a3, p.a4 + m.a4⟩

def AA (a p m : Q5) : Q5 :=
  ⟨a.a0 + 3 * (p.a0 + m.a0), a.a1 + 3 * (p.a1 + m.a1), a.a2 + 3 * (p.a2 + m.a2),
    a.a3 + 3 * (p.a3 + m.a3), a.a4 + 3 * (p.a4 + m.a4)⟩

set_option maxHeartbeats 4000000 in
/-- The sum of squares splits into the `(A, u)` part and the `d` part. -/
theorem energy (a p m : Q5) :
    ((eu (AA a p m) (uu p m) : Nat) : Int) +
      3 * (((p.a0 : Int) - m.a0) * ((p.a0 : Int) - m.a0) +
        7 * (((p.a1 : Int) - m.a1) * ((p.a1 : Int) - m.a1) +
          ((p.a2 : Int) - m.a2) * ((p.a2 : Int) - m.a2) +
          ((p.a3 : Int) - m.a3) * ((p.a3 : Int) - m.a3) +
          ((p.a4 : Int) - m.a4) * ((p.a4 : Int) - m.a4))) =
    2 * (n0 a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 : Int) := by
  simp only [eu, eu1, sq, AA, uu, n0, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_sub_cancel]
  push_cast
  grind

set_option maxHeartbeats 4000000 in
/-- The autocorrelation at shift 175 splits into the `(A, u)` part and the `d` part. -/
theorem separate (a p m : Q5) :
    ((ku (AA a p m) (uu p m) : Nat) : Int) +
      6 * (((p.a0 : Int) - m.a0) * ((p.a0 : Int) - m.a0) +
        7 * (((p.a1 : Int) - m.a1) * ((p.a1 : Int) - m.a1) +
          ((p.a2 : Int) - m.a2) * ((p.a2 : Int) - m.a2) +
          ((p.a3 : Int) - m.a3) * ((p.a3 : Int) - m.a3) +
          ((p.a4 : Int) - m.a4) * ((p.a4 : Int) - m.a4))) -
      3 * ((((p.a0 : Int) - m.a0) - ((p.a1 : Int) - m.a1)) * (((p.a0 : Int) - m.a0) - ((p.a1 : Int) - m.a1)) +
        (((p.a0 : Int) - m.a0) - ((p.a3 : Int) - m.a3)) * (((p.a0 : Int) - m.a0) - ((p.a3 : Int) - m.a3)) +
        4 * ((((p.a1 : Int) - m.a1) - ((p.a2 : Int) - m.a2)) * (((p.a1 : Int) - m.a1) - ((p.a2 : Int) - m.a2))) +
        2 * ((((p.a1 : Int) - m.a1) - ((p.a3 : Int) - m.a3)) * (((p.a1 : Int) - m.a1) - ((p.a3 : Int) - m.a3))) +
        3 * ((((p.a1 : Int) - m.a1) - ((p.a4 : Int) - m.a4)) * (((p.a1 : Int) - m.a1) - ((p.a4 : Int) - m.a4))) +
        3 * ((((p.a2 : Int) - m.a2) - ((p.a3 : Int) - m.a3)) * (((p.a2 : Int) - m.a2) - ((p.a3 : Int) - m.a3))) +
        5 * ((((p.a2 : Int) - m.a2) - ((p.a4 : Int) - m.a4)) * (((p.a2 : Int) - m.a2) - ((p.a4 : Int) - m.a4))) +
        4 * ((((p.a3 : Int) - m.a3) - ((p.a4 : Int) - m.a4)) * (((p.a3 : Int) - m.a3) - ((p.a4 : Int) - m.a4)))) =
    4 * (n175 a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 : Int) := by
  have hk : ku (AA a p m) (uu p m) = n175 (2 * a.a0) (2 * a.a1) (2 * a.a2) (2 * a.a3) (2 * a.a4)
      (p.a0 + m.a0) (p.a1 + m.a1) (p.a2 + m.a2) (p.a3 + m.a3) (p.a4 + m.a4)
      (p.a0 + m.a0) (p.a1 + m.a1) (p.a2 + m.a2) (p.a3 + m.a3) (p.a4 + m.a4) := by
    unfold ku; rw [k175_eq]; simp only [AA, uu, Nat.mul_eq, Nat.sub_eq]
    congr 1 <;> omega
  rw [hk]; unfold n175; push_cast; grind

set_option maxHeartbeats 4000000 in
theorem wsum (a p m : Q5) :
    49 * ((eu (AA a p m) (uu p m) : Nat) : Int) =
      21 * ((((p.a0 : Int) + m.a0) - 2 * a.a0) * (((p.a0 : Int) + m.a0) - 2 * a.a0) +
        7 * ((((p.a1 : Int) + m.a1) - 2 * a.a1) * (((p.a1 : Int) + m.a1) - 2 * a.a1) +
          (((p.a2 : Int) + m.a2) - 2 * a.a2) * (((p.a2 : Int) + m.a2) - 2 * a.a2) +
          (((p.a3 : Int) + m.a3) - 2 * a.a3) * (((p.a3 : Int) + m.a3) - 2 * a.a3) +
          (((p.a4 : Int) + m.a4) - 2 * a.a4) * (((p.a4 : Int) + m.a4) - 2 * a.a4))) +
      14 * ((((AA a p m).a0 * (AA a p m).a0 + 7 * ((AA a p m).a1 * (AA a p m).a1 +
        (AA a p m).a2 * (AA a p m).a2 + (AA a p m).a3 * (AA a p m).a3 +
        (AA a p m).a4 * (AA a p m).a4) : Nat) : Int)) := by
  simp only [eu, eu1, sq, AA, uu, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_sub_cancel]
  push_cast
  grind

theorem sumsqA {A : Q5} (h : A ∈ A29) :
    A.a0 * A.a0 + 7 * (A.a1 * A.a1 + A.a2 * A.a2 + A.a3 * A.a3 + A.a4 * A.a4) = 721429 := by
  simp only [A29, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl


theorem sdiff_cast {Sd e1 e2 e3 e4 : Nat} {D0 D1 D2 D3 D4 : Int} (h1 : (e1 : Int) = D1 + 13)
    (h2 : (e2 : Int) = D2 + 13) (h3 : (e3 : Int) = D3 + 13) (h4 : (e4 : Int) = D4 + 13)
    (h0 : (Sd : Int) = D0 + 7 * (D1 + D2 + D3 + D4)) :
    ((sdiff Sd e1 e2 e3 e4 : Nat) : Int) =
      (D0 - D1) * (D0 - D1) + (D0 - D3) * (D0 - D3) + 4 * ((D1 - D2) * (D1 - D2)) +
      2 * ((D1 - D3) * (D1 - D3)) + 3 * ((D1 - D4) * (D1 - D4)) + 3 * ((D2 - D3) * (D2 - D3)) +
      5 * ((D2 - D4) * (D2 - D4)) + 4 * ((D3 - D4) * (D3 - D4)) := by
  unfold sdiff
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [sq_ad_eq (a := Sd + 377) (b := 7 * (e1 + e2 + e3 + e4) + e1) (t := D0 - D1) (by omega),
    sq_ad_eq (a := Sd + 377) (b := 7 * (e1 + e2 + e3 + e4) + e3) (t := D0 - D3) (by omega),
    sq_ad_eq (a := e1) (b := e2) (t := D1 - D2) (by omega),
    sq_ad_eq (a := e1) (b := e3) (t := D1 - D3) (by omega),
    sq_ad_eq (a := e1) (b := e4) (t := D1 - D4) (by omega),
    sq_ad_eq (a := e2) (b := e3) (t := D2 - D3) (by omega),
    sq_ad_eq (a := e2) (b := e4) (t := D2 - D4) (by omega),
    sq_ad_eq (a := e3) (b := e4) (t := D3 - D4) (by omega)]

theorem hit_spec {A u : Q5} {Sd e1 e2 e3 e4 : Nat} {a p m : Q5}
    (ha0 : A.a0 - 3 * u.a0 = a.a0) (ha1 : A.a1 - 3 * u.a1 = a.a1) (ha2 : A.a2 - 3 * u.a2 = a.a2)
    (ha3 : A.a3 - 3 * u.a3 = a.a3) (ha4 : A.a4 - 3 * u.a4 = a.a4)
    (hp0 : (u.a0 + Sd + 364 - 7 * (e1 + e2 + e3 + e4)) / 2 = p.a0)
    (hp1 : (u.a1 + e1 - 13) / 2 = p.a1) (hp2 : (u.a2 + e2 - 13) / 2 = p.a2)
    (hp3 : (u.a3 + e3 - 13) / 2 = p.a3) (hp4 : (u.a4 + e4 - 13) / 2 = p.a4)
    (hm0 : (u.a0 + 7 * (e1 + e2 + e3 + e4) - (Sd + 364)) / 2 = m.a0)
    (hm1 : (u.a1 + 13 - e1) / 2 = m.a1) (hm2 : (u.a2 + 13 - e2) / 2 = m.a2)
    (hm3 : (u.a3 + 13 - e3) / 2 = m.a3) (hm4 : (u.a4 + 13 - e4) / 2 = m.a4)
    (hq1 : (u.a1 + e1 + 1) % 2 = 0) (hq2 : (u.a2 + e2 + 1) % 2 = 0)
    (hq3 : (u.a3 + e3 + 1) % 2 = 0) (hq4 : (u.a4 + e4 + 1) % 2 = 0)
    (hg : (good a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 ||
      good a.a0 a.a1 a.a2 a.a3 a.a4 m.a0 m.a1 m.a2 m.a3 m.a4 p.a0 p.a1 p.a2 p.a3 p.a4) = true) :
    hit A u Sd e1 e2 e3 e4 = true := by
  unfold hit
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, div_eq', mod_eq']
  rw [ha0, ha1, ha2, ha3, ha4, hp0, hp1, hp2, hp3, hp4, hm0, hm1, hm2, hm3, hm4, hq1, hq2, hq3, hq4]
  simpa using hg

theorem check_spec {mk : Nat} {tr : Trie Ent} {Sd e1 e2 e3 e4 ed : Nat} {x : Ent}
    (h : check mk tr Sd e1 e2 e3 e4 ed = true) (hx : x ∈ tr.find (x.e / 3))
    (hm : bit mk (mkey x.e x.r) = true) (he : x.e = ed) (hr : x.r = 3 * sdiff Sd e1 e2 e3 e4)
    (hle : ed ≤ 3915) : hit x.A x.u Sd e1 e2 e3 e4 = false := by
  unfold check at h
  subst he
  have hc : (Nat.ble x.e 3915 && bit mk (mkey x.e (Nat.mul 3 (sdiff Sd e1 e2 e3 e4)))) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq]
    refine ⟨hle, ?_⟩
    rw [Nat.mul_eq, ← hr]; exact hm
  have h' := allL_spec (cond_true_of h hc) x (by rw [div_eq']; exact hx)
  rw [Nat.mul_eq, ← hr] at h'
  simpa using h'


theorem sq_nonneg' (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem mem_cond_of {β : Type} {c : Bool} {L : List β} {x : β} (hc : c = true) (h : x ∈ L) :
    x ∈ (bif c then L else []) := by
  rw [hc, Bool.cond_true]; exact h

/-- The search excludes every candidate. The rows of the cells `5 + j` and `10 + j` are `p` and
`m`, in the order for which `B 1 - B 2 = Sd` (`hSd`). -/
theorem core {Su Sd : Nat} (hs : search Su Sd = true) {a p m : Q5} (hA : AA a p m ∈ A29)
    (hSu : p.a0 + m.a0 + 7 * (p.a1 + m.a1 + (p.a2 + m.a2) + (p.a3 + m.a3) + (p.a4 + m.a4)) = Su)
    (hSd : p.a0 + 7 * (p.a1 + p.a2 + p.a3 + p.a4) = m.a0 + 7 * (m.a1 + m.a2 + m.a3 + m.a4) + Sd)
    (h0 : n0 a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 = 105019)
    (h175 : n175 a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 =
      102735)
    (hg : (good a.a0 a.a1 a.a2 a.a3 a.a4 p.a0 p.a1 p.a2 p.a3 p.a4 m.a0 m.a1 m.a2 m.a3 m.a4 ||
      good a.a0 a.a1 a.a2 a.a3 a.a4 m.a0 m.a1 m.a2 m.a3 m.a4 p.a0 p.a1 p.a2 p.a3 p.a4) = true) :
    False := by
  -- `d` and `7 u - 2 A` as integers
  obtain ⟨D0, hD0⟩ : ∃ t : Int, t = (p.a0 : Int) - m.a0 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ t : Int, t = (p.a1 : Int) - m.a1 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ t : Int, t = (p.a2 : Int) - m.a2 := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ t : Int, t = (p.a3 : Int) - m.a3 := ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ t : Int, t = (p.a4 : Int) - m.a4 := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ t : Int, t = ((p.a0 : Int) + m.a0) - 2 * a.a0 := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ t : Int, t = ((p.a1 : Int) + m.a1) - 2 * a.a1 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ t : Int, t = ((p.a2 : Int) + m.a2) - 2 * a.a2 := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ t : Int, t = ((p.a3 : Int) + m.a3) - 2 * a.a3 := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ t : Int, t = ((p.a4 : Int) + m.a4) - 2 * a.a4 := ⟨_, rfl⟩
  have hE := energy a p m
  rw [← hD0, ← hD1, ← hD2, ← hD3, ← hD4, h0] at hE
  have hK := separate a p m
  rw [← hD0, ← hD1, ← hD2, ← hD3, ← hD4, h175] at hK
  have hW := wsum a p m
  rw [← hT0, ← hT1, ← hT2, ← hT3, ← hT4, sumsqA hA] at hW
  have q0 := sq_nonneg' D0
  have q1 := sq_nonneg' D1
  have q2 := sq_nonneg' D2
  have q3 := sq_nonneg' D3
  have q4 := sq_nonneg' D4
  have r0 := sq_nonneg' T0
  have r1 := sq_nonneg' T1
  have r2 := sq_nonneg' T2
  have r3 := sq_nonneg' T3
  have r4 := sq_nonneg' T4
  -- bounds
  have bd1 := sq_bound 13 (by omega) (show D1 * D1 < (13 + 1) * (13 + 1) by omega)
  have bd2 := sq_bound 13 (by omega) (show D2 * D2 < (13 + 1) * (13 + 1) by omega)
  have bd3 := sq_bound 13 (by omega) (show D3 * D3 < (13 + 1) * (13 + 1) by omega)
  have bd4 := sq_bound 13 (by omega) (show D4 * D4 < (13 + 1) * (13 + 1) by omega)
  have bt1 := sq_bound 36 (by omega) (show T1 * T1 < (36 + 1) * (36 + 1) by omega)
  have bt2 := sq_bound 36 (by omega) (show T2 * T2 < (36 + 1) * (36 + 1) by omega)
  have bt3 := sq_bound 36 (by omega) (show T3 * T3 < (36 + 1) * (36 + 1) by omega)
  have bt4 := sq_bound 36 (by omega) (show T4 * T4 < (36 + 1) * (36 + 1) by omega)
  have hsos : 8 * (3 * (D0 * D0) + 21 * (D4 * D4)) =
      21 * ((8 * D4 - (D0 + 7 * D4)) * (8 * D4 - (D0 + 7 * D4))) +
      3 * ((D0 + 7 * D4) * (D0 + 7 * D4)) := by grind
  have q5 := sq_nonneg' (8 * D4 - (D0 + 7 * D4))
  have q6 := sq_nonneg' (D0 + 7 * D4)
  have bw := sq_bound 38 (by omega)
    (show (8 * D4 - (D0 + 7 * D4)) * (8 * D4 - (D0 + 7 * D4)) < (38 + 1) * (38 + 1) by omega)
  -- the `(A, u)` entry
  have hw0 : ((w (uu p m).a0 (AA a p m).a0 : Nat) : Int) = T0 * T0 := by
    unfold w; exact sq_ad_eq (by simp only [uu, AA, Nat.mul_eq]; omega)
  have hw1 : ((w (uu p m).a1 (AA a p m).a1 : Nat) : Int) = T1 * T1 := by
    unfold w; exact sq_ad_eq (by simp only [uu, AA, Nat.mul_eq]; omega)
  have hw2 : ((w (uu p m).a2 (AA a p m).a2 : Nat) : Int) = T2 * T2 := by
    unfold w; exact sq_ad_eq (by simp only [uu, AA, Nat.mul_eq]; omega)
  have hw3 : ((w (uu p m).a3 (AA a p m).a3 : Nat) : Int) = T3 * T3 := by
    unfold w; exact sq_ad_eq (by simp only [uu, AA, Nat.mul_eq]; omega)
  have hw4 : ((w (uu p m).a4 (AA a p m).a4 : Nat) : Int) = T4 * T4 := by
    unfold w; exact sq_ad_eq (by simp only [uu, AA, Nat.mul_eq]; omega)
  have hu0 : Su -ₖ 7 *ₖ ((uu p m).a1 +ₖ (uu p m).a2 +ₖ (uu p m).a3 +ₖ (uu p m).a4) = (uu p m).a0 := by
    simp only [uu, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega
  have hxu : mkEnt (AA a p m) (uu p m) ∈ uList (AA a p m) Su := by
    unfold uList
    refine mem_collect (i := (uu p m).a1) ?_ ?_ ?_
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    refine mem_cond_of (by simp only [Nat.ble_eq, Nat.mul_eq]; omega) ?_
    refine mem_collect (i := (uu p m).a2) ?_ ?_ ?_
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    refine mem_cond_of (by simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq]; omega) ?_
    refine mem_collect (i := (uu p m).a3) ?_ ?_ ?_
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    refine mem_cond_of (by simp only [Nat.ble_eq, Nat.add_eq, Nat.mul_eq]; omega) ?_
    refine mem_collect (i := (uu p m).a4) ?_ ?_ ?_
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    · simp only [lo, uu, AA, Nat.mul_eq, Nat.sub_eq, div_eq']; omega
    rw [hu0]
    refine mem_cond_of ?_ (List.mem_singleton.mpr rfl)
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [uu]; omega
    · simp only [uu, AA]; omega
    · omega
  have hxE : mkEnt (AA a p m) (uu p m) ∈ entries Su := by
    have hA' := hA
    simp only [A29, List.mem_cons, List.mem_nil_iff, or_false] at hA'
    unfold entries
    rcases hA' with h | h | h | h <;> rw [h] at hxu ⊢ <;>
      simp only [List.mem_append, hxu, true_or, or_true]
  -- the `d` side
  obtain ⟨e1, he1⟩ : ∃ e : Nat, e = p.a1 + 13 - m.a1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e : Nat, e = p.a2 + 13 - m.a2 := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ e : Nat, e = p.a3 + 13 - m.a3 := ⟨_, rfl⟩
  obtain ⟨e4, he4⟩ : ∃ e : Nat, e = p.a4 + 13 - m.a4 := ⟨_, rfl⟩
  have he1' : (e1 : Int) = D1 + 13 := by omega
  have he2' : (e2 : Int) = D2 + 13 := by omega
  have he3' : (e3 : Int) = D3 + 13 := by omega
  have he4' : (e4 : Int) = D4 + 13 := by omega
  have hSdI : (Sd : Int) = D0 + 7 * (D1 + D2 + D3 + D4) := by omega
  have hS1 : ((sq (ad e1 13) : Nat) : Int) = D1 * D1 := sq_ad_eq (by omega)
  have hS2 : ((sq (ad e2 13) : Nat) : Int) = D2 * D2 := sq_ad_eq (by omega)
  have hS3 : ((sq (ad e3 13) : Nat) : Int) = D3 * D3 := sq_ad_eq (by omega)
  have hS4 : ((sq (ad e4 13) : Nat) : Int) = D4 * D4 := sq_ad_eq (by omega)
  have hS0 : ((sq (ad (Sd + 364) (7 * (e1 + e2 + e3 + e4))) : Nat) : Int) = D0 * D0 :=
    sq_ad_eq (by omega)
  have hSc : ((sq (ad (Sd + 273) (7 * (e1 + e2 + e3))) : Nat) : Int) =
      (D0 + 7 * D4) * (D0 + 7 * D4) := sq_ad_eq (by omega)
  have hSD := sdiff_cast he1' he2' he3' he4' hSdI
  have hp : probe (mask (entries Su)) (table (entries Su)) Sd = true := hs
  have k1 := allBelow_spec hp e1 (by omega)
  have k1' := cond_true_of k1 (by simp only [Nat.ble_eq, s21, Nat.mul_eq]; omega)
  have k2 := allBelow_spec k1' e2 (by omega)
  have k2' := cond_true_of k2 (by simp only [Nat.ble_eq, s21, Nat.add_eq, Nat.mul_eq]; omega)
  have k3 := allBelow_spec k2' e3 (by omega)
  have k3' := cond_true_of k3 (by
    simp only [Bool.and_eq_true, Nat.ble_eq, s21, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega)
  have k4 := allFrom_spec k3' (i := e4)
    (by simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, div_eq']; omega)
    (by simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, div_eq']; omega)
  have hh := check_spec k4 (mem_table hxE) (bit_mask hxE)
    (by simp only [mkEnt, s21, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega)
    (by simp only [mkEnt, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega)
    (by simp only [s21, Nat.add_eq, Nat.mul_eq]; omega)
  simp only [mkEnt] at hh
  have hh' := hit_spec (A := AA a p m) (u := uu p m) (Sd := Sd) (e1 := e1) (e2 := e2) (e3 := e3)
    (e4 := e4) (a := a) (p := p) (m := m)
    (by simp only [AA, uu]; omega) (by simp only [AA, uu]; omega) (by simp only [AA, uu]; omega)
    (by simp only [AA, uu]; omega) (by simp only [AA, uu]; omega)
    (by simp only [uu]; omega) (by simp only [uu]; omega) (by simp only [uu]; omega)
    (by simp only [uu]; omega) (by simp only [uu]; omega)
    (by simp only [uu]; omega) (by simp only [uu]; omega) (by simp only [uu]; omega)
    (by simp only [uu]; omega) (by simp only [uu]; omega)
    (by simp only [uu]; omega) (by simp only [uu]; omega) (by simp only [uu]; omega)
    (by simp only [uu]; omega) hg
  rw [hh] at hh'
  exact Bool.false_ne_true hh'


/-! ### The search, evaluated by the kernel -/

set_option maxRecDepth 100000 in
theorem search_1313 : search 1313 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_1306 : search 1306 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem search_1295 : search 1295 25 = true := by decide +kernel

/-! ### The result -/

set_option maxHeartbeats 4000000 in
theorem n0_swap (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) :
    n0 x0 x1 x2 x3 x4 x10 x11 x12 x13 x14 x5 x6 x7 x8 x9 =
      n0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  unfold n0; grind

set_option maxHeartbeats 4000000 in
theorem n175_swap (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat) :
    n175 x0 x1 x2 x3 x4 x10 x11 x12 x13 x14 x5 x6 x7 x8 x9 =
      n175 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 := by
  unfold n175; grind

theorem good_of {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat}
    (h1 : n1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = 102735)
    (h2 : n2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = 102735) :
    good x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 = true := by
  unfold good; rw [k1_eq, k2_eq, h1, h2]; rfl

/-- No values `x c` on the 15 cells have images in ℤ/29 and ℤ/7 of the possible forms, the sum of
squares of a difference set and its autocorrelations at the shifts 175, 1 and 2. -/
theorem no_cells (x : Nat → Nat)
    (hA : (⟨acol x 0, acol x 1, acol x 2, acol x 3, acol x 4⟩ : Q5) ∈ A29)
    (hB : (brow x 1, brow x 2) ∈
      [(642, 671), (671, 642), (635, 671), (671, 635), (635, 660), (660, 635)])
    (h0 : n0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
      (x 13) (x 14) = 105019)
    (h175 : n175 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
      (x 13) (x 14) = 102735)
    (h1 : n1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
      (x 13) (x 14) = 102735)
    (h2 : n2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12)
      (x 13) (x 14) = 102735) : False := by
  have hg := good_of h1 h2
  have hA1 : AA ⟨x 0, x 1, x 2, x 3, x 4⟩ ⟨x 5, x 6, x 7, x 8, x 9⟩ ⟨x 10, x 11, x 12, x 13, x 14⟩ ∈
      A29 := by
    have : AA ⟨x 0, x 1, x 2, x 3, x 4⟩ ⟨x 5, x 6, x 7, x 8, x 9⟩ ⟨x 10, x 11, x 12, x 13, x 14⟩ =
        ⟨acol x 0, acol x 1, acol x 2, acol x 3, acol x 4⟩ := by
      simp only [AA, acol, Q5.mk.injEq, Nat.reduceAdd]; omega
    rw [this]; exact hA
  have hA2 : AA ⟨x 0, x 1, x 2, x 3, x 4⟩ ⟨x 10, x 11, x 12, x 13, x 14⟩ ⟨x 5, x 6, x 7, x 8, x 9⟩ ∈
      A29 := by
    have : AA ⟨x 0, x 1, x 2, x 3, x 4⟩ ⟨x 10, x 11, x 12, x 13, x 14⟩ ⟨x 5, x 6, x 7, x 8, x 9⟩ =
        ⟨acol x 0, acol x 1, acol x 2, acol x 3, acol x 4⟩ := by
      simp only [AA, acol, Q5.mk.injEq, Nat.reduceAdd]; omega
    rw [this]; exact hA
  have h0' := (n0_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans h0
  have h175' := (n175_swap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans h175
  simp only [brow, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq, Nat.reduceMul,
    Nat.reduceAdd] at hB
  rcases hB with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · exact core search_1313 hA2 (by dsimp only; omega) (by dsimp only; omega) h0' h175'
      (by rw [hg, Bool.or_true])
  · exact core search_1313 hA1 (by dsimp only; omega) (by dsimp only; omega) h0 h175
      (by rw [hg, Bool.true_or])
  · exact core search_1306 hA2 (by dsimp only; omega) (by dsimp only; omega) h0' h175'
      (by rw [hg, Bool.or_true])
  · exact core search_1306 hA1 (by dsimp only; omega) (by dsimp only; omega) h0 h175
      (by rw [hg, Bool.true_or])
  · exact core search_1295 hA2 (by dsimp only; omega) (by dsimp only; omega) h0' h175'
      (by rw [hg, Bool.or_true])
  · exact core search_1295 hA1 (by dsimp only; omega) (by dsimp only; omega) h0 h175
      (by rw [hg, Bool.true_or])

end CyclicHadamard.V9135
