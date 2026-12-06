import CyclicHadamard.Polys

/-!
# The finite search

After the reduction in `Main.lean`, the remaining unknowns are ten orbit values
`u, t, a1, …, a4, c1, …, c4`, each in `{0, …, 19}` and `≢ 2 (mod 3)`, with

  u + t = 18,   u + a1 + a2 + a3 + a4 = 47,   t + c1 + c2 + c3 + c4 = 47,
  u² + t² + a1² + ⋯ + c4² = 922,

and the shift-1 and shift-5 autocorrelations equal to 43757. `search` enumerates `(u, a1, a2, a3)`,
looks up every `(c1, c2, c3, c4)` with the matching sum of squares in a binary trie, and checks
`corr1` and `corr5` on each. `search_eq_true` is evaluated by the kernel; `no_solution` shows
that the enumeration misses nothing.
-/

namespace CyclicHadamard

def S14 : List Nat := [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19]

abbrev Quad := Nat × Nat × Nat × Nat

inductive Trie where
  | leaf : List Quad → Trie
  | node : Trie → Trie → Trie

namespace Trie
def empty : Nat → Trie
  | 0 => leaf []
  | d + 1 => node (empty d) (empty d)

def insert : Nat → Nat → Quad → Trie → Trie
  | 0, _, q, leaf xs => leaf (q :: xs)
  | d + 1, k, q, node l r =>
    if k % 2 = 0 then node (insert d (k / 2) q l) r else node l (insert d (k / 2) q r)
  | _, _, _, t => t

def find : Nat → Nat → Trie → List Quad
  | 0, _, leaf xs => xs
  | d + 1, k, node l r => if k % 2 = 0 then find d (k / 2) l else find d (k / 2) r
  | _, _, _ => []
end Trie

def key (c : Quad) : Nat := c.1 * c.1 + c.2.1 * c.2.1 + c.2.2.1 * c.2.2.1 + c.2.2.2 * c.2.2.2

/-- All `(c1, c2, c3, c4)` with entries in `S14` and `t + c1 + c2 + c3 + c4 = 47`. -/
def quads (t : Nat) : List Quad :=
  S14.flatMap fun c1 => S14.flatMap fun c2 => S14.filterMap fun c3 =>
    if t + c1 + c2 + c3 ≤ 47 ∧ 47 - (t + c1 + c2 + c3) ≤ 19 ∧
        (47 - (t + c1 + c2 + c3)) % 3 ≠ 2 then
      some (c1, c2, c3, 47 - (t + c1 + c2 + c3))
    else none

def table (t : Nat) : Trie := (quads t).foldr (fun c tr => tr.insert 11 (key c) c) (Trie.empty 11)

def ok (u t a1 a2 a3 a4 : Nat) (c : Quad) : Bool :=
  corr1 19 19 u t a1 a2 a3 a4 c.1 c.2.1 c.2.2.1 c.2.2.2 == 43757 &&
  corr5 19 19 u t a1 a2 a3 a4 c.1 c.2.1 c.2.2.1 c.2.2.2 == 43757

def searchA (u t : Nat) (tr : Trie) (a1 a2 a3 : Nat) : Bool :=
  if u + a1 + a2 + a3 ≤ 47 ∧ 47 - (u + a1 + a2 + a3) ≤ 19 ∧
      (47 - (u + a1 + a2 + a3)) % 3 ≠ 2 then
    (tr.find 11 (922 - (u * u + t * t + key (a1, a2, a3, 47 - (u + a1 + a2 + a3))))).all fun c =>
      !ok u t a1 a2 a3 (47 - (u + a1 + a2 + a3)) c
  else true

def searchU (u : Nat) (tr : Trie) : Bool :=
  S14.all fun a1 => S14.all fun a2 => S14.all fun a3 => searchA u (18 - u) tr a1 a2 a3

def search : Bool := [0, 3, 6, 9, 12, 15, 18].all fun u => searchU u (table (18 - u))


namespace Trie

def Shaped : Nat → Trie → Prop
  | 0, leaf _ => True
  | d + 1, node l r => Shaped d l ∧ Shaped d r
  | _, _ => False

theorem shaped_empty : ∀ d, Shaped d (empty d)
  | 0 => trivial
  | d + 1 => ⟨shaped_empty d, shaped_empty d⟩

theorem shaped_insert : ∀ {d k q t}, Shaped d t → Shaped d (insert d k q t)
  | 0, _, _, leaf _, _ => trivial
  | d + 1, k, q, node l r, ⟨hl, hr⟩ => by
    unfold insert
    split
    · exact ⟨shaped_insert hl, hr⟩
    · exact ⟨hl, shaped_insert hr⟩

theorem mem_find_insert : ∀ {d k q t}, Shaped d t → q ∈ find d k (insert d k q t)
  | 0, _, _, leaf _, _ => by simp [insert, find]
  | d + 1, k, q, node l r, ⟨hl, hr⟩ => by
    unfold insert
    split
    · simp only [find, *]; exact mem_find_insert hl
    · simp only [find, *]; exact mem_find_insert hr

theorem mem_find_of_mem :
    ∀ {d k k' q x t}, Shaped d t → x ∈ find d k t → x ∈ find d k (insert d k' q t)
  | 0, _, _, _, _, leaf _, _, h => by simp [insert, find] at h ⊢; exact Or.inr h
  | d + 1, k, k', q, x, node l r, ⟨hl, hr⟩, h => by
    unfold insert
    by_cases hk' : k' % 2 = 0 <;> by_cases hk : k % 2 = 0 <;>
      simp only [find, hk, hk', ite_true, ite_false] at h ⊢
    all_goals first | exact mem_find_of_mem hl h | exact mem_find_of_mem hr h | exact h

end Trie

theorem table_spec (L : List Quad) :
    Trie.Shaped 11 (L.foldr (fun c tr => tr.insert 11 (key c) c) (Trie.empty 11)) ∧
    ∀ c ∈ L,
      c ∈ (L.foldr (fun c tr => tr.insert 11 (key c) c) (Trie.empty 11)).find 11 (key c) := by
  induction L with
  | nil => exact ⟨Trie.shaped_empty 11, by simp⟩
  | cons d L ih =>
    refine ⟨Trie.shaped_insert ih.1, ?_⟩
    intro c hc
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Trie.mem_find_insert ih.1
    · exact Trie.mem_find_of_mem ih.1 (ih.2 c hc)

theorem mem_S14 {a : Nat} (h : a ≤ 19) (h3 : a % 3 ≠ 2) : a ∈ S14 := by
  have key : ∀ a, a < 20 → a % 3 ≠ 2 → a ∈ S14 := by decide
  exact key a (by omega) h3

theorem mem_quads {t c1 c2 c3 c4 : Nat}
    (h1 : c1 ≤ 19) (h2 : c2 ≤ 19) (h3 : c3 ≤ 19) (h4 : c4 ≤ 19)
    (m1 : c1 % 3 ≠ 2) (m2 : c2 % 3 ≠ 2) (m3 : c3 % 3 ≠ 2) (m4 : c4 % 3 ≠ 2)
    (hs : t + c1 + c2 + c3 + c4 = 47) : (c1, c2, c3, c4) ∈ quads t := by
  have e : 47 - (t + c1 + c2 + c3) = c4 := by omega
  simp only [quads, List.mem_flatMap, List.mem_filterMap]
  refine ⟨c1, mem_S14 h1 m1, c2, mem_S14 h2 m2, c3, mem_S14 h3 m3, ?_⟩
  rw [e, ite_eq_left ⟨by omega, h4, m4⟩]

theorem arith {u t a1 a2 a3 a4 : Nat} (hu : u ≤ 19) (mu : u % 3 ≠ 2) (mt : t % 3 ≠ 2)
    (hut : u + t = 18) (ha : u + a1 + a2 + a3 + a4 = 47) :
    u ∈ [0, 3, 6, 9, 12, 15, 18] ∧ 18 - u = t ∧ 47 - (u + a1 + a2 + a3) = a4 ∧
      u + a1 + a2 + a3 ≤ 47 := by
  have key : ∀ u, u < 19 → u % 3 = 0 → u ∈ [0, 3, 6, 9, 12, 15, 18] := by decide
  exact ⟨key u (by omega) (by omega), by omega, by omega, by omega⟩

theorem sumsq_split {u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat}
    (hsq : u * u + t * t + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 +
      c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 = 922) :
    922 - (u * u + t * t + key (a1, a2, a3, a4)) = key (c1, c2, c3, c4) := by
  simp only [key]
  generalize u * u = U at *
  generalize t * t = T at *
  generalize a1 * a1 = A1 at *
  generalize a2 * a2 = A2 at *
  generalize a3 * a3 = A3 at *
  generalize a4 * a4 = A4 at *
  generalize c1 * c1 = C1 at *
  generalize c2 * c2 = C2 at *
  generalize c3 * c3 = C3 at *
  generalize c4 * c4 = C4 at *
  omega

theorem no_solution_of_search (hsearch : search = true) {u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat}
    (hu : u ≤ 19) (ha1 : a1 ≤ 19) (ha2 : a2 ≤ 19) (ha3 : a3 ≤ 19) (ha4 : a4 ≤ 19)
    (hc1 : c1 ≤ 19) (hc2 : c2 ≤ 19) (hc3 : c3 ≤ 19) (hc4 : c4 ≤ 19)
    (mu : u % 3 ≠ 2) (mt : t % 3 ≠ 2)
    (ma1 : a1 % 3 ≠ 2) (ma2 : a2 % 3 ≠ 2) (ma3 : a3 % 3 ≠ 2) (ma4 : a4 % 3 ≠ 2)
    (mc1 : c1 % 3 ≠ 2) (mc2 : c2 % 3 ≠ 2) (mc3 : c3 % 3 ≠ 2) (mc4 : c4 % 3 ≠ 2)
    (hut : u + t = 18) (ha : u + a1 + a2 + a3 + a4 = 47) (hc : t + c1 + c2 + c3 + c4 = 47)
    (hsq : u * u + t * t + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 +
      c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 = 922)
    (h1 : corr1 19 19 u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757)
    (h5 : corr5 19 19 u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757) : False := by
  obtain ⟨hu', ht', ea4, hle⟩ := arith hu mu mt hut ha
  have hmem : (c1, c2, c3, c4) ∈ (table t).find 11 (key (c1, c2, c3, c4)) :=
    (table_spec (quads t)).2 _ (mem_quads hc1 hc2 hc3 hc4 mc1 mc2 mc3 mc4 hc)
  have hU := (List.all_eq_true.1 hsearch) u hu'
  rw [ht'] at hU
  have hA := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hU a1 (mem_S14 ha1 ma1))
    a2 (mem_S14 ha2 ma2)) a3 (mem_S14 ha3 ma3)
  rw [ht'] at hA
  unfold searchA at hA
  rw [ea4, ite_eq_left ⟨hle, ha4, ma4⟩, sumsq_split hsq, List.all_eq_true] at hA
  have := hA _ hmem
  simp [ok, h1, h5] at this

set_option maxRecDepth 100000 in
theorem search_eq_true : search = true := by decide +kernel

/-- No ten orbit values satisfy the constraints listed at the top of this file. -/
theorem no_solution {u t a1 a2 a3 a4 c1 c2 c3 c4 : Nat}
    (hu : u ≤ 19) (ha1 : a1 ≤ 19) (ha2 : a2 ≤ 19) (ha3 : a3 ≤ 19) (ha4 : a4 ≤ 19)
    (hc1 : c1 ≤ 19) (hc2 : c2 ≤ 19) (hc3 : c3 ≤ 19) (hc4 : c4 ≤ 19)
    (mu : u % 3 ≠ 2) (mt : t % 3 ≠ 2)
    (ma1 : a1 % 3 ≠ 2) (ma2 : a2 % 3 ≠ 2) (ma3 : a3 % 3 ≠ 2) (ma4 : a4 % 3 ≠ 2)
    (mc1 : c1 % 3 ≠ 2) (mc2 : c2 % 3 ≠ 2) (mc3 : c3 % 3 ≠ 2) (mc4 : c4 % 3 ≠ 2)
    (hut : u + t = 18) (ha : u + a1 + a2 + a3 + a4 = 47) (hc : t + c1 + c2 + c3 + c4 = 47)
    (hsq : u * u + t * t + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 +
      c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 = 922)
    (h1 : corr1 19 19 u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757)
    (h5 : corr5 19 19 u t a1 a2 a3 a4 c1 c2 c3 c4 = 43757) : False :=
  no_solution_of_search search_eq_true hu ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 mu mt ma1 ma2 ma3 ma4
    mc1 mc2 mc3 mc4 hut ha hc hsq h1 h5

end CyclicHadamard
