import CyclicHadamard.V3439Certs

/-!
# The contradiction in the ring of integers of `M`

`om_contra`: let `α ∈ OM` with `α ᾱ = 215⁴⁵`, and suppose that `5^(15 a_r)` divides `φ_r(α)` and
`43^(9 b_r)` divides `ψ_r(α)` for `r < 4`, where `a_r + a_(r+2) ≥ 3` and `b_r + b_(r+2) ≥ 5`.
With `π = pi a₀ a₁` and `ν = nu b₀ b₁`, every image of `x = α π̄ ν̄` at the eight primes above 5 and
43 is divisible by `5⁴⁵` or `43⁴⁵`, so `β = x / 215⁴⁵` lies in `OM` (`recover_row`, `bezout`), and
`β β̄ = γ` with `γ = gam i`. `noSol` says that no such `β` exists.
-/

namespace CyclicHadamard

namespace V3439

open OM Emb

theorem intCast_mul' (a b : Int) : ((a * b : Int) : OM) = (a : OM) * (b : OM) := by
  rw [intCast_mul]; ext <;> simp only [intCast_v0, intCast_v1, intCast_v2, intCast_v3] <;> grind

/-- If `p^m` divides `L A` and `p^n` divides `L B` with `m + n ≥ 45`, then `p⁴⁵` divides
`L (A B C)`. -/
theorem part {q : Int} {L : Emb} (hL : L.IsHom q) (p : Int) (hq : q = p ^ 45) (m n : Nat)
    (A B C : OM) (hA : p ^ m ∣ L.ev A) (hB : p ^ n ∣ L.ev B) (hmn : 45 ≤ m + n) :
    q ∣ L.ev (A * B * C) := by
  have h1 := ev_mul3 hL A B C
  have h2 : q ∣ L.ev A * L.ev B * L.ev C := by
    rw [hq]; exact dvd_mul_r (pow_dvd_mul p m n 45 _ _ hA hB hmn) _
  have : L.ev (A * B * C) = (L.ev (A * B * C) - L.ev A * L.ev B * L.ev C) +
      L.ev A * L.ev B * L.ev C := by grind
  rw [this]; exact Int.dvd_add h1 h2

theorem coprime_dvd (c : Int) (h5 : q5 ∣ c) (h43 : q43 ∣ c) : q5 * q43 ∣ c := by
  obtain ⟨k1, hk1⟩ := h5
  obtain ⟨k2, hk2⟩ := h43
  refine ⟨BU * k2 + BV * k1, ?_⟩
  have hb := bezout
  calc c = BU * q5 * c + BV * q43 * c := by rw [← Int.add_mul, hb, Int.one_mul]
    _ = BU * q5 * (q43 * k2) + BV * q43 * (q5 * k1) := by
      rw [show BU * q5 * c = BU * q5 * (q43 * k2) by rw [← hk2],
        show BV * q43 * c = BV * q43 * (q5 * k1) by rw [← hk1]]
    _ = q5 * q43 * (BU * k2 + BV * k1) := by grind

theorem q_ne : q5 * q43 * (q5 * q43) ≠ 0 := by unfold q5 q43; decide

/-- **The arithmetic of `M`.** -/
theorem om_contra (α : OM) (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (hαα : α * conj α = ((q5 * q43 : Int) : OM))
    (h50 : (5 : Int) ^ (15 * a0) ∣ (phi 0).ev α) (h51 : (5 : Int) ^ (15 * a1) ∣ (phi 1).ev α)
    (h52 : (5 : Int) ^ (15 * a2) ∣ (phi 2).ev α) (h53 : (5 : Int) ^ (15 * a3) ∣ (phi 3).ev α)
    (h430 : (43 : Int) ^ (9 * b0) ∣ (psi 0).ev α) (h431 : (43 : Int) ^ (9 * b1) ∣ (psi 1).ev α)
    (h432 : (43 : Int) ^ (9 * b2) ∣ (psi 2).ev α) (h433 : (43 : Int) ^ (9 * b3) ∣ (psi 3).ev α)
    (ha0 : a0 ≤ 3) (ha1 : a1 ≤ 3) (ha02 : 3 ≤ a0 + a2) (ha13 : 3 ≤ a1 + a3)
    (hb0 : b0 ≤ 5) (hb1 : b1 ≤ 5) (hb02 : 5 ≤ b0 + b2) (hb13 : 5 ≤ b1 + b3) : False := by
  have hπ := pi_norm a0 (by omega) a1 (by omega)
  have hν := nu_norm b0 (by omega) b1 (by omega)
  have hπv := pi_val a0 (by omega) a1 (by omega)
  have hνv := nu_val b0 (by omega) b1 (by omega)
  have hg := gidx_lt b0 (by omega) b1 (by omega)
  generalize pi a0 a1 = π at hπ hπv
  generalize nu b0 b1 = ν at hν hνv
  generalize gidx b0 b1 = g at hν hg
  -- the images at the primes above 5
  have p5 : ∀ r, r < 4 → (5 : Int) ^ epi a0 a1 r ∣ (phi r).ev (conj π) :=
    fun r hr => dvd_of_emod (hπv r hr)
  have d50 := part (phi_hom 0 (by decide)) 5 rfl _ _ α (conj π) (conj ν) h50 (p5 0 (by decide))
    (by simp only [epi, List.getD_cons_zero]; omega)
  have d51 := part (phi_hom 1 (by decide)) 5 rfl _ _ α (conj π) (conj ν) h51 (p5 1 (by decide))
    (by simp only [epi, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have d52 := part (phi_hom 2 (by decide)) 5 rfl _ _ α (conj π) (conj ν) h52 (p5 2 (by decide))
    (by simp only [epi, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have d53 := part (phi_hom 3 (by decide)) 5 rfl _ _ α (conj π) (conj ν) h53 (p5 3 (by decide))
    (by simp only [epi, List.getD_cons_succ, List.getD_cons_zero]; omega)
  -- the images at the primes above 43
  have p43 : ∀ r, r < 4 → (43 : Int) ^ enu b0 b1 r ∣ (psi r).ev (conj ν) :=
    fun r hr => dvd_of_emod (hνv r hr)
  have d430 := part (psi_hom 0 (by decide)) 43 rfl _ _ α (conj ν) (conj π) h430
    (p43 0 (by decide)) (by simp only [enu, List.getD_cons_zero]; omega)
  have d431 := part (psi_hom 1 (by decide)) 43 rfl _ _ α (conj ν) (conj π) h431
    (p43 1 (by decide)) (by simp only [enu, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have d432 := part (psi_hom 2 (by decide)) 43 rfl _ _ α (conj ν) (conj π) h432
    (p43 2 (by decide)) (by simp only [enu, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have d433 := part (psi_hom 3 (by decide)) 43 rfl _ _ α (conj ν) (conj π) h433
    (p43 3 (by decide)) (by simp only [enu, List.getD_cons_succ, List.getD_cons_zero]; omega)
  have hxx : α * conj ν * conj π = α * conj π * conj ν := by grind
  rw [hxx] at d430 d431 d432 d433
  generalize hx : α * conj π * conj ν = x at d50 d51 d52 d53 d430 d431 d432 d433
  -- every coordinate of `x` is divisible by `5⁴⁵` and by `43⁴⁵`
  have e0 := recover_row q5 _ _ _ _ w5_0 1 0 0 0 w5_0_inv.1 w5_0_inv.2.1 w5_0_inv.2.2.1
    w5_0_inv.2.2.2 x d50 d51 d52 d53
  have e1 := recover_row q5 _ _ _ _ w5_1 0 1 0 0 w5_1_inv.1 w5_1_inv.2.1 w5_1_inv.2.2.1
    w5_1_inv.2.2.2 x d50 d51 d52 d53
  have e2 := recover_row q5 _ _ _ _ w5_2 0 0 1 0 w5_2_inv.1 w5_2_inv.2.1 w5_2_inv.2.2.1
    w5_2_inv.2.2.2 x d50 d51 d52 d53
  have e3 := recover_row q5 _ _ _ _ w5_3 0 0 0 1 w5_3_inv.1 w5_3_inv.2.1 w5_3_inv.2.2.1
    w5_3_inv.2.2.2 x d50 d51 d52 d53
  have f0 := recover_row q43 _ _ _ _ w43_0 1 0 0 0 w43_0_inv.1 w43_0_inv.2.1 w43_0_inv.2.2.1
    w43_0_inv.2.2.2 x d430 d431 d432 d433
  have f1 := recover_row q43 _ _ _ _ w43_1 0 1 0 0 w43_1_inv.1 w43_1_inv.2.1 w43_1_inv.2.2.1
    w43_1_inv.2.2.2 x d430 d431 d432 d433
  have f2 := recover_row q43 _ _ _ _ w43_2 0 0 1 0 w43_2_inv.1 w43_2_inv.2.1 w43_2_inv.2.2.1
    w43_2_inv.2.2.2 x d430 d431 d432 d433
  have f3 := recover_row q43 _ _ _ _ w43_3 0 0 0 1 w43_3_inv.1 w43_3_inv.2.1 w43_3_inv.2.2.1
    w43_3_inv.2.2.2 x d430 d431 d432 d433
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] at e0 e1 e2 e3 f0 f1 f2 f3
  -- `β = x / 215⁴⁵`
  let β : OM := ⟨x.v0 / (q5 * q43), x.v1 / (q5 * q43), x.v2 / (q5 * q43), x.v3 / (q5 * q43)⟩
  have hxβ : ((q5 * q43 : Int) : OM) * β = x := by
    rw [intCast_mul]; ext
    · exact Int.mul_ediv_cancel' (coprime_dvd _ e0 f0)
    · exact Int.mul_ediv_cancel' (coprime_dvd _ e1 f1)
    · exact Int.mul_ediv_cancel' (coprime_dvd _ e2 f2)
    · exact Int.mul_ediv_cancel' (coprime_dvd _ e3 f3)
  have hβ : β * conj β = gam g := by
    apply intCast_mul_cancel _ q_ne
    rw [intCast_mul' (q5 * q43) (q5 * q43)]
    calc ((q5 * q43 : Int) : OM) * ((q5 * q43 : Int) : OM) * (β * conj β)
        = (((q5 * q43 : Int) : OM) * β) * conj (((q5 * q43 : Int) : OM) * β) := by
          rw [conj_mul, conj_intCast]; grind
      _ = x * conj x := by rw [hxβ]
      _ = (α * conj α) * (π * conj π) * (ν * conj ν) := by
          rw [← hx, conj_mul, conj_mul, conj_conj, conj_conj]; grind
      _ = ((q5 * q43 : Int) : OM) * (q5 : OM) * ((q43 : OM) * gam g) := by rw [hαα, hπ, hν]
      _ = ((q5 * q43 : Int) : OM) * ((q5 * q43 : Int) : OM) * gam g := by
          rw [intCast_mul' q5 q43]; grind
  exact noSol g hg β hβ

end V3439

end CyclicHadamard
