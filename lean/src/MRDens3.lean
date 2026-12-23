/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRDens2

/-! The few-body density of a highest state, final statement `dens`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

variable {n n' M : ℕ} {ψ : Pl}

theorem ip_g (φ ψ : Pl) (j : ℕ) (x : Pl) : ipP x ((LP ^ j) (ctr φ ψ)) = ipP φ (ctr ((ZP ^ j) x) ψ) := by
  rw [ip_Lp, ← ip_ctr, mul_comm, ip_ctr]

/-- **The few-body density of a highest state.** For a highest state `ψ` of `n + n'` particles there are finitely many highest `n`-body states
`φ_β` of degree `D_β ≤ M` such that for all `n`-body states `u, v` of degree `d` the average over the centre of mass is
`∑_m w_m ⟨u(∂) Z^m ψ, v(∂) Z^m ψ⟩ = (N/n) ∑_β (n^k k!)⁻¹ ⟨u, Z^k φ_β⟩ ⟨v, Z^k φ_β⟩` with `k = d - D_β`. -/
theorem dens (hn : 0 < n) (hN : ψ.IsHomogeneous (n + n')) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∃ (S : Finset (ℕ × (ℕ →₀ ℕ))) (φ : ℕ × (ℕ →₀ ℕ) → Pl) (D : ℕ × (ℕ →₀ ℕ) → ℕ),
      (∀ β ∈ S, (φ β).IsHomogeneous n ∧ WtP (φ β) (D β) ∧ LP (φ β) = 0 ∧ D β ≤ M) ∧
      ∀ (d : ℕ) (u v : Pl), u.IsHomogeneous n → v.IsHomogeneous n → WtP u d → WtP v d →
        HasSum (Rt (n + n') ψ u v) (((n + n' : ℕ) : ℝ) / n * ∑ β ∈ S, if D β ≤ d then
          wm n (d - D β) * (ipP u ((ZP ^ (d - D β)) (φ β)) * ipP v ((ZP ^ (d - D β)) (φ β))) else 0) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let S : Finset (ℕ × (ℕ →₀ ℕ)) := range (M + 1) ×ˢ monS n' M
  let g : ℕ × (ℕ →₀ ℕ) → Pl := fun β => ctr ((ZP ^ β.1) (monomial β.2 1)) ψ
  let D : ℕ × (ℕ →₀ ℕ) → ℕ := fun β => M - (Finsupp.weight (fun i : ℕ => i) β.2 + β.1)
  have hS : ∀ β ∈ S, β.2.degree = n' := fun β hβ => (mem_filter.1 (mem_product.1 hβ).2).2
  have hZw : ∀ β : ℕ × (ℕ →₀ ℕ), WtP ((ZP ^ β.1) (monomial β.2 (1 : ℝ))) (Finsupp.weight (fun i : ℕ => i) β.2 + β.1) := fun β =>
    wt_Zp (isWeightedHomogeneous_monomial _ _ _ rfl) _
  have hg : ∀ β ∈ S, (g β).IsHomogeneous n := fun β hβ =>
    ctr_wt (hom_Z (isHomogeneous_monomial 1 (hS β hβ)) β.1) (by rw [add_comm]; exact hN)
  have hgw : ∀ β, WtP (g β) (D β) := fun β => by
    rcases Nat.lt_or_ge M (Finsupp.weight (fun i : ℕ => i) β.2 + β.1) with h | h
    · have : g β = 0 := ctr_wt0 (hZw β) hM h
      rw [this]; exact isWeightedHomogeneous_zero _ _ _
    · refine ctr_wt (hZw β) ?_
      simp only [D]; rw [Nat.add_sub_cancel' h]; exact hM
  have ex : ∀ β, ∃ g0 : Pl, β ∈ S → g0.IsHomogeneous n ∧ WtP g0 (D β) ∧ LP g0 = 0 ∧ ∀ φ : Pl, φ.IsHomogeneous n → LP φ = 0 → ipP φ (g β) = ipP φ g0 :=
    fun β => by
      by_cases hβ : β ∈ S
      · obtain ⟨g0, h⟩ := top_comp hn (hg β hβ) (hgw β); exact ⟨g0, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hβ⟩
  choose g0 hg0 using ex
  let cf : ℕ × (ℕ →₀ ℕ) → ℝ := fun β => 1 / ((n : ℝ) ^ β.1 * β.1.factorial) * (1 / nrm β.2)
  have hcf : ∀ β, 0 ≤ cf β := fun β => mul_nonneg (by positivity) (one_div_nonneg.2 (nrm_pos _).le)
  let φ : ℕ × (ℕ →₀ ℕ) → Pl := fun β => √(cf β) • g0 β
  have hφ : ∀ β ∈ S, (φ β).IsHomogeneous n ∧ WtP (φ β) (D β) ∧ LP (φ β) = 0 ∧ D β ≤ M := fun β hβ =>
    ⟨wt_smul _ (hg0 β hβ).1, wt_smul _ (hg0 β hβ).2.1, by simp only [φ]; rw [map_smul, (hg0 β hβ).2.2.1, smul_zero], Nat.sub_le _ _⟩
  -- the value on highest vectors
  have val : ∀ (e e' : ℕ) (θ θ' : Pl), θ.IsHomogeneous n → θ'.IsHomogeneous n → WtP θ e → WtP θ' e' → LP θ = 0 → LP θ' = 0 →
      HasSum (Rt (n + n') ψ θ θ') (((n + n' : ℕ) : ℝ) / n * ∑ β ∈ S, ipP θ (φ β) * ipP θ' (φ β)) := by
    intro e e' θ θ' h1 h1' h2 h2' h3 h3'
    convert baseR hn hN hM h1 h1' h3 h3' using 2
    rw [sum_product]
    refine sum_congr rfl fun j hj => ?_
    have hy : ((LP ^ j) (ctr θ ψ)).IsHomogeneous n' := (mem_homogeneousSubmodule _ _).1 ((plane_osc n').hap j (homS (ctr_wt h1 hN)))
    have hw : ∃ e₁ ≤ M, WtP ((LP ^ j) (ctr θ ψ)) e₁ := by
      rcases Nat.lt_or_ge M e with h | h
      · exact ⟨0, Nat.zero_le _, by rw [ctr_wt0 h2 hM h, map_zero]; exact isWeightedHomogeneous_zero _ _ _⟩
      · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
        exact ⟨b - j, by omega, wt_Lp (ctr_wt h2 (by rw [← hb]; exact hM)) j⟩
    obtain ⟨e₁, he₁, hw⟩ := hw
    rw [ip_slices he₁ hy hw, mul_sum]
    refine sum_congr rfl fun α hα => ?_
    have hβ : (j, α) ∈ S := mem_product.2 ⟨hj, hα⟩
    have q : ∀ x : Pl, x.IsHomogeneous n → LP x = 0 → ipP x (φ (j, α)) = √(cf (j, α)) * ipP (monomial α 1) ((LP ^ j) (ctr x ψ)) := fun x hx hx0 => by
      rw [ip_g]; simp only [φ]; rw [map_smul, smul_eq_mul, ← (hg0 _ hβ).2.2.2 x hx hx0]
    rw [q θ h1 h3, q θ' h1' h3']
    have := Real.mul_self_sqrt (hcf (j, α))
    calc _ = (√(cf (j, α)) * √(cf (j, α))) * (ipP (monomial α 1) ((LP ^ j) (ctr θ ψ)) * ipP (monomial α 1) ((LP ^ j) (ctr θ' ψ))) := by ring
      _ = _ := by rw [this]; simp only [cf]; ring
  refine ⟨S, φ, D, hφ, fun d u v hu hv hud hvd => ?_⟩
  have dec : ∀ u : Pl, u.IsHomogeneous n → WtP u d → ∃ f : ℕ → Pl, (∀ k, (f k).IsHomogeneous n ∧ LP (f k) = 0 ∧ WtP (f k) (d - k)) ∧
      u = ∑ k ∈ range (d + 1), (ZP ^ k) (f k) := fun u hu hud => by
    obtain ⟨f, h1, h2⟩ := (plane_osc n).decompG hn' (G := fun i => weightedHomogeneousSubmodule ℝ (fun i : ℕ => i) i)
      (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_L ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
      (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_Z ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
      d (d + 1) le_rfl (homS hu) ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hud) (nilp hud)
    exact ⟨f, fun k => ⟨(mem_homogeneousSubmodule _ _).1 (h1 k).1, (h1 k).2.1, (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h1 k).2.2⟩, h2⟩
  obtain ⟨f, hf, hfu⟩ := dec u hu hud
  obtain ⟨f', hf', hfv⟩ := dec v hv hvd
  -- pairing with a tower over `φ β`
  have pair : ∀ (u : Pl) (f : ℕ → Pl), (∀ k, (f k).IsHomogeneous n ∧ LP (f k) = 0 ∧ WtP (f k) (d - k)) → u = ∑ k ∈ range (d + 1), (ZP ^ k) (f k) →
      ∀ β ∈ S, ipP u ((ZP ^ (d - D β)) (φ β)) = (n : ℝ) ^ (d - D β) * (d - D β).factorial * ipP (f (d - D β)) (φ β) := by
    intro u f hf hfu β hβ
    rw [hfu, map_sum, LinearMap.sum_apply, sum_eq_single (d - D β)]
    · rw [(plane_osc n).tower (homS (hf _).1) (homS (hφ β hβ).1) (hf _).2.1 (hφ β hβ).2.2.1, if_pos rfl]
    · intro k _ hk
      rw [(plane_osc n).tower (homS (hf _).1) (homS (hφ β hβ).1) (hf _).2.1 (hφ β hβ).2.2.1, if_neg hk]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  have main := hasSum_sum (s := range (d + 1)) fun k _ => hasSum_sum (s := range (d + 1)) fun l _ =>
    towR hn hN hM h0 l k (hf k).1 (hf' l).1 (hf k).2.1 (hf' l).2.1
      (val _ _ _ _ (hf k).1 (hf' l).1 (hf k).2.2 (hf' l).2.2 (hf k).2.1 (hf' l).2.1)
  convert main using 1
  · funext m
    rw [Rt, hfu, hfv, tw_sum, tw_sum, map_sum ipP, LinearMap.sum_apply, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, mul_sum]; rfl
  · have e1 : ∀ k ∈ range (d + 1), (∑ l ∈ range (d + 1), if k = l then (n : ℝ) ^ k * k.factorial *
        (((n + n' : ℕ) : ℝ) / n * ∑ β ∈ S, ipP (f k) (φ β) * ipP (f' l) (φ β)) else 0) =
        ((n + n' : ℕ) : ℝ) / n * ∑ β ∈ S, (n : ℝ) ^ k * k.factorial * (ipP (f k) (φ β) * ipP (f' k) (φ β)) := fun k hk => by
      rw [sum_ite_eq, if_pos hk, ← mul_sum]; ring
    rw [sum_congr rfl e1, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun β hβ => ?_
    have z : ∀ k, d - k ≠ D β → ipP (f k) (φ β) = 0 := fun k hk => ip_wt (hf k).2.2 (hφ β hβ).2.1 hk
    split_ifs with h
    · rw [pair u f hf hfu β hβ, pair v f' hf' hfv β hβ, sum_eq_single (d - D β)]
      · have : (n : ℝ) ^ (d - D β) * (d - D β).factorial ≠ 0 := by positivity
        rw [wm]; field_simp
      · intro k hk hk'
        rw [z k (by have := mem_range.1 hk; omega)]; ring
      · intro h'; exact absurd (mem_range.2 (by omega)) h'
    · exact (sum_eq_zero fun k _ => by rw [z k (by omega)]; ring).symm
end Cert
end MooreReadGap
