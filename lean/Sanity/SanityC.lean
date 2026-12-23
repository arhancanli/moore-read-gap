/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRFinal
import SanityB

/-! `plane_gap` for **every** polynomial state, not only for states with one particle number and one degree, and for complex states `u + i v`.
So the restriction to homogeneous states in `plane_gap` loses nothing. -/
namespace Sanity
open MooreReadGap MooreReadGap.Cert Finset MvPolynomial

/-- Particle number and degree of a monomial. -/
noncomputable def ty (m : ℕ →₀ ℕ) : ℕ × ℕ := (Finsupp.weight 1 m, Finsupp.weight (fun i : ℕ => i) m)
/-- The part of `ψ` with `a.1` particles and degree `a.2`. -/
noncomputable def pt (ψ : Pl) (a : ℕ × ℕ) : Pl := ∑ m ∈ ψ.support with ty m = a, monomial m (ψ.coeff m)
theorem pt_hom (ψ : Pl) (a : ℕ × ℕ) : (pt ψ a).IsHomogeneous a.1 := by
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← (mem_filter.1 hm).2]; rfl
theorem pt_wt (ψ : Pl) (a : ℕ × ℕ) : WtP (pt ψ a) a.2 := by
  refine IsWeightedHomogeneous.sum _ _ _ fun m hm => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← (mem_filter.1 hm).2]; rfl
theorem pt_sum (ψ : Pl) : ψ = ∑ a ∈ ψ.support.image ty, pt ψ a := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff ψ]
  exact (sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem ty hm) _).symm
theorem HK_type {N : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous N) (K : ℕ) : (HK K ψ).IsHomogeneous N := by
  rcases Nat.lt_or_ge N 3 with h3 | h3
  · rw [few_zero h3 h]; exact isHomogeneous_zero _ _ _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h3; exact HK_hom h K
theorem diag {s : Finset (ℕ × ℕ)} {f g : ℕ × ℕ → Pl} (hf : ∀ a, (f a).IsHomogeneous a.1 ∧ WtP (f a) a.2) (hg : ∀ a, (g a).IsHomogeneous a.1 ∧ WtP (g a) a.2) :
    ipP (∑ a ∈ s, f a) (∑ a ∈ s, g a) = ∑ a ∈ s, ipP (f a) (g a) := by
  rw [map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_eq_single a (fun b _ hb => ?_) fun h => absurd ha h
  by_cases h1 : b.1 = a.1
  · exact ip_wt (hf b).2 (hg a).2 fun h2 => hb (Prod.ext h1 h2)
  · exact ip_wt (hf b).1 (hg a).1 h1
theorem HK_split (ψ : Pl) (K : ℕ) (hK : ∀ m ∈ ψ.support, Finsupp.weight (fun i : ℕ => i) m ≤ K) :
    HK K ψ = ∑ a ∈ ψ.support.image ty, HK a.2 (pt ψ a) := by
  have h : HK K ψ = HK K (∑ a ∈ ψ.support.image ty, pt ψ a) := congrArg _ (pt_sum ψ)
  rw [h, map_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
  exact HK_ext (pt_wt ψ _) (hK m hm)
/-- **The gap inequality for every finite superposition**, `K` any bound of the degrees in `ψ`. -/
theorem gap_all (ψ : Pl) (K : ℕ) (hK : ∀ m ∈ ψ.support, Finsupp.weight (fun i : ℕ => i) m ≤ K) : 1 / 25 * ipP ψ (HK K ψ) ≤ ipP (HK K ψ) (HK K ψ) := by
  have t : ∀ a : ℕ × ℕ, (pt ψ a).IsHomogeneous a.1 ∧ WtP (pt ψ a) a.2 := fun a => ⟨pt_hom ψ a, pt_wt ψ a⟩
  have t' : ∀ a : ℕ × ℕ, (HK a.2 (pt ψ a)).IsHomogeneous a.1 ∧ WtP (HK a.2 (pt ψ a)) a.2 := fun a => ⟨HK_type (pt_hom ψ a) a.2, HK_wt (pt_wt ψ a) a.2⟩
  have d1 : ipP ψ (HK K ψ) = ∑ a ∈ ψ.support.image ty, ipP (pt ψ a) (HK a.2 (pt ψ a)) := by
    have d := diag (s := ψ.support.image ty) (f := fun a => pt ψ a) (g := fun a => HK a.2 (pt ψ a)) t t'
    beta_reduce at d
    rwa [← HK_split ψ K hK, ← pt_sum ψ] at d
  have d2 : ipP (HK K ψ) (HK K ψ) = ∑ a ∈ ψ.support.image ty, ipP (HK a.2 (pt ψ a)) (HK a.2 (pt ψ a)) := by
    have d := diag (s := ψ.support.image ty) (f := fun a => HK a.2 (pt ψ a)) (g := fun a => HK a.2 (pt ψ a)) t' t'
    beta_reduce at d
    rwa [← HK_split ψ K hK] at d
  rw [d1, d2, mul_sum]
  exact sum_le_sum fun a _ => plane_gap a.1 (pt_hom ψ a) (pt_wt ψ a)
/-- Complex states `ψ = u + i v`: `⟨ψ|H|ψ⟩ = ⟨u|H u⟩ + ⟨v|H v⟩` (the imaginary part `⟨u|H v⟩ - ⟨v|H u⟩` is 0), the same for `H²`, and the inequality. -/
theorem gap_complex (u v : Pl) (K : ℕ) (hu : ∀ m ∈ u.support, Finsupp.weight (fun i : ℕ => i) m ≤ K) (hv : ∀ m ∈ v.support, Finsupp.weight (fun i : ℕ => i) m ≤ K) :
    ipP u (HK K v) - ipP v (HK K u) = 0 ∧ ipP (HK K u) (HK K v) - ipP (HK K v) (HK K u) = 0 ∧
    1 / 25 * (ipP u (HK K u) + ipP v (HK K v)) ≤ ipP (HK K u) (HK K u) + ipP (HK K v) (HK K v) :=
  ⟨sub_eq_zero.2 (HK_symm K u v), sub_eq_zero.2 (ipP_comm _ _), by linarith [gap_all u K hu, gap_all v K hv]⟩
/-- The best constant for all `N` lies between 1/25 and 8/9. -/
theorem best_constant {c : ℝ} (h : ∀ (N M : ℕ) (ψ : Pl), ψ.IsHomogeneous N → WtP ψ M → c * ipP ψ (HK M ψ) ≤ ipP (HK M ψ) (HK M ψ)) : c ≤ 8 / 9 :=
  not_lt.1 fun hc => gap_above_eight_ninths_false hc h
end Sanity
