/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRHigh

/-! **The uniform gap in the plane**: `H² ≥ H/25` for every number of particles.
`H = ∑_p T_p† T_p` is the three-body contact Hamiltonian of bosons in the lowest Landau level of the plane, with energy 1 for a contact triple;
`HK M` is `H` on states of degree at most `M` in the positions, `Hq M ψ = ⟨ψ|H ψ⟩`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-! ### All states -/
theorem few_zero {N : ℕ} (h : N < 3) {ψ : Pl} (hN : ψ.IsHomogeneous N) (M : ℕ) : HK M ψ = 0 := by
  rw [HK_ap]
  refine sum_eq_zero fun q _ => ?_
  rw [← lad3.c, ctr_wt0 (w := 1) (lad3.h q) hN h, mul_zero, smul_zero]
/-- **The uniform gap of the bosonic Moore-Read parent Hamiltonian in the plane.** For every number `N` of particles and every state `ψ` of degree `M`:
`⟨ψ|H²|ψ⟩ ≥ (1/25) ⟨ψ|H|ψ⟩`. -/
theorem plane_gap (N : ℕ) {M : ℕ} {ψ : Pl} (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) : 1 / 25 * ipP ψ (HK M ψ) ≤ ipP (HK M ψ) (HK M ψ) := by
  rcases Nat.lt_or_ge N 3 with h | h
  · rw [few_zero h hN]; simp
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨f, h1, h2⟩ := (plane_osc (3 + n')).decompG n0 (G := fun i => weightedHomogeneousSubmodule ℝ (fun i : ℕ => i) i)
    (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_L ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
    (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_Z ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
    M (M + 1) le_rfl (homS hN) ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hM) (nilp hM)
  have g1 : ∀ k, (f k).IsHomogeneous (3 + n') ∧ LP (f k) = 0 ∧ WtP (f k) (M - k) := fun k =>
    ⟨(mem_homogeneousSubmodule _ _).1 (h1 k).1, (h1 k).2.1, (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h1 k).2.2⟩
  have g2 : ∀ k, (HK (M - k) (f k)).IsHomogeneous (3 + n') ∧ LP (HK (M - k) (f k)) = 0 := fun k =>
    ⟨HK_hom (g1 k).1 _, by rw [← HK_L (g1 k).2.2 le_rfl, (g1 k).2.1, map_zero]⟩
  have e1 : HK M ψ = ∑ k ∈ range (M + 1), (ZP ^ k) (HK (M - k) (f k)) := by
    conv_lhs => rw [h2, map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [HK_Zp (g1 k).2.2, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  have t : ∀ a b : ℕ → Pl, (∀ k, (a k).IsHomogeneous (3 + n') ∧ LP (a k) = 0) → (∀ k, (b k).IsHomogeneous (3 + n') ∧ LP (b k) = 0) →
      ipP (∑ k ∈ range (M + 1), (ZP ^ k) (a k)) (∑ k ∈ range (M + 1), (ZP ^ k) (b k)) =
        ∑ k ∈ range (M + 1), ((3 + n' : ℕ) : ℝ) ^ k * k.factorial * ipP (a k) (b k) := fun a b ha hb => by
    rw [map_sum ipP, LinearMap.sum_apply]
    refine sum_congr rfl fun k hk => ?_
    rw [map_sum, sum_eq_single k]
    · rw [(plane_osc (3 + n')).tower (homS (ha k).1) (homS (hb k).1) (ha k).2 (hb k).2, ite_eq_left rfl]
    · intro l _ hl
      rw [(plane_osc (3 + n')).tower (homS (ha k).1) (homS (hb l).1) (ha k).2 (hb l).2, ite_eq_right (Ne.symm hl)]
    · intro q; exact absurd hk q
  have e2 : ipP ψ (HK M ψ) = ∑ k ∈ range (M + 1), ((3 + n' : ℕ) : ℝ) ^ k * k.factorial * ipP (f k) (HK (M - k) (f k)) := by
    rw [e1]; conv_lhs => rw [h2]
    exact t f _ (fun k => ⟨(g1 k).1, (g1 k).2.1⟩) g2
  rw [e2, e1, t _ _ g2 g2, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have := gap_high h (g1 k).1 (g1 k).2.2 (g1 k).2.1
  rw [← HK_Hq] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ ((3 + n' : ℕ) : ℝ) ^ k * k.factorial)
  exact (le_of_eq (by ring)).trans this

/-- **No eigenvalue in `(0, 1/25)`**, for any number of particles. -/
theorem plane_no_eigenvalue (N : ℕ) {M : ℕ} {ψ : Pl} (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (hψ : ψ ≠ 0) {E : ℝ} (hE : HK M ψ = E • ψ) : E = 0 ∨ 1 / 25 ≤ E := by
  have p : 0 < ipP ψ ψ := by
    refine lt_of_le_of_ne (ip_nonneg _) fun q => hψ ?_
    rw [ip_self] at q
    have := (sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (sq_nonneg _) (nrm_pos m).le).1 q.symm
    by_contra hc
    obtain ⟨m, hm⟩ : ψ.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun z => hc (MvPolynomial.support_eq_empty.1 z)
    have h1 := this m hm
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (mem_support_iff.1 hm) ((pow_eq_zero_iff two_ne_zero).1 h2)
    · exact (nrm_pos m).ne' h2
  have h1 := plane_gap N hN hM
  have h2 : 0 ≤ ipP ψ (HK M ψ) := by rw [HK_Hq]; exact Hq_nonneg _ _
  rw [hE] at h1 h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2
  have h3 : 0 ≤ E := (mul_nonneg_iff_of_pos_right p).1 h2
  rcases h3.eq_or_lt with h4 | h4
  · exact Or.inl h4.symm
  · right
    have h5 : 1 / 25 * (E * ipP ψ ψ) ≤ E * (E * ipP ψ ψ) := by first | exact h1 | linarith
    exact le_of_mul_le_mul_right h5 (mul_pos h4 p)
end Cert
end MooreReadGap
#print axioms MooreReadGap.Cert.plane_gap
#print axioms MooreReadGap.Cert.plane_no_eigenvalue
