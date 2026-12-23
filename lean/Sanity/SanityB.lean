/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRHsq
import SanityA

/-! Sanity statements on `HK` and `ipP`, as used in `plane_gap`: the theorem is neither empty nor trivial. The theorem itself is not imported here. -/
namespace Sanity
open MooreReadGap MooreReadGap.Cert Finset MvPolynomial

noncomputable def x3 : Pl := X 0 * X 0 * X 0
theorem x3_hom : x3.IsHomogeneous 3 := by
  have h := ((isHomogeneous_X ℝ 0).mul (isHomogeneous_X ℝ 0)).mul (isHomogeneous_X ℝ (0 : ℕ)); exact h
theorem x3_wt : WtP x3 0 := by
  have h := isWeightedHomogeneous_X ℝ (fun i : ℕ => i) 0; exact (h.mul h).mul h
theorem x3_T0 : TP 0 x3 = C 6 := by
  rw [TPx]; refine MvPolynomial.funext fun x => ?_; simp [sum_range_succ, x3, pM, pX, p1, Nat.factorial]; norm_num
/-- Three bosons in one point (`z^0` each): eigenvalue 1. -/
theorem HK_x3 : HK 0 x3 = x3 := by
  rw [HK_ap, zero_add, sum_range_one, x3_T0]; refine MvPolynomial.funext fun x => ?_
  simp [sum_range_succ, TPdx, cw, smul_eq_C_mul, x3, Nat.factorial]; try ring
theorem x3_norm : ipP x3 x3 = 6 := by
  have h := HK_ip 0 x3 x3
  rw [HK_x3, zero_add, sum_range_one, x3_T0] at h
  rw [h, show (C 6 : Pl) = (6 : ℝ) • 1 by rw [smul_eq_C_mul, mul_one]]
  norm_num [cw, one_one]
/-- The inequality of `plane_gap` with a constant `c > 1` is false. -/
theorem gap_above_one_false {c : ℝ} (hc : 1 < c) :
    ¬ ∀ (N M : ℕ) (ψ : Pl), ψ.IsHomogeneous N → WtP ψ M → c * ipP ψ (HK M ψ) ≤ ipP (HK M ψ) (HK M ψ) := fun h => by
  have := h 3 0 x3 x3_hom x3_wt
  rw [HK_x3, x3_norm] at this; linarith
/-- The Moore-Read state of four bosons has energy zero. -/
theorem HK_mr4 : HK 4 mr4 = 0 := by
  rw [HK_ap]; exact sum_eq_zero fun q hq => by rw [mr4_T q (Nat.lt_succ_iff.1 (mem_range.1 hq)), mul_zero, smul_zero]
theorem mr4_ne : mr4 ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval fun i : ℕ => if i = 1 then (1 : ℝ) else 0) h
  simp [mr4] at this
/-- Four bosons, degree 3: eigenvalue 8/9. -/
theorem HK_u43 : HK 3 u43 = (8 / 9 : ℝ) • u43 := by
  rw [HK_ap, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, u43_T0, u43_T1, u43_T2, u43_T3]; refine MvPolynomial.funext fun x => ?_
  simp [sum_range_succ, TPdx, cw, smul_eq_C_mul, u43, Nat.factorial]; ring
theorem u43_hom : u43.IsHomogeneous 4 := by
  have a := fun i : ℕ => isHomogeneous_X ℝ i
  have c := fun r : ℝ => isHomogeneous_C ℕ r
  exact ((((a 3).mul (a 0)).mul (a 0)).mul (a 0)).sub (by simpa using (c 3).mul ((((a 2).mul (a 1)).mul (a 0)).mul (a 0))) |>.add
    (by simpa using (c 2).mul ((((a 1).mul (a 1)).mul (a 1)).mul (a 0)))
theorem u43_wt : WtP u43 3 := by
  have a := fun i : ℕ => isWeightedHomogeneous_X ℝ (fun i : ℕ => i) i
  have c := fun r : ℝ => isWeightedHomogeneous_C (fun i : ℕ => i) r
  have h1 := (((a 3).mul (a 0)).mul (a 0)).mul (a 0)
  have h2 := (c 3).mul ((((a 2).mul (a 1)).mul (a 0)).mul (a 0))
  have h3 := (c 2).mul ((((a 1).mul (a 1)).mul (a 1)).mul (a 0))
  have S := weightedHomogeneousSubmodule ℝ (fun i : ℕ => i) 3
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.add_mem _ (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)) ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h3))
theorem u43_pos : 0 < ipP u43 u43 := by
  refine lt_of_le_of_ne (ip_nonneg _) fun q => ?_
  have h := HK_ip 3 u43 u43
  rw [HK_u43, map_smul, ← q] at h
  have h0 : (0 : ℝ) < ∑ q ∈ range (3 + 1), cw 3 6 q * ipP (TP q u43) (TP q u43) := by
    refine sum_pos' (fun q _ => mul_nonneg (cw_nonneg 3 (by norm_num) q) (ip_nonneg _)) ⟨3, by simp, ?_⟩
    rw [u43_T3, show (C (-36) * X 0 : Pl) = (-36 : ℝ) • (X 0 * 1) by rw [smul_eq_C_mul, mul_one], map_smul, map_smul, LinearMap.smul_apply, ipP_X]
    rw [show aP 0 (X 0 * 1 : Pl) = 1 by simp [aP, pX], one_one]
    norm_num [cw, Nat.factorial]
  simp at h; linarith
/-- The inequality of `plane_gap` with a constant `c > 8/9` is false (four bosons, degree 3). -/
theorem gap_above_eight_ninths_false {c : ℝ} (hc : 8 / 9 < c) :
    ¬ ∀ (N M : ℕ) (ψ : Pl), ψ.IsHomogeneous N → WtP ψ M → c * ipP ψ (HK M ψ) ≤ ipP (HK M ψ) (HK M ψ) := fun h => by
  have := h 4 3 u43 u43_hom u43_wt
  rw [HK_u43] at this
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  nlinarith [u43_pos, mul_pos (sub_pos.2 hc) u43_pos]
end Sanity
