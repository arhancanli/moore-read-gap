/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRPlane
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

/-! Computations with the operators of `MRPlane`, from their definitions only. -/
namespace Sanity
open MooreReadGap MooreReadGap.Cert Finset MvPolynomial

theorem pX (i j : ℕ) : dP i (X j : Pl) = if i = j then 1 else 0 := by
  show pderiv i (X j : Pl) = _
  by_cases h : i = j
  · subst h; simp
  · rw [pderiv_X_of_ne (Ne.symm h)]; simp [h]
theorem pC (i : ℕ) (r : ℝ) : dP i (C r : Pl) = 0 := by show pderiv i (C r : Pl) = _; simp
theorem p1 (i : ℕ) : dP i (1 : Pl) = 0 := by show pderiv i (1 : Pl) = _; simp
theorem pM (i : ℕ) (a b : Pl) : dP i (a * b) = dP i a * b + a * dP i b := by
  show pderiv i (a * b) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]; rfl
theorem cX (i : ℕ) (a : Pl) : cs i a = C (1 / (i.factorial : ℝ)) * (X i * a) := by
  simp [cs, cP, smul_eq_C_mul]
theorem TPx (q : ℕ) (y : Pl) : TP q y = C (q.factorial : ℝ) * ∑ i ∈ range (q + 1), ∑ j ∈ range (q - i + 1), dP i (dP j (dP (q - i - j) y)) := by
  simp only [TP, D3, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum, smul_eq_C_mul]
theorem TPdx (q : ℕ) (y : Pl) : TPd q y = C (q.factorial : ℝ) * ∑ i ∈ range (q + 1), ∑ j ∈ range (q - i + 1),
    C (1 / (i.factorial : ℝ)) * (X i * (C (1 / (j.factorial : ℝ)) * (X j * (C (1 / ((q - i - j).factorial : ℝ)) * (X (q - i - j) * y))))) := by
  simp only [TPd, D3, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sum, smul_eq_C_mul, cX]

/-- Moore-Read state of four bosons, `Pf(1/(z_i - z_j)) ∏ (z_i - z_j)` in the variables of `Pl`, up to a factor. -/
noncomputable def mr4 : Pl := (X 0 * X 2 - X 1 * X 1) * (X 0 * X 2 - X 1 * X 1)
/-- Highest state of four bosons of degree 3. -/
noncomputable def u43 : Pl := X 3 * X 0 * X 0 * X 0 - C 3 * (X 2 * X 1 * X 0 * X 0) + C 2 * (X 1 * X 1 * X 1 * X 0)

/-- `T_q` of the Moore-Read state is 0. -/
theorem mr4_T (q : ℕ) (hq : q ≤ 4) : TP q mr4 = 0 := by
  interval_cases q <;> rw [TPx] <;> refine MvPolynomial.funext fun x => ?_ <;> simp [sum_range_succ, mr4, pM, pX, p1, Nat.factorial] <;> ring
theorem u43_T0 : TP 0 u43 = C 6 * X 3 := by
  rw [TPx]; refine MvPolynomial.funext fun x => ?_; simp [sum_range_succ, u43, pM, pX, p1, pC, Nat.factorial]; ring
theorem u43_T1 : TP 1 u43 = C (-18) * X 2 := by
  rw [TPx]; refine MvPolynomial.funext fun x => ?_; simp [sum_range_succ, u43, pM, pX, p1, pC, Nat.factorial]; ring
theorem u43_T2 : TP 2 u43 = C 36 * X 1 := by
  rw [TPx]; refine MvPolynomial.funext fun x => ?_; simp [sum_range_succ, u43, pM, pX, p1, pC, Nat.factorial]; ring
theorem u43_T3 : TP 3 u43 = C (-36) * X 0 := by
  rw [TPx]; refine MvPolynomial.funext fun x => ?_; simp [sum_range_succ, u43, pM, pX, p1, pC, Nat.factorial]; ring
end Sanity
