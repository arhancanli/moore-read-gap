/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRPts

/-! Thermal density bounds: the point `S` is averaged with a Gaussian weight. Only `∫ λ^q e^(-cλ) dλ = q!/c^(q+1)`
is used, and all resulting weights are rational. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial MeasureTheory Set

theorem gam_val {c : ℝ} (hc : 0 < c) (q : ℕ) : ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-(c * x)) = q.factorial / c ^ (q + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (q : ℝ) + 1) (r := c) (by positivity) hc
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : ((1 / c : ℝ) ^ ((q : ℝ) + 1)) = 1 / c ^ (q + 1) := by
    rw [show (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div, inv_pow, one_div]
  rw [e] at h
  rw [← mul_one_div, mul_comm, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]
theorem gam_int {c : ℝ} (hc : 0 < c) (q : ℕ) : IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-(c * x))) (Ioi 0) := by
  by_contra h
  have h1 := gam_val hc q
  rw [integral_undef h] at h1
  have : (0 : ℝ) < q.factorial / c ^ (q + 1) := by positivity
  linarith

/-- An inequality for every `λ ≥ 0` between polynomials with exponential weights gives the inequality between their Laplace transforms. -/
theorem laplace {c c₀ c₁ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (K : ℕ) (f g : ℕ → ℝ) (b : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → ∑ q ∈ range K, f q * (x ^ q * Real.exp (-(c * x))) ≤
      b * (x ^ 0 * Real.exp (-(c₀ * x))) + ∑ q ∈ range K, g q * (x ^ q * Real.exp (-(c₁ * x)))) :
    ∑ q ∈ range K, f q * (q.factorial / c ^ (q + 1)) ≤ b / c₀ + ∑ q ∈ range K, g q * (q.factorial / c₁ ^ (q + 1)) := by
  have i1 : ∀ q ∈ range K, IntegrableOn (fun x : ℝ => f q * (x ^ q * Real.exp (-(c * x)))) (Ioi 0) := fun q _ => (gam_int hc q).const_mul _
  have i2 : ∀ q ∈ range K, IntegrableOn (fun x : ℝ => g q * (x ^ q * Real.exp (-(c₁ * x)))) (Ioi 0) := fun q _ => (gam_int hc₁ q).const_mul _
  have i3 : IntegrableOn (fun x : ℝ => b * (x ^ 0 * Real.exp (-(c₀ * x)))) (Ioi 0) := (gam_int hc₀ 0).const_mul _
  have m := setIntegral_mono_on (integrable_finsetSum _ i1) (i3.add (integrable_finsetSum _ i2)) measurableSet_Ioi
    (fun x hx => h x (le_of_lt hx))
  rw [integral_finsetSum _ i1] at m
  have e2 : ∫ x in Ioi (0 : ℝ), ((fun x : ℝ => b * (x ^ 0 * Real.exp (-(c₀ * x)))) + fun x : ℝ => ∑ q ∈ range K, g q * (x ^ q * Real.exp (-(c₁ * x)))) x
      = b / c₀ + ∑ q ∈ range K, g q * (q.factorial / c₁ ^ (q + 1)) := by
    simp only [Pi.add_apply]
    rw [integral_add i3 (integrable_finsetSum _ i2), integral_finsetSum _ i2, integral_const_mul, gam_val hc₀]
    congr 1
    · simp [div_eq_mul_inv]
    · exact sum_congr rfl fun q _ => by rw [integral_const_mul, gam_val hc₁]
  rw [e2] at m
  refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) m
  rw [integral_const_mul, gam_val hc]

variable {y : Pl} {n e : ℕ}
/-- **One particle at a thermal point**: `c > 1`, weights `q!/c^(q+1)`. -/
theorem thermal_one (hh : y.IsHomogeneous n) (hy : WtP y e) {c : ℝ} (hc : 1 < c) :
    ∑ q ∈ range (e + 1), ipP (dP q y) (dP q y) * (q.factorial / c ^ (q + 1)) ≤
      2 * ipP y y / (c - 1) + ∑ q ∈ range (e + 1), 1 / 6 * ipP (D3 dP q y) (D3 dP q y) * (q.factorial / (c + 2) ^ (q + 1)) := by
  refine laplace (by linarith) (by linarith) (by linarith) _ _ _ _ fun x hx => ?_
  have h := mul_le_mul_of_nonneg_left (point_one hh hy (√x)) (Real.exp_pos (-((c - 1) * x))).le
  have p : ∀ q : ℕ, (√x ^ q) ^ 2 = x ^ q := fun q => by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  simp only [p, Real.sq_sqrt hx] at h
  have e1 : Real.exp (-(c * x)) = Real.exp (-((c - 1) * x)) * Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((c + 2) * x)) = Real.exp (-((c - 1) * x)) * Real.exp (-x) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, e3, pow_zero, one_mul]
  convert h using 1
  · rw [mul_sum, mul_sum]; exact sum_congr rfl fun q _ => by ring
  · rw [mul_add]; congr 1
    · ring
    · simp only [mul_sum]; exact sum_congr rfl fun q _ => by ring
/-- **Two particles at a thermal point**: `c > 2`. -/
theorem thermal_two (hh : y.IsHomogeneous n) (hy : WtP y e) {c : ℝ} (hc : 2 < c) :
    ∑ q ∈ range (e + 1), 1 / 2 * ipP (conv dP dP q y) (conv dP dP q y) * (q.factorial / c ^ (q + 1)) ≤
      ipP y y / (c - 2) + ∑ q ∈ range (e + 1), 1 / 3 * ipP (D3 dP q y) (D3 dP q y) * (q.factorial / (c + 1) ^ (q + 1)) := by
  refine laplace (by linarith) (by linarith) (by linarith) _ _ _ _ fun x hx => ?_
  have h := mul_le_mul_of_nonneg_left (point_two hh hy (√x)) (Real.exp_pos (-((c - 2) * x))).le
  have p : ∀ q : ℕ, (√x ^ q) ^ 2 = x ^ q := fun q => by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  simp only [p, Real.sq_sqrt hx] at h
  have e1 : Real.exp (-(c * x)) = Real.exp (-((c - 2) * x)) * Real.exp (-x) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e3 : Real.exp (-((c + 1) * x)) = Real.exp (-((c - 2) * x)) * Real.exp (-x) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e1, e3, pow_zero, one_mul]
  convert h using 1
  · simp only [mul_sum]; exact sum_congr rfl fun q _ => by ring
  · rw [mul_add]; congr 1
    · ring
    · simp only [mul_sum]; exact sum_congr rfl fun q _ => by ring
end Cert
end MooreReadGap
