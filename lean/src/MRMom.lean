/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRThree

/-! Thermal moments: `core_two`, `core_three` at the point `t`, then the Gaussian average over the point. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

variable {y : Pl} {n e : ℕ}

theorem ag_low (f : ℕ → ℝ) (hy : WtP y e) : Ag f (e + 2) y = ∑ q ∈ range (e + 1), f q • dP q y := by
  rw [Ag, sum_range_succ, LinearMap.add_apply, LinearMap.smul_apply, dP_big hy (by omega : e < e + 1), smul_zero, add_zero, LinearMap.sum_apply]
  rfl
theorem ag_ip (f g : ℕ → ℝ) {u u' : Pl} (hu : WtP u e) (hu' : WtP u' e) :
    ipP (Ag f (e + 2) u) (Ag g (e + 2) u') = ∑ q ∈ range (e + 1), f q * g q * ipP (dP q u) (dP q u') := by
  rw [ag_low f hu, ag_low g hu']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_eq_single q]
  · ring
  · intro p hp hpq
    have h1 := mem_range.1 hq; have h2 := mem_range.1 hp
    rw [ip_wt (wt_d hu _) (wt_d hu' _) (by omega)]; ring
  · intro h; exact absurd hq h
theorem wt_cs {w : Pl} {d : ℕ} (hw : WtP w d) (i : ℕ) : WtP (cs i w) (i + d) := by
  rw [cs, LinearMap.smul_apply]; exact wt_smul _ ((wt_X i).mul hw)
theorem wt_vg (r : ℕ → ℝ) (K : ℕ) (hy : WtP y e) : WtP (Vg r K y) e := by
  rw [Vg, LinearMap.sum_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply]
  refine wt_smul _ ?_
  rcases Nat.lt_or_ge e i with h | h
  · rw [dP_big hy h, map_zero]; exact isWeightedHomogeneous_zero _ _ _
  · have := wt_cs (wt_d hy i) i
    rwa [Nat.add_sub_cancel' h] at this
theorem ip_vg' (r : ℕ → ℝ) (x : Pl) (hy : WtP y e) : ipP x (Vg r (e + 2) y) = ∑ q ∈ range (e + 1), r q * ipP (dP q x) (dP q y) := by
  rw [ip_vg, sum_range_succ, dP_big hy (by omega : e < e + 1), map_zero, mul_zero, add_zero]

/-- The annihilator at the point `t`, normalised, and its first three powers on `y`. -/
theorem point_ex (hh : y.IsHomogeneous n) (hy : WtP y e) (t : ℝ) : ∃ f : ℕ → ℝ, ∑ i ∈ range (e + 2), f i * f i / i.factorial = 1 ∧
    (∀ q ∈ range (e + 1), f q * f q = Real.exp (-t ^ 2) * (t ^ q) ^ 2) ∧
    (∀ α : ℕ → ℝ, (∀ k : ℕ, 0 ≤ ∑ j ∈ range 4, α j * (k.descFactorial j : ℝ)) →
      0 ≤ ∑ j ∈ range 4, α j * ipP ((Ag f (e + 2) ^ j) y) ((Ag f (e + 2) ^ j) y)) ∧
    ipP (Ag f (e + 2) (Ag f (e + 2) (Ag f (e + 2) y))) (Ag f (e + 2) (Ag f (e + 2) (Ag f (e + 2) y))) =
      Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y) := by
  set κ : ℝ := √(Real.exp (-t ^ 2)) with hκ
  have k2 : κ ^ 2 = Real.exp (-t ^ 2) := Real.sq_sqrt (Real.exp_pos _).le
  set σ : ℝ := κ ^ 2 * ∑ j ∈ range (e + 1), (t ^ j) ^ 2 / j.factorial with hσ
  have s1 : σ ≤ 1 := by
    have h1 : ∑ j ∈ range (e + 1), (t ^ j) ^ 2 / (j.factorial : ℝ) ≤ Real.exp (t ^ 2) := by
      have := Real.sum_le_exp_of_nonneg (sq_nonneg t) (e + 1)
      refine le_trans (le_of_eq (sum_congr rfl fun j _ => by ring)) this
    rw [hσ, k2]
    calc _ ≤ Real.exp (-t ^ 2) * Real.exp (t ^ 2) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  set ρ : ℝ := √((1 - σ) * (e + 1).factorial) with hρ
  have r2 : ρ ^ 2 = (1 - σ) * (e + 1).factorial := Real.sq_sqrt (mul_nonneg (by linarith) (by positivity))
  have hn : κ ^ 2 * ∑ j ∈ range (e + 1), (t ^ j) ^ 2 / j.factorial + ρ ^ 2 / (e + 1).factorial = 1 := by
    rw [r2, ← hσ, mul_div_assoc, div_self (by positivity)]; ring
  have hO := point_osc κ t ρ e hn
  set f : ℕ → ℝ := fun i => if i ≤ e then κ * t ^ i else ρ with hf
  have f1 : ∀ i ∈ range (e + 1), f i = κ * t ^ i := fun i hi => ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have f2 : f (e + 1) = ρ := ite_eq_right (by omega)
  have hA : Ap κ t ρ e = Ag f (e + 2) := by
    rw [Ag, sum_range_succ, Ap, f2]
    congr 1
    exact sum_congr rfl fun i hi => by rw [f1 i hi]
  have a1 : Ap κ t ρ e y = ∑ q ∈ range (e + 1), (κ * t ^ q) • dP q y := by
    simp only [Ap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [dP_big hy (by omega : e < e + 1), smul_zero, add_zero]
  have a2 : Ap κ t ρ e (Ap κ t ρ e y) = ∑ q ∈ range (e + 1), (κ * κ * t ^ q) • conv dP dP q y := by
    rw [a1, Ap_comp κ t ρ e low_d le_rfl hy κ]
  have a3 : Ap κ t ρ e (Ap κ t ρ e (Ap κ t ρ e y)) = ∑ q ∈ range (e + 1), (κ * (κ * κ) * t ^ q) • D3 dP q y := by
    rw [a2, Ap_comp κ t ρ e (low_conv low_d low_d) le_rfl hy (κ * κ)]; rfl
  refine ⟨f, ?_, fun q hq => ?_, fun α hα => ?_, ?_⟩
  · rw [sum_range_succ, f2, ← hn, mul_sum]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [f1 i hi]; ring
    · ring
  · rw [f1 q hq, ← k2]; ring
  · have h := hO.poly α hα (x := y) trivial (Ap_nil κ t ρ e n hh)
    rwa [hA] at h
  · rw [← hA, a3, norm_comp (F := D3 dP) (low_conv low_d (low_conv low_d low_d)) hy, ← k2, mul_sum]
    exact sum_congr rfl fun q _ => by ring

section Point
variable (hh : y.IsHomogeneous n) (hy : WtP y e) (t : ℝ) {r : ℕ → ℝ}
include hh hy
theorem point_two' : Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (2 * ipP (dP q y) (dP q (Vg r (e + 2) y))) ≤
    (4 * ipP y y + ipP (Vg r (e + 2) y) (Vg r (e + 2) y)) + Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (5 / 6 * ipP (D3 dP q y) (D3 dP q y)) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := point_ex hh hy t
  have h5 := core_two (r := r) h1 y
  have h6 := h3 (fun j => if j = 0 then 4 else if j = 1 then -1 else if j = 2 then -1 else 5 / 6) (fun k => by
    rcases k with _ | _ | _ | k
    · norm_num [sum_range_succ, Nat.descFactorial]
    · norm_num [sum_range_succ, Nat.descFactorial]
    · norm_num [sum_range_succ, Nat.descFactorial]
    · simp [sum_range_succ, Nat.descFactorial] <;> (try push_cast) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 2, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3])
  have p2 : (Ag f (e + 2) ^ 2) y = Ag f (e + 2) (Ag f (e + 2) y) := by rw [pow_two]; rfl
  have p3 : (Ag f (e + 2) ^ 3) y = Ag f (e + 2) (Ag f (e + 2) (Ag f (e + 2) y)) := by rw [pow_succ, pow_two]; rfl
  simp only [sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_succ (n := 0), range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Module.End.one_apply, p2, p3, h4] at h6
  norm_num at h6
  rw [ag_ip f f hy (wt_vg r _ hy)] at h5
  have e1 : Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (2 * ipP (dP q y) (dP q (Vg r (e + 2) y))) =
      2 * ∑ q ∈ range (e + 1), f q * f q * ipP (dP q y) (dP q (Vg r (e + 2) y)) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun q hq => by rw [h2 q hq]; ring
  have e2 : ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (5 / 6 * ipP (D3 dP q y) (D3 dP q y)) = 5 / 6 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e1, e2]; linarith
theorem point_three' (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i / i.factorial ≤ 1) :
    Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 *
      (4 * ipP (dP q y) (dP q (Vg r (e + 2) (Vg r (e + 2) y))) - ipP (dP q (Vg r (e + 2) y)) (dP q (Vg r (e + 2) y))) ≤
    (12 * ipP y y + 2 * ipP (Vg r (e + 2) y) (Vg r (e + 2) (Vg r (e + 2) y))) +
      Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (7 / 2 * ipP (D3 dP q y) (D3 dP q y)) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := point_ex hh hy t
  have h5 := core_three h1 hr hr1 y
  have h6 := h3 (fun j => if j = 0 then 12 else if j = 1 then -3 else if j = 2 then -3 else 5 / 2) (fun k => by
    rcases k with _ | _ | _ | k
    · norm_num [sum_range_succ, Nat.descFactorial]
    · norm_num [sum_range_succ, Nat.descFactorial]
    · norm_num [sum_range_succ, Nat.descFactorial]
    · simp [sum_range_succ, Nat.descFactorial] <;> (try push_cast) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 2, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3])
  have p2 : (Ag f (e + 2) ^ 2) y = Ag f (e + 2) (Ag f (e + 2) y) := by rw [pow_two]; rfl
  have p3 : (Ag f (e + 2) ^ 3) y = Ag f (e + 2) (Ag f (e + 2) (Ag f (e + 2) y)) := by rw [pow_succ, pow_two]; rfl
  simp only [sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_succ (n := 0), range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Module.End.one_apply, p2, p3, h4] at h6
  norm_num at h6
  rw [h4, ag_ip f f hy (wt_vg r _ (wt_vg r _ hy)), ag_ip f f (wt_vg r _ hy) (wt_vg r _ hy), ag_ip f (fun i => f i * r i / i.factorial) hy hy] at h5
  have h7 : 0 ≤ ∑ q ∈ range (e + 1), f q * (f q * r q / q.factorial) * ipP (dP q y) (dP q y) := sum_nonneg fun q _ => by
    have := mul_self_nonneg (f q); have := hr q; have := ip_nonneg (dP q y)
    calc (0 : ℝ) ≤ (f q * f q) * (r q / q.factorial) * ipP (dP q y) (dP q y) := by positivity
      _ = _ := by ring
  have e1 : Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 *
      (4 * ipP (dP q y) (dP q (Vg r (e + 2) (Vg r (e + 2) y))) - ipP (dP q (Vg r (e + 2) y)) (dP q (Vg r (e + 2) y))) =
      4 * ∑ q ∈ range (e + 1), f q * f q * ipP (dP q y) (dP q (Vg r (e + 2) (Vg r (e + 2) y))) -
        ∑ q ∈ range (e + 1), f q * f q * ipP (dP q (Vg r (e + 2) y)) (dP q (Vg r (e + 2) y)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q hq => by rw [h2 q hq]; ring
  have e2 : ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * (7 / 2 * ipP (D3 dP q y) (D3 dP q y)) = 7 / 2 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y) := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e1, e2]; linarith
end Point

/-- Gaussian average over the point. -/
theorem lap_pt {F G : ℕ → ℝ} {B : ℝ} (H : ∀ t : ℝ, Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * F q ≤
    B + Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * G q) {c : ℝ} (hc : 1 < c) :
    ∑ q ∈ range (e + 1), F q * (q.factorial / c ^ (q + 1)) ≤ B / (c - 1) + ∑ q ∈ range (e + 1), G q * (q.factorial / (c + 2) ^ (q + 1)) := by
  refine laplace (by linarith) (by linarith) (by linarith) _ _ _ _ fun x hx => ?_
  have h := mul_le_mul_of_nonneg_left (H (√x)) (Real.exp_pos (-((c - 1) * x))).le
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

/-- `‖t_q y‖²` with `t_q = T̃_q/√(6·3^q q!)`: contact triples of momentum `q`. -/
noncomputable def tq (q : ℕ) (y : Pl) : ℝ := ipP (TP q y) (TP q y) / (6 * 3 ^ q * q.factorial)
theorem tq_nonneg (q : ℕ) (y : Pl) : 0 ≤ tq q y := div_nonneg (ip_nonneg _) (by positivity)
/-- Thermal density of contact triples. -/
noncomputable def Ten (z : ℝ) (e : ℕ) (y : Pl) : ℝ := ∑ q ∈ range (e + 1), z ^ q * tq q y
theorem d3_tq {s : ℝ} (hs : 0 < s) (a : ℝ) (y : Pl) :
    ∑ q ∈ range (e + 1), a * ipP (D3 dP q y) (D3 dP q y) * (q.factorial / s ^ (q + 1)) = 6 * a / s * Ten (3 / s) e y := by
  rw [Ten, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have h : (q.factorial : ℝ) ≠ 0 := by positivity
  rw [tq, TP, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, div_pow, pow_succ]
  field_simp

/-- Weights of the thermal number operator with mass 1; `x = 1/c`. -/
noncomputable def rw' (c : ℝ) (q : ℕ) : ℝ := (c - 1) * (q.factorial / c ^ (q + 1))
theorem rw_nonneg {c : ℝ} (hc : 1 < c) (q : ℕ) : 0 ≤ rw' c q := by
  have h1 : 0 < c - 1 := by linarith
  have h2 : 0 < c := by linarith
  unfold rw'; positivity
theorem rw_le {c : ℝ} (hc : 1 < c) (q : ℕ) : rw' c q / q.factorial ≤ 1 := by
  have h2 : 0 < c := by linarith
  have h3 : (q.factorial : ℝ) ≠ 0 := by positivity
  have h4 : c ≤ c ^ (q + 1) := le_self_pow₀ hc.le (by omega)
  have : rw' c q / q.factorial = (c - 1) / c ^ (q + 1) := by unfold rw'; field_simp
  rw [this, div_le_one (by positivity)]; linarith
theorem rw_ip {c : ℝ} (hc : 1 < c) (x : Pl) (hy : WtP y e) :
    ∑ q ∈ range (e + 1), ipP (dP q x) (dP q y) * (q.factorial / c ^ (q + 1)) = ipP x (Vg (rw' c) (e + 2) y) / (c - 1) := by
  have h1 : c - 1 ≠ 0 := by linarith
  rw [ip_vg' _ _ hy, sum_div]
  exact sum_congr rfl fun q _ => by unfold rw'; field_simp

section Moments
variable (hh : y.IsHomogeneous n) (hy : WtP y e) {c : ℝ}
include hh hy
theorem mom_one (hc : 1 < c) : ipP y (Vg (rw' c) (e + 2) y) ≤ 2 * ipP y y + (c - 1) / (c + 2) * Ten (3 / (c + 2)) e y := by
  have h := thermal_one hh hy hc
  rw [rw_ip hc y hy, d3_tq (by linarith)] at h
  have h1 : 0 < c - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h h1.le
  rw [mul_div_cancel₀ _ h1.ne', mul_add, mul_div_cancel₀ _ h1.ne'] at h2
  refine h2.trans (le_of_eq ?_); ring
/-- **Second thermal moment**. -/
theorem mom_two (hc : 1 < c) : ipP (Vg (rw' c) (e + 2) y) (Vg (rw' c) (e + 2) y) ≤ 4 * ipP y y + 5 * ((c - 1) / (c + 2)) * Ten (3 / (c + 2)) e y := by
  have h := lap_pt (fun t => point_two' hh hy t (r := rw' c)) hc
  have e1 : ∑ q ∈ range (e + 1), 2 * ipP (dP q y) (dP q (Vg (rw' c) (e + 2) y)) * (q.factorial / c ^ (q + 1)) =
      2 * (ipP (Vg (rw' c) (e + 2) y) (Vg (rw' c) (e + 2) y) / (c - 1)) := by
    rw [← vg_symm, ← rw_ip hc y (wt_vg _ _ hy), mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e1, d3_tq (by linarith)] at h
  have h1 : 0 < c - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h h1.le
  rw [mul_add, mul_div_cancel₀ _ h1.ne', mul_left_comm, mul_div_cancel₀ _ h1.ne'] at h2
  have e2 : (c - 1) * (6 * (5 / 6) / (c + 2) * Ten (3 / (c + 2)) e y) = 5 * ((c - 1) / (c + 2)) * Ten (3 / (c + 2)) e y := by ring
  rw [e2] at h2; linarith
/-- **Third thermal moment**. -/
theorem mom_three (hc : 1 < c) : ipP (Vg (rw' c) (e + 2) y) (Vg (rw' c) (e + 2) (Vg (rw' c) (e + 2) y)) ≤
    12 * ipP y y + 21 * ((c - 1) / (c + 2)) * Ten (3 / (c + 2)) e y := by
  have h := lap_pt (fun t => point_three' hh hy t (rw_nonneg hc) (rw_le hc)) hc
  have w1 := wt_vg (rw' c) (e + 2) hy
  have e1 : ∑ q ∈ range (e + 1), (4 * ipP (dP q y) (dP q (Vg (rw' c) (e + 2) (Vg (rw' c) (e + 2) y))) -
      ipP (dP q (Vg (rw' c) (e + 2) y)) (dP q (Vg (rw' c) (e + 2) y))) * (q.factorial / c ^ (q + 1)) =
      3 * (ipP (Vg (rw' c) (e + 2) y) (Vg (rw' c) (e + 2) (Vg (rw' c) (e + 2) y)) / (c - 1)) := by
    have e2 := rw_ip hc y (wt_vg (rw' c) (e + 2) w1)
    rw [vg_symm] at e2
    have e3 := rw_ip hc (Vg (rw' c) (e + 2) y) w1
    calc _ = 4 * ∑ q ∈ range (e + 1), ipP (dP q y) (dP q (Vg (rw' c) (e + 2) (Vg (rw' c) (e + 2) y))) * (q.factorial / c ^ (q + 1)) -
          ∑ q ∈ range (e + 1), ipP (dP q (Vg (rw' c) (e + 2) y)) (dP q (Vg (rw' c) (e + 2) y)) * (q.factorial / c ^ (q + 1)) := by
          rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
      _ = _ := by rw [e2, e3]; ring
  rw [e1, d3_tq (by linarith)] at h
  have h1 : 0 < c - 1 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h h1.le
  rw [mul_add, mul_div_cancel₀ _ h1.ne', mul_left_comm, mul_div_cancel₀ _ h1.ne'] at h2
  have e2 : (c - 1) * (6 * (7 / 2) / (c + 2) * Ten (3 / (c + 2)) e y) = 21 * ((c - 1) / (c + 2)) * Ten (3 / (c + 2)) e y := by ring
  rw [e2] at h2; linarith
end Moments
end Cert
end MooreReadGap
