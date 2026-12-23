/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRThermal

/-! Two and three spectators, in the thermal form used by the prices. `v = ∑ r_j n_j` is the thermal number operator of mass 1.
`⟨v²⟩ ≤ 4 + 5 ε` and `⟨v³⟩ ≤ 12 + 21 ε` with `ε` the thermal density of contact triples. Proof: `(n-v)² ≥ 0` and `(n-v)(n+2v)(n-v) ≥ 0` for the number `n`
of particles at a point; the mean of `n` over the points is `v`, and the double commutator is a one-body operator. Only one point occurs. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

/-- The commutator identity behind the third moment. -/
theorem cub_ring {R : Type*} [Ring R] [Algebra ℝ R] {a b v a' b' : R} {c : ℝ} (h1 : a * b = b * a + 1) (h2 : a * v = v * a + a')
    (h3 : v * b = b * v + b') (h4 : a' * b = b * a' + c • (1 : R)) (h5 : a * b' = b' * a + c • (1 : R)) (h6 : a * a' = a' * a) (h7 : b * b' = b' * b) :
    (b * a - v) * (b * a + (v + v)) * (b * a - v) = b * a * (b * a) * (b * a) + (c • (b * a) + c • (b * a)) - b * a' - b' * a
      - (v * v * (b * a) + v * v * (b * a)) - (b * a * (v * v) + b * a * (v * v)) + v * (b * a) * v + (v * v * v + v * v * v) := by
  have h3' : b * v = v * b - b' := by rw [h3]; abel
  have k1 : b * a * v - v * (b * a) = b * a' - b' * a := by
    calc b * a * v - v * (b * a) = b * (a * v) - v * b * a := by noncomm_ring
      _ = b * v * a + b * a' - v * b * a := by rw [h2]; noncomm_ring
      _ = _ := by rw [h3']; noncomm_ring
  have k2 : b * a * (b * a') - b * a' * (b * a) = b * a' - c • (b * a) := by
    calc b * a * (b * a') - b * a' * (b * a) = b * (a * b) * a' - b * (a' * b) * a := by noncomm_ring
      _ = b * b * (a * a') + b * a' - (b * b * (a' * a) + c • (b * a)) := by
        rw [h1, h4]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = _ := by rw [h6]; abel
  have k3 : b * a * (b' * a) - b' * a * (b * a) = c • (b * a) - b' * a := by
    calc b * a * (b' * a) - b' * a * (b * a) = b * (a * b') * a - b' * (a * b) * a := by noncomm_ring
      _ = b * b' * (a * a) + c • (b * a) - (b' * b * (a * a) + b' * a) := by
        rw [h5, h1]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = _ := by rw [h7]; abel
  have k4 : (b * a * v - v * (b * a)) * (b * a) - b * a * (b * a * v - v * (b * a)) = c • (b * a) + c • (b * a) - b * a' - b' * a := by
    rw [k1]
    calc (b * a' - b' * a) * (b * a) - b * a * (b * a' - b' * a)
        = (b * a * (b' * a) - b' * a * (b * a)) - (b * a * (b * a') - b * a' * (b * a)) := by noncomm_ring
      _ = _ := by rw [k2, k3]; abel
  generalize hn : b * a = n at *
  calc (n - v) * (n + (v + v)) * (n - v) = n * n * n + ((n * v - v * n) * n - n * (n * v - v * n))
        - (v * v * n + v * v * n) - (n * (v * v) + n * (v * v)) + v * n * v + (v * v * v + v * v * v) := by noncomm_ring
    _ = _ := by rw [k4]; abel

/-! ### Finite linear combinations of the modes -/
noncomputable def Ag (f : ℕ → ℝ) (K : ℕ) : Module.End ℝ Pl := ∑ i ∈ range K, f i • dP i
noncomputable def Bg (f : ℕ → ℝ) (K : ℕ) : Module.End ℝ Pl := ∑ i ∈ range K, f i • cs i
/-- `∑_i r_i ∂_i† ∂_i`: a weighted number operator. -/
noncomputable def Vg (r : ℕ → ℝ) (K : ℕ) : Module.End ℝ Pl := ∑ i ∈ range K, r i • (cs i * dP i)

theorem dc (i j : ℕ) : dP i * cs j = cs j * dP i + (if i = j then 1 / (i.factorial : ℝ) else 0) • (1 : Module.End ℝ Pl) := LinearMap.ext (ac_dc i j)
theorem cs_comm (i j : ℕ) : cs i * cs j = cs j * cs i := by
  refine LinearMap.ext fun f => ?_
  simp only [cs, cP, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul_comm]
  rw [smul_comm, mul_left_comm]
theorem swap_sum {f g : ℕ → Module.End ℝ Pl} {e : ℕ → ℕ → Module.End ℝ Pl} (h : ∀ i j, f i * g j = g j * f i + e i j) (K : ℕ) :
    (∑ i ∈ range K, f i) * (∑ j ∈ range K, g j) = (∑ j ∈ range K, g j) * (∑ i ∈ range K, f i) + ∑ i ∈ range K, ∑ j ∈ range K, e i j := by
  have e1 : (∑ j ∈ range K, g j) * (∑ i ∈ range K, f i) = ∑ i ∈ range K, ∑ j ∈ range K, g j * f i := by rw [sum_mul_sum]; exact sum_comm
  rw [e1, sum_mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => h i j
theorem diag_sum (K : ℕ) (s : ℕ → ℝ) (g : ℕ → Module.End ℝ Pl) :
    ∑ i ∈ range K, ∑ j ∈ range K, (if i = j then s i else 0) • g i = ∑ i ∈ range K, s i • g i :=
  sum_congr rfl fun i hi => by rw [← sum_smul, sum_ite_eq, ite_eq_left hi]
theorem ag_bg (f g : ℕ → ℝ) (K : ℕ) : Ag f K * Bg g K = Bg g K * Ag f K + (∑ i ∈ range K, f i * g i / i.factorial) • (1 : Module.End ℝ Pl) := by
  rw [Ag, Bg, swap_sum (e := fun i j => (if i = j then f i * g i / i.factorial else 0) • 1), diag_sum, sum_smul]
  intro i j
  rw [smul_mul_smul_comm, smul_mul_smul_comm, dc, smul_add, smul_smul, mul_comm (g j)]
  congr 2; split_ifs with h
  · subst h; ring
  · ring
theorem ag_vg (f r : ℕ → ℝ) (K : ℕ) : Ag f K * Vg r K = Vg r K * Ag f K + Ag (fun i => f i * r i / i.factorial) K := by
  rw [Ag, Vg, swap_sum (e := fun i j => (if i = j then f i * r i / i.factorial else 0) • dP i), diag_sum, Ag]
  intro i j
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← mul_assoc, dc, add_mul, smul_mul_assoc, one_mul, smul_add, smul_smul, mul_comm (r j), mul_assoc, mul_assoc, dP_comm i j]
  congr 1; split_ifs with h
  · subst h; congr 1; ring
  · simp
theorem vg_bg (g r : ℕ → ℝ) (K : ℕ) : Vg r K * Bg g K = Bg g K * Vg r K + Bg (fun i => g i * r i / i.factorial) K := by
  rw [Bg, Vg, swap_sum (e := fun i j => (if i = j then g i * r i / i.factorial else 0) • cs i), diag_sum, Bg]
  intro i j
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc, dc, mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, mul_comm (g j), ← mul_assoc, ← mul_assoc, cs_comm i j]
  congr 1; split_ifs with h
  · subst h; congr 1; ring
  · simp
theorem ag_ag (f g : ℕ → ℝ) (K : ℕ) : Ag f K * Ag g K = Ag g K * Ag f K := by
  rw [Ag, Ag, swap_sum (e := fun _ _ => 0)]
  · simp
  · intro i j; rw [smul_mul_smul_comm, smul_mul_smul_comm, dP_comm, mul_comm, add_zero]
theorem bg_bg (f g : ℕ → ℝ) (K : ℕ) : Bg f K * Bg g K = Bg g K * Bg f K := by
  rw [Bg, Bg, swap_sum (e := fun _ _ => 0)]
  · simp
  · intro i j; rw [smul_mul_smul_comm, smul_mul_smul_comm, cs_comm, mul_comm, add_zero]
theorem ip_bg (f : ℕ → ℝ) (K : ℕ) (x y : Pl) : ipP x (Bg f K y) = ipP (Ag f K x) y := by
  simp only [Ag, Bg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, ip_cs]
theorem ip_vg (r : ℕ → ℝ) (K : ℕ) (x y : Pl) : ipP x (Vg r K y) = ∑ i ∈ range K, r i * ipP (dP i x) (dP i y) := by
  simp only [Vg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Module.End.mul_apply, ip_cs, smul_eq_mul]
theorem vg_symm (r : ℕ → ℝ) (K : ℕ) (x y : Pl) : ipP x (Vg r K y) = ipP (Vg r K x) y := by
  rw [ipP_comm (Vg r K x), ip_vg, ip_vg]; exact sum_congr rfl fun i _ => by rw [ipP_comm]
theorem vg_nonneg {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (K : ℕ) (x : Pl) : 0 ≤ ipP x (Vg r K x) := by
  rw [ip_vg]; exact sum_nonneg fun i _ => mul_nonneg (hr i) (ip_nonneg _)

section Core
variable {f r : ℕ → ℝ} {K : ℕ}
theorem a_b (hf : ∑ i ∈ range K, f i * f i / i.factorial = 1) (w : Pl) : Ag f K (Bg f K w) = Bg f K (Ag f K w) + w := by
  have := LinearMap.congr_fun (ag_bg f f K) w
  rwa [hf, one_smul] at this

/-- Second moment at a point, from `(n - v)² ≥ 0`. -/
theorem core_two (hf : ∑ i ∈ range K, f i * f i / i.factorial = 1) (y : Pl) :
    2 * ipP (Ag f K y) (Ag f K (Vg r K y)) - ipP (Vg r K y) (Vg r K y) ≤ ipP (Ag f K (Ag f K y)) (Ag f K (Ag f K y)) + ipP (Ag f K y) (Ag f K y) := by
  have h := ip_nonneg (Bg f K (Ag f K y) - Vg r K y)
  have e1 : ipP (Bg f K (Ag f K y)) (Bg f K (Ag f K y)) = ipP (Ag f K (Ag f K y)) (Ag f K (Ag f K y)) + ipP (Ag f K y) (Ag f K y) := by
    rw [ip_bg, a_b hf, map_add, LinearMap.add_apply, ipP_comm, ip_bg]
  have e2 : ipP (Bg f K (Ag f K y)) (Vg r K y) = ipP (Ag f K y) (Ag f K (Vg r K y)) := by rw [ipP_comm, ip_bg, ipP_comm]
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [ipP_comm (Vg r K y) (Bg f K _), e1, e2] at h; linarith

/-- Third moment at a point, from `(n - v)(n + 2v)(n - v) ≥ 0`. -/
theorem core_three (hf : ∑ i ∈ range K, f i * f i / i.factorial = 1) (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i / i.factorial ≤ 1) (y : Pl) :
    4 * ipP (Ag f K y) (Ag f K (Vg r K (Vg r K y))) - ipP (Ag f K (Vg r K y)) (Ag f K (Vg r K y)) - 2 * ipP (Vg r K y) (Vg r K (Vg r K y))
      + 2 * ipP (Ag f K y) (Ag (fun i => f i * r i / i.factorial) K y) ≤
    ipP (Ag f K (Ag f K (Ag f K y))) (Ag f K (Ag f K (Ag f K y))) + 3 * ipP (Ag f K (Ag f K y)) (Ag f K (Ag f K y)) + 3 * ipP (Ag f K y) (Ag f K y) := by
  set a := Ag f K with ha
  set b := Bg f K with hb
  set v := Vg r K with hv
  set a' := Ag (fun i => f i * r i / i.factorial) K with ha'
  set b' := Bg (fun i => f i * r i / i.factorial) K with hb'
  set c := ∑ i ∈ range K, f i * r i / i.factorial * f i / i.factorial with hc
  have c1 : c ≤ 1 := by
    rw [hc, ← hf]
    refine sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hr1 i) (div_nonneg (mul_self_nonneg (f i)) (Nat.cast_nonneg (α := ℝ) i.factorial))
    calc _ = f i * f i / i.factorial * (r i / i.factorial) := by ring
      _ ≤ _ := by rw [mul_one] at h1; exact h1
  have R := cub_ring (a := a) (b := b) (v := v) (a' := a') (b' := b') (c := c) (by rw [ha, hb, ag_bg, hf, one_smul]) (ag_vg f r K) (vg_bg f r K)
    (ag_bg _ f K) (by rw [ha, hb', ag_bg]; congr 2; exact sum_congr rfl fun i _ => by ring) (ag_ag _ _ K) (bg_bg _ _ K)
  have B : ∀ x w, ipP x (b w) = ipP (a x) w := ip_bg f K
  have B' : ∀ x w, ipP x (b' w) = ipP (a' x) w := ip_bg _ K
  have S : ∀ x w, ipP x (v w) = ipP (v x) w := vg_symm r K
  have AB : ∀ w, a (b w) = b (a w) + w := a_b hf
  have N : ∀ x w, ipP x ((b * a) w) = ipP (a x) (a w) := fun x w => B x (a w)
  have h0 : 0 ≤ ipP y (((b * a - v) * (b * a + (v + v)) * (b * a - v)) y) := by
    set z := (b * a - v) y with hz
    have D : ∀ w, ipP y ((b * a - v) w) = ipP z w := fun w => by
      rw [LinearMap.sub_apply, map_sub, S, N, hz, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
      congr 1
      rw [ipP_comm ((b * a) y), N, ipP_comm]
    have e : ipP y (((b * a - v) * (b * a + (v + v)) * (b * a - v)) y) = ipP z ((b * a + (v + v)) z) := D _
    rw [e, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, N]
    have := ip_nonneg (a z); have := vg_nonneg hr K z; linarith
  have n3 : ipP y ((b * a * (b * a) * (b * a)) y) = ipP (a (a (a y))) (a (a (a y))) + 3 * ipP (a (a y)) (a (a y)) + ipP (a y) (a y) := by
    have e : a (b (a (b (a y)))) = b (b (a (a (a y)))) + (3 : ℝ) • b (a (a y)) + a y := by
      rw [AB (a y), AB (b (a (a y)) + a y)]; simp only [map_add]; rw [AB (a (a y)), map_add]; module
    calc ipP y ((b * a * (b * a) * (b * a)) y) = ipP (a y) (a (b (a (b (a y))))) := B y _
      _ = _ := by rw [e, map_add, map_add, map_smul, B, B, B, smul_eq_mul]
  rw [R] at h0
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, LinearMap.smul_apply, map_smul, smul_eq_mul, n3, N] at h0
  have t1 : ipP y ((b * a') y) = ipP (a y) (a' y) := B y _
  have t2 : ipP y ((b' * a) y) = ipP (a y) (a' y) := by rw [ipP_comm (a y)]; exact B' y _
  have t3 : ipP y ((v * v * (b * a)) y) = ipP (a y) (a (v (v y))) := by
    show ipP y (v (v ((b * a) y))) = _
    rw [S, S, N, ipP_comm]
  have t4 : ipP y ((b * a * (v * v)) y) = ipP (a y) (a (v (v y))) := N y _
  have t5 : ipP y ((v * (b * a) * v) y) = ipP (a (v y)) (a (v y)) := by
    show ipP y (v ((b * a) (v y))) = _
    rw [S, N]
  have t6 : ipP y ((v * v * v) y) = ipP (v y) (v (v y)) := S y _
  rw [t1, t2, t3, t4, t5, t6] at h0
  have := mul_le_mul_of_nonneg_right c1 (ip_nonneg (a y))
  linarith
end Core

/-! ### Occupation numbers: normal ordered powers are smaller than powers -/
theorem d_vg (r : ℕ → ℝ) {K i : ℕ} (hi : i ∈ range K) (y : Pl) : dP i (Vg r K y) = Vg r K (dP i y) + (r i / i.factorial) • dP i y := by
  have h := LinearMap.congr_fun (ag_vg (fun j => if j = i then 1 else 0) r K) y
  have e : ∀ g : ℕ → ℝ, Ag (fun j => (if j = i then 1 else 0) * g j) K = g i • dP i := fun g => by
    rw [Ag, sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd hi h)]; simp
  have e1 : Ag (fun j => if j = i then 1 else 0) K = dP i := by simpa using e fun _ => 1
  have e2 : Ag (fun j => (if j = i then 1 else 0) * r j / j.factorial) K = (r i / i.factorial) • dP i := by
    have := e fun j => r j / j.factorial
    simpa only [mul_div_assoc] using this
  rw [e1, e2] at h
  simpa using h
theorem occ_two {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (K : ℕ) (y : Pl) :
    ∑ i ∈ range K, r i * ∑ j ∈ range K, r j * ipP (dP j (dP i y)) (dP j (dP i y)) ≤ ipP (Vg r K y) (Vg r K y) := by
  rw [← vg_symm, ip_vg]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i)
  rw [← ip_vg, d_vg r hi, map_add, map_smul, smul_eq_mul]
  have := ip_nonneg (dP i y); have := hr i
  have : 0 ≤ r i / i.factorial * ipP (dP i y) (dP i y) := by positivity
  linarith
theorem occ_three {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (K : ℕ) (y : Pl) :
    ∑ i ∈ range K, r i * ∑ j ∈ range K, r j * ∑ k ∈ range K, r k * ipP (dP k (dP j (dP i y))) (dP k (dP j (dP i y))) ≤ ipP (Vg r K y) (Vg r K (Vg r K y)) := by
  rw [ip_vg]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((occ_two hr K _).trans ?_) (hr i)
  rw [d_vg r hi]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h1 := ip_nonneg (dP i y); have h2 := hr i; have h3 := vg_nonneg hr K (dP i y)
  rw [ipP_comm (Vg r K (dP i y)) (dP i y)]
  have : 0 ≤ r i / i.factorial * ipP (dP i y) (Vg r K (dP i y)) := by positivity
  have : 0 ≤ r i / i.factorial * (r i / i.factorial * ipP (dP i y) (dP i y)) := by positivity
  linarith
end Cert
end MooreReadGap
