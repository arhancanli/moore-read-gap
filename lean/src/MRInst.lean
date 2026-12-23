/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRPrice
import MRSq

/-! The four thermal bounds and the four prices: one, two, three spectators (`Sp k`), and a contact pair. `x = 1/c`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-! ### `k` free spectators -/
/-- `k!` times the norm of the part with `k` bosons of total momentum `q`, summed over ordered `k`-tuples of modes. -/
noncomputable def Sp : ℕ → ℕ → Pl → ℝ
  | 0, q, y => if q = 0 then ipP y y else 0
  | k + 1, q, y => ∑ x ∈ antidiagonal q, 1 / (x.1.factorial : ℝ) * Sp k x.2 (aP x.1 y)
theorem Sp_obs : ∀ k q, Obs k q (Sp k q)
  | 0, q => by
    by_cases h : q = 0
    · subst h
      have h1 := Obs.single (u := 1) (isHomogeneous_one ℕ ℝ) (isWeightedHomogeneous_one ℝ (fun i : ℕ => i))
      have e : (fun y : Pl => ipP (ctr 1 y) (ctr 1 y)) = Sp 0 0 := funext fun y => by rw [map_one]; simp [Sp]
      rwa [e] at h1
    · have : Sp 0 q = fun _ => 0 := funext fun y => by simp [Sp, h]
      rw [this]; exact Obs.zero _ _
  | k + 1, q => by
    have : Sp (k + 1) q = fun y => ∑ x ∈ antidiagonal q, 1 / (x.1.factorial : ℝ) * Sp k x.2 (aP x.1 y) := funext fun y => by rw [Sp]
    rw [this]
    refine Obs.sum _ fun x hx => ?_
    have h1 := (lad1.obs (Sp_obs k x.2) x.1).smul (r := 1 / (x.1.factorial : ℝ)) (by positivity)
    rwa [add_comm x.2, HasAntidiagonal.mem_antidiagonal.1 hx] at h1

theorem vars_le {χ : Pl} {q i : ℕ} (h : WtP χ q) (hi : i ∈ χ.vars) : i ≤ q := by
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).1 hi
  have h1 := h (mem_support_iff.1 hm)
  rw [← h1, Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (single_le_sum (f := fun j => m j • j) (fun _ _ => Nat.zero_le _) hi)
  have : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  simpa using Nat.le_mul_of_pos_left i this
theorem der_sum (s : Finset ℕ) (F : ℕ → Derivation ℝ Pl Pl) (χ : Pl) : (∑ i ∈ s, F i) χ = ∑ i ∈ s, F i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Derivation.add_apply, ih]
/-- The number operator as a sum over modes. -/
theorem num_id {k q : ℕ} {χ : Pl} (h : χ.IsHomogeneous k) (hq : WtP χ q) :
    ∑ i ∈ range (q + 1), 1 / (i.factorial : ℝ) * ipP (aP i χ) (aP i χ) = k * ipP χ χ := by
  have e : (mkDerivation ℝ fun i : ℕ => (X i : Pl)) χ = ∑ i ∈ range (q + 1), cP i (dP i χ) := by
    have h1 : (mkDerivation ℝ fun i : ℕ => (X i : Pl)) χ = (∑ i ∈ range (q + 1), (X i : Pl) • (pderiv i : Derivation ℝ Pl Pl)) χ := by
      refine derivation_eq_of_forall_mem_vars fun j hj => ?_
      have hj' : j ∈ range (q + 1) := mem_range.2 (Nat.lt_succ_of_le (vars_le hq hj))
      rw [mkDerivation_X, der_sum, sum_eq_single j]
      · first | simp | (rw [Derivation.smul_apply, pderiv_X_self, smul_eq_mul, mul_one])
      · intro i _ hi; first | (rw [Derivation.smul_apply, pderiv_X_of_ne (Ne.symm hi), smul_zero]) | simp [pderiv_X_of_ne (Ne.symm hi)]
      · intro h; exact absurd hj' h
    rw [h1, der_sum]
    exact sum_congr rfl fun i _ => by first | rfl | (rw [Derivation.smul_apply, smul_eq_mul]; rfl)
  have h2 := congrArg (ipP χ) (hom_num h)
  rw [e, map_sum, map_smul, smul_eq_mul] at h2
  rw [← h2]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_cP, dP_eq, ctr_X, map_smul, smul_eq_mul]
theorem Sp_val : ∀ k q (χ : Pl), χ.IsHomogeneous k → WtP χ q → Sp k q χ = k.factorial * ipP χ χ
  | 0, q, χ, h, hq => by
    rcases Nat.eq_zero_or_pos q with h1 | h1
    · simp [Sp, h1]
    · rw [zero_body h hq h1]; simp [Sp]
  | k + 1, q, χ, h, hq => by
    rw [Sp, Nat.factorial_succ]
    have h1 := num_id h hq
    have e : ∀ x ∈ antidiagonal q, 1 / (x.1.factorial : ℝ) * Sp k x.2 (aP x.1 χ) = k.factorial * (1 / (x.1.factorial : ℝ) * ipP (aP x.1 χ) (aP x.1 χ)) := fun x hx => by
      rw [Sp_val k x.2 _ (hom_a h _) (lad1.wt (by rwa [HasAntidiagonal.mem_antidiagonal.1 hx]))]; ring
    rw [sum_congr rfl e, ← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => 1 / (i.factorial : ℝ) * ipP (aP i χ) (aP i χ)), h1]
    push_cast; ring
theorem Sp_inv (k : ℕ) : Inv k (Sp k) fun _ => (k.factorial : ℝ) • 1 where
  val _ q χ h h' _ := by rw [Sp_val k q χ h h']; simp
  Z _ y _ _ _ := by simp
theorem FT_Sp {k d : ℕ} {φ : Pl} (h : φ.IsHomogeneous (k + 3)) (hd : WtP φ d) : FT (Sp k) d φ = k.factorial * Hq d φ := by
  rw [FT, Hq, ← Nat.sum_antidiagonal_eq_sum_range_succ (fun p _ => ipP (TP p φ) (TP p φ) / (6 * 3 ^ p * p.factorial)), mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [Sp_val k x.2 _ (lad3.hom (by rw [add_comm]; exact h) _) (lad3.wt (by rwa [HasAntidiagonal.mem_antidiagonal.1 hx])), cw]; push_cast; ring

/-! ### Thermal bounds -/
section Thermal
variable {c : ℝ}
theorem mu_r (hc : 1 < c) (i : ℕ) : (1 / c) ^ i * i.factorial = c / (c - 1) * rw' c i := by
  have h1 : c - 1 ≠ 0 := by linarith
  have h2 : c ≠ 0 := by linarith
  unfold rw'; rw [one_div, inv_pow, pow_succ]; field_simp
theorem W_succ (k : ℕ) {J e : ℕ} (hJ : e ≤ J) {y : Pl} (hy : WtP y e) (hc : 1 < c) :
    ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp (k + 1) q y = ∑ i ∈ range (J + 1), c / (c - 1) * (rw' c i * ((1 / (i.factorial : ℝ)) ^ 2 * ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp k q (aP i y))) := by
  have h := regroup (le_refl J) (fun i q => (1 / c) ^ i * (1 / (i.factorial : ℝ)) * ((1 / c) ^ q * Sp k q (aP i y))) fun i j hij => by
    rcases Nat.lt_or_ge e i with h1 | h1
    · rw [lad1.big hy h1, (Sp_obs k j).at0]; simp
    · rw [(Sp_obs k j).big (lad1.wt' hy i) (by omega)]; simp
  have e1 : ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp (k + 1) q y = ∑ q ∈ range (J + 1), ∑ x ∈ antidiagonal q, (1 / c) ^ x.1 * (1 / (x.1.factorial : ℝ)) * ((1 / c) ^ x.2 * Sp k x.2 (aP x.1 y)) := by
    refine sum_congr rfl fun q _ => ?_
    rw [Sp, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]; ring
  rw [e1, ← h]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_sum, ← mul_assoc (c / (c - 1)), ← mu_r hc]; field_simp
theorem Sp_smul : ∀ k q (r : ℝ) (y : Pl), Sp k q (r • y) = r ^ 2 * Sp k q y
  | 0, q, r, y => by by_cases h : q = 0 <;> simp [Sp, h]; ring
  | k + 1, q, r, y => by
    rw [Sp, Sp, mul_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, Sp_smul k]; ring
/-- One more spectator: `aP i = i! ∂_i`. -/
theorem W_succ' (k : ℕ) {J e : ℕ} (hJ : e ≤ J) {y : Pl} (hy : WtP y e) (hc : 1 < c) :
    ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp (k + 1) q y = c / (c - 1) * ∑ i ∈ range (J + 1), rw' c i * ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp k q (dP i y) := by
  rw [W_succ k hJ hy hc, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [aP, LinearMap.smul_apply, Sp_smul]; field_simp
theorem W_zero (J : ℕ) (y : Pl) : ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp 0 q y = ipP y y := by
  rw [sum_eq_single 0 (fun q _ hq => by simp [Sp, hq]) (fun h => absurd (mem_range.2 (Nat.succ_pos J)) h)]; simp [Sp]
theorem W_two {J e : ℕ} (hJ : e ≤ J) {y : Pl} (hy : WtP y e) (hc : 1 < c) : ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp 2 q y =
    (c / (c - 1)) ^ 2 * ∑ i ∈ range (J + 1), rw' c i * ∑ j ∈ range (J + 1), rw' c j * ipP (dP j (dP i y)) (dP j (dP i y)) := by
  rw [W_succ' 1 hJ hy hc, pow_two, mul_assoc]
  congr 1; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [W_succ' 0 (show e - i ≤ J by omega) (wt_d hy i) hc]
  simp only [W_zero]; ring
theorem W_three {J e : ℕ} (hJ : e ≤ J) {y : Pl} (hy : WtP y e) (hc : 1 < c) : ∑ q ∈ range (J + 1), (1 / c) ^ q * Sp 3 q y =
    (c / (c - 1)) ^ 3 * ∑ i ∈ range (J + 1), rw' c i * ∑ j ∈ range (J + 1), rw' c j * ∑ k ∈ range (J + 1), rw' c k * ipP (dP k (dP j (dP i y))) (dP k (dP j (dP i y))) := by
  rw [W_succ' 2 hJ hy hc, pow_succ' _ 2, mul_assoc]
  congr 1; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [W_two (show e - i ≤ J by omega) (wt_d hy i) hc]; ring
theorem vg_ext (r : ℕ → ℝ) {y : Pl} {e : ℕ} (hy : WtP y e) : Vg r (e + 1) y = Vg r (e + 2) y := by
  rw [Vg, Vg, sum_range_succ _ (e + 1), LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, dP_big hy (by omega : e < e + 1), map_zero, smul_zero, add_zero]

variable {y : Pl} {n e : ℕ}
theorem th_one (hc : 1 < c) (hh : y.IsHomogeneous n) (hy : WtP y e) :
    ∑ q ∈ range (e + 1), (1 / c) ^ q * Sp 1 q y ≤ 2 * (c / (c - 1)) * ipP y y + c / (c + 2) * Ten (3 / (c + 2)) e y := by
  have h1 : 0 < c - 1 := by linarith
  rw [W_succ' 0 le_rfl hy hc]
  simp only [W_zero]
  rw [← ip_vg' (rw' c) y hy]
  have := mul_le_mul_of_nonneg_left (mom_one hh hy hc) (by positivity : 0 ≤ c / (c - 1))
  refine this.trans (le_of_eq ?_)
  have : c + 2 ≠ 0 := by linarith
  field_simp
theorem th_two (hc : 1 < c) (hh : y.IsHomogeneous n) (hy : WtP y e) :
    ∑ q ∈ range (e + 1), (1 / c) ^ q * Sp 2 q y ≤ 4 * (c / (c - 1)) ^ 2 * ipP y y + 5 * ((c / (c - 1)) ^ 2 * ((c - 1) / (c + 2))) * Ten (3 / (c + 2)) e y := by
  have h1 : 0 < c - 1 := by linarith
  rw [W_two le_rfl hy hc]
  have h2 := (occ_two (rw_nonneg hc) (e + 1) y).trans_eq (by rw [vg_ext _ hy])
  have := mul_le_mul_of_nonneg_left (h2.trans (mom_two hh hy hc)) (by positivity : 0 ≤ (c / (c - 1)) ^ 2)
  refine this.trans (le_of_eq ?_); ring
theorem th_three (hc : 1 < c) (hh : y.IsHomogeneous n) (hy : WtP y e) :
    ∑ q ∈ range (e + 1), (1 / c) ^ q * Sp 3 q y ≤ 12 * (c / (c - 1)) ^ 3 * ipP y y + 21 * ((c / (c - 1)) ^ 3 * ((c - 1) / (c + 2))) * Ten (3 / (c + 2)) e y := by
  have h1 : 0 < c - 1 := by linarith
  rw [W_three le_rfl hy hc]
  have h2 := (occ_three (rw_nonneg hc) (e + 1) y).trans_eq (by rw [vg_ext _ hy, vg_ext _ (wt_vg _ _ hy)])
  have := mul_le_mul_of_nonneg_left (h2.trans (mom_three hh hy hc)) (by positivity : 0 ≤ (c / (c - 1)) ^ 3)
  refine this.trans (le_of_eq ?_); ring
theorem th_pair (hc : 2 < c) (hh : y.IsHomogeneous n) (hy : WtP y e) :
    ∑ q ∈ range (e + 1), (2 / c) ^ q * Gl PP 2 2 q y ≤ c / (c - 2) * ipP y y + 2 * c / (c + 1) * Ten (3 / (c + 1)) e y := by
  have h := thermal_two hh hy hc
  rw [d3_tq (by linarith)] at h
  have c0 : 0 < c := by linarith
  have h2 := mul_le_mul_of_nonneg_left h c0.le
  refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
  · rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have h : (q.factorial : ℝ) ≠ 0 := by positivity
    rw [Gl, cw, PP, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, div_pow, pow_succ]
    push_cast; field_simp
  · ring
end Thermal

/-! ### The energy and the six-body quantity as averages -/
section Avg
variable {N M : ℕ} {ψ : Pl}
theorem avg_h (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) (p : ℕ) : HasSum (fun m => wm N m * tq p ((ZP ^ m) ψ)) ((N : ℝ) / 3 * Hq M ψ) := by
  rcases Nat.lt_or_ge N 3 with h | h
  · have t0 : ∀ q (y : Pl), y.IsHomogeneous N → TP q y = 0 := fun q y hy => by rw [← lad3.c]; exact ctr_wt0 (w := 1) (lad3.h q) hy h
    have e1 : ∀ m, tq p ((ZP ^ m) ψ) = 0 := fun m => by rw [tq, t0 p _ (hom_Z hN m)]; simp
    have e2 : Hq M ψ = 0 := sum_eq_zero fun q _ => by rw [t0 q ψ hN]; simp
    simpa [e1, e2] using hasSum_zero
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := (towR (n := 3) (by norm_num) hN hM h0 p p (lad3.h 0) (lad3.h 0) lad3.L0 lad3.L0
      (baseR (by norm_num) hN hM (lad3.h 0) (lad3.h 0) lad3.L0 lad3.L0)).mul_left (cw 3 6 p)
    rw [ite_eq_left rfl] at h1
    convert h1 using 1
    · funext m
      rw [Rt, tw, lad3.Zp, lad3.c, tq_eq, Gl]; ring
    · have e : ∀ j ∈ range (M + 1), 1 / (((3 : ℕ) : ℝ) ^ j * j.factorial) * ipP ((LP ^ j) (ctr (TPd 0 1) ψ)) ((LP ^ j) (ctr (TPd 0 1) ψ)) =
          6 * (ipP (TP j ψ) (TP j ψ) / (6 * 3 ^ j * j.factorial)) := fun j _ => by
        rw [lad3.c, lad3.Lj h0, zero_add]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have s : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
        have hj : (j.factorial : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc ((-1 : ℝ) ^ j), s, one_mul]; push_cast; field_simp <;> ring
      rw [sum_congr rfl e, ← mul_sum, Hq, cw]
      have : (p.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
variable {S : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ}
/-- The six-body quantity. -/
noncomputable def C6 (S : Finset (ℕ × (ℕ →₀ ℕ))) (φ : ℕ × (ℕ →₀ ℕ) → Pl) (D : ℕ × (ℕ →₀ ℕ) → ℕ) : ℝ := ∑ β ∈ S, FT (Gl TP 3 6) (D β) (φ β)
theorem FT_nonneg {G : ℕ → Pl → ℝ} {k : ℕ} (hG : ∀ q, Obs k q (G q)) (d : ℕ) (y : Pl) : 0 ≤ FT G d y := (FT_obs hG d).nonneg y
theorem avg_c (hf : Few N 6 M ψ S φ D) (d : ℕ) :
    ∃ a, a ≤ (N : ℝ) / 6 * C6 S φ D ∧ HasSum (fun m => wm N m * FT (Gl TP 3 6) d ((ZP ^ m) ψ)) a := by
  have h := loc (k := 3) hf (Gl_obs lad3 (by norm_num : (0 : ℝ) ≤ 6)) (Gl_inv lad3 (by norm_num) 6) d
  refine ⟨_, ?_, h⟩
  rw [show (((3 + 3 : ℕ) : ℝ)) = 6 by norm_num, C6]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun β _ => ?_) (by positivity)
  split_ifs
  · exact le_rfl
  · exact FT_nonneg (Gl_obs lad3 (by norm_num)) _ _
theorem Hq_nonneg (M : ℕ) (ψ : Pl) : 0 ≤ Hq M ψ := sum_nonneg fun p _ => div_nonneg (ip_nonneg _) (by positivity)

variable {B : Finset (ℕ × (ℕ →₀ ℕ))} {θ : ℕ × (ℕ →₀ ℕ) → Pl} {E : ℕ × (ℕ →₀ ℕ) → ℕ}
/-- `price` without the factor `N`. -/
theorem price' {k : ℕ} {G : ℕ → Pl → ℝ} {X : ℕ → Module.End ℝ Pl} (hN0 : 0 < N) (hf : Few N (k + 3) M ψ B θ E) (hf6 : Few N 6 M ψ S φ D) (hG : ∀ q, Obs k q (G q))
    (hI : Inv k G X) {x z a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hxz : x ≤ z) (hz1 : z < 1) (hA : 0 ≤ a) (hB : 0 ≤ b) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0)
    (hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), x ^ q * G q y ≤ a * ipP y y + b * Ten z e y) :
    ∑ β ∈ B, x ^ E β * FT G (E β) (θ β) ≤ ((k : ℝ) + 3) * (a / 3 * Hq M ψ + b * (1 - x) / (6 * (1 - z)) * C6 S φ D) := by
  have h := price hf hG hI hx0 hx1 hxz hz1 hA hB (Hq_nonneg M ψ) (sum_nonneg fun β _ => FT_nonneg (Gl_obs lad3 (by norm_num)) _ _) hN hM hT (avg_h hN hM h0) (avg_c hf6)
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have k0 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
  have x0 : 0 < 1 - x := by linarith
  have z0 : 0 < 1 - z := by linarith
  rw [← sum_div] at h
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (k + 3 : ℕ) / N * (1 - x))
  have e1 : ((k + 3 : ℕ) : ℝ) / N * (1 - x) * ((N : ℝ) / (k + 3 : ℕ) * ((∑ β ∈ B, x ^ E β * FT G (E β) (θ β)) / (1 - x))) = ∑ β ∈ B, x ^ E β * FT G (E β) (θ β) := by field_simp
  rw [e1] at h1
  refine h1.trans (le_of_eq ?_)
  unfold C6; push_cast; field_simp
end Avg
end Cert
end MooreReadGap
