/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRSq
import MRInst

/-! The square of `H`, final form `Hsq`: for a highest state `ψ` of any number of particles
`‖Hψ‖² = h + 3 ∑ (-1/3)^D b4 + 3 ∑ (-2/3)^D b5 + ∑ b6`. The Leibniz rule for `T_0 = ∂_0³` gives the four terms. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-! ### Leibniz rule -/
noncomputable def E0 (p : ℕ) : Module.End ℝ Pl := if p = 0 then (-1 : ℝ) • 1 else 0
theorem cs_d0 (p : ℕ) : cs p * dP 0 = dP 0 * cs p + E0 p := by
  rw [dc, E0]
  by_cases h : p = 0
  · subst h
    simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one]
    module
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
theorem conv_E0l (g : ℕ → Module.End ℝ Pl) (p : ℕ) : conv E0 g p = (-1 : ℝ) • g p := by
  rw [conv, sum_eq_single (0, p)]
  · first | (show E0 0 * g p = _; rw [E0, ite_eq_left rfl, smul_mul_assoc, one_mul]; done) | (simp [E0]; module) | (simp [E0]; exact (neg_one_smul ℝ _).symm)
  · rintro ⟨i, j⟩ h h1
    have h2 : i + j = p := HasAntidiagonal.mem_antidiagonal.1 h
    have : i ≠ 0 := fun h3 => h1 (Prod.ext h3 (by show j = p; omega))
    simp [E0, this]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
theorem conv_smulr (f g : ℕ → Module.End ℝ Pl) (r : ℝ) (p : ℕ) : conv f (fun q => r • g q) p = r • conv f g p := by
  simp only [conv, mul_smul_comm, smul_sum]
theorem conv_E0r (g : ℕ → Module.End ℝ Pl) (p : ℕ) : conv g E0 p = (-1 : ℝ) • g p := by
  rw [conv, sum_eq_single (p, 0)]
  · first | (show g p * E0 0 = _; rw [E0, ite_eq_left rfl, mul_smul_comm, mul_one]; done) | (simp [E0]; module) | (simp [E0]; exact (neg_one_smul ℝ _).symm)
  · rintro ⟨i, j⟩ h h1
    have h2 : i + j = p := HasAntidiagonal.mem_antidiagonal.1 h
    have : j ≠ 0 := fun h3 => h1 (Prod.ext (by show i = p; omega) h3)
    simp [E0, this]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
theorem cc_d0 (p : ℕ) : conv cs cs p * dP 0 = dP 0 * conv cs cs p + (-2 : ℝ) • cs p := by
  rw [conv_op cs_d0 cs_d0, conv_E0l, conv_E0r]; module
theorem ccc_d0 (p : ℕ) : D3 cs p * dP 0 = dP 0 * D3 cs p + (-3 : ℝ) • conv cs cs p := by
  rw [D3, conv_op cs_d0 cc_d0, conv_E0l, conv_smulr]; module
theorem d0_one : dP 0 1 = 0 := by show pderiv 0 (1 : Pl) = 0; exact Derivation.map_one_eq_zero _
theorem d0_T (q : ℕ) : dP 0 (TPd q 1) = (3 : ℝ) • PPd q 1 := by
  have h := LinearMap.congr_fun (ccc_d0 q) 1
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, d0_one, map_zero] at h
  rw [TPd, LinearMap.smul_apply, map_smul, eq_neg_of_add_eq_zero_left h.symm, PPd, LinearMap.smul_apply]; module
theorem d0_P (q : ℕ) : dP 0 (PPd q 1) = (2 : ℝ) • cP q 1 := by
  have h := LinearMap.congr_fun (cc_d0 q) 1
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, d0_one, map_zero] at h
  have hq : (q.factorial : ℝ) ≠ 0 := by positivity
  rw [PPd, LinearMap.smul_apply, map_smul, eq_neg_of_add_eq_zero_left h.symm, cs, LinearMap.smul_apply, ← neg_smul, smul_smul, smul_smul]
  congr 1; first | (field_simp; done) | (field_simp; norm_num; done) | (field_simp; ring)
theorem d0_X (q : ℕ) : dP 0 (cP q 1) = if q = 0 then (1 : Pl) else 0 := by
  have h : cP q 1 = X q := by simp [cP]
  rw [h]; show pderiv 0 (X q : Pl) = _
  by_cases hq : q = 0
  · subst hq; simp
  · rw [ite_eq_right hq, pderiv_X_of_ne hq]
theorem d0_mul (u f : Pl) : dP 0 (u * f) = dP 0 u * f + u * dP 0 f := by
  show pderiv 0 (u * f) = _
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm f, add_comm]; rfl
theorem TP0 (y : Pl) : TP 0 y = dP 0 (dP 0 (dP 0 y)) := by simp [TP, D3, conv]
theorem PP0 (y : Pl) : PP 0 y = dP 0 (dP 0 y) := by simp [PP, conv]
theorem aP0 (y : Pl) : aP 0 y = dP 0 y := by simp [aP]
theorem leib (q : ℕ) (f : Pl) : TP 0 (TPd q 1 * f) = (if q = 0 then (6 : ℝ) • f else 0) + (18 : ℝ) • (cP q 1 * aP 0 f) + (9 : ℝ) • (PPd q 1 * PP 0 f) + TPd q 1 * TP 0 f := by
  rw [TP0, TP0, PP0, aP0]
  simp only [d0_mul, map_add, d0_T, d0_P, d0_X, map_smul, smul_mul_assoc, smul_add]
  split_ifs
  · simp only [one_mul, d0_one, zero_mul]; module
  · simp only [zero_mul, map_zero]; module
theorem ip_mul (u g w : Pl) : ipP g (u * w) = ipP (ctr u g) w := by rw [ipP_comm, ip_ctr, ipP_comm]
theorem leib_ip (q : ℕ) (g f : Pl) : ipP g (TP 0 (TPd q 1 * f)) = (if q = 0 then 6 * ipP g f else 0) + 18 * ipP (aP q g) (aP 0 f) + 9 * ipP (PP q g) (PP 0 f)
    + ipP (TP q g) (TP 0 f) := by
  rw [leib, map_add, map_add, map_add, map_smul, map_smul, ip_mul, ip_mul, ip_mul, lad1.c, lad2.c, lad3.c, smul_eq_mul, smul_eq_mul]
  split_ifs <;> simp only [map_smul, smul_eq_mul, map_zero]

/-! ### The Hamiltonian -/
/-- `H = ∑_(p<=K) T_p† T_p`; on states of degree at most `K` this is the whole Hamiltonian. -/
noncomputable def HK (K : ℕ) : Module.End ℝ Pl := Lad.Cx TP TPd 3 6 1 K
theorem HK_ap (K : ℕ) (y : Pl) : HK K y = ∑ q ∈ range (K + 1), cw 3 6 q • (TPd q 1 * TP q y) := by
  first | exact Lad.Cx_ap 6 1 K y | (rw [HK, Lad.Cx_ap]; rfl)
theorem HK_ip (K : ℕ) (x y : Pl) : ipP x (HK K y) = ∑ q ∈ range (K + 1), cw 3 6 q * ipP (TP q x) (TP q y) := lad3.Cx_ip 6 1 K x y
theorem HK_symm (K : ℕ) (x y : Pl) : ipP x (HK K y) = ipP y (HK K x) := by
  rw [HK_ip, HK_ip]; exact sum_congr rfl fun q _ => by rw [ipP_comm]
theorem HK_Hq (K : ℕ) (y : Pl) : ipP y (HK K y) = Hq K y := by
  rw [HK_ip, Hq]; exact sum_congr rfl fun q _ => by rw [cw]; push_cast; ring
theorem HK_ext {e K : ℕ} {y : Pl} (hy : WtP y e) (h : e ≤ K) : HK K y = HK e y := by
  rw [HK_ap, HK_ap]
  refine (sum_subset (range_mono (by omega)) fun q _ hq => ?_).symm
  rw [lad3.big hy (by simpa using hq), mul_zero, smul_zero]
theorem HK_wt {e : ℕ} {y : Pl} (hy : WtP y e) (K : ℕ) : WtP (HK K y) e := by
  rw [HK_ap]
  refine IsWeightedHomogeneous.sum _ _ _ fun q _ => wt_smul _ ?_
  rcases Nat.lt_or_ge e q with h | h
  · rw [lad3.big hy h, mul_zero]; exact isWeightedHomogeneous_zero _ _ _
  · have := (lad3.w q).mul (lad3.wt' hy q)
    rwa [Nat.add_sub_cancel' h] at this
theorem HK_hom {N : ℕ} {y : Pl} (hy : y.IsHomogeneous (3 + N)) (K : ℕ) : (HK K y).IsHomogeneous (3 + N) := by
  rw [HK_ap]
  exact IsHomogeneous.sum _ _ _ fun q _ => wt_smul _ ((lad3.h q).mul (lad3.hom hy q))
theorem HK_Z {e K : ℕ} {y : Pl} (hy : WtP y e) (h : e < K) : HK K (ZP y) = ZP (HK K y) := lad3.Cx_Z (by norm_num) 6 hy h fun _ => rfl
theorem HK_Zp {M : ℕ} {ψ : Pl} (hM : WtP ψ M) (m : ℕ) : (ZP ^ m) (HK M ψ) = HK (M + m) ((ZP ^ m) ψ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, ← HK_ext (wt_Zp hM m) (by omega : M + m ≤ M + (m + 1)), HK_Z (wt_Zp hM m) (by omega)]
theorem Lu (p : ℕ) : LP (TPd p 1) = ((3 : ℝ) * p) • TPd (p - 1) 1 := ip_ext fun x => by
  have e := LinearMap.congr_fun (TP_Z p) x
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e
  rw [← ZP_adj, lad3.ip1, e, map_add, ip_Z, show LP 1 = 0 from LP_C 1, map_zero, LinearMap.zero_apply, zero_add, map_smul, map_smul, lad3.ip1]
theorem HK_L {e K : ℕ} {y : Pl} (hy : WtP y e) (h : e ≤ K) : HK K (LP y) = LP (HK K y) := by
  have e1 : ∀ p, TP p (LP y) = LP (TP p y) + TP (p + 1) y := fun p => LinearMap.congr_fun (TP_L p) y
  rw [HK_ap, HK_ap, map_sum]
  have l1 : ∀ p, cw 3 6 p • (TPd p 1 * TP p (LP y)) = cw 3 6 p • (TPd p 1 * LP (TP p y)) + cw 3 6 p • (TPd p 1 * TP (p + 1) y) := fun p => by
    rw [e1, mul_add, smul_add]
  have l2 : ∀ p, LP (cw 3 6 p • (TPd p 1 * TP p y)) = cw 3 6 p • (TPd p 1 * LP (TP p y)) + (cw 3 6 p * (3 * p)) • (TPd (p - 1) 1 * TP p y) := fun p => by
    rw [map_smul, LP_mul, Lu, smul_add, smul_mul_assoc, smul_smul, add_comm]
  rw [sum_congr rfl fun p _ => l1 p, sum_congr rfl fun p _ => l2 p, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [sum_range_succ, sum_range_succ' _ K, lad3.big hy (by omega : e < K + 1)]
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, smul_zero]
  refine sum_congr rfl fun p _ => ?_
  have := cw_succ (κ := 3) (by norm_num) 6 p
  rw [Nat.add_sub_cancel]; congr 1; rw [← this]; push_cast <;> ring

/-- One term of `cross` in terms of the block. -/
theorem bval {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ} (h : Lad S Sd κ) (hκ : 0 < κ) {ν : ℝ} (hν : 0 < ν) {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous (κ + 3)) (h0 : LP φ = 0) :
    Lad.sg S D φ * ((-1) ^ D * Lad.sg S D φ) / (6 * 3 ^ D * D.factorial) * (1 / (1 - (κ : ℝ) / (κ + 3 : ℕ)) ^ (D + 1)) =
      ((κ : ℝ) + 3) / 3 * ν * ((-(κ : ℝ) / 3) ^ D * FT (Gl S κ ν) D φ) := by
  have e : FT (Gl S κ ν) D φ = _ := blk_val h hκ hν hφ h0
  have k0 : (κ : ℝ) ≠ 0 := by positivity
  have k1 : (κ : ℝ) + 3 ≠ 0 := by positivity
  have e1 : 1 - (κ : ℝ) / (κ + 3 : ℕ) = 3 / (κ + 3) := by push_cast; field_simp <;> ring
  have e2 : 1 / 3 + 1 / (κ : ℝ) = (κ + 3) / (3 * κ) := by field_simp <;> ring
  have e3 : (-(κ : ℝ) / 3) ^ D = (-1) ^ D * κ ^ D / 3 ^ D := by rw [neg_div, neg_pow, div_pow]; ring
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  rw [e, e1, e2, e3, div_pow, div_pow, mul_pow, pow_succ, pow_succ]; field_simp <;> ring

section Main
variable {N M : ℕ} {ψ : Pl} {S4 S5 S6 : Finset (ℕ × (ℕ →₀ ℕ))} {φ4 φ5 φ6 : ℕ × (ℕ →₀ ℕ) → Pl} {D4 D5 D6 : ℕ × (ℕ →₀ ℕ) → ℕ}
theorem odd6 {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous 6) (h0 : LP φ = 0) : (-1) ^ D * FT (Gl TP 3 6) D φ = FT (Gl TP 3 6) D φ := by
  have h1 : FT (Gl TP 3 6) D φ = _ := blk_val lad3 (by norm_num) (by norm_num : (0 : ℝ) < 6) hφ h0
  have h2 := lad3.sc_T h0 0 D
  have h3 : TP 0 (TP D φ) = TP D (TP 0 φ) := LinearMap.congr_fun (TP_comm 0 D) φ
  rw [h3, zero_add] at h2
  rcases Nat.even_or_odd D with h | h
  · rw [h.neg_one_pow, one_mul]
  · rw [h.neg_one_pow] at h2
    have : Lad.sg TP D φ = 0 := by have : Lad.sg TP D φ = -1 * Lad.sg TP D φ := h2; linarith
    rw [h1, this]; ring

/-- **`H²` in blocks**, for a highest state of `N ≥ 3` particles. -/
theorem Hsq (hN3 : 3 ≤ N) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) (f4 : Few N 4 M ψ S4 φ4 D4) (f5 : Few N 5 M ψ S5 φ5 D5) (f6 : Few N 6 M ψ S6 φ6 D6) :
    ipP (HK M ψ) (HK M ψ) = Hq M ψ + 3 * ∑ β ∈ S4, (-1 / 3) ^ D4 β * FT (Gl aP 1 1) (D4 β) (φ4 β) + 3 * ∑ β ∈ S5, (-2 / 3) ^ D5 β * FT (Gl PP 2 2) (D5 β) (φ5 β)
      + ∑ β ∈ S6, FT (Gl TP 3 6) (D6 β) (φ6 β) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hN3
  have n0 : (0 : ℝ) < (3 + n' : ℕ) := by positivity
  set ψ' := HK M ψ with hψ'
  have hN' : ψ'.IsHomogeneous (3 + n') := HK_hom hN M
  have hM' : WtP ψ' M := HK_wt hM M
  have h0' : LP ψ' = 0 := by rw [hψ', ← HK_L hM le_rfl, h0, map_zero]
  -- the average of `⟨T_0 ψ, T_0 H ψ⟩`
  have A : HasSum (fun m => wm (3 + n') m * ipP (TP 0 ((ZP ^ m) ψ)) (TP 0 ((ZP ^ m) ψ'))) (2 * (3 + n' : ℕ) * ipP ψ' ψ') := by
    have h := (plane_osc n').avg (C := ((3 + n' : ℕ) : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (homS (lad3.hom hN 0)) (homS (lad3.hom hN' 0))
      (nilp (lad3.wt' hM 0))
    have e : ((3 + n' : ℕ) : ℝ) - n' = 3 := by push_cast; ring
    rw [e] at h
    convert h using 1
    · funext m; rw [lad3.S0Z, lad3.S0Z, wm]
    · have e1 : ∀ j ∈ range (M - 0 + 1), 1 / ((3 : ℝ) ^ j * j.factorial) * ipP ((LP ^ j) (TP 0 ψ)) ((LP ^ j) (TP 0 ψ')) = 6 * (cw 3 6 j * ipP (TP j ψ) (TP j ψ')) := fun j _ => by
        rw [lad3.Lj h0, lad3.Lj h0', zero_add, cw]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have s : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
        have hj : (j.factorial : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc ((-1 : ℝ) ^ j), s, one_mul]; push_cast; field_simp <;> ring
      have e2 : ipP ψ' ψ' = ∑ j ∈ range (M + 1), cw 3 6 j * ipP (TP j ψ) (TP j ψ') :=
        ((HK_ip M ψ ψ').symm.trans (HK_symm M ψ ψ')).symm
      rw [sum_congr rfl e1, ← mul_sum, Nat.sub_zero, ← e2]; push_cast; ring
  -- its four terms
  have B0 := (avg_h hN hM h0 0).mul_left 6
  have B1 := (cross lad1 (by norm_num) (by norm_num) f4 hM).mul_left 18
  have B2 := (cross lad2 (by norm_num) (by norm_num) f5 hM).mul_left 9
  have B3 := cross lad3 (by norm_num) (by norm_num) f6 hM
  have eq : ∀ m, wm (3 + n') m * ipP (TP 0 ((ZP ^ m) ψ)) (TP 0 ((ZP ^ m) ψ')) = 6 * (wm (3 + n') m * tq 0 ((ZP ^ m) ψ)) +
      18 * ∑ q ∈ range (M + m + 1), cw 3 6 q * (wm (3 + n') m * ipP (aP q (TP 0 ((ZP ^ m) ψ))) (aP 0 (TP q ((ZP ^ m) ψ)))) +
      9 * ∑ q ∈ range (M + m + 1), cw 3 6 q * (wm (3 + n') m * ipP (PP q (TP 0 ((ZP ^ m) ψ))) (PP 0 (TP q ((ZP ^ m) ψ)))) +
      ∑ q ∈ range (M + m + 1), cw 3 6 q * (wm (3 + n') m * ipP (TP q (TP 0 ((ZP ^ m) ψ))) (TP 0 (TP q ((ZP ^ m) ψ)))) := fun m => by
    rw [hψ', HK_Zp hM, HK_ap, map_sum, map_sum, mul_sum]
    have e3 : 6 * (wm (3 + n') m * tq 0 ((ZP ^ m) ψ)) = ∑ q ∈ range (M + m + 1), if q = 0 then wm (3 + n') m * ipP (TP 0 ((ZP ^ m) ψ)) (TP q ((ZP ^ m) ψ)) else 0 := by
      have t0 : ∀ y, tq 0 y = ipP (TP 0 y) (TP 0 y) / 6 := fun y => by simp [tq]
      rw [sum_ite_eq', ite_eq_left (mem_range.2 (Nat.succ_pos _)), t0]; ring
    rw [e3, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, leib_ip]
    split_ifs with hq
    · subst hq; rw [show cw 3 6 0 = 1 / 6 by simp [cw]]; ring
    · ring
  have R := ((B0.add B1).add B2).add B3
  have A' := A
  rw [funext eq] at A'
  have U := A'.unique R
  have v1 := sum_congr (rfl : S4 = S4) fun β hβ => bval lad1 (by norm_num) (by norm_num : (0 : ℝ) < 1) (D := D4 β) (f4.st β hβ).1 (f4.st β hβ).2.2.1
  have v2 := sum_congr (rfl : S5 = S5) fun β hβ => bval lad2 (by norm_num) (by norm_num : (0 : ℝ) < 2) (D := D5 β) (f5.st β hβ).1 (f5.st β hβ).2.2.1
  have v3 := sum_congr (rfl : S6 = S6) fun β hβ => bval lad3 (by norm_num) (by norm_num : (0 : ℝ) < 6) (D := D6 β) (f6.st β hβ).1 (f6.st β hβ).2.2.1
  rw [v1, v2, v3, ← mul_sum, ← mul_sum, ← mul_sum] at U
  have o6 : ∑ β ∈ S6, (-((3 : ℕ) : ℝ) / 3) ^ D6 β * FT (Gl TP 3 6) (D6 β) (φ6 β) = ∑ β ∈ S6, FT (Gl TP 3 6) (D6 β) (φ6 β) := by
    refine sum_congr rfl fun β hβ => ?_
    rw [show (-((3 : ℕ) : ℝ) / 3) = -1 by norm_num]; exact odd6 (f6.st β hβ).1 (f6.st β hβ).2.2.1
  rw [o6] at U
  refine mul_left_cancel₀ (by positivity : (2 : ℝ) * (3 + n' : ℕ) ≠ 0) (U.trans ?_)
  push_cast; ring
end Main
end Cert
end MooreReadGap
