/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntry5
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The concrete Fock space of the plane.  Polynomials over `ℝ` in the variables `x_0, x_1, …`; the variable `x_m` is the
one-particle function `z^m` (square norm `m!`), `a†_m` multiplies by `x_m`, `a_m = m! ∂/∂x_m`.  `n` bosons are the homogeneous
polynomials of degree `n`; the polynomial degree in the positions is the weighted degree with weight `m` for `x_m`.
All hypotheses of `MREntry5` hold here. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

/-! ### Convolutions of operators -/
section Conv
variable {A : Type*} [Ring A] [Algebra ℝ A]
def conv (f g : ℕ → A) (p : ℕ) : A := ∑ x ∈ antidiagonal p, f x.1 * g x.2
def sh (f : ℕ → A) : ℕ → A
  | 0 => 0
  | p + 1 => f p
def dl (f : ℕ → A) (p : ℕ) : A := ((p + 1 : ℕ) : ℝ) • f (p + 1)
def wg (f : ℕ → A) (p : ℕ) : A := (p : ℝ) • f p
/-- `∑_{i+j+k=p} d_i d_j d_k`. -/
def D3 (d : ℕ → A) : ℕ → A := conv d (conv d d)

theorem conv_shl (f g : ℕ → A) : conv (sh f) g = sh (conv f g) := by
  funext p
  rcases p with _ | p
  · simp [conv, sh]
  · rw [conv, Finset.Nat.sum_antidiagonal_succ]; simp [conv, sh]
theorem conv_shr (f g : ℕ → A) : conv f (sh g) = sh (conv f g) := by
  funext p
  rcases p with _ | p
  · simp [conv, sh]
  · rw [conv, Finset.Nat.sum_antidiagonal_succ']; simp [conv, sh]
theorem conv_wg (f g : ℕ → A) (p : ℕ) : conv (wg f) g p + conv f (wg g) p = wg (conv f g) p := by
  simp only [conv, wg, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← mem_antidiagonal.mp hx, smul_mul_assoc, mul_smul_comm, ← add_smul]; push_cast; rfl
theorem conv_dl (f g : ℕ → A) (p : ℕ) : conv (dl f) g p + conv f (dl g) p = dl (conv f g) p := by
  have h := conv_wg f g (p + 1)
  rw [conv, conv, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'] at h
  simp only [wg, Nat.cast_zero, zero_smul, zero_mul, mul_zero, zero_add] at h
  exact h
theorem conv_addr (f g h : ℕ → A) (p : ℕ) : conv f (fun q => g q + h q) p = conv f g p + conv f h p := by
  simp only [conv, mul_add, sum_add_distrib]
theorem conv_op {f g F G : ℕ → A} {Z : A} (hf : ∀ p, f p * Z = Z * f p + F p) (hg : ∀ p, g p * Z = Z * g p + G p) (p : ℕ) :
    conv f g p * Z = Z * conv f g p + (conv F g p + conv f G p) := by
  simp only [conv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc, hg, mul_add, ← mul_assoc, hf, add_mul]; simp only [mul_assoc, add_assoc]
theorem conv_swap {f g : ℕ → A} (h : ∀ i j, f i * g j = g j * f i) (p : ℕ) : conv f g p = conv g f p := by
  rw [conv, ← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun x _ => h _ _
theorem conv_commute {x : A} {f g : ℕ → A} (hf : ∀ i, x * f i = f i * x) (hg : ∀ i, x * g i = g i * x) (p : ℕ) :
    x * conv f g p = conv f g p * x := by
  simp only [conv, sum_mul, mul_sum]
  exact sum_congr rfl fun y _ => by rw [← mul_assoc, hf, mul_assoc, hg, mul_assoc]

theorem D3_sh {d : ℕ → A} {Z : A} (h : ∀ p, d p * Z = Z * d p + sh d p) (p : ℕ) :
    D3 d p * Z = Z * D3 d p + (3 : ℝ) • sh (D3 d) p := by
  have h2 : ∀ q, conv d d q * Z = Z * conv d d q + (sh (conv d d) q + sh (conv d d) q) := fun q => by
    rw [conv_op h h, conv_shl, conv_shr]
  rw [D3, conv_op h h2, conv_shl, conv_addr, conv_shr]
  congr 1; module
theorem D3_dl {d : ℕ → A} {Z : A} (h : ∀ p, d p * Z = Z * d p + dl d p) (p : ℕ) :
    D3 d p * Z = Z * D3 d p + dl (D3 d) p := by
  have h2 : ∀ q, conv d d q * Z = Z * conv d d q + dl (conv d d) q := fun q => by rw [conv_op h h, conv_dl]
  rw [D3, conv_op h h2, conv_dl]
theorem D3_wg {d : ℕ → A} {Z : A} (h : ∀ p, d p * Z = Z * d p + wg d p) (p : ℕ) :
    D3 d p * Z = Z * D3 d p + wg (D3 d) p := by
  have h2 : ∀ q, conv d d q * Z = Z * conv d d q + wg (conv d d) q := fun q => by rw [conv_op h h, conv_wg]
  rw [D3, conv_op h h2, conv_wg]
theorem D3_commute {x : A} {d : ℕ → A} (h : ∀ i, x * d i = d i * x) (p : ℕ) : x * D3 d p = D3 d p * x :=
  conv_commute h (conv_commute h h) p
end Conv

/-! ### The operators -/
/-- The Fock space of the plane (real coefficients). -/
abbrev Pl := MvPolynomial ℕ ℝ
noncomputable def dP (i : ℕ) : Module.End ℝ Pl := (pderiv i : Derivation ℝ Pl Pl).toLinearMap
/-- `a†_m`: a boson in the state `z^m`. -/
noncomputable def cP (i : ℕ) : Module.End ℝ Pl := LinearMap.mulLeft ℝ (X i)
/-- `a_m = m! ∂/∂x_m`. -/
noncomputable def aP (i : ℕ) : Module.End ℝ Pl := (i.factorial : ℝ) • dP i
/-- `T̃_p = p! ∑_{i+j+k=p} ∂_i ∂_j ∂_k = ∑ p!/(i!j!k!) a_i a_j a_k` (`TP_tri`). -/
noncomputable def TP (p : ℕ) : Module.End ℝ Pl := (p.factorial : ℝ) • D3 dP p
noncomputable def cs (i : ℕ) : Module.End ℝ Pl := (1 / (i.factorial : ℝ)) • cP i
/-- `T̃_p†`: three bosons in `(z_1+z_2+z_3)^p`. -/
noncomputable def TPd (p : ℕ) : Module.End ℝ Pl := (p.factorial : ℝ) • D3 cs p
/-- `∑_i z_i` (raising). -/
noncomputable def ZP : Module.End ℝ Pl := (mkDerivation ℝ fun i => (X (i + 1) : Pl)).toLinearMap
/-- `∑_i ∂/∂z_i` (lowering): `x_m ↦ m x_{m-1}`. -/
noncomputable def LP : Module.End ℝ Pl := (mkDerivation ℝ fun i : ℕ => ((i : ℝ) • X (i - 1) : Pl)).toLinearMap
/-- Degree in the positions: `x_m ↦ m x_m`. -/
noncomputable def EP : Module.End ℝ Pl := (mkDerivation ℝ fun i : ℕ => ((i : ℝ) • X i : Pl)).toLinearMap
/-- The vacuum component. -/
noncomputable def epsP : Pl →ₗ[ℝ] ℝ where
  toFun f := constantCoeff f
  map_add' := map_add _
  map_smul' r f := by simp [smul_eq_C_mul]

theorem der_comm {D₁ D₂ : Derivation ℝ Pl Pl} (D₃ : Derivation ℝ Pl Pl) {F : Module.End ℝ Pl} (hF : ∀ x, F x = D₃ x)
    (h : ∀ j, D₁ (D₂ (X j)) - D₂ (D₁ (X j)) = D₃ (X j)) : D₁.toLinearMap * D₂.toLinearMap = D₂.toLinearMap * D₁.toLinearMap + F := by
  have e : ⁅D₁, D₂⁆ = D₃ := MvPolynomial.derivation_ext fun j => by rw [Derivation.commutator_apply]; exact h j
  refine LinearMap.ext fun x => ?_
  have h1 : D₁ (D₂ x) - D₂ (D₁ x) = D₃ x := by rw [← e, Derivation.commutator_apply]
  show D₁ (D₂ x) = D₂ (D₁ x) + F x
  rw [hF, ← h1]; abel

theorem dP_Z (p : ℕ) : dP p * ZP = ZP * dP p + sh dP p := by
  rcases p with _ | p
  · refine der_comm 0 (fun x => rfl) fun j => ?_
    simp only [mkDerivation_X, pderiv_X, Pi.single_apply]
    by_cases h : j = 0 <;> simp [h]
  · refine der_comm (pderiv p) (fun x => rfl) fun j => ?_
    simp only [mkDerivation_X, pderiv_X, Pi.single_apply]
    by_cases h : j = p + 1 <;> by_cases h' : j = p <;> simp [h, h']
theorem dP_L (p : ℕ) : dP p * LP = LP * dP p + dl dP p := by
  refine der_comm (((p + 1 : ℕ) : ℝ) • pderiv (p + 1)) (fun x => rfl) fun j => ?_
  simp only [mkDerivation_X, Derivation.map_smul, Derivation.smul_apply, pderiv_X, Pi.single_apply]
  rcases j with _ | j
  · by_cases h : 0 = p
    · subst h; simp
    · simp [h]
  · by_cases h : j = p
    · subst h; simp
    · by_cases h' : j + 1 = p
      · subst h'; simp
      · simp [h, h']
theorem dP_E (p : ℕ) : dP p * EP = EP * dP p + wg dP p := by
  refine der_comm ((p : ℝ) • pderiv p) (fun x => rfl) fun j => ?_
  simp only [mkDerivation_X, Derivation.map_smul, Derivation.smul_apply, pderiv_X, Pi.single_apply]
  by_cases h : j = p <;> simp [h]
theorem dP_comm (i j : ℕ) : dP i * dP j = dP j * dP i := by
  have e : ∀ (D : Derivation ℝ Pl Pl) (P : Prop) [Decidable P], D (if P then 1 else 0) = 0 := by
    intro D P _; split_ifs <;> simp
  refine (der_comm (F := 0) 0 (fun x => rfl) fun k => ?_).trans (add_zero _)
  simp only [pderiv_X, Pi.single_apply, e]; simp

theorem eps_Z (x : Pl) : epsP (ZP x) = 0 := by
  show constantCoeff (mkDerivation ℝ (fun i => (X (i + 1) : Pl)) x) = 0
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [Derivation.leibniz, mkDerivation_X]; simp [hp]
theorem eps_L (x : Pl) : epsP (LP x) = 0 := by
  show constantCoeff (mkDerivation ℝ (fun i : ℕ => ((i : ℝ) • X (i - 1) : Pl)) x) = 0
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [Derivation.leibniz, mkDerivation_X]; simp [hp, smul_eq_C_mul]
theorem eps_E (x : Pl) : epsP (EP x) = 0 := by
  show constantCoeff (mkDerivation ℝ (fun i : ℕ => ((i : ℝ) • X i : Pl)) x) = 0
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [Derivation.leibniz, mkDerivation_X]; simp [hp, smul_eq_C_mul]

theorem aP_Z (i : ℕ) : aP i * ZP = ZP * aP i + (i : ℝ) • aP (i - 1) := by
  rw [aP, smul_mul_assoc, dP_Z, smul_add, mul_smul_comm]
  rcases i with _ | i
  · simp [sh]
  · simp only [sh, aP, Nat.add_sub_cancel, smul_smul, Nat.factorial_succ, Nat.cast_mul]
theorem aP_L (i : ℕ) : aP i * LP = LP * aP i + aP (i + 1) := by
  rw [aP, smul_mul_assoc, dP_L, smul_add, mul_smul_comm, dl, smul_smul, aP, Nat.factorial_succ]; push_cast; rw [mul_comm ((i : ℝ) + 1)]
theorem aP_E (i : ℕ) : aP i * EP = EP * aP i + (i : ℝ) • aP i := by
  rw [aP, smul_mul_assoc, dP_E, smul_add, mul_smul_comm, wg, smul_comm]
/-- `[T_p, Z] = 3p T_{p-1}`. -/
theorem TP_Z (p : ℕ) : TP p * ZP = ZP * TP p + (3 * p : ℝ) • TP (p - 1) := by
  rw [TP, smul_mul_assoc, D3_sh dP_Z, smul_add, mul_smul_comm]
  rcases p with _ | p
  · simp [sh]
  · simp only [sh, TP, Nat.add_sub_cancel, smul_smul, Nat.factorial_succ, Nat.cast_mul]; congr 2; ring
/-- `[T_p, L] = T_{p+1}`. -/
theorem TP_L (p : ℕ) : TP p * LP = LP * TP p + TP (p + 1) := by
  rw [TP, smul_mul_assoc, D3_dl dP_L, smul_add, mul_smul_comm, dl, smul_smul, TP, Nat.factorial_succ]; push_cast; rw [mul_comm ((p : ℝ) + 1)]
theorem TP_E (p : ℕ) : TP p * EP = EP * TP p + (p : ℝ) • TP p := by
  rw [TP, smul_mul_assoc, D3_wg dP_E, smul_add, mul_smul_comm, wg, smul_comm]
theorem TP_comm (p q : ℕ) : TP p * TP q = TP q * TP p := by
  have h : ∀ i, D3 dP p * dP i = dP i * D3 dP p := fun i => (D3_commute (fun j => dP_comm i j) p).symm
  simp only [TP, smul_mul_smul_comm, D3_commute h q, mul_comm]

/-- **The plane satisfies the relations of `MREntry5`.** -/
theorem plane_heis : Heis aP cP where
  ac i j := by
    refine LinearMap.ext fun f => ?_
    show (i.factorial : ℝ) • pderiv i (X j * f) = X j * ((i.factorial : ℝ) • pderiv i f) + (if i = j then (i.factorial : ℝ) else 0) • f
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_smul_comm, smul_add]
    by_cases h : i = j
    · subst h; rw [pderiv_X_self, if_pos rfl, mul_one]
    · rw [pderiv_X_of_ne (Ne.symm h), if_neg h, mul_zero, zero_smul, smul_zero]
  aa i j := by simp only [aP, smul_mul_smul_comm, dP_comm i j, mul_comm]

/-! ### The inner product -/
/-- `‖x^m‖² = ∏_i (i!)^{m_i} m_i!`. -/
noncomputable def nrm (m : ℕ →₀ ℕ) : ℝ := m.prod fun i k => (i.factorial : ℝ) ^ k * (k.factorial : ℝ)
theorem nrm_pos (m : ℕ →₀ ℕ) : 0 < nrm m := prod_pos fun i _ => by positivity
theorem nrm_zero : nrm 0 = 1 := by simp [nrm]
theorem nrm_add (j : ℕ) (m : ℕ →₀ ℕ) : nrm (m + Finsupp.single j 1) = j.factorial * (m j + 1) * nrm m := by
  have h1 := Finsupp.prod_of_support_subset (m + Finsupp.single j 1) (s := insert j m.support) (fun i hi => by
    by_cases h : i = j
    · simp [h]
    · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h), add_zero] at hi
      simp [hi]) (fun i k => (i.factorial : ℝ) ^ k * (k.factorial : ℝ)) (by simp)
  have h2 := Finsupp.prod_of_support_subset m (s := insert j m.support) (subset_insert _ _)
    (fun i k => (i.factorial : ℝ) ^ k * (k.factorial : ℝ)) (by simp)
  rw [nrm, h1, nrm, h2]
  have h3 : ∀ i ∈ insert j m.support, (i.factorial : ℝ) ^ ((m + Finsupp.single j 1 : ℕ →₀ ℕ) i) * (((m + Finsupp.single j 1 : ℕ →₀ ℕ) i).factorial : ℝ)
      = (if j = i then ((j.factorial : ℝ) * (m j + 1)) else 1) * ((i.factorial : ℝ) ^ (m i) * ((m i).factorial : ℝ)) := by
    intro i _
    by_cases h : j = i
    · subst h; simp [Nat.factorial_succ, pow_succ]; ring
    · simp [Finsupp.single_apply, h]
  rw [prod_congr rfl h3, prod_mul_distrib, prod_ite_eq, if_pos (mem_insert_self _ _)]

noncomputable def ipF (f g : Pl) : ℝ := ∑ m ∈ f.support, f.coeff m * g.coeff m * nrm m
theorem ipF_eq (f g : Pl) {s : Finset (ℕ →₀ ℕ)} (hs : f.support ⊆ s) : ipF f g = ∑ m ∈ s, f.coeff m * g.coeff m * nrm m := by
  refine sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; simp
theorem ipF_comm (f g : Pl) : ipF f g = ipF g f := by
  classical
  rw [ipF_eq f g (subset_union_left (s₂ := g.support)), ipF_eq g f (subset_union_right (s₁ := f.support))]
  exact sum_congr rfl fun m _ => by ring
theorem ipF_addr (f g h : Pl) : ipF f (g + h) = ipF f g + ipF f h := by
  rw [ipF, ipF, ipF, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; ring
theorem ipF_smulr (r : ℝ) (f g : Pl) : ipF f (r • g) = r • ipF f g := by
  rw [ipF, ipF, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun m _ => by rw [coeff_smul, smul_eq_mul]; ring
/-- The inner product of the Fock space: monomials are orthogonal, `‖x^m‖² = nrm m`. -/
noncomputable def ipP : Pl →ₗ[ℝ] Pl →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ ipF
  (fun f g h => by rw [ipF_comm, ipF_addr, ipF_comm h, ipF_comm h]) (fun r f g => by rw [ipF_comm, ipF_smulr, ipF_comm g])
  ipF_addr ipF_smulr
theorem ipP_comm (f g : Pl) : ipP f g = ipP g f := ipF_comm f g
theorem ipP_X (j : ℕ) (f g : Pl) : ipP (X j * f) g = ipP f (aP j g) := by
  show ipF (X j * f) g = ipF f ((j.factorial : ℝ) • pderiv j g)
  rw [ipF, support_X_mul, sum_map, ipF]
  refine sum_congr rfl fun m _ => ?_
  rw [addLeftEmbedding_apply, coeff_X_mul, coeff_smul, coeff_pderiv, add_comm (Finsupp.single j 1) m, nrm_add, smul_eq_mul]; ring
theorem ip_cP (i : ℕ) (x y : Pl) : ipP x (cP i y) = ipP (aP i x) y := by
  rw [ipP_comm, ipP_comm (aP i x)]; exact ipP_X i y x
theorem ip_cs (i : ℕ) (x y : Pl) : ipP x (cs i y) = ipP (dP i x) y := by
  have h : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [cs, LinearMap.smul_apply, map_smul, ip_cP, aP, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_smul, one_div_mul_cancel h, one_smul]
theorem ip_conv {f g f' g' : ℕ → Module.End ℝ Pl} (hf : ∀ i x y, ipP x (f' i y) = ipP (f i x) y) (hg : ∀ i x y, ipP x (g' i y) = ipP (g i x) y)
    (h : ∀ i j, f i * g j = g j * f i) (p : ℕ) (x y : Pl) : ipP x (conv f' g' p y) = ipP (conv f g p x) y := by
  simp only [conv, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Module.End.mul_apply, hf, hg, h, Module.End.mul_apply]
theorem plane_adj : Adj ipP aP cP TP TPd where
  c := ip_cP
  T p x y := by
    rw [TPd, LinearMap.smul_apply, map_smul, TP, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    congr 1
    exact ip_conv ip_cs (ip_conv ip_cs ip_cs dP_comm) (fun i j => conv_commute (dP_comm i) (dP_comm i) j) p x y
theorem ip_one (x : Pl) : ipP 1 x = epsP x := by
  show ipF 1 x = constantCoeff x
  rw [ipF_eq 1 x (s := {0}) (fun m hm => by
    rw [mem_support_iff, coeff_one] at hm; rw [mem_singleton]; by_contra h; exact hm (if_neg (Ne.symm h))), sum_singleton, nrm_zero, constantCoeff_eq]; simp

/-! ### Overlaps -/
/-- `t(p,L) = ⟨0| a_L T̃_p |ψ⟩`. -/
noncomputable def ovP (ψ : Pl) : Ov := fun p L => epsP (wd aP L (TP p ψ))
theorem ov_up (ψ : Pl) : ovP (ZP ψ) = up (ovP ψ) := up_eq aP_Z TP_Z eps_Z ψ
theorem ov_iter (ψ : Pl) (k : ℕ) : ovP ((ZP ^ k) ψ) = up^[k] (ovP ψ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ov_up, ih, Function.iterate_succ_apply']

theorem hom_d {n : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous (n + 1)) (i : ℕ) : (dP i ψ).IsHomogeneous n := h.pderiv
theorem hom_a {n : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous (n + 1)) (i : ℕ) : (aP i ψ).IsHomogeneous n := by
  have := (homogeneousSubmodule ℕ ℝ n).smul_mem (i.factorial : ℝ) ((mem_homogeneousSubmodule _ _).mpr (hom_d h i))
  exact (mem_homogeneousSubmodule _ _).mp this
theorem hom_conv {f g : ℕ → Module.End ℝ Pl} {a b c : ℕ} (hf : ∀ i ψ, IsHomogeneous ψ b → IsHomogeneous (f i ψ) c)
    (hg : ∀ i ψ, IsHomogeneous ψ a → IsHomogeneous (g i ψ) b) (p : ℕ) {ψ : Pl} (h : ψ.IsHomogeneous a) : (conv f g p ψ).IsHomogeneous c := by
  rw [conv, LinearMap.sum_apply]
  exact IsHomogeneous.sum _ _ _ fun x _ => hf _ _ (hg _ _ h)
theorem hom_T {n : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous (n + 3)) (p : ℕ) : (TP p ψ).IsHomogeneous n := by
  have h1 : (D3 dP p ψ).IsHomogeneous n := hom_conv (b := n + 1) (fun i ψ h => hom_d h i)
    (fun q ψ h => hom_conv (b := n + 2) (fun i ψ h => hom_d h i) (fun i ψ h => hom_d h i) q h) p h
  exact (mem_homogeneousSubmodule _ _).mp ((homogeneousSubmodule ℕ ℝ n).smul_mem (p.factorial : ℝ) ((mem_homogeneousSubmodule _ _).mpr h1))
theorem hom_wd {n : ℕ} (L : List ℕ) {ψ : Pl} (h : ψ.IsHomogeneous (n + L.length)) : (wd aP L ψ).IsHomogeneous n := by
  induction L generalizing n with
  | nil => simpa [wd] using h
  | cons i L ih => rw [wd_cons]; exact hom_a (ih (n := n + 1) (by rw [List.length_cons] at h; convert h using 1; ring)) i
theorem plane_ov {s : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous (s + 3)) : HasOv aP TP 1 s ψ (ovP ψ) := by
  intro p L hL
  have h0 : (wd aP L (TP p ψ)).IsHomogeneous 0 := hom_wd L (by rw [hL, zero_add]; exact hom_T h p)
  have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)
  rw [ovP, h1]
  show _ = (constantCoeff (C _)) • (1 : Pl)
  rw [constantCoeff_C, smul_eq_C_mul, mul_one]
theorem hom_der {f : ℕ → Pl} (hf : ∀ i, (f i).IsHomogeneous 1) {n : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous n) :
    (mkDerivation ℝ f ψ).IsHomogeneous n := by
  rw [ψ.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hd : m.degree = n := by
    have := h (mem_support_iff.mp hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [mkDerivation_monomial, Finsupp.sum]
  refine (mem_homogeneousSubmodule _ _).mp ((homogeneousSubmodule ℕ ℝ n).smul_mem _ ((mem_homogeneousSubmodule _ _).mpr ?_))
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h2 : (m - Finsupp.single i 1) + Finsupp.single i 1 = m := by
    ext j; by_cases hj : i = j
    · subst hj; simp [Nat.sub_add_cancel h1]
    · simp [Finsupp.single_apply, hj]
  have h3 : (m - Finsupp.single i 1).degree + 1 = n := by
    rw [← hd]; conv_rhs => rw [← h2, map_add, Finsupp.degree_single]
  rw [smul_eq_mul, ← h3]
  exact (isHomogeneous_monomial _ rfl).mul (hf i)
theorem hom_Z {n : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous n) (k : ℕ) : ((ZP ^ k) ψ).IsHomogeneous n := by
  induction k with
  | zero => exact h
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hom_der (fun i => isHomogeneous_X _ _) ih

/-- A state of degree `D` in the positions: weight `m` for the variable `x_m`. -/
def IsDeg (ψ : Pl) (D : ℕ) : Prop := EP ψ = (D : ℝ) • ψ
theorem isDeg_of_weighted {ψ : Pl} {D : ℕ} (h : IsWeightedHomogeneous (fun i : ℕ => i) ψ D) : IsDeg ψ D := by
  have hE : ∀ x, EP x = mkDerivation ℝ (fun i : ℕ => ((i : ℝ) • X i : Pl)) x := fun _ => rfl
  have key : ∀ (m : ℕ →₀ ℕ) (c : ℝ), EP (monomial m c) = ((Finsupp.weight (fun i : ℕ => i) m : ℕ) : ℝ) • monomial m c := by
    intro m c
    induction m using Finsupp.induction_linear generalizing c with
    | zero => simp [hE]
    | add m m' h1 h2 =>
      have e : (monomial (m + m') c : Pl) = monomial m c * monomial m' 1 := by rw [monomial_mul, mul_one]
      have h1' := h1 c
      have h2' := h2 1
      simp only [hE] at h1' h2' ⊢
      rw [e, Derivation.leibniz, h1', h2', map_add, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm (monomial m' 1), ← add_smul]
      push_cast; rw [add_comm]
    | single i k =>
      have h3 : ∀ k : ℕ, EP ((X i : Pl) ^ k) = ((k * i : ℕ) : ℝ) • (X i : Pl) ^ k := by
        intro k
        induction k with
        | zero => simp [hE]
        | succ k ih =>
          simp only [hE] at ih ⊢
          rw [pow_succ, Derivation.leibniz, ih, mkDerivation_X, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm (X i), ← add_smul]
          congr 1; push_cast; ring
      rw [show (monomial (Finsupp.single i k) c : Pl) = c • X i ^ k by rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one], map_smul, h3,
        smul_comm, Finsupp.weight_single, smul_eq_mul]
  rw [IsDeg]
  conv_lhs => rw [ψ.as_sum, map_sum]
  conv_rhs => rw [ψ.as_sum, smul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [key, h (mem_support_iff.mp hm)]

theorem ov_deg {ψ : Pl} {D : ℕ} (h : IsDeg ψ D) : Deg D (ovP ψ) := by
  have key : ∀ (L : List ℕ) (W : Module.End ℝ Pl) (x : Pl), epsP (W (wd aP L (EP x))) = epsP (W (EP (wd aP L x))) + (L.sum : ℝ) * epsP (W (wd aP L x)) := by
    intro L
    induction L with
    | nil => intro W x; simp [wd]
    | cons i L ih =>
      intro W x
      have h1 := ih (W * aP i) x
      simp only [Module.End.mul_apply] at h1
      have h2 : aP i (EP (wd aP L x)) = EP (aP i (wd aP L x)) + (i : ℝ) • aP i (wd aP L x) := by
        simpa using LinearMap.congr_fun (aP_E i) (wd aP L x)
      simp only [wd_cons, Module.End.mul_apply, h1, h2, map_add, map_smul, smul_eq_mul, List.sum_cons]; push_cast; ring
  intro p A hA
  have h1 := key A 1 (TP p ψ)
  have h2 : TP p (EP ψ) = EP (TP p ψ) + (p : ℝ) • TP p ψ := by simpa using LinearMap.congr_fun (TP_E p) ψ
  have h3 : EP (TP p ψ) = ((D : ℝ) - p) • TP p ψ := by
    rw [h, map_smul] at h2; rw [sub_smul, h2]; abel
  simp only [Module.End.one_apply, eps_E, zero_add, h3, map_smul, smul_eq_mul] at h1
  have h4 : ((D : ℝ) - p - A.sum) * ovP ψ p A = 0 := by rw [ovP]; linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact absurd (by have : ((p + A.sum : ℕ) : ℝ) = D := by rw [Nat.cast_add]; linarith
                     exact_mod_cast this) hA
  · exact h5

end Cert
end MooreReadGap
