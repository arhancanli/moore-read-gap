/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRCtr

/-! One point: `n ≤ 2 + C(n,3)` and `C(n,2) ≤ 1 + 2 C(n,3)` for the density at a point `S`, summed over the
directions of `S` (automatic for states of definite degree). `λ = |S|²`, `d_j = a_j/j!`. -/

namespace MooreReadGap
open Finset

namespace Osc
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a b : Module.End ℝ V} {W : Submodule ℝ V}

theorem apow_bpow (h : Osc ip a b W 1) {φ : V} (hφ : φ ∈ W) (h0 : a φ = 0) (k j : ℕ) :
    (a ^ j) ((b ^ k) φ) = (k.descFactorial j : ℝ) • (b ^ (k - j)) φ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Nat.descFactorial_succ]
    rcases Nat.eq_zero_or_pos (k - j) with hk | hk
    · rw [hk]; simp [h0]
    · obtain ⟨i, hi⟩ : ∃ i, k - j = i + 1 := ⟨k - j - 1, by omega⟩
      rw [hi, h.a_bpow i hφ, h0, map_zero, zero_add, smul_smul, show k - (j + 1) = i by omega]
      congr 1; push_cast; ring

/-- **Integer spectrum without spectral theory**: a combination of the `‖a^j x‖²` is nonnegative if the same combination of
`k(k-1)...(k-j+1)` is nonnegative for every natural number `k`. -/
theorem poly (h : Osc ip a b W 1) {J : ℕ} (α : ℕ → ℝ) (hα : ∀ k : ℕ, 0 ≤ ∑ j ∈ range J, α j * (k.descFactorial j : ℝ)) {K : ℕ} {x : V} (hx : x ∈ W)
    (hK : (a ^ K) x = 0) : 0 ≤ ∑ j ∈ range J, α j * ip ((a ^ j) x) ((a ^ j) x) := by
  obtain ⟨φ, hφ, e⟩ := h.decomp one_ne_zero K hx hK
  have key : ∀ j, ip ((a ^ j) x) ((a ^ j) x) = ∑ k ∈ range K, (k.descFactorial j : ℝ) * (k.factorial * ip (φ k) (φ k)) := fun j => by
    rw [e]; simp only [map_sum, LinearMap.sum_apply, h.apow_bpow (hφ _).1 (hφ _).2]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_eq_single k]
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [h.tower (hφ k).1 (hφ k).1 (hφ k).2 (hφ k).2, if_pos rfl, one_pow, one_mul]
      rcases Nat.lt_or_ge k j with hj | hj
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hj]; simp
      · rw [← Nat.factorial_mul_descFactorial hj]; push_cast; ring
    · intro l _ hl
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases Nat.lt_or_ge k j with hj | hj
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hj]; simp
      rcases Nat.lt_or_ge l j with hj' | hj'
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hj']; simp
      rw [h.tower (hφ _).1 (hφ _).1 (hφ _).2 (hφ _).2, if_neg (by omega)]; ring
    · intro hk'; exact absurd hk hk'
  simp only [key, mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun k _ => ?_
  have h1 : ∑ j ∈ range J, α j * ((k.descFactorial j : ℝ) * (k.factorial * ip (φ k) (φ k))) =
      (∑ j ∈ range J, α j * (k.descFactorial j : ℝ)) * (k.factorial * ip (φ k) (φ k)) := by
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [h1]
  exact mul_nonneg (hα k) (mul_nonneg (by positivity) (h.nonneg _))
end Osc

namespace Cert
open MvPolynomial

theorem dP_eq (i : ℕ) (y : Pl) : dP i y = (1 / (i.factorial : ℝ)) • ctr (X i) y := by
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [ctr_X, aP, LinearMap.smul_apply, smul_smul, one_div_mul_cancel this, one_smul]
theorem dP_big {y : Pl} {e i : ℕ} (hy : WtP y e) (h : e < i) : dP i y = 0 := by rw [dP_eq, ctr_wt0 (wt_X i) hy h, smul_zero]
theorem wt_d {y : Pl} {e : ℕ} (hy : WtP y e) (i : ℕ) : WtP (dP i y) (e - i) := by
  rcases Nat.lt_or_ge e i with h | h
  · rw [dP_big hy h]; exact isWeightedHomogeneous_zero _ _ _
  · rw [dP_eq]; exact wt_smul _ (ctr_wt (wt_X i) (by rwa [Nat.add_sub_cancel' h]))
/-- Families of lowering operators of weight `q`. -/
def Low (F : ℕ → Module.End ℝ Pl) : Prop := ∀ y e, WtP y e → ∀ q, WtP (F q y) (e - q) ∧ (e < q → F q y = 0)
theorem low_d : Low dP := fun _ _ hy q => ⟨wt_d hy q, dP_big hy⟩
theorem low_conv {F G : ℕ → Module.End ℝ Pl} (hF : Low F) (hG : Low G) : Low (conv F G) := fun y e hy q => by
  constructor
  · rw [conv, LinearMap.sum_apply]
    refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
    have := (hF _ _ (hG y e hy x.2).1 x.1).1
    rwa [Nat.sub_sub, add_comm x.2, mem_antidiagonal.1 hx] at this
  · intro h
    rw [conv, LinearMap.sum_apply]
    refine sum_eq_zero fun x hx => ?_
    have h1 := mem_antidiagonal.1 hx
    rcases Nat.lt_or_ge e x.2 with h2 | h2
    · rw [Module.End.mul_apply, (hG y e hy x.2).2 h2, map_zero]
    · exact (hF _ _ (hG y e hy x.2).1 x.1).2 (by omega)

theorem regroup {A : Type*} [AddCommMonoid A] {e J : ℕ} (hJ : e ≤ J) (f : ℕ → ℕ → A) (hz : ∀ i j, e < i + j → f i j = 0) :
    ∑ i ∈ range (J + 1), ∑ j ∈ range (e + 1), f i j = ∑ q ∈ range (e + 1), ∑ x ∈ antidiagonal q, f x.1 x.2 := by
  rw [← sum_product', sum_sigma']
  symm
  refine sum_of_injOn (fun x : (_ : ℕ) × (ℕ × ℕ) => x.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨q, x⟩ h ⟨q', x'⟩ h' (rfl : x = x')
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, HasAntidiagonal.mem_antidiagonal] at h h'
    rw [← h.2, ← h'.2]
  · rintro ⟨q, x⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, HasAntidiagonal.mem_antidiagonal, mem_range] at h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range]; omega
  · intro x _ h
    exact hz _ _ (by_contra fun h' => h ⟨⟨x.1 + x.2, x⟩,
      mem_coe.2 (mem_sigma.2 ⟨mem_range.2 (show x.1 + x.2 < e + 1 by omega), HasAntidiagonal.mem_antidiagonal.2 rfl⟩), rfl⟩)

/-- Orthogonality of the components of different degree. -/
theorem norm_comp {F : ℕ → Module.End ℝ Pl} (hF : Low F) {y : Pl} {e : ℕ} (hy : WtP y e) (r : ℕ → ℝ) :
    ipP (∑ q ∈ range (e + 1), r q • F q y) (∑ q ∈ range (e + 1), r q • F q y) = ∑ q ∈ range (e + 1), r q ^ 2 * ipP (F q y) (F q y) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_eq_single q]
  · ring
  · intro p hp hpq
    have h1 := mem_range.1 hq; have h2 := mem_range.1 hp
    rw [ip_wt (hF y e hy _).1 (hF y e hy _).1 (by omega)]; ring
  · intro h; exact absurd hq h

section Point
variable (κ s ρ : ℝ) (J : ℕ)
/-- Annihilator at the point: `κ ∑_(j<=J) s^j d_j`, completed by a mode `J+1` that the state does not contain. -/
noncomputable def Ap : Module.End ℝ Pl := ∑ j ∈ range (J + 1), (κ * s ^ j) • dP j + ρ • dP (J + 1)
noncomputable def Ad : Module.End ℝ Pl := ∑ j ∈ range (J + 1), (κ * s ^ j) • cs j + ρ • cs (J + 1)

theorem ac_dc (i j : ℕ) (y : Pl) : dP i (cs j y) = cs j (dP i y) + (if i = j then 1 / (i.factorial : ℝ) else 0) • y := by
  have hi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have h := LinearMap.congr_fun (plane_heis.ac i j) y
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at h
  have h1 : ∀ y, dP i y = (1 / (i.factorial : ℝ)) • aP i y := fun y => by rw [dP_eq, ctr_X]
  rw [h1, h1, cs, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, h]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, smul_add, smul_smul]; congr 1; congr 1; field_simp
  · simp only [hij, ↓reduceIte, zero_smul, add_zero, smul_smul]; congr 1; ring

theorem point_osc (h1 : κ ^ 2 * ∑ j ∈ range (J + 1), (s ^ j) ^ 2 / j.factorial + ρ ^ 2 / (J + 1).factorial = 1) :
    Osc ipP (Ap κ s ρ J) (Ad κ s ρ J) ⊤ 1 where
  symm := ipP_comm
  nonneg := ip_nonneg
  adj x y := by
    have : ipP y (Ad κ s ρ J x) = ipP (Ap κ s ρ J y) x := by
      simp only [Ap, Ad, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, ip_cs]
    rw [ipP_comm, this, ipP_comm]
  ha _ _ := trivial
  hb _ _ := trivial
  comm x _ := by
    have hz : ∀ i ∈ range (J + 1), (i = J + 1) = False := fun i hi => by simp [(mem_range.1 hi).ne]
    have hz' : ∀ i ∈ range (J + 1), (J + 1 = i) = False := fun i hi => by simp [(mem_range.1 hi).ne']
    have e1 : ∀ i ∈ range (J + 1), dP i (Ad κ s ρ J x) = Ad κ s ρ J (dP i x) + (κ * s ^ i / i.factorial) • x := fun i hi => by
      simp only [Ad, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, ac_dc, hz i hi, ↓reduceIte, smul_add, sum_add_distrib,
        zero_smul, add_zero, smul_zero]
      have : ∑ j ∈ range (J + 1), (κ * s ^ j) • (if i = j then 1 / (i.factorial : ℝ) else 0) • x = (κ * s ^ i / i.factorial) • x := by
        rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd hi h)]; simp [smul_smul, div_eq_mul_inv]
      rw [this]; abel
    have e2 : dP (J + 1) (Ad κ s ρ J x) = Ad κ s ρ J (dP (J + 1) x) + (ρ / (J + 1).factorial) • x := by
      simp only [Ad, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, ac_dc, ↓reduceIte, smul_add, sum_add_distrib]
      have : ∑ j ∈ range (J + 1), (κ * s ^ j) • (if J + 1 = j then 1 / ((J + 1).factorial : ℝ) else 0) • x = 0 :=
        sum_eq_zero fun j hj => by simp [hz' j hj]
      rw [this, smul_smul, mul_one_div]; abel
    have e3 : Ap κ s ρ J (Ad κ s ρ J x) = Ad κ s ρ J (Ap κ s ρ J x) +
        ((∑ j ∈ range (J + 1), (κ * s ^ j) * (κ * s ^ j / j.factorial)) + ρ * (ρ / (J + 1).factorial)) • x := by
      conv_lhs => rw [Ap]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [e2, sum_congr rfl fun i hi => by rw [e1 i hi]]
      conv_rhs => rw [show Ap κ s ρ J x = ∑ j ∈ range (J + 1), (κ * s ^ j) • dP j x + ρ • dP (J + 1) x by
        simp only [Ap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]]
      simp only [smul_add, sum_add_distrib, map_add, map_sum, map_smul, smul_smul, add_smul, sum_smul]; abel
    rw [e3]; congr 2
    rw [← h1, mul_sum]; congr 1
    · exact sum_congr rfl fun j _ => by ring
    · ring

theorem Ap_comp {F : ℕ → Module.End ℝ Pl} (hF : Low F) {y : Pl} {e : ℕ} (he : e ≤ J) (hy : WtP y e) (μ : ℝ) :
    Ap κ s ρ J (∑ q ∈ range (e + 1), (μ * s ^ q) • F q y) = ∑ q ∈ range (e + 1), (κ * μ * s ^ q) • conv dP F q y := by
  have z : dP (J + 1) (∑ q ∈ range (e + 1), (μ * s ^ q) • F q y) = 0 := by
    rw [map_sum]; exact sum_eq_zero fun q _ => by rw [map_smul, dP_big (hF y e hy q).1 (by omega), smul_zero]
  simp only [Ap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [z, smul_zero, add_zero]
  simp only [map_sum, smul_sum, map_smul]
  rw [regroup he (fun i j => (κ * s ^ i) • (μ * s ^ j) • dP i (F j y)) fun i j hij => by
    have : dP i (F j y) = 0 := by
      rcases Nat.lt_or_ge e j with h | h
      · rw [(hF y e hy j).2 h, map_zero]
      · exact dP_big (hF y e hy j).1 (by omega)
    simp [this]]
  refine sum_congr rfl fun q _ => ?_
  rw [conv, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [smul_smul, Module.End.mul_apply, ← mem_antidiagonal.1 hx, pow_add]; congr 1; ring
end Point

theorem Ap_nil (κ s ρ : ℝ) (J : ℕ) (n : ℕ) : ∀ {y : Pl}, y.IsHomogeneous n → (Ap κ s ρ J ^ (n + 1)) y = 0 := by
  have hs : ∀ {m : ℕ} {x : Pl} (r : ℝ), x.IsHomogeneous m → (r • x).IsHomogeneous m := fun r h => wt_smul r h
  induction n with
  | zero =>
    intro y hy
    have z : ∀ i, dP i y = 0 := fun i => by rw [dP_eq, ctr_wt0 (w := 1) (isHomogeneous_X _ i) hy one_pos, smul_zero]
    simp [Ap, z]
  | succ n ih =>
    intro y hy
    rw [pow_succ, Module.End.mul_apply]
    refine ih ?_
    simp only [Ap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    exact (IsHomogeneous.sum _ _ _ fun i _ => hs _ (hom_d hy i)).add (hs _ (hom_d hy _))

/-- The three norms at the point `t` (`λ = t²`), with the normalisation `e^(-λ)` per particle. -/
theorem point_poly {y : Pl} {n e : ℕ} (hh : y.IsHomogeneous n) (hy : WtP y e) (t : ℝ) (α : ℕ → ℝ)
    (hα : ∀ k : ℕ, 0 ≤ ∑ j ∈ range 4, α j * (k.descFactorial j : ℝ)) :
    0 ≤ α 0 * ipP y y + α 1 * (Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (dP q y) (dP q y)) +
      α 2 * (Real.exp (-t ^ 2) ^ 2 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (conv dP dP q y) (conv dP dP q y)) +
      α 3 * (Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y)) := by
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
  have hO := point_osc κ t ρ e (by
    rw [r2, ← hσ, mul_div_assoc, div_self (by positivity)]; ring)
  have h := hO.poly α hα (x := y) trivial (Ap_nil κ t ρ e n hh)
  have a1 : Ap κ t ρ e y = ∑ q ∈ range (e + 1), (κ * t ^ q) • dP q y := by
    simp only [Ap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [dP_big hy (by omega : e < e + 1), smul_zero, add_zero]
  have a2 : Ap κ t ρ e (Ap κ t ρ e y) = ∑ q ∈ range (e + 1), (κ * κ * t ^ q) • conv dP dP q y := by
    rw [a1, Ap_comp κ t ρ e low_d le_rfl hy κ]
  have a3 : Ap κ t ρ e (Ap κ t ρ e (Ap κ t ρ e y)) = ∑ q ∈ range (e + 1), (κ * (κ * κ) * t ^ q) • D3 dP q y := by
    rw [a2, Ap_comp κ t ρ e (low_conv low_d low_d) le_rfl hy (κ * κ)]; rfl
  have p2 : (Ap κ t ρ e ^ 2) y = Ap κ t ρ e (Ap κ t ρ e y) := by rw [pow_two]; rfl
  have p3 : (Ap κ t ρ e ^ 3) y = Ap κ t ρ e (Ap κ t ρ e (Ap κ t ρ e y)) := by rw [pow_succ, pow_two]; rfl
  simp only [sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_succ (n := 0), range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Module.End.one_apply] at h
  rw [p2, p3, a3, a2, a1, norm_comp low_d hy, norm_comp (low_conv low_d low_d) hy, norm_comp (F := D3 dP) (low_conv low_d (low_conv low_d low_d)) hy] at h
  refine h.trans_eq ?_
  rw [← k2]
  simp only [mul_sum]
  refine congr_arg₂ _ (congr_arg₂ _ (congr_arg₂ _ rfl ?_) ?_) ?_ <;> exact sum_congr rfl fun q _ => by ring

/-- `n ≤ 2 + C(n,3)` at the point `t`. -/
theorem point_one {y : Pl} {n e : ℕ} (hh : y.IsHomogeneous n) (hy : WtP y e) (t : ℝ) :
    Real.exp (-t ^ 2) * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (dP q y) (dP q y) ≤
      2 * ipP y y + 1 / 6 * (Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y)) := by
  have h := point_poly hh hy t (fun j => if j = 0 then 2 else if j = 1 then -1 else if j = 2 then 0 else 1 / 6) (fun k => by
    rcases k with _ | _ | _ | k <;> simp [sum_range_succ, Nat.descFactorial] <;> (try push_cast) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 2, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3])
  norm_num at h ⊢; linarith
/-- `C(n,2) ≤ 1 + 2 C(n,3)` at the point `t`. -/
theorem point_two {y : Pl} {n e : ℕ} (hh : y.IsHomogeneous n) (hy : WtP y e) (t : ℝ) :
    1 / 2 * (Real.exp (-t ^ 2) ^ 2 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (conv dP dP q y) (conv dP dP q y)) ≤
      ipP y y + 1 / 3 * (Real.exp (-t ^ 2) ^ 3 * ∑ q ∈ range (e + 1), (t ^ q) ^ 2 * ipP (D3 dP q y) (D3 dP q y)) := by
  have h := point_poly hh hy t (fun j => if j = 0 then 1 else if j = 1 then 0 else if j = 2 then -1 / 2 else 1 / 3) (fun k => by
    rcases k with _ | _ | _ | k <;> simp [sum_range_succ, Nat.descFactorial] <;> (try push_cast) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 2, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3])
  norm_num at h ⊢; linarith
end Cert
end MooreReadGap
