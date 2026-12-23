/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRDens

/-! The few-body density of a highest state, final form (`dens`): for a highest state `ψ` of `N` particles there are finitely many highest
`n`-body states `φ_β` with  `∑_m w_m ⟨u(∂)Z^m ψ, v(∂)Z^m ψ⟩ = (N/n) ∑_β (n^k k!)⁻¹ ⟨u, Z^k φ_β⟩⟨v, Z^k φ_β⟩`, `k = d - D_β`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

theorem homS {n : ℕ} {x : Pl} (h : x.IsHomogeneous n) : x ∈ homogeneousSubmodule ℕ ℝ n := (mem_homogeneousSubmodule _ _).2 h
theorem tw_smul (ψ u : Pl) (r : ℝ) (m : ℕ) : tw ψ (r • u) m = r • tw ψ u m := by simp [tw]
theorem tw_sum {ι : Type*} (ψ : Pl) (s : Finset ι) (f : ι → Pl) (m : ℕ) : tw ψ (∑ i ∈ s, f i) m = ∑ i ∈ s, tw ψ (f i) m := by
  simp [tw, map_sum, LinearMap.sum_apply]

/-- The `m`-th term of the average of `|u⟩⟨v|`. -/
noncomputable def Rt (N : ℕ) (ψ u v : Pl) (m : ℕ) : ℝ := wm N m * ipP (tw ψ u m) (tw ψ v m)
theorem Rt_comm (N : ℕ) (ψ u v : Pl) : Rt N ψ u v = Rt N ψ v u := funext fun m => by rw [Rt, Rt, ipP_comm]

/-- **Invariance of the average**: `R(u, Z v) = R(L u, v)`; the partial sums telescope. -/
theorem tele {N : ℕ} {ψ : Pl} (hN0 : 0 < N) (hN : ψ.IsHomogeneous N) (h0 : LP ψ = 0) {u v : Pl} (hu : Sm N (tw ψ u)) (hv : Sm N (tw ψ v))
    (hZ : Sm N (tw ψ (ZP v))) {s : ℝ} (hs : HasSum (Rt N ψ (LP u) v) s) : HasSum (Rt N ψ u (ZP v)) s := by
  set t : ℕ → ℝ := fun m => wm N m * ipP (tw ψ u m) (((N : ℝ) * m) • tw ψ v (m - 1)) with ht
  have key : ∀ m, Rt N ψ u (ZP v) m = Rt N ψ (LP u) v m + (t m - t (m + 1)) := fun m => by
    have h1 : ipP (tw ψ u m) (LP (tw ψ v m)) = ipP (tw ψ u (m + 1)) (tw ψ v m) - ipP (tw ψ (LP u) m) (tw ψ v m) := by
      rw [← ZP_adj, tw_up, map_sub, LinearMap.sub_apply]
    have h2 : t (m + 1) = wm N m * ipP (tw ψ u (m + 1)) (tw ψ v m) := by
      simp only [ht, Nat.add_sub_cancel, map_smul, smul_eq_mul]
      rw [← wm_succ hN0 m]; push_cast; ring
    rw [h2, Rt, Rt, tw_succ hN h0, map_sub, h1]; simp only [ht]; ring
  have t0 : Tendsto t atTop (𝓝 0) := (hu.summable (hv.shift hN0)).tendsto_atTop_zero
  refine ((hu.summable hZ).hasSum_iff_tendsto_nat).2 ?_
  have h3 : ∀ K, ∑ m ∈ range K, wm N m * ipP (tw ψ u m) (tw ψ (ZP v) m) = ∑ m ∈ range K, Rt N ψ (LP u) v m - t K := fun K => by
    have h4 : ∑ m ∈ range K, wm N m * ipP (tw ψ u m) (tw ψ (ZP v) m) = ∑ m ∈ range K, (Rt N ψ (LP u) v m + (t m - t (m + 1))) :=
      sum_congr rfl fun m _ => key m
    rw [h4, sum_add_distrib, sum_range_sub']
    have : t 0 = 0 := by simp [ht]
    rw [this]; ring
  have := hs.tendsto_sum_nat.sub t0
  rw [sub_zero] at this
  exact this.congr fun K => (h3 K).symm

section
variable {n n' M : ℕ} {ψ : Pl}

theorem towR (hn : 0 < n) (hN : ψ.IsHomogeneous (n + n')) (hM : WtP ψ M) (h0 : LP ψ = 0) (l : ℕ) : ∀ (k : ℕ) {φ φ' : Pl}, φ.IsHomogeneous n →
    φ'.IsHomogeneous n → LP φ = 0 → LP φ' = 0 → ∀ {r : ℝ}, HasSum (Rt (n + n') ψ φ φ') r →
    HasSum (Rt (n + n') ψ ((ZP ^ k) φ) ((ZP ^ l) φ')) (if k = l then (n : ℝ) ^ k * k.factorial * r else 0) := by
  have hnn : 0 < n + n' := by omega
  have z : ∀ v, HasSum (Rt (n + n') ψ 0 v) 0 := fun v => by
    have : Rt (n + n') ψ 0 v = fun _ => 0 := funext fun m => by simp [Rt, tw]
    rw [this]; exact hasSum_zero
  have S : ∀ {φ : Pl}, φ.IsHomogeneous n → LP φ = 0 → ∀ k, Sm (n + n') (tw ψ ((ZP ^ k) φ)) := fun h h1 k => tw_sm hn hN hM h0 h h1 k
  have e : ∀ (k : ℕ) (φ : Pl), (ZP ^ (k + 1)) φ = ZP ((ZP ^ k) φ) := fun k φ => by rw [pow_succ']; rfl
  induction l with
  | zero =>
    intro k φ φ' hφ hφ' h1 h1' r hr
    rcases k with _ | k
    · simpa using hr
    · rw [if_neg (by omega), Rt_comm, e]
      refine tele hnn hN h0 (S hφ' h1' 0) (S hφ h1 k) (by rw [← e]; exact S hφ h1 (k + 1)) ?_
      rw [pow_zero, Module.End.one_apply, h1']; exact z _
  | succ l ih =>
    intro k φ φ' hφ hφ' h1 h1' r hr
    rw [e l φ']
    refine tele hnn hN h0 (S hφ h1 k) (S hφ' h1' l) (by rw [← e]; exact S hφ' h1' (l + 1)) ?_
    rcases k with _ | k
    · rw [if_neg (by omega), pow_zero, Module.End.one_apply, h1]; exact z _
    · have h2 : LP ((ZP ^ (k + 1)) φ) = ((n : ℝ) * (k + 1)) • (ZP ^ k) φ := by
        rw [(plane_osc n).a_bpow k (homS hφ), h1, map_zero, zero_add]
      have h3 : Rt (n + n') ψ (LP ((ZP ^ (k + 1)) φ)) ((ZP ^ l) φ') = fun m => ((n : ℝ) * (k + 1)) * Rt (n + n') ψ ((ZP ^ k) φ) ((ZP ^ l) φ') m :=
        funext fun m => by rw [h2, Rt, Rt, tw_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      rw [h3]
      convert (ih k hφ hφ' h1 h1' hr).mul_left ((n : ℝ) * (k + 1)) using 1
      by_cases hk : k = l
      · subst hk; simp [Nat.factorial_succ, pow_succ]; ring
      · simp [hk]

theorem baseR (hn : 0 < n) (hN : ψ.IsHomogeneous (n + n')) (hM : WtP ψ M) {φ φ' : Pl} (hφ : φ.IsHomogeneous n) (hφ' : φ'.IsHomogeneous n)
    (h1 : LP φ = 0) (h1' : LP φ' = 0) : HasSum (Rt (n + n') ψ φ φ')
      (((n + n' : ℕ) : ℝ) / n * ∑ j ∈ range (M + 1), 1 / ((n : ℝ) ^ j * j.factorial) * ipP ((LP ^ j) (ctr φ ψ)) ((LP ^ j) (ctr φ' ψ))) := by
  have hn' : (0 : ℝ) < n := by positivity
  have h := (plane_osc n').avg (C := ((n + n' : ℕ) : ℝ)) (Nat.cast_nonneg _) (by push_cast; linarith) (homS (ctr_wt hφ hN)) (homS (ctr_wt hφ' hN))
    (tw_nil hM φ 0)
  have e : ((n + n' : ℕ) : ℝ) - n' = n := by push_cast; ring
  rw [e] at h
  convert h using 1
  funext m; rw [Rt, tw_high h1, tw_high h1', wm]

/-- The monomials that occur in a state of `n'` particles with weight at most `M`. -/
noncomputable def monS (n' M : ℕ) : Finset (ℕ →₀ ℕ) := (Icc 0 (∑ i ∈ range (M + 1), Finsupp.single i n')).filter fun α => α.degree = n'
theorem mem_monS {e : ℕ} (he : e ≤ M) {y : Pl} (hy : y.IsHomogeneous n') (hw : WtP y e) : y.support ⊆ monS n' M := by
  intro α hα
  have h1 : α.degree = n' := by
    have := hy (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  have h2 : Finsupp.weight (fun i : ℕ => i) α = e := hw (mem_support_iff.mp hα)
  refine mem_filter.2 ⟨mem_Icc.2 ⟨zero_le, fun i => ?_⟩, h1⟩
  have h3 : (∑ j ∈ range (M + 1), Finsupp.single j n') i = if i < M + 1 then n' else 0 := by
    rw [Finsupp.finset_sum_apply]; simp [Finsupp.single_apply]
  rw [h3]
  split_ifs with h
  · rw [← h1]; exact Finsupp.le_degree i α
  · by_contra h4
    have := Finsupp.le_weight_of_ne_zero (w := fun i : ℕ => i) (fun _ => Nat.zero_le _) (s := i) (f := α) (by omega)
    omega
theorem ip_slices {e : ℕ} (he : e ≤ M) {y y' : Pl} (hy : y.IsHomogeneous n') (hw : WtP y e) :
    ipP y y' = ∑ α ∈ monS n' M, 1 / nrm α * (ipP (monomial α 1) y * ipP (monomial α 1) y') := by
  show ipF y y' = _
  rw [ipF_eq y y' (mem_monS he hy hw)]
  refine sum_congr rfl fun α _ => ?_
  have := (nrm_pos α).ne'
  rw [ip_mono, ip_mono]; field_simp
theorem wt_Lp {y : Pl} {e : ℕ} (h : WtP y e) (j : ℕ) : WtP ((LP ^ j) y) (e - j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases Nat.eq_zero_or_pos (e - j) with h1 | h1
    · rw [h1] at ih; rw [wt_L0 ih]; exact isWeightedHomogeneous_zero _ _ _
    · exact wt_L (by rwa [show e - (j + 1) + 1 = e - j by omega])
theorem ip_Lp (x y : Pl) (j : ℕ) : ipP x ((LP ^ j) y) = ipP ((ZP ^ j) x) y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, ← ZP_adj, pow_succ', Module.End.mul_apply]

/-- The highest component. -/
theorem top_comp (hn : 0 < n) {g : Pl} {D : ℕ} (hg : g.IsHomogeneous n) (hw : WtP g D) :
    ∃ g0 : Pl, g0.IsHomogeneous n ∧ WtP g0 D ∧ LP g0 = 0 ∧ ∀ φ : Pl, φ.IsHomogeneous n → LP φ = 0 → ipP φ g = ipP φ g0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨φ, h1, h2⟩ := (plane_osc n).decompG hn' (G := fun i => weightedHomogeneousSubmodule ℝ (fun i : ℕ => i) i)
    (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_L ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
    (fun i x hx => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (wt_Z ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx)))
    D (D + 1) le_rfl (homS hg) ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hw) (nilp hw)
  refine ⟨φ 0, (mem_homogeneousSubmodule _ _).1 (h1 0).1, (mem_weightedHomogeneousSubmodule _ _ _ _).1 (h1 0).2.2, (h1 0).2.1, fun θ hθ hθ0 => ?_⟩
  rw [h2, map_sum, sum_eq_single 0]
  · rfl
  · intro k _ hk
    have := (plane_osc n).tower (homS hθ) (h1 k).1 hθ0 (h1 k).2.1 0 k
    rw [if_neg (Ne.symm hk)] at this
    simpa using this
  · simp
end
end Cert
end MooreReadGap
