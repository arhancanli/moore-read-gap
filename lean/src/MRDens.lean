/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRCtr

/-! The few-body density of a highest state in the plane: the average over the centre of mass of a few-body
operator depends only on its trace over the centre of mass. -/

namespace MooreReadGap
open Finset Filter Topology

namespace Osc
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a b : Module.End ℝ V} {W : Submodule ℝ V} {c : ℝ}

/-- `‖a x‖² ≤ (c+1) d ‖x‖²` if `a^d x = 0`. -/
theorem low (h : Osc ip a b W c) (hc : 0 ≤ c) (d : ℕ) : ∀ {x : V}, x ∈ W → (a ^ d) x = 0 → ip (a x) (a x) ≤ (c + 1) * d * ip x x := by
  induction d with
  | zero => intro x _ hx; have : x = 0 := by simpa using hx
            simp [this]
  | succ d ih =>
    intro x hx hK
    have h1 := ih (h.ha _ hx) (by rw [← hK, pow_succ]; rfl)
    have h2 : ip (b (a x)) (b (a x)) = ip (a (a x)) (a (a x)) + c * ip (a x) (a x) := by
      rw [h.adj, h.comm _ (h.ha _ hx), map_add, map_smul, h.adj', smul_eq_mul]
    have hn := h.nonneg (a x); have hx0 := h.nonneg x
    set t : ℝ := (c + 1) * ((d + 1 : ℕ) : ℝ) with ht
    have ht0 : 0 < t := by positivity
    have h3 := h.nonneg (t • x - b (a x))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    have h4 : ip x (b (a x)) = ip (a x) (a x) := h.adj' _ _
    have h5 : ip (b (a x)) x = ip (a x) (a x) := h.adj _ _
    rw [h4, h5, h2] at h3
    have h6 : ip (a (a x)) (a (a x)) + c * ip (a x) (a x) ≤ t * ip (a x) (a x) := by
      have : t = (c + 1) * d + (c + 1) := by rw [ht]; push_cast; ring
      rw [this]; nlinarith
    have h7 : 0 ≤ t * (t * ip x x - ip (a x) (a x)) := by nlinarith
    have := nonneg_of_mul_nonneg_right h7 ht0
    linarith

/-- The decomposition into towers respects a grading: `x` of grade `d` has highest vectors of grade `d - k`. -/
theorem decompG (h : Osc ip a b W c) (hc : c ≠ 0) {G : ℕ → Submodule ℝ V} (ga : ∀ i, ∀ x ∈ G (i + 1), a x ∈ G i) (gb : ∀ i, ∀ x ∈ G i, b x ∈ G (i + 1))
    (d K : ℕ) (hKd : K ≤ d + 1) : ∀ {x : V}, x ∈ W → x ∈ G d → (a ^ K) x = 0 →
    ∃ φ : ℕ → V, (∀ k, φ k ∈ W ∧ a (φ k) = 0 ∧ φ k ∈ G (d - k)) ∧ x = ∑ k ∈ range K, (b ^ k) (φ k) := by
  have ab : ∀ k, ∀ φ, φ ∈ W → a φ = 0 → (a ^ k) ((b ^ k) φ) = (c ^ k * k.factorial) • φ := by
    intro k
    induction k with
    | zero => intro φ _ _; simp
    | succ k ih =>
      intro φ hφ h0
      have e : (a ^ (k + 1)) ((b ^ (k + 1)) φ) = (a ^ k) (a ((b ^ (k + 1)) φ)) := by rw [pow_succ a k]; rfl
      rw [e, h.a_bpow k hφ, h0, map_zero, zero_add, map_smul, ih φ hφ h0, smul_smul]
      congr 1; rw [Nat.factorial_succ]; push_cast; ring
  have gpa : ∀ k, k ≤ d → ∀ x ∈ G d, (a ^ k) x ∈ G (d - k) := by
    intro k
    induction k with
    | zero => intro _ x hx; simpa
    | succ k ih => intro hk x hx; rw [pow_succ']; exact ga _ _ (by rw [show d - (k + 1) + 1 = d - k by omega]; exact ih (by omega) x hx)
  have gpb : ∀ k e, ∀ x ∈ G e, (b ^ k) x ∈ G (e + k) := by
    intro k
    induction k with
    | zero => intro e x hx; simpa
    | succ k ih => intro e x hx; rw [pow_succ', ← add_assoc]; exact gb _ _ (ih e x hx)
  induction K with
  | zero => intro x _ _ hx; exact ⟨fun _ => 0, fun _ => ⟨W.zero_mem, map_zero a, Submodule.zero_mem _⟩, by simpa using hx⟩
  | succ K ih =>
    intro x hx hG hK
    have hd : c ^ K * (K.factorial : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (by positivity)
    set θ : V := (c ^ K * (K.factorial : ℝ))⁻¹ • (a ^ K) x with hθ
    have hθW : θ ∈ W := W.smul_mem _ (h.hap _ hx)
    have hθG : θ ∈ G (d - K) := Submodule.smul_mem _ _ (gpa K (by omega) x hG)
    have hθ0 : a θ = 0 := by
      have : a ((a ^ K) x) = 0 := by rw [← hK, pow_succ']; rfl
      rw [hθ, map_smul, this, smul_zero]
    have hbG : (b ^ K) θ ∈ G d := by have := gpb K _ _ hθG; rwa [show d - K + K = d by omega] at this
    obtain ⟨φ, hφ, e⟩ := ih (by omega) (x := x - (b ^ K) θ) (W.sub_mem hx (h.hbp _ hθW)) (Submodule.sub_mem _ hG hbG) (by
      rw [map_sub, ab K θ hθW hθ0, hθ, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_self])
    refine ⟨fun k => if k = K then θ else φ k, fun k => ?_, ?_⟩
    · by_cases hk : k = K
      · subst hk; simp only [↓reduceIte]; exact ⟨hθW, hθ0, hθG⟩
      · simpa [hk] using hφ k
    · have e5 : ∑ k ∈ range K, (b ^ k) (if k = K then θ else φ k) = ∑ k ∈ range K, (b ^ k) (φ k) :=
        sum_congr rfl fun k hk => by simp [(mem_range.1 hk).ne]
      rw [sum_range_succ, e5, ← e]; simp
end Osc

namespace Cert
open MvPolynomial
/-- Weight of the `m`-th state of a tower of the centre of mass of `N` particles. -/
noncomputable def wm (N m : ℕ) : ℝ := 1 / ((N : ℝ) ^ m * m.factorial)
theorem wm_nonneg (N m : ℕ) : 0 ≤ wm N m := by unfold wm; positivity
theorem wm_succ {N : ℕ} (hN : 0 < N) (m : ℕ) : wm N (m + 1) * (N * (m + 1)) = wm N m := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold wm; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
/-- Decay faster than every power, with the weights of the average. -/
def Sm (N : ℕ) (f : ℕ → Pl) : Prop := ∀ p : ℕ, Tendsto (fun m : ℕ => (m : ℝ) ^ p * (wm N m * ipP (f m) (f m))) atTop (𝓝 0)

theorem Sm.of_le {N : ℕ} {f g h : ℕ → Pl} (hf : Sm N f) (hg : Sm N g) (A : ℝ) (q : ℕ)
    (H : ∀ m, 0 < m → ipP (h m) (h m) ≤ A * (m : ℝ) ^ q * ipP (f m) (f m) + A * (m : ℝ) ^ q * ipP (g m) (g m)) : Sm N h := fun p => by
  have t := (((hf (p + q)).const_mul A).add ((hg (p + q)).const_mul A))
  rw [mul_zero, add_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun m => by have := wm_nonneg N m; have := ip_nonneg (h m); positivity)
    ((eventually_gt_atTop 0).mono fun m hm => ?_) t
  have h1 := mul_le_mul_of_nonneg_left (H m hm) (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) p) (wm_nonneg N m))
  rw [pow_add]; nlinarith [h1]
theorem Sm.add {N : ℕ} {f g : ℕ → Pl} (hf : Sm N f) (hg : Sm N g) : Sm N fun m => f m + g m :=
  hf.of_le hg 2 0 fun m _ => by
    have := ip_nonneg (f m - g m)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at this ⊢
    rw [ipP_comm (g m) (f m)] at this ⊢; rw [pow_zero]; linarith
theorem Sm.zero (N : ℕ) : Sm N fun _ => 0 := fun p => by simp
theorem Sm.sum {N : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℕ → Pl} (h : ∀ i ∈ s, Sm N (f i)) : Sm N fun m => ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sm.zero N
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Sm.shift {N : ℕ} (hN : 0 < N) {f : ℕ → Pl} (hf : Sm N f) : Sm N fun m => ((N : ℝ) * m) • f (m - 1) := fun p => by
  rw [← tendsto_add_atTop_iff_nat 1]
  have t := ((hf (p + 1)).const_mul (N * 2 ^ (p + 1) : ℝ)).add ((hf 0).const_mul (N * 2 ^ (p + 1) : ℝ))
  rw [mul_zero, add_zero] at t
  refine squeeze_zero (fun m => ?_) (fun m => ?_) t
  · have := wm_nonneg N (m + 1); have := ip_nonneg (((N : ℝ) * ((m + 1 : ℕ) : ℝ)) • f (m + 1 - 1)); positivity
  · have h1 : ((m : ℝ) + 1) ^ (p + 1) ≤ 2 ^ (p + 1) * ((m : ℝ) ^ (p + 1) + 1) := by
      rcases le_total (m : ℝ) 1 with h | h
      · calc ((m : ℝ) + 1) ^ (p + 1) ≤ 2 ^ (p + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) (p + 1)])
      · calc ((m : ℝ) + 1) ^ (p + 1) ≤ (2 * m) ^ (p + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 2 ^ (p + 1) * (m : ℝ) ^ (p + 1) := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    have h2 : 0 ≤ wm N m * ipP (f m) (f m) := mul_nonneg (wm_nonneg _ _) (ip_nonneg _)
    simp only [Nat.add_sub_cancel, map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    calc ((m : ℝ) + 1) ^ p * (wm N (m + 1) * (N * (m + 1) * (N * (m + 1) * ipP (f m) (f m))))
        = N * (((m : ℝ) + 1) ^ (p + 1) * ((wm N (m + 1) * (N * (m + 1))) * ipP (f m) (f m))) := by ring
      _ = N * (((m : ℝ) + 1) ^ (p + 1) * (wm N m * ipP (f m) (f m))) := by rw [wm_succ hN]
      _ ≤ N * ((2 ^ (p + 1) * ((m : ℝ) ^ (p + 1) + 1)) * (wm N m * ipP (f m) (f m))) := by gcongr
      _ = _ := by rw [pow_zero]; ring
theorem Sm.summable {N : ℕ} {f g : ℕ → Pl} (hf : Sm N f) (hg : Sm N g) : Summable fun m => wm N m * ipP (f m) (g m) := by
  have key : ∀ {f : ℕ → Pl}, Sm N f → Summable fun m => wm N m * ipP (f m) (f m) := fun {f} hf => by
    have h1 := (hf 2).eventually (gt_mem_nhds one_pos)
    refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => 1 / (m : ℝ) ^ 2) (by simpa using Real.summable_one_div_nat_pow.2 one_lt_two) ?_
    filter_upwards [h1, eventually_gt_atTop 0] with m h2 h3
    have hm : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (wm_nonneg _ _) (ip_nonneg _)), le_div_iff₀ hm]; linarith
  refine Summable.of_norm_bounded ((key hf).add (key hg)) fun m => ?_
  have h1 := (plane_osc 0).two_ip (f m) (g m)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wm_nonneg N m), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (wm_nonneg _ _)
  rw [abs_mul, abs_two] at h1
  have := abs_nonneg (ipP (f m) (g m)); linarith

section Tower
variable {N M : ℕ} {ψ : Pl}
/-- `u` tested on the tower over `ψ`. -/
noncomputable def tw (ψ u : Pl) (m : ℕ) : Pl := ctr u ((ZP ^ m) ψ)

theorem tw_succ (hN : ψ.IsHomogeneous N) (h0 : LP ψ = 0) (u : Pl) (m : ℕ) :
    tw ψ (ZP u) m = ((N : ℝ) * m) • tw ψ u (m - 1) - LP (tw ψ u m) := by
  have h1 := ctr_L u ((ZP ^ m) ψ)
  have h2 : LP ((ZP ^ m) ψ) = ((N : ℝ) * m) • (ZP ^ (m - 1)) ψ := by
    rcases m with _ | m
    · simpa using h0
    · rw [(plane_osc N).a_bpow m ((mem_homogeneousSubmodule _ _).2 hN), h0, map_zero, zero_add]; push_cast; rfl
  rw [h2, map_smul] at h1
  rw [tw, tw, tw, h1]; abel
theorem tw_up (u : Pl) (m : ℕ) : ZP (tw ψ u m) = tw ψ u (m + 1) - tw ψ (LP u) m := by
  have h1 := ctr_Z u ((ZP ^ m) ψ)
  have h2 : ZP ((ZP ^ m) ψ) = (ZP ^ (m + 1)) ψ := by rw [pow_succ']; rfl
  rw [tw, tw, tw, ← h2, h1]; abel
theorem wt_Zp {ψ : Pl} {D : ℕ} (h : WtP ψ D) (k : ℕ) : WtP ((ZP ^ k) ψ) (D + k) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', ← add_assoc]; exact wt_Z ih
theorem tw_nil (hM : WtP ψ M) (u : Pl) (m : ℕ) : (LP ^ (M + m + 1)) (tw ψ u m) = 0 := by
  induction u using MvPolynomial.induction_on' with
  | monomial k r =>
    have h1 : WtP (monomial k r) (Finsupp.weight (fun i : ℕ => i) k) := isWeightedHomogeneous_monomial _ k r rfl
    rcases Nat.lt_or_ge (M + m) (Finsupp.weight (fun i : ℕ => i) k) with h | h
    · rw [tw, ctr_wt0 h1 (wt_Zp hM m) h, map_zero]
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
      have h2 := nilp (ctr_wt h1 (b := e) (by rw [← he]; exact wt_Zp hM m))
      exact Osc.apow_zero h2 (by omega)
  | add p q hp hq => rw [tw, map_add, LinearMap.add_apply, map_add]; rw [tw] at hp hq; rw [hp, hq, add_zero]
theorem tw_hom {n n' : ℕ} (hN : ψ.IsHomogeneous (n + n')) {u : Pl} (hu : u.IsHomogeneous n) (m : ℕ) : (tw ψ u m).IsHomogeneous n' :=
  ctr_wt hu (hom_Z hN m)
theorem tw_high {u : Pl} (hu : LP u = 0) (m : ℕ) : tw ψ u m = (ZP ^ m) (ctr u ψ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := tw_up (ψ := ψ) u m
    rw [hu] at h1
    have h2 : tw ψ 0 m = 0 := by simp [tw]
    rw [h2, sub_zero, ih] at h1
    rw [← h1, pow_succ']; rfl

/-- All the sequences of the average decay. -/
theorem tw_sm {n n' : ℕ} (hn : 0 < n) (hN : ψ.IsHomogeneous (n + n')) (hM : WtP ψ M) (h0 : LP ψ = 0) {φ : Pl} (hφ : φ.IsHomogeneous n) (h1 : LP φ = 0) (k : ℕ) :
    Sm (n + n') (tw ψ ((ZP ^ k) φ)) := by
  have hnn : 0 < n + n' := by omega
  induction k with
  | zero =>
    intro p
    have hx : ctr φ ψ ∈ homogeneousSubmodule ℕ ℝ n' := (mem_homogeneousSubmodule _ _).2 (ctr_wt hφ hN)
    have hlt : ((n' : ℕ) : ℝ) < ((n + n' : ℕ) : ℝ) := by exact_mod_cast (by omega : n' < n + n')
    have := (plane_osc n').decay (Nat.cast_nonneg _) hlt hx (tw_nil hM φ 0) p
    refine this.congr fun m => ?_
    rw [pow_zero, Module.End.one_apply, tw_high h1]; rfl
  | succ k ih =>
    have e : (ZP ^ (k + 1)) φ = ZP ((ZP ^ k) φ) := by rw [pow_succ']; rfl
    rw [e]
    refine (ih.shift hnn).of_le ih (2 * ((n' + 1) * (M + 2)) + 2) 1 fun m hm => ?_
    set g := ((((n + n' : ℕ) : ℝ) * m) • tw ψ ((ZP ^ k) φ) (m - 1)) with hg
    set f := tw ψ ((ZP ^ k) φ) m with hf
    have h2 : tw ψ (ZP ((ZP ^ k) φ)) m = g - LP f := tw_succ hN h0 _ m
    have h3 := (plane_osc n').low (Nat.cast_nonneg _) (M + m + 1) ((mem_homogeneousSubmodule _ _).2 (tw_hom hN (hom_Z hφ k) m)) (tw_nil hM ((ZP ^ k) φ) m)
    have h4 := ip_nonneg (g + LP f)
    have h5 := ip_nonneg g; have h6 := ip_nonneg f
    rw [h2]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h4 ⊢
    rw [ipP_comm (LP f) g] at h4 ⊢
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h7 : ((n' : ℝ) + 1) * ((M + m + 1 : ℕ) : ℝ) ≤ (n' + 1) * (M + 2) * m := by
      push_cast
      have : (M : ℝ) + m + 1 ≤ (M + 2) * m := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      calc _ ≤ ((n' : ℝ) + 1) * ((M + 2) * m) := by gcongr
        _ = _ := by ring
    have h8 := mul_le_mul_of_nonneg_right h7 h6
    have h9 : (0 : ℝ) ≤ (n' + 1) * (M + 2) := by positivity
    rw [pow_one]
    have h10 : 2 * ipP g g ≤ (2 * ((n' + 1) * (M + 2)) + 2 : ℝ) * m * ipP g g := by
      have : (2 : ℝ) ≤ (2 * ((n' + 1) * (M + 2)) + 2) * m := by nlinarith
      exact mul_le_mul_of_nonneg_right this h5
    nlinarith
end Tower
end Cert
end MooreReadGap
