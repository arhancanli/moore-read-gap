/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! One oscillator on a real vector space: `a` lowers, `b` raises, `[a,b] = c` on a stable subspace `W`.
It is used for the centre of mass (`a = LP`, `b = ZP`, `c` = particle number) of a few-body and of a many-body state.
No measure and no completeness: all identities are finite sums, except `avg` (a geometric series). -/

namespace MooreReadGap
open Finset Filter Topology

structure Osc {V : Type*} [AddCommGroup V] [Module ℝ V] (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : Module.End ℝ V) (W : Submodule ℝ V)
    (c : ℝ) : Prop where
  symm : ∀ x y, ip x y = ip y x
  nonneg : ∀ x, 0 ≤ ip x x
  adj : ∀ x y, ip (b x) y = ip x (a y)
  ha : ∀ x ∈ W, a x ∈ W
  hb : ∀ x ∈ W, b x ∈ W
  comm : ∀ x ∈ W, a (b x) = b (a x) + c • x

/-- Coefficients of the normal ordering of `a^m b^m`. -/
noncomputable def be (c : ℝ) (m j : ℕ) : ℝ := if j ≤ m then (m.factorial : ℝ) ^ 2 / ((j.factorial : ℝ) ^ 2 * (m - j).factorial) * c ^ (m - j) else 0
theorem be_add (c : ℝ) (j i : ℕ) : be c (j + i) j = ((j + i).factorial : ℝ) ^ 2 / ((j.factorial : ℝ) ^ 2 * i.factorial) * c ^ i := by
  simp [be]
theorem be_big (c : ℝ) {m j : ℕ} (h : m < j) : be c m j = 0 := by simp [be, h]
theorem be_z (c : ℝ) (m : ℕ) : be c (m + 1) 0 = c * be c m 0 + c ^ 2 * be c m 1 := by
  rcases m with _ | m
  · simp [be]
  · have h0 := be_add c 0 (m + 1 + 1)
    have h1 := be_add c 0 (m + 1)
    have h2 := be_add c 1 m
    rw [zero_add] at h0 h1
    rw [add_comm 1 m] at h2
    rw [h0, h1, h2]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.factorial_zero]; push_cast; field_simp; ring
theorem be_s (c : ℝ) {m j : ℕ} (h : j ≤ m) :
    be c (m + 1) (j + 1) = be c m j + c * (2 * j + 3) * be c m (j + 1) + c ^ 2 * (j + 2) ^ 2 * be c m (j + 2) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hji : ((j + i).factorial : ℝ) ≠ 0 := by positivity
  have e1 := be_add c (j + 1) i
  rw [show j + 1 + i = j + i + 1 by ring] at e1
  rw [e1, be_add]
  rcases i with _ | _ | i
  · rw [be_big c (by omega : j + 0 < j + 1), be_big c (by omega : j + 0 < j + 2)]
    simp only [Nat.factorial_succ, add_zero, Nat.factorial_zero]; push_cast; field_simp; ring
  · have e2 := be_add c (j + 1) 0
    rw [show j + 1 + 0 = j + (0 + 1) by ring] at e2
    rw [e2, be_big c (by omega : j + (0 + 1) < j + 2)]
    simp only [← add_assoc, Nat.factorial_succ, add_zero, zero_add, Nat.factorial_zero]; push_cast; field_simp; ring
  · have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hm : ((j + i).factorial : ℝ) ≠ 0 := by positivity
    have e2 := be_add c (j + 1) (i + 1)
    have e3 := be_add c (j + 2) i
    rw [show j + 1 + (i + 1) = j + (i + 1 + 1) by ring] at e2
    rw [show j + 2 + i = j + (i + 1 + 1) by ring] at e3
    rw [e2, e3]
    have e5 : j + (i + 1 + 1) = (j + i) + 1 + 1 := by ring
    simp only [e5, Nat.factorial_succ]; push_cast; field_simp; ring

theorem be_sum (c : ℝ) (m : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), be c m j * (g (j + 1) + c * (2 * j + 1) * g j + c ^ 2 * (j : ℝ) ^ 2 * g (j - 1)) =
      ∑ j ∈ range (m + 2), be c (m + 1) j * g j := by
  have ext : ∀ f : ℕ → ℝ, ∑ j ∈ range (m + 1), be c m j * f j = ∑ j ∈ range (m + 3), be c m j * f j := fun f => by
    rw [sum_range_succ _ (m + 2), sum_range_succ _ (m + 1), be_big c (by omega : m < m + 2), be_big c (by omega : m < m + 1)]; simp
  have e1 : ∑ j ∈ range (m + 1), be c m j * (c * (2 * j + 1) * g j) =
      ∑ j ∈ range (m + 1), be c m (j + 1) * (c * (2 * j + 3) * g (j + 1)) + be c m 0 * (c * g 0) := by
    rw [ext, sum_range_succ', sum_range_succ _ (m + 1), be_big c (by omega : m < m + 1 + 1)]
    simp only [zero_mul, add_zero]
    congr 1
    · exact sum_congr rfl fun j _ => by push_cast; ring
    · push_cast; ring
  have e2 : ∑ j ∈ range (m + 1), be c m j * (c ^ 2 * (j : ℝ) ^ 2 * g (j - 1)) =
      ∑ j ∈ range (m + 1), be c m (j + 2) * (c ^ 2 * (j + 2) ^ 2 * g (j + 1)) + be c m 1 * (c ^ 2 * g 0) := by
    rw [ext, sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
    congr 1
    · exact sum_congr rfl fun j _ => by
        rw [show j + 1 + 1 - 1 = j + 1 by omega]; push_cast; ring
    · simp
  rw [sum_range_succ' _ (m + 1), be_z]
  have e3 : ∑ j ∈ range (m + 1), be c m j * (g (j + 1) + c * (2 * j + 1) * g j + c ^ 2 * (j : ℝ) ^ 2 * g (j - 1)) =
      ∑ j ∈ range (m + 1), be c m j * g (j + 1) + ∑ j ∈ range (m + 1), be c m j * (c * (2 * j + 1) * g j) +
        ∑ j ∈ range (m + 1), be c m j * (c ^ 2 * (j : ℝ) ^ 2 * g (j - 1)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have e4 : ∑ j ∈ range (m + 1), be c (m + 1) (j + 1) * g (j + 1) = ∑ j ∈ range (m + 1), be c m j * g (j + 1) +
      ∑ j ∈ range (m + 1), be c m (j + 1) * (c * (2 * j + 3) * g (j + 1)) +
        ∑ j ∈ range (m + 1), be c m (j + 2) * (c ^ 2 * (j + 2) ^ 2 * g (j + 1)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [be_s c (by simpa [Nat.lt_succ_iff] using hj)]; ring
  rw [e3, e1, e2, e4]; ring

/-- The geometric series behind the average over the centre of mass. -/
theorem be_hasSum {c C : ℝ} (hc : 0 ≤ c) (hC : c < C) (j : ℕ) :
    HasSum (fun m : ℕ => 1 / (C ^ m * m.factorial) * be c m j) (C / (C - c) * (1 / ((C - c) ^ j * j.factorial))) := by
  have hC0 : 0 < C := lt_of_le_of_lt hc hC
  have hd : 0 < C - c := sub_pos.2 hC
  have hr : ‖c / C‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact (div_lt_one hC0).2 hC
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j hr).mul_left (1 / (C ^ j * j.factorial))
  rw [← hasSum_nat_add_iff' j]
  have z : ∑ i ∈ range j, 1 / (C ^ i * i.factorial) * be c i j = 0 := sum_eq_zero fun i hi => by rw [be_big c (mem_range.1 hi)]; simp
  rw [z, sub_zero]
  convert h using 1
  · funext i
    rw [show i + j = j + i by ring, be_add, Nat.cast_add_choose]
    have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((j + i).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_add]; field_simp
  · have : 1 - c / C = (C - c) / C := by field_simp
    rw [this, div_pow]; field_simp; ring

namespace Osc
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a b : Module.End ℝ V} {W : Submodule ℝ V} {c : ℝ}

theorem adj' (h : Osc ip a b W c) (x y : V) : ip x (b y) = ip (a x) y := by rw [h.symm, h.adj, h.symm]
theorem hap (h : Osc ip a b W c) (k : ℕ) {x : V} (hx : x ∈ W) : (a ^ k) x ∈ W := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ']; exact h.ha _ ih
theorem hbp (h : Osc ip a b W c) (k : ℕ) {x : V} (hx : x ∈ W) : (b ^ k) x ∈ W := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ']; exact h.hb _ ih
theorem a_bpow (h : Osc ip a b W c) (k : ℕ) {x : V} (hx : x ∈ W) :
    a ((b ^ (k + 1)) x) = (b ^ (k + 1)) (a x) + (c * (k + 1)) • (b ^ k) x := by
  induction k with
  | zero => simpa using h.comm x hx
  | succ k ih =>
    have e : (b ^ (k + 1 + 1)) x = b ((b ^ (k + 1)) x) := by rw [pow_succ' b (k + 1)]; rfl
    have e' : (b ^ (k + 1 + 1)) (a x) = b ((b ^ (k + 1)) (a x)) := by rw [pow_succ' b (k + 1)]; rfl
    have e'' : (b ^ (k + 1)) x = b ((b ^ k) x) := by rw [pow_succ' b k]; rfl
    rw [e, h.comm _ (h.hbp _ hx), ih, map_add, map_smul, e', ← e'']; push_cast; module
theorem apow_b (h : Osc ip a b W c) (k : ℕ) {x : V} (hx : x ∈ W) :
    (a ^ (k + 1)) (b x) = b ((a ^ (k + 1)) x) + (c * (k + 1)) • (a ^ k) x := by
  induction k with
  | zero => simpa using h.comm x hx
  | succ k ih =>
    have e : ∀ y, (a ^ (k + 1 + 1)) y = a ((a ^ (k + 1)) y) := fun y => by rw [pow_succ' a (k + 1)]; rfl
    have e'' : (a ^ (k + 1)) x = a ((a ^ k) x) := by rw [pow_succ' a k]; rfl
    rw [e, ih, map_add, map_smul, h.comm _ (h.hap _ hx), e x, ← e'']; push_cast; module

theorem step (h : Osc ip a b W c) (j : ℕ) {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    ip ((a ^ j) (b x)) ((a ^ j) (b y)) = ip ((a ^ (j + 1)) x) ((a ^ (j + 1)) y) + c * (2 * j + 1) * ip ((a ^ j) x) ((a ^ j) y) +
      c ^ 2 * (j : ℝ) ^ 2 * ip ((a ^ (j - 1)) x) ((a ^ (j - 1)) y) := by
  have key : ∀ u v, u ∈ W → v ∈ W → ip (b u) (b v) = ip (a u) (a v) + c * ip u v := fun u v _ hv => by
    rw [h.adj, h.comm v hv, map_add, map_smul, h.adj', smul_eq_mul]
  rcases j with _ | j
  · simpa using key x y hx hy
  · have e : ∀ y, (a ^ (j + 1 + 1)) y = a ((a ^ (j + 1)) y) := fun y => by rw [pow_succ' a (j + 1)]; rfl
    have e'' : ∀ x, (a ^ (j + 1)) x = a ((a ^ j) x) := fun x => by rw [pow_succ' a j]; rfl
    rw [h.apow_b j hx, h.apow_b j hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [key _ _ (h.hap _ hx) (h.hap _ hy), h.adj, h.adj', ← e, ← e, ← e'', ← e'']
    rw [show j + 1 - 1 = j by omega]; push_cast; ring

/-- Normal ordering of `a^m b^m`, as a form. -/
theorem norm_pow (h : Osc ip a b W c) (m : ℕ) : ∀ {x y : V}, x ∈ W → y ∈ W →
    ip ((b ^ m) x) ((b ^ m) y) = ∑ j ∈ range (m + 1), be c m j * ip ((a ^ j) x) ((a ^ j) y) := by
  induction m with
  | zero => intro x y _ _; simp [be]
  | succ m ih =>
    intro x y hx hy
    have e : ∀ x, (b ^ (m + 1)) x = (b ^ m) (b x) := fun x => by rw [pow_succ]; rfl
    rw [e, e, ih (h.hb _ hx) (h.hb _ hy), ← be_sum c m fun j => ip ((a ^ j) x) ((a ^ j) y)]
    exact sum_congr rfl fun j _ => by rw [h.step j hx hy]

theorem apow_zero {K j : ℕ} {x : V} (hK : (a ^ K) x = 0) (hj : K ≤ j) : (a ^ j) x = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, pow_add]; simp [hK]

/-- **Average over the centre of mass**: `∑_m (C^m m!)⁻¹ ⟨b^m x, b^m y⟩ = C/(C-c) ∑_j ((C-c)^j j!)⁻¹ ⟨a^j x, a^j y⟩`. -/
theorem avg (h : Osc ip a b W c) {C : ℝ} (hc : 0 ≤ c) (hC : c < C) {x y : V} (hx : x ∈ W) (hy : y ∈ W) {K : ℕ} (hK : (a ^ K) x = 0) :
    HasSum (fun m : ℕ => 1 / (C ^ m * m.factorial) * ip ((b ^ m) x) ((b ^ m) y))
      (C / (C - c) * ∑ j ∈ range K, 1 / ((C - c) ^ j * j.factorial) * ip ((a ^ j) x) ((a ^ j) y)) := by
  have hs := hasSum_sum (s := range K) fun j _ => (be_hasSum hc hC j).mul_right (ip ((a ^ j) x) ((a ^ j) y))
  convert hs using 1
  · funext m
    rw [h.norm_pow m hx hy, mul_sum]
    have A : ∀ j, (j ∉ range K ∨ j ∉ range (m + 1)) → 1 / (C ^ m * m.factorial) * (be c m j * ip ((a ^ j) x) ((a ^ j) y)) = 0 := by
      rintro j (hj | hj)
      · rw [apow_zero hK (by simpa using hj)]; simp
      · rw [be_big c (by simpa using hj)]; simp
    rw [← sum_subset (inter_subset_left : range (m + 1) ∩ range K ⊆ _) fun j h1 h2 => A j (.inl fun h3 => h2 (mem_inter.2 ⟨h1, h3⟩))]
    simp only [mul_assoc]
    exact sum_subset inter_subset_right fun j h1 h2 => A j (.inr fun h3 => h2 (mem_inter.2 ⟨h3, h1⟩))
  · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

/-- The terms of the average decay faster than every power. -/
theorem decay (h : Osc ip a b W c) {C : ℝ} (hc : 0 ≤ c) (hC : c < C) {x : V} (hx : x ∈ W) {K : ℕ} (hK : (a ^ K) x = 0) (p : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ p * (1 / (C ^ m * m.factorial) * ip ((b ^ m) x) ((b ^ m) x))) atTop (𝓝 0) := by
  obtain ⟨C', h1, h2⟩ := exists_between hC
  have hC' : 0 < C' := lt_of_le_of_lt hc h1
  have hC0 : 0 < C := hC'.trans h2
  have s := (h.avg hc h1 hx hx hK).summable.tendsto_atTop_zero
  have r : |C' / C| < 1 := by rw [abs_of_pos (by positivity)]; exact (div_lt_one hC0).2 h2
  have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one p r).mul s
  rw [mul_zero] at t
  refine t.congr fun m => ?_
  rw [div_pow]; field_simp

theorem two_ip (h : Osc ip a b W c) (x y : V) : |2 * ip x y| ≤ ip x x + ip y y := by
  have h1 := h.nonneg (x + y); have h2 := h.nonneg (x - y)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  rw [h.symm y x] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Inner products of the towers over highest vectors. -/
theorem tower (h : Osc ip a b W c) {φ φ' : V} (hφ : φ ∈ W) (hφ' : φ' ∈ W) (h0 : a φ = 0) (h0' : a φ' = 0) (k l : ℕ) :
    ip ((b ^ k) φ) ((b ^ l) φ') = if k = l then c ^ k * k.factorial * ip φ φ' else 0 := by
  induction k generalizing l with
  | zero =>
    rcases l with _ | l
    · simp
    · rw [pow_succ']; simp [h.adj', h0]
  | succ k ih =>
    have e : (b ^ (k + 1)) φ = b ((b ^ k) φ) := by rw [pow_succ' b k]; rfl
    rw [e, h.adj]
    rcases l with _ | l
    · simp [h0']
    · rw [h.a_bpow l hφ', h0', map_zero, zero_add, map_smul, ih l]
      by_cases hk : k = l
      · subst hk; simp [Nat.factorial_succ, pow_succ]; ring
      · simp [hk]

/-- Every vector is a finite sum of towers over highest vectors. -/
theorem decomp (h : Osc ip a b W c) (hc : c ≠ 0) (K : ℕ) : ∀ {x : V}, x ∈ W → (a ^ K) x = 0 →
    ∃ φ : ℕ → V, (∀ k, φ k ∈ W ∧ a (φ k) = 0) ∧ x = ∑ k ∈ range K, (b ^ k) (φ k) := by
  have ab : ∀ k, ∀ φ ∈ W, a φ = 0 → (a ^ k) ((b ^ k) φ) = (c ^ k * k.factorial) • φ := by
    intro k
    induction k with
    | zero => intro φ _ _; simp
    | succ k ih =>
      intro φ hφ h0
      have e : (a ^ (k + 1)) ((b ^ (k + 1)) φ) = (a ^ k) (a ((b ^ (k + 1)) φ)) := by rw [pow_succ a k]; rfl
      rw [e, h.a_bpow k hφ, h0, map_zero, zero_add, map_smul, ih φ hφ h0, smul_smul]
      congr 1; rw [Nat.factorial_succ]; push_cast; ring
  induction K with
  | zero => intro x _ hx; exact ⟨fun _ => 0, fun _ => ⟨W.zero_mem, map_zero a⟩, by simpa using hx⟩
  | succ K ih =>
    intro x hx hK
    have hd : c ^ K * (K.factorial : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) (by positivity)
    set θ : V := (c ^ K * (K.factorial : ℝ))⁻¹ • (a ^ K) x with hθ
    have hθW : θ ∈ W := W.smul_mem _ (h.hap _ hx)
    have hθ0 : a θ = 0 := by
      have : a ((a ^ K) x) = 0 := by rw [← hK, pow_succ']; rfl
      rw [hθ, map_smul, this, smul_zero]
    obtain ⟨φ, hφ, e⟩ := ih (x := x - (b ^ K) θ) (W.sub_mem hx (h.hbp _ hθW)) (by
      rw [map_sub, ab K θ hθW hθ0, hθ, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_self])
    refine ⟨fun k => if k = K then θ else φ k, fun k => ?_, ?_⟩
    · by_cases hk : k = K
      · simp [hk, hθW, hθ0]
      · simpa [hk] using hφ k
    · have e5 : ∑ k ∈ range K, (b ^ k) (if k = K then θ else φ k) = ∑ k ∈ range K, (b ^ k) (φ k) :=
        sum_congr rfl fun k hk => by simp [(mem_range.1 hk).ne]
      rw [sum_range_succ, e5, ← e]; simp

end Osc
end MooreReadGap
