/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRCapK
import MRHsq
import MRWpl

/-! The gap inequality on highest states for every number of particles: `gap_high`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

theorem tab_le {l : List (ℕ × ℝ)} {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (h : ∀ e ∈ l, 0 ≤ e.2 ∧ e.2 ≤ t * x ^ e.1) (hn : (l.map Prod.fst).Nodup) (D : ℕ) : tab l D ≤ t * x ^ D := by
  induction l with
  | nil => simp only [tab, List.map_nil, List.sum_nil]; positivity
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have h1 := ih (fun a ha => h a (by simp [ha])) hn.2
    simp only [tab, List.map_cons, List.sum_cons] at h1 ⊢
    by_cases hD : e.1 = D
    · have z : (l.map fun e => if e.1 = D then e.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact ite_eq_right fun q => hn.1 (by rw [hD, ← q]; exact List.mem_map_of_mem ha)
      rw [z, ite_eq_left hD, add_zero, ← hD]; exact (h e (by simp)).2
    · rw [ite_eq_right hD, zero_add]; exact h1
theorem a4_le (D : ℕ) : tab a4 D ≤ 1 / 60000 * (19 / 20) ^ D :=
  tab_le (by norm_num) (by norm_num) (by first | (simp only [a4, List.forall_mem_cons]; norm_num; done) | (intro e he; simp only [a4] at he; fin_cases he <;> norm_num))
    (by first | (simp [a4]; done) | (simp only [a4, List.map_cons, List.map_nil]; decide)) D
theorem a5_le (D : ℕ) : tab a5 D ≤ 3 / 2500 * (19 / 20) ^ D :=
  tab_le (by norm_num) (by norm_num) (by first | (simp only [a5, List.forall_mem_cons]; norm_num; done) | (intro e he; simp only [a5] at he; fin_cases he <;> norm_num))
    (by first | (simp [a5]; done) | (simp only [a5, List.map_cons, List.map_nil]; decide)) D
theorem d5_le (D : ℕ) : tab d5 D ≤ 1 / 400000 * (37 / 40) ^ D :=
  tab_le (by norm_num) (by norm_num) (by first | (simp only [d5, List.forall_mem_cons]; norm_num; done) | (intro e he; simp only [d5] at he; fin_cases he <;> norm_num))
    (by first | (simp [d5]; done) | (simp only [d5, List.map_cons, List.map_nil]; decide)) D
theorem d6_le (D : ℕ) : tab d6 D ≤ 7 / 1250000 * (17 / 20) ^ D :=
  tab_le (by norm_num) (by norm_num) (by first | (simp only [d6, List.forall_mem_cons]; norm_num; done) | (intro e he; simp only [d6] at he; fin_cases he <;> norm_num))
    (by first | (simp [d6]; done) | (simp only [d6, List.map_cons, List.map_nil]; decide)) D
theorem tail_le {u x t : ℝ} (hu : 0 ≤ u) (hux : u ≤ x) (h : 3 * u ^ 24 ≤ t * x ^ 24) {D : ℕ} (hD : 24 ≤ D) : 0 ≤ 3 * (-u) ^ D + t * x ^ D := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hD
  have h1 : |(-u) ^ (24 + i)| = u ^ 24 * u ^ i := by rw [abs_pow, abs_neg, abs_of_nonneg hu, pow_add u 24 i]
  have h2 := neg_abs_le ((-u) ^ (24 + i))
  have h3 : 3 * (u ^ 24 * u ^ i) ≤ t * x ^ (24 + i) := by
    have := mul_le_mul h (pow_le_pow_left₀ hu hux i) (pow_nonneg hu i) (le_trans (by positivity) h)
    calc 3 * (u ^ 24 * u ^ i) = 3 * u ^ 24 * u ^ i := by ring
      _ ≤ t * x ^ 24 * x ^ i := this
      _ = _ := by rw [pow_add x 24 i]; ring
  rw [h1] at h2; linarith
theorem c4 (D : ℕ) : (if D ≤ 23 then tau 4 D else 0) ≤ 3 * (-1 / 3) ^ D + 1 / 60000 * (19 / 20) ^ D := by
  split_ifs with h
  · rw [tau, ite_eq_left rfl]; linarith [a4_le D]
  · have := tail_le (u := 1 / 3) (x := 19 / 20) (t := 1 / 60000) (by norm_num) (by norm_num) (by norm_num) (show 24 ≤ D by omega)
    rwa [show -(1 / 3 : ℝ) = -1 / 3 by norm_num] at this
theorem c5 (D : ℕ) : (if D ≤ 23 then tau 5 D else 0) ≤ 3 * (-2 / 3) ^ D + 3 / 2500 * (19 / 20) ^ D := by
  split_ifs with h
  · rw [tau, ite_eq_right (by norm_num), ite_eq_left rfl]; linarith [a5_le D]
  · have := tail_le (u := 2 / 3) (x := 19 / 20) (t := 3 / 2500) (by norm_num) (by norm_num) (by norm_num) (show 24 ≤ D by omega)
    rwa [show -(2 / 3 : ℝ) = -2 / 3 by norm_num] at this

section High
variable {N M : ℕ} {ψ : Pl}
/-- The certificate, block by block, inside a state of `N` particles. -/
theorem cert_avg {n s : ℕ} (hn : n = s + 3) (hs : n = 4 ∨ n = 5 ∨ n = 6) (hc : ∀ f ∈ families, f.capOK s (Dmax n) = true) {S : Finset (ℕ × (ℕ →₀ ℕ))}
    {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ} (hf : Few N n M ψ S φ D) (hM : WtP ψ M) :
    ∃ v, v ≤ (N : ℝ) / 3 * ∑ β ∈ S, (if D β ≤ Dmax n then tau n (D β) * ipP (wpl n (D β)) (φ β) ^ 2 + del n (D β) * Hq (D β) (φ β) else 0) ∧
      HasSum (fun m => wm N m * ipP ((ZP ^ m) ψ) (Xop families s ((ZP ^ m) ψ))) v := by
  subst hn
  have hB : Bob (s + 3) (Dmax (s + 3)) (Xop families s) := Xop_bob families_wf hc
  refine ⟨_, ?_, hB.avg hf hM⟩
  have n0 : ((s + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (N : ℝ) / (s + 3 : ℕ) = N / 3 * (3 / (s + 3 : ℕ)) by field_simp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun β hβ => ?_
  obtain ⟨h1, h2, h3, _⟩ := hf.st β hβ
  split_ifs with h
  · have := F1_certificate hs h (φ β) h1 h2 h3
    rw [Nat.add_sub_cancel, ← Nat.sub_add_comm h] at this
    exact this
  · rw [show Dmax (s + 3) + 1 - D β = 0 by omega]; simp

set_option maxHeartbeats 1000000 in
/-- **The gap inequality on highest states.** -/
theorem gap_high (hN3 : 3 ≤ N) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) : 1 / 25 * Hq M ψ ≤ ipP (HK M ψ) (HK M ψ) := by
  have hN0 : 0 < N := by omega
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨S4, φ4, D4, f4⟩ := few_ex (n := 4) (by norm_num) hN hM h0
  obtain ⟨S5, φ5, D5, f5⟩ := few_ex (n := 5) (by norm_num) hN hM h0
  obtain ⟨S6, φ6, D6, f6⟩ := few_ex (n := 6) (by norm_num) hN hM h0
  have P4 := pr4 hN0 f4 f6 hN hM h0
  have P5 := pr5 hN0 f5 f6 hN hM h0
  have P5' := pr5' hN0 f5 f6 hN hM h0
  have P6 := pr6 hN0 f6 f6 hN hM h0
  have H := Hsq hN3 hN hM h0 f4 f5 f6
  have t3 := eta_avg (avg_h hN hM h0) hM families
  obtain ⟨v4, b4, t4⟩ := cert_avg (n := 4) (s := 1) rfl (Or.inl rfl) cap1 f4 hM
  obtain ⟨v5, b5, t5⟩ := cert_avg (n := 5) (s := 2) rfl (Or.inr (Or.inl rfl)) cap2 f5 hM
  obtain ⟨v6, b6, t6⟩ := cert_avg (n := 6) (s := 3) rfl (Or.inr (Or.inr rfl)) cap3 f6 hM
  have S : SqF families = Xop families 0 + Xop families 1 + Xop families 2 + Xop families 3 := by
    first | (rw [squares_eq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add]; done) | (rw [squares_eq]; simp [Finset.sum_range_succ])
  have Q : 0 ≤ (N : ℝ) / 3 * Hq M ψ * (1 / 2 ^ 160 * (etaS families : ℝ)) + v4 + v5 + v6 := by
    refine (((t3.add t4).add t5).add t6).nonneg fun m => ?_
    have := mul_nonneg (wm_nonneg N m) (SqF_nonneg families ((ZP ^ m) ψ))
    rw [S, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, map_add, mul_add, mul_add, mul_add] at this
    exact this
  have hh := Hq_nonneg M ψ
  have hC : 0 ≤ C6 S6 φ6 D6 := sum_nonneg fun β _ => FT_nonneg (Gl_obs lad3 (by norm_num)) _ _
  have e0 : (N : ℝ) / 3 * Hq M ψ * (1 / 2 ^ 160 * (etaS families : ℝ)) ≤ N / 3 * (91078 / 100000 * Hq M ψ) := by
    have h1 : (1 : ℝ) / 2 ^ 160 * (etaS families : ℝ) ≤ 91078 / 100000 := by
      refine (mul_le_mul_of_nonneg_left eta_le (by positivity)).trans (le_of_eq ?_)
      first | (norm_num; done) | field_simp
    calc _ = (N : ℝ) / 3 * (1 / 2 ^ 160 * (etaS families : ℝ) * Hq M ψ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hh) (by positivity)
  have q4 : ∑ β ∈ S4, (if D4 β ≤ Dmax 4 then tau 4 (D4 β) * ipP (wpl 4 (D4 β)) (φ4 β) ^ 2 + del 4 (D4 β) * Hq (D4 β) (φ4 β) else 0) ≤
      3 * ∑ β ∈ S4, (-1 / 3) ^ D4 β * FT (Gl aP 1 1) (D4 β) (φ4 β) + 1 / 60000 * ∑ β ∈ S4, (19 / 20) ^ D4 β * FT (Gl aP 1 1) (D4 β) (φ4 β) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun β hβ => ?_
    obtain ⟨h1, _, h3, _⟩ := f4.st β hβ
    have p := FT_nonneg (Gl_obs lad1 (by norm_num : (0 : ℝ) ≤ 1)) (D4 β) (φ4 β)
    have q := mul_le_mul_of_nonneg_right (c4 (D4 β)) p
    rw [w4 h1 h3, show Dmax 4 = 23 from rfl, show del 4 (D4 β) = 0 by simp [del]]
    split_ifs at q ⊢ <;> first | linarith | nlinarith
  have q5 : ∑ β ∈ S5, (if D5 β ≤ Dmax 5 then tau 5 (D5 β) * ipP (wpl 5 (D5 β)) (φ5 β) ^ 2 + del 5 (D5 β) * Hq (D5 β) (φ5 β) else 0) ≤
      3 * ∑ β ∈ S5, (-2 / 3) ^ D5 β * FT (Gl PP 2 2) (D5 β) (φ5 β) + 3 / 2500 * ∑ β ∈ S5, (19 / 20) ^ D5 β * FT (Gl PP 2 2) (D5 β) (φ5 β) +
        1 / 400000 * ∑ β ∈ S5, (37 / 40) ^ D5 β * Hq (D5 β) (φ5 β) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun β hβ => ?_
    obtain ⟨h1, _, h3, _⟩ := f5.st β hβ
    have p := FT_nonneg (Gl_obs lad2 (by norm_num : (0 : ℝ) ≤ 2)) (D5 β) (φ5 β)
    have q := mul_le_mul_of_nonneg_right (c5 (D5 β)) p
    have p' := Hq_nonneg (D5 β) (φ5 β)
    have q' := mul_le_mul_of_nonneg_right (d5_le (D5 β)) p'
    have z : 0 ≤ (37 / 40 : ℝ) ^ D5 β * Hq (D5 β) (φ5 β) := by positivity
    rw [w5 h1 h3, show Dmax 5 = 23 from rfl, show del 5 (D5 β) = tab d5 (D5 β) by simp [del]]
    split_ifs at q ⊢ <;> first | linarith | nlinarith
  have q6 : ∑ β ∈ S6, (if D6 β ≤ Dmax 6 then tau 6 (D6 β) * ipP (wpl 6 (D6 β)) (φ6 β) ^ 2 + del 6 (D6 β) * Hq (D6 β) (φ6 β) else 0) ≤
      49 / 50 * ∑ β ∈ S6, FT (Gl TP 3 6) (D6 β) (φ6 β) + 7 / 1250000 * ∑ β ∈ S6, (17 / 20) ^ D6 β * Hq (D6 β) (φ6 β) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun β hβ => ?_
    obtain ⟨h1, _, h3, _⟩ := f6.st β hβ
    have p := FT_nonneg (Gl_obs lad3 (by norm_num : (0 : ℝ) ≤ 6)) (D6 β) (φ6 β)
    have p' := Hq_nonneg (D6 β) (φ6 β)
    have q' := mul_le_mul_of_nonneg_right (d6_le (D6 β)) p'
    have z : 0 ≤ (17 / 20 : ℝ) ^ D6 β * Hq (D6 β) (φ6 β) := by positivity
    rw [w6 h1 h3, show del 6 (D6 β) = tab d6 (D6 β) by simp [del], show tau 6 (D6 β) = 49 / 50 by norm_num [tau, theta]]
    split_ifs <;> first | linarith | nlinarith
  have c6 : ∑ β ∈ S6, FT (Gl TP 3 6) (D6 β) (φ6 β) = C6 S6 φ6 D6 := rfl
  rw [c6] at H q6
  have n3 : (0 : ℝ) < N / 3 := by positivity
  have Q' := Q.trans (add_le_add (add_le_add (add_le_add e0 (b4.trans (mul_le_mul_of_nonneg_left q4 n3.le))) (b5.trans (mul_le_mul_of_nonneg_left q5 n3.le)))
    (b6.trans (mul_le_mul_of_nonneg_left q6 n3.le)))
  rw [← mul_add, ← mul_add, ← mul_add] at Q'
  have Q'' := (mul_nonneg_iff_of_pos_left n3).1 Q'
  linarith only [P4, P5, P5', P6, H, Q'', hh, hC]
end High

end Cert
end MooreReadGap
