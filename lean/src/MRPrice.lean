/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRLoc

/-! The prices from one theorem: `price`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-- Partial sums over the tower (real sequences only). -/
theorem bdR {w f : ℕ → ℝ} {t g : ℕ → ℕ → ℝ} {M : ℕ} {x z A B H C : ℝ} (hw : ∀ m, 0 ≤ w m) (ht : ∀ p m, 0 ≤ t p m) (hg : ∀ d m, 0 ≤ g d m)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (pw : ∀ m, f m ≤ A * ∑ p ∈ range (M + m + 1), x ^ p * t p m + B * ∑ d ∈ range (M + m + 1), z ^ d * g d m)
    (h3 : ∀ p, HasSum (fun m => w m * t p m) H) (h6 : ∀ d, ∃ a, a ≤ C ∧ HasSum (fun m => w m * g d m) a) (m₁ : ℕ) :
    ∑ m ∈ range m₁, w m * f m ≤ A * H / (1 - x) + B * C / (1 - z) := by
  have mono : ∀ (f : ℕ → ℝ) (m : ℕ), m ∈ range m₁ → (∀ i, 0 ≤ f i) → ∑ i ∈ range (M + m + 1), f i ≤ ∑ i ∈ range (M + m₁), f i := fun f m hm hf0 =>
    sum_le_sum_of_subset_of_nonneg (range_mono (by have := mem_range.1 hm; omega)) fun i _ _ => hf0 i
  have s1 : ∑ m ∈ range m₁, w m * f m ≤ ∑ m ∈ range m₁, w m * (A * ∑ p ∈ range (M + m₁), x ^ p * t p m + B * ∑ d ∈ range (M + m₁), z ^ d * g d m) := by
    refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ((pw m).trans (add_le_add ?_ ?_)) (hw _)
    · exact mul_le_mul_of_nonneg_left (mono _ m hm fun i => mul_nonneg (pow_nonneg hx0 i) (ht _ _)) hA
    · exact mul_le_mul_of_nonneg_left (mono _ m hm fun i => mul_nonneg (pow_nonneg hz0 i) (hg _ _)) hB
  have s2 : ∑ m ∈ range m₁, w m * (A * ∑ p ∈ range (M + m₁), x ^ p * t p m + B * ∑ d ∈ range (M + m₁), z ^ d * g d m) =
      A * ∑ p ∈ range (M + m₁), x ^ p * ∑ m ∈ range m₁, w m * t p m + B * ∑ d ∈ range (M + m₁), z ^ d * ∑ m ∈ range m₁, w m * g d m := by
    have q : ∀ (K : ℝ) (u : ℝ) (t : ℕ → ℕ → ℝ), ∑ m ∈ range m₁, w m * (K * ∑ p ∈ range (M + m₁), u ^ p * t p m) = K * ∑ p ∈ range (M + m₁), u ^ p * ∑ m ∈ range m₁, w m * t p m := fun K u t => by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [← q, ← q, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => mul_add _ _ _
  have s3 : ∑ p ∈ range (M + m₁), x ^ p * ∑ m ∈ range m₁, w m * t p m ≤ 1 / (1 - x) * H := by
    calc _ ≤ ∑ p ∈ range (M + m₁), x ^ p * H := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun m _ => mul_nonneg (hw m) (ht _ _)) (h3 p)) (pow_nonneg hx0 p)
      _ = (∑ p ∈ range (M + m₁), x ^ p) * H := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (geo_le hx0 hx1 _) hH
  have s4 : ∑ d ∈ range (M + m₁), z ^ d * ∑ m ∈ range m₁, w m * g d m ≤ 1 / (1 - z) * C := by
    calc _ ≤ ∑ d ∈ range (M + m₁), z ^ d * C := sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by
          obtain ⟨a, ha, hs⟩ := h6 d
          exact (sum_le_hasSum _ (fun m _ => mul_nonneg (hw m) (hg _ _)) hs).trans ha) (pow_nonneg hz0 d)
      _ = (∑ d ∈ range (M + m₁), z ^ d) * C := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (geo_le hz0 hz1 _) hC
  rw [s2] at s1
  refine s1.trans ((add_le_add (mul_le_mul_of_nonneg_left s3 hA) (mul_le_mul_of_nonneg_left s4 hB)).trans (le_of_eq ?_))
  ring

/-- The thermal bound for one many-body state. -/
theorem pwL {k : ℕ} {G : ℕ → Pl → ℝ} (hG : ∀ q, Obs k q (G q)) {x z A B : ℝ} (hx0 : 0 ≤ x) (hxz : x ≤ z) (hB : 0 ≤ B)
    (hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), x ^ q * G q y ≤ A * ipP y y + B * Ten z e y)
    {y : Pl} {N e : ℕ} (hy : y.IsHomogeneous N) (hw : WtP y e) (K : ℕ) :
    ∑ d ∈ range K, x ^ d * FT G d y ≤ A * ∑ p ∈ range (e + 1), x ^ p * tq p y + B * ∑ d ∈ range (e + 1), z ^ d * FT (Gl TP 3 6) d y := by
  have hz0 : 0 ≤ z := hx0.trans hxz
  have tG : ∀ q, Obs 3 q (Gl TP 3 6 q) := Gl_obs lad3 (by norm_num)
  have c0 : ∀ p, 0 ≤ cw 3 6 p := cw_nonneg 3 (by norm_num)
  refine (cutS (e := e) (fun d => mul_nonneg (pow_nonneg hx0 d) ((FT_obs hG d).nonneg y)) (fun d hd => by rw [(FT_obs hG d).big hw hd, mul_zero]) K).trans ?_
  rw [regroupF hG hw, regroupF tG hw, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hw' := lad3.wt' hw p
  obtain ⟨n', hn'⟩ : ∃ n', (TP p y).IsHomogeneous n' := by
    rcases Nat.lt_or_ge N 3 with h' | h'
    · exact ⟨0, by rw [← lad3.c, ctr_wt0 (w := 1) (lad3.h p) hy h']; exact isHomogeneous_zero _ _ _⟩
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h'; exact ⟨n', lad3.hom hy p⟩
  rw [← mul_sum, ← mul_sum]
  have h3 : tq p y = cw 3 6 p * ipP (TP p y) (TP p y) := by rw [tq_eq, Gl]
  rw [h3]
  generalize TP p y = u at hw' hn' ⊢
  have s0 : 0 ≤ ∑ q ∈ range (e + 1), z ^ q * Gl TP 3 6 q u := sum_nonneg fun q _ => mul_nonneg (pow_nonneg hz0 q) (Gl_nonneg _ _ (by norm_num) _ _)
  have t1 : Ten z (e - p) u ≤ ∑ q ∈ range (e + 1), z ^ q * Gl TP 3 6 q u := by
    rw [Ten]; simp only [tq_eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun q _ _ => mul_nonneg (pow_nonneg hz0 q) (Gl_nonneg _ _ (by norm_num) _ _)
  have hT' : ∑ q ∈ range (e + 1), x ^ q * G q u ≤ A * ipP u u + B * ∑ q ∈ range (e + 1), z ^ q * Gl TP 3 6 q u :=
    ((cutS (e := e - p) (fun q => mul_nonneg (pow_nonneg hx0 q) ((hG q).nonneg _)) (fun q hq => by rw [(hG q).big hw' hq, mul_zero]) _).trans (hT _ _ _ hn' hw')).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left t1 hB))
  have h1 := mul_le_mul_of_nonneg_left hT' (mul_nonneg (pow_nonneg hx0 p) (c0 p))
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxz p) (mul_nonneg (c0 p) (mul_nonneg hB s0))
  generalize ∑ q ∈ range (e + 1), z ^ q * Gl TP 3 6 q u = T at h1 h2 ⊢
  generalize ∑ q ∈ range (e + 1), x ^ q * G q u = T' at h1 ⊢
  linarith [h1, h2]

section Avg
variable {N M : ℕ} {ψ : Pl} {S : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ}
/-- **The price theorem.** `h` is the energy, `C` the six-body quantity, `A`, `B` the constants of the thermal bound. -/
theorem price {k : ℕ} {G : ℕ → Pl → ℝ} {X : ℕ → Module.End ℝ Pl} (hf : Few N (k + 3) M ψ S φ D) (hG : ∀ q, Obs k q (G q)) (hI : Inv k G X) {x z A B h C : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hxz : x ≤ z) (hz1 : z < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) (hC : 0 ≤ C) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M)
    (hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), x ^ q * G q y ≤ A * ipP y y + B * Ten z e y)
    (h3 : ∀ p, HasSum (fun m => wm N m * tq p ((ZP ^ m) ψ)) (N / 3 * h))
    (h6 : ∀ d, ∃ a, a ≤ N / 6 * C ∧ HasSum (fun m => wm N m * FT (Gl TP 3 6) d ((ZP ^ m) ψ)) a) :
    (N : ℝ) / (k + 3 : ℕ) * ∑ β ∈ S, x ^ D β * FT G (D β) (φ β) / (1 - x) ≤ A * (N / 3 * h) / (1 - x) + B * (N / 6 * C) / (1 - z) := by
  have bd := fun K => bdR (w := wm N) (f := fun m => ∑ d ∈ range K, x ^ d * FT G d ((ZP ^ m) ψ)) (t := fun p m => tq p ((ZP ^ m) ψ))
    (g := fun d m => FT (Gl TP 3 6) d ((ZP ^ m) ψ)) (M := M) (wm_nonneg N) (fun _ _ => tq_nonneg _ _) (fun d _ => (FT_obs (Gl_obs lad3 (by norm_num)) d).nonneg _)
    hx0 hx1 (hx0.trans hxz) hz1 hA hB (by positivity) (by positivity) (fun m => pwL hG hx0 hxz hB hT (hom_Z hN m) (wt_Zp hM m) K) h3 h6
  generalize A * (N / 3 * h) / (1 - x) + B * (N / 6 * C) / (1 - z) = R at bd ⊢
  have lim : ∀ K, ∑ d ∈ range K, x ^ d * ((N : ℝ) / (k + 3 : ℕ) * ∑ β ∈ S, if D β ≤ d then FT G (D β) (φ β) else 0) ≤ R := fun K => by
    have hs := hasSum_sum (s := range K) fun d _ => (loc hf hG hI d).mul_left (x ^ d)
    refine le_of_tendsto' hs.tendsto_sum_nat fun m₁ => le_trans (le_of_eq ?_) (bd K m₁)
    refine sum_congr rfl fun m _ => ?_
    show _ = wm N m * ∑ d ∈ range K, x ^ d * FT G d ((ZP ^ m) ψ)
    rw [mul_sum]; exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  have hs : HasSum (fun d => x ^ d * ((N : ℝ) / (k + 3 : ℕ) * ∑ β ∈ S, if D β ≤ d then FT G (D β) (φ β) else 0))
      ((N : ℝ) / (k + 3 : ℕ) * ∑ β ∈ S, x ^ D β * FT G (D β) (φ β) / (1 - x)) := by
    have := (hasSum_sum (s := S) fun β _ => geo_tail hx0 hx1 (FT G (D β) (φ β)) (D β)).mul_left ((N : ℝ) / (k + 3 : ℕ))
    convert this using 1
    funext d; rw [mul_left_comm, mul_sum]
  exact le_of_tendsto' hs.tendsto_sum_nat lim
end Avg
end Cert
end MooreReadGap
