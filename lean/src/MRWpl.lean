/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRSq
import MRInst
import MRF1

/-! The vectors `w*_(n,D)` of the certificate against the blocks of `H²`: `⟨w*|φ⟩² = b_n(φ)` on highest states; and the four prices with numbers. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

theorem pair_pp (q : ℕ) : ∑ i ∈ range (q + 1), (q.choose i : ℝ) • cP i (cP (q - i) (1 : Pl)) = PPd q 1 := by
  rw [PPd, LinearMap.smul_apply, conv, LinearMap.sum_apply, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (cs i * cs j) (1 : Pl)), smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : (q.choose i : ℝ) = q.factorial / (i.factorial * (q - i).factorial) := Nat.cast_choose ℝ (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [h, Module.End.mul_apply, cs, cs, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, smul_smul]
  congr 1; field_simp <;> ring

/-- `⟨w̃_D|φ⟩` for a ladder: `∑_q (-1)^q C(D,q) 3^q u^(D-q) ⟨S_q T_(D-q) φ⟩ = (-1)^D (r+u)^D σ`. -/
theorem w_val {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ} (h : Lad S Sd κ) {φ : Pl} (h0 : LP φ = 0) (D : ℕ) (r u : ℝ) :
    ipP (∑ q ∈ range (D + 1), ((-1) ^ q * ((D.choose q : ℝ) * r ^ q * u ^ (D - q))) • TPd (D - q) (Sd q 1)) φ = (-1) ^ D * (r + u) ^ D * Lad.sg S D φ := by
  rw [map_sum, LinearMap.sum_apply, add_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have e : ipP (TPd (D - q) (Sd q 1)) φ = (-1) ^ (D - q) * Lad.sg S D φ := by
    rw [ipP_comm, plane_adj.T, h.ip1, h.sc_T h0, Nat.add_sub_cancel' hq']
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, e]
  have e2 : (-1 : ℝ) ^ D = (-1) ^ q * (-1) ^ (D - q) := by rw [← pow_add, Nat.add_sub_cancel' hq']
  rw [e2]; ring

theorem sqD (a s : ℝ) (D : ℕ) : ((-1) ^ D * a ^ D * s) ^ 2 = (a ^ 2) ^ D * s ^ 2 := by
  have h : ((-1 : ℝ) ^ D) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ = ((-1 : ℝ) ^ D) ^ 2 * (a ^ 2) ^ D * s ^ 2 := by rw [mul_pow, mul_pow, ← pow_mul a D 2, ← pow_mul a 2 D, mul_comm D 2]
    _ = _ := by rw [h, one_mul]
theorem alg {A B F s c : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hF : F ≠ 0) (hc : c ≠ 0) : A * A * B * s ^ 2 / (c * F * A * B) = s ^ 2 * (A / (c * F)) := by field_simp
theorem alg' {A B F s c : ℝ} (hB : B ≠ 0) (hF : F ≠ 0) (hc : c ≠ 0) : A * B * s ^ 2 / (c * B * F) = s ^ 2 * (A / (c * F)) := by field_simp
theorem w4 {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous 4) (h0 : LP φ = 0) : ipP (wpl 4 D) φ ^ 2 = FT (Gl aP 1 1) D φ := by
  have e : FT (Gl aP 1 1) D φ = _ := blk_val lad1 (by norm_num) (by norm_num : (0 : ℝ) < 1) hφ h0
  have w := w_val lad1 h0 D 3 1
  simp only [one_pow, mul_one] at w
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  have e1 : ((3 + 1 : ℝ) ^ 2) ^ D = (4 / 3) ^ D * (4 / 3) ^ D * 9 ^ D := by rw [← mul_pow, ← mul_pow]; norm_num
  have e2 : (1 / 3 + 1 / ((1 : ℕ) : ℝ)) = 4 / 3 := by norm_num
  have e3 : ((3 : ℝ) ^ D) ^ 2 = 9 ^ D := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e4 : nw 4 D = 6 * (D.factorial : ℝ) * (4 / 3) ^ D * 9 ^ D := by rw [nw, ite_eq_left rfl, e3]
  rw [wpl_sq (s := 1) rfl (Or.inl rfl), wvec4, w, e, sqD, e1, e2, e4, mul_one]
  exact alg (by positivity) (by positivity) hD (by norm_num)
theorem w5 {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous 5) (h0 : LP φ = 0) : ipP (wpl 5 D) φ ^ 2 = FT (Gl PP 2 2) D φ := by
  have e : FT (Gl PP 2 2) D φ = _ := blk_val lad2 (by norm_num) (by norm_num : (0 : ℝ) < 2) hφ h0
  have w := w_val lad2 h0 D 3 2
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  have e1 : ((3 + 2 : ℝ) ^ 2) ^ D = (5 / 6) ^ D * (5 / 6) ^ D * 36 ^ D := by rw [← mul_pow, ← mul_pow]; norm_num
  have e2 : (1 / 3 + 1 / ((2 : ℕ) : ℝ)) = 5 / 6 := by norm_num
  have e3 : ((6 : ℝ) ^ D) ^ 2 = 36 ^ D := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e4 : nw 5 D = 12 * (D.factorial : ℝ) * (5 / 6) ^ D * 36 ^ D := by rw [nw, ite_eq_right (by norm_num), ite_eq_left rfl, e3]
  rw [wpl_sq (s := 2) rfl (Or.inr (Or.inl rfl)), wvec5]
  simp only [pair_pp]
  rw [w, e, sqD, e1, e2, e4, show (6 : ℝ) * 2 = 12 by norm_num]
  exact alg (by positivity) (by positivity) hD (by norm_num)
theorem w6 {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous 6) (h0 : LP φ = 0) : ipP (wpl 6 D) φ ^ 2 = FT (Gl TP 3 6) D φ := by
  have e : FT (Gl TP 3 6) D φ = _ := blk_val lad3 (by norm_num) (by norm_num : (0 : ℝ) < 6) hφ h0
  have w := w_val lad3 h0 D 1 1
  simp only [one_pow, mul_one] at w
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  have e1 : ((1 + 1 : ℝ) ^ 2) ^ D = (2 / 3) ^ D * 6 ^ D := by rw [← mul_pow]; norm_num
  have e2 : (1 / 3 + 1 / ((3 : ℕ) : ℝ)) = 2 / 3 := by norm_num
  have e4 : nw 6 D = 36 * 6 ^ D * (D.factorial : ℝ) := by rw [nw, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  rw [wpl_sq (s := 3) rfl (Or.inr (Or.inr rfl)), wvec6, w, e, sqD, e1, e2, e4, show (6 : ℝ) * 6 = 36 by norm_num]
  exact alg' (by positivity) hD (by norm_num)

theorem Sp1_eq (q : ℕ) : Sp 1 q = Gl aP 1 1 q := funext fun y => by
  rw [Sp, sum_eq_single (q, 0)]
  · simp [Sp, Gl, cw]
  · rintro ⟨i, j⟩ h h1
    have h2 : i + j = q := HasAntidiagonal.mem_antidiagonal.1 h
    have : j ≠ 0 := fun h3 => h1 (Prod.ext (by show i = q; omega) h3)
    simp [Sp, this]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

section Prices
variable {N M : ℕ} {ψ : Pl} {S B : Finset (ℕ × (ℕ →₀ ℕ))} {φ θ : ℕ × (ℕ →₀ ℕ) → Pl} {D E : ℕ × (ℕ →₀ ℕ) → ℕ}
theorem pr4 (hN0 : 0 < N) (hf : Few N 4 M ψ B θ E) (hf6 : Few N 6 M ψ S φ D) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∑ β ∈ B, (19 / 20 : ℝ) ^ E β * FT (Gl aP 1 1) (E β) (θ β) ≤ 160 / 3 * Hq M ψ + 2 / 3 * C6 S φ D := by
  have hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), (19 / 20 : ℝ) ^ q * Gl aP 1 1 q y ≤ 40 * ipP y y + 10 / 29 * Ten (57 / 58) e y :=
    fun y n e h h' => by
      have t := th_one (c := 20 / 19) (by norm_num) h h'
      rw [show (1 / (20 / 19) : ℝ) = 19 / 20 by norm_num, show 2 * ((20 / 19 : ℝ) / (20 / 19 - 1)) = 40 by norm_num,
        show (20 / 19 : ℝ) / (20 / 19 + 2) = 10 / 29 by norm_num, show 3 / ((20 / 19 : ℝ) + 2) = 57 / 58 by norm_num] at t
      simpa only [Sp1_eq] using t
  refine (price' (k := 1) hN0 hf hf6 (Gl_obs lad1 (by norm_num)) (Gl_inv lad1 (by norm_num) 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hN hM h0 hT).trans (le_of_eq ?_)
  push_cast; ring
theorem pr5 (hN0 : 0 < N) (hf : Few N 5 M ψ B θ E) (hf6 : Few N 6 M ψ S φ D) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∑ β ∈ B, (19 / 20 : ℝ) ^ E β * FT (Gl PP 2 2) (E β) (θ β) ≤ 100 / 3 * Hq M ψ + 5 / 3 * C6 S φ D := by
  have hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), (19 / 20 : ℝ) ^ q * Gl PP 2 2 q y ≤ 20 * ipP y y + 80 / 59 * Ten (57 / 59) e y :=
    fun y n e h h' => by
      have t := th_pair (c := 40 / 19) (by norm_num) h h'
      rwa [show (2 / (40 / 19) : ℝ) = 19 / 20 by norm_num, show (40 / 19 : ℝ) / (40 / 19 - 2) = 20 by norm_num,
        show 2 * (40 / 19 : ℝ) / (40 / 19 + 1) = 80 / 59 by norm_num, show 3 / ((40 / 19 : ℝ) + 1) = 57 / 59 by norm_num] at t
  refine (price' (k := 2) hN0 hf hf6 (Gl_obs lad2 (by norm_num)) (Gl_inv lad2 (by norm_num) 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hN hM h0 hT).trans (le_of_eq ?_)
  push_cast; ring
theorem pr5' (hN0 : 0 < N) (hf : Few N 5 M ψ B θ E) (hf6 : Few N 6 M ψ S φ D) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∑ β ∈ B, (37 / 40 : ℝ) ^ E β * Hq (E β) (θ β) ≤ 16000 / 27 * Hq M ψ + 250 / 9 * C6 S φ D := by
  have hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), (37 / 40 : ℝ) ^ q * Sp 2 q y ≤ 6400 / 9 * ipP y y + 4000 / 171 * Ten (37 / 38) e y :=
    fun y n e h h' => by
      have t := th_two (c := 40 / 37) (by norm_num) h h'
      rwa [show (1 / (40 / 37) : ℝ) = 37 / 40 by norm_num, show 4 * ((40 / 37 : ℝ) / (40 / 37 - 1)) ^ 2 = 6400 / 9 by norm_num,
        show 5 * (((40 / 37 : ℝ) / (40 / 37 - 1)) ^ 2 * ((40 / 37 - 1) / (40 / 37 + 2))) = 4000 / 171 by norm_num, show 3 / ((40 / 37 : ℝ) + 2) = 37 / 38 by norm_num] at t
  have h := price' (k := 2) hN0 hf hf6 (Sp_obs 2) (Sp_inv 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN hM h0 hT
  have f : ∀ β ∈ B, (37 / 40 : ℝ) ^ E β * FT (Sp 2) (E β) (θ β) = 2 * ((37 / 40 : ℝ) ^ E β * Hq (E β) (θ β)) := fun β hβ => by
    rw [FT_Sp (k := 2) (hf.st β hβ).1 (hf.st β hβ).2.1, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], mul_left_comm]
  rw [sum_congr rfl f, ← mul_sum] at h
  push_cast at h
  linarith
theorem pr6 (hN0 : 0 < N) (hf : Few N 6 M ψ B θ E) (hf6 : Few N 6 M ψ S φ D) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∑ β ∈ B, (17 / 20 : ℝ) ^ E β * Hq (E β) (θ β) ≤ 32000 / 27 * Hq M ψ + 1400 / 9 * C6 S φ D := by
  have hT : ∀ (y : Pl) (n e : ℕ), y.IsHomogeneous n → WtP y e → ∑ q ∈ range (e + 1), (17 / 20 : ℝ) ^ q * Sp 3 q y ≤ 32000 / 9 * ipP y y + 28000 / 81 * Ten (17 / 18) e y :=
    fun y n e h h' => by
      have t := th_three (c := 20 / 17) (by norm_num) h h'
      rwa [show (1 / (20 / 17) : ℝ) = 17 / 20 by norm_num, show 12 * ((20 / 17 : ℝ) / (20 / 17 - 1)) ^ 3 = 32000 / 9 by norm_num,
        show 21 * (((20 / 17 : ℝ) / (20 / 17 - 1)) ^ 3 * ((20 / 17 - 1) / (20 / 17 + 2))) = 28000 / 81 by norm_num, show 3 / ((20 / 17 : ℝ) + 2) = 17 / 18 by norm_num] at t
  have h := price' (k := 3) hN0 hf hf6 (Sp_obs 3) (Sp_inv 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN hM h0 hT
  have f : ∀ β ∈ B, (17 / 20 : ℝ) ^ E β * FT (Sp 3) (E β) (θ β) = 6 * ((17 / 20 : ℝ) ^ E β * Hq (E β) (θ β)) := fun β hβ => by
    rw [FT_Sp (k := 3) (hf.st β hβ).1 (hf.st β hβ).2.1, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial], mul_left_comm]
  rw [sum_congr rfl f, ← mul_sum] at h
  push_cast at h
  linarith
end Prices
end Cert
end MooreReadGap
