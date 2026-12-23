/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRLoc

/-! `H²` in blocks. For the ladder `S` with `κ` bosons (`κ = 1, 2, 3`), `n = κ + 3`, and a highest `n`-body state `φ` of degree `D`,
everything is a multiple of one number `σ = ⟨1|S_D T_0 φ⟩`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-! ### Values on the tower of a highest few-body state -/
namespace Lad
variable {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ}
/-- On a highest state `L^j S_i = (-1)^j S_(i+j)`. -/
theorem Lj (h : Lad S Sd κ) {φ : Pl} (h0 : LP φ = 0) (i j : ℕ) : (LP ^ j) (S i φ) = (-1 : ℝ) ^ j • S (i + j) φ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := LinearMap.congr_fun (h.L (i + j)) φ
    simp only [Module.End.mul_apply, LinearMap.add_apply, h0, map_zero] at e
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, eq_neg_of_add_eq_zero_left e.symm, pow_succ, ← add_assoc]; module
theorem S0Z (h : Lad S Sd κ) (φ : Pl) (j : ℕ) : S 0 ((ZP ^ j) φ) = (ZP ^ j) (S 0 φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := LinearMap.congr_fun (h.Z 0) ((ZP ^ j) φ)
    simp only [Module.End.mul_apply, LinearMap.add_apply, Nat.cast_zero, mul_zero, zero_smul, LinearMap.zero_apply, add_zero] at e
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, e, ih]
/-- Scalar part: `⟨1|S_(D+j) Z^j χ⟩ = κ^j (D+j)!/D! ⟨1|S_D χ⟩`. -/
theorem sc_Z (h : Lad S Sd κ) (χ : Pl) (D j : ℕ) : ipP 1 (S (D + j) ((ZP ^ j) χ)) * D.factorial = (κ : ℝ) ^ j * (D + j).factorial * ipP 1 (S D χ) := by
  induction j with
  | zero => simp; ring
  | succ j ih =>
    have e := LinearMap.congr_fun (h.Z (D + (j + 1))) ((ZP ^ j) χ)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e
    rw [pow_succ', Module.End.mul_apply, e, map_add, map_smul, ip_Z, show LP 1 = 0 from LP_C 1, map_zero, LinearMap.zero_apply, zero_add, smul_eq_mul,
      show D + (j + 1) - 1 = D + j by omega, mul_assoc, ih, ← add_assoc, Nat.factorial_succ, pow_succ]
    push_cast; ring
/-- `⟨1|S_i L^j χ⟩ = ⟨1|S_(i+j) χ⟩`. -/
theorem sc_L (h : Lad S Sd κ) (χ : Pl) (i j : ℕ) : ipP 1 (S i ((LP ^ j) χ)) = ipP 1 (S (i + j) χ) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have e := LinearMap.congr_fun (h.L i) ((LP ^ j) χ)
    simp only [Module.End.mul_apply, LinearMap.add_apply] at e
    rw [pow_succ', Module.End.mul_apply, e, map_add, ← ZP_adj, show ZP 1 = 0 from ZP_C 1, map_zero, LinearMap.zero_apply, zero_add, ih, add_right_comm, add_assoc]

/-- `σ = ⟨1|S_D T_0 φ⟩`. -/
noncomputable def sg (S : ℕ → Module.End ℝ Pl) (D : ℕ) (φ : Pl) : ℝ := ipP 1 (S D (TP 0 φ))
/-- `⟨1|S_i T_j φ⟩ = (-1)^j σ` for `i + j = D`. -/
theorem sc_T (h : Lad S Sd κ) {φ : Pl} (h0 : LP φ = 0) (i j : ℕ) : ipP 1 (S i (TP j φ)) = (-1) ^ j * sg S (i + j) φ := by
  have e := lad3.Lj h0 0 j
  rw [zero_add] at e
  have e1 : TP j φ = (-1 : ℝ) ^ j • (LP ^ j) (TP 0 φ) := by rw [e, smul_smul, ← mul_pow]; norm_num
  rw [e1, map_smul, map_smul, h.sc_L, smul_eq_mul, sg]
/-- The two factors of the cross term, on `Z^j φ`. -/
theorem val1 (h : Lad S Sd κ) (φ : Pl) (D j : ℕ) : ipP 1 (S (D + j) (TP 0 ((ZP ^ j) φ))) * D.factorial = (κ : ℝ) ^ j * (D + j).factorial * sg S D φ := by
  rw [lad3.S0Z, h.sc_Z, sg]
theorem val2 (h : Lad S Sd κ) {φ : Pl} (h0 : LP φ = 0) (D j : ℕ) :
    ipP 1 (S 0 (TP (D + j) ((ZP ^ j) φ))) * D.factorial = (3 : ℝ) ^ j * (D + j).factorial * ((-1) ^ D * sg S D φ) := by
  -- `⟨1|S_0 T_q Z^j φ⟩ = ⟨1|T_q Z^j (S_0 φ)⟩` because the annihilators commute
  have comm : ∀ p y, S 0 (TP p y) = TP p (S 0 y) := fun p y => by rw [← h.c, ← lad3.c p y, ← ctr_mul, mul_comm, ctr_mul, h.c, lad3.c]
  rw [comm, h.S0Z]
  have := lad3.sc_Z (S 0 φ) D j
  rw [this, ← comm, h.sc_T h0, zero_add]; norm_num
end Lad

/-- The form of the block `n = κ + 3` on a highest state: `∑_(p+q=D) t(p) c(q) ⟨1|S_q T_p φ⟩² = σ² (1/3+1/κ)^D / (6ν D!)`. -/
theorem blk_val {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ} (h : Lad S Sd κ) (hκ : 0 < κ) {ν : ℝ} (hν : 0 < ν) {φ : Pl} {D : ℕ} (hφ : φ.IsHomogeneous (κ + 3)) (h0 : LP φ = 0) :
    ∑ x ∈ antidiagonal D, cw 3 6 x.1 * (cw κ ν x.2 * ipP (S x.2 (TP x.1 φ)) (S x.2 (TP x.1 φ))) =
      Lad.sg S D φ ^ 2 * ((1 / 3 + 1 / κ) ^ D / (6 * ν * D.factorial)) := by
  have hκ' : (κ : ℝ) ≠ 0 := by positivity
  have e : ∀ x ∈ antidiagonal D, cw 3 6 x.1 * (cw κ ν x.2 * ipP (S x.2 (TP x.1 φ)) (S x.2 (TP x.1 φ))) =
      Lad.sg S D φ ^ 2 / (6 * ν * D.factorial) * ((1 / 3) ^ x.1 * (1 / (κ : ℝ)) ^ x.2 * (D.choose x.1 : ℝ)) := by
    intro x hx
    have hx' := HasAntidiagonal.mem_antidiagonal.1 hx
    have e1 : ipP (S x.2 (TP x.1 φ)) (S x.2 (TP x.1 φ)) = Lad.sg S D φ ^ 2 := by
      have h1 : (TP x.1 φ).IsHomogeneous κ := lad3.hom (by rw [add_comm]; exact hφ) _
      have h2 : S x.2 (TP x.1 φ) = ipP 1 (S x.2 (TP x.1 φ)) • (1 : Pl) := by
        conv_lhs => rw [← h.c, ctr_self (h.h _) h1]
        rw [ipP_comm, h.ip1]
      rw [h2, h.sc_T h0, add_comm x.2, hx']
      simp only [map_smul, LinearMap.smul_apply, one_one, smul_eq_mul, mul_one]
      rw [mul_mul_mul_comm, ← mul_pow]; norm_num; ring
    have h3 : (D.choose x.1 : ℝ) = D.factorial / (x.1.factorial * x.2.factorial) := by rw [← hx', Nat.cast_add_choose]
    rw [e1, h3, cw, cw, one_div_pow, one_div_pow]; push_cast; field_simp
  rw [sum_congr rfl e, ← mul_sum, Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => (1 / 3 : ℝ) ^ p * (1 / (κ : ℝ)) ^ q * (D.choose p : ℝ)), ← add_pow]
  ring

/-- The geometric series behind every sum over the momentum `q` of the contact triple. -/
theorem tow_sum {n D : ℕ} (hn : 0 < n) {ρ ρ' s s' r : ℝ} {a b : ℕ → ℝ} (ha : ∀ i, a i * D.factorial = ρ ^ i * (D + i).factorial * s)
    (hb : ∀ i, b i * D.factorial = ρ' ^ i * (D + i).factorial * s') (hr : ρ * ρ' = 3 * n * r) (hr1 : |r| < 1) :
    HasSum (fun q => if D ≤ q then cw 3 6 q * (wm n (q - D) * (a (q - D) * b (q - D))) else 0) (s * s' / (6 * 3 ^ D * D.factorial) * (1 / (1 - r) ^ (D + 1))) := by
  rw [← hasSum_nat_add_iff' D]
  have z : ∀ i ∈ range D, (if D ≤ i then cw 3 6 i * (wm n (i - D) * (a (i - D) * b (i - D))) else 0) = 0 := fun i hi => ite_eq_right (by simpa using mem_range.1 hi)
  rw [sum_eq_zero z, sub_zero]
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) D (r := r) hr1).mul_left (s * s' / (6 * 3 ^ D * D.factorial))
  convert hs using 1
  funext i
  have hD : (D.factorial : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have v1 := (eq_div_iff hD).2 (ha i)
  have v2 := (eq_div_iff hD).2 (hb i)
  have hc : (((i + D).choose D : ℕ) : ℝ) = (D + i).factorial / (D.factorial * i.factorial) := by rw [add_comm i D, Nat.cast_add_choose]
  have h1 : ((D + i).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hr' : r = ρ * ρ' / (3 * n) := by rw [hr]; field_simp
  rw [ite_eq_left (by omega), Nat.add_sub_cancel, add_comm i D, v1, v2, add_comm D i, hc, wm, cw, hr', div_pow, mul_pow, mul_pow, add_comm i D]
  push_cast; rw [pow_add (3 : ℝ) D i]; field_simp

/-- Exchange of two sums. -/
theorem exch {f g : ℕ → ℕ → ℝ} {F G T : ℕ → ℝ} {a : ℝ} (hg0 : ∀ q m, 0 ≤ g q m) (hfg : ∀ q m, |f q m| ≤ g q m) (hG : ∀ q, HasSum (g q) (G q)) (hGs : Summable G)
    (hF : ∀ q, HasSum (f q) (F q)) (hT : ∀ m, HasSum (fun q => f q m) (T m)) (ha : HasSum F a) : HasSum T a := by
  have sg : Summable fun x : ℕ × ℕ => g x.1 x.2 := (summable_prod_of_nonneg fun x => hg0 x.1 x.2).2 ⟨fun q => (hG q).summable, by simpa only [(hG _).tsum_eq] using hGs⟩
  have sf : Summable fun x : ℕ × ℕ => f x.1 x.2 := Summable.of_norm_bounded sg fun x => by rw [Real.norm_eq_abs]; exact hfg _ _
  have h1 : HasSum F (∑' x : ℕ × ℕ, f x.1 x.2) := sf.hasSum.prod_fiberwise hF
  have h2 : HasSum (fun x : ℕ × ℕ => f x.2 x.1) (∑' x : ℕ × ℕ, f x.1 x.2) := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 sf.hasSum
  have h3 := h2.prod_fiberwise hT
  rwa [h1.unique ha] at h3

section Cross
variable {S Sd : ℕ → Module.End ℝ Pl} {κ N M : ℕ} {ψ : Pl} {B : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ}
theorem st_ip (h : Lad S Sd κ) (q p : ℕ) (x : Pl) : ipP (Sd q 1 * TPd p 1) x = ipP 1 (S q (TP p x)) := by
  rw [← mul_one (Sd q 1 * TPd p 1), ip_ctr, ctr_mul, h.c, lad3.c]
/-- Sum over the momentum `q` of the triple, all highest few-body states together. -/
theorem colS {n : ℕ} {R : ℝ} (v : ℕ × (ℕ →₀ ℕ) → ℕ → ℕ → ℝ) {t : ℕ × (ℕ →₀ ℕ) → ℝ}
    (ht : ∀ β ∈ B, HasSum (fun q => if D β ≤ q then cw 3 6 q * (wm n (q - D β) * v β (D β + (q - D β)) (q - D β)) else 0) (t β)) :
    HasSum (fun q => cw 3 6 q * (R * ∑ β ∈ B, if D β ≤ q then wm n (q - D β) * v β q (q - D β) else 0)) (R * ∑ β ∈ B, t β) := by
  convert (hasSum_sum ht).mul_left R using 1
  funext q
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun β _ => ?_
  split_ifs with hq
  · rw [Nat.add_sub_cancel' hq]
  · simp
/-- Exchange for the cross term: real numbers only. -/
theorem exch2 {w c : ℕ → ℝ} {p s t : ℕ → ℕ → ℝ} {P Q R T : ℕ → ℝ} {a b d : ℝ} (hw : ∀ m, 0 ≤ w m) (hc : ∀ q, 0 ≤ c q) (hs : ∀ q m, 0 ≤ s q m) (ht : ∀ q m, 0 ≤ t q m)
    (hp : ∀ q m, |2 * p q m| ≤ s q m + t q m) (h1 : ∀ q, HasSum (fun m => w m * p q m) (P q)) (h2 : ∀ q, HasSum (fun m => w m * s q m) (Q q))
    (h3 : ∀ q, HasSum (fun m => w m * t q m) (R q)) (s1 : HasSum (fun q => c q * P q) a) (s2 : HasSum (fun q => c q * Q q) b) (s3 : HasSum (fun q => c q * R q) d)
    (hT : ∀ m, HasSum (fun q => c q * (w m * p q m)) (T m)) : HasSum T a := by
  refine exch (f := fun q m => c q * (w m * p q m)) (g := fun q m => c q * (w m * s q m) + c q * (w m * t q m)) (fun q m => ?_) (fun q m => ?_)
    (fun q => ((h2 q).mul_left (c q)).add ((h3 q).mul_left (c q))) (s2.add s3).summable (fun q => (h1 q).mul_left (c q)) hT s1
  · have := hc q; have := hw m; have := hs q m; have := ht q m; positivity
  · have h := hp q m
    rw [abs_mul, abs_mul, abs_of_nonneg (hc q), abs_of_nonneg (hw m), ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hw m)) (hc q)
    rw [abs_mul, abs_two] at h
    have := abs_nonneg (p q m); linarith
theorem ratios (hκ : 0 < κ) (hκ3 : κ ≤ 3) : |(κ : ℝ) / (κ + 3 : ℕ)| < 1 ∧ |(κ : ℝ) * κ / (3 * (κ + 3 : ℕ))| < 1 ∧ |(3 : ℝ) / (κ + 3 : ℕ)| < 1 := by
  have hnR : (0 : ℝ) < (κ + 3 : ℕ) := by positivity
  have k3 : (κ : ℝ) ≤ 3 := by exact_mod_cast hκ3
  have k1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), div_lt_one hnR]; push_cast; linarith
  · rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]; push_cast; nlinarith
  · rw [abs_of_nonneg (by positivity), div_lt_one hnR]; push_cast; linarith
/-- The three averages that occur. -/
theorem three (h : Lad S Sd κ) (hf : Few N (κ + 3) M ψ B φ D) (q : ℕ) :
    HasSum (fun m => wm N m * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ)))) ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β))))) else 0) ∧
    HasSum (fun m => wm N m * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S q (TP 0 ((ZP ^ m) ψ)))) ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β))))) else 0) ∧
    HasSum (fun m => wm N m * ipP (S 0 (TP q ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ)))) ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β))))) else 0) := by
  have hu : (Sd q 1 * TPd 0 1).IsHomogeneous (κ + 3) := (h.h q).mul (lad3.h 0)
  have hu' : WtP (Sd q 1 * TPd 0 1) q := (h.w q).mul (lad3.w 0)
  have hv : (Sd 0 1 * TPd q 1).IsHomogeneous (κ + 3) := (h.h 0).mul (lad3.h q)
  have hv' : WtP (Sd 0 1 * TPd q 1) q := by simpa using (h.w 0).mul (lad3.w q)
  have cu : ∀ y, ctr (Sd q 1 * TPd 0 1) y = S q (TP 0 y) := fun y => by rw [ctr_mul, h.c, lad3.c]
  have cv : ∀ y, ctr (Sd 0 1 * TPd q 1) y = S 0 (TP q y) := fun y => by rw [ctr_mul, h.c, lad3.c]
  have dd := hf.sum q _ _ hu hv hu' hv'
  have uu := hf.sum q _ _ hu hu hu' hu'
  have vv := hf.sum q _ _ hv hv hv' hv'
  simp only [cu, cv, st_ip h] at dd uu vv
  exact ⟨dd, uu, vv⟩
set_option maxHeartbeats 1600000 in
theorem col1 (h : Lad S Sd κ) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hf : Few N (κ + 3) M ψ B φ D) :
    HasSum (fun q => cw 3 6 q * ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β))))) else 0))
      ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, Lad.sg S (D β) (φ β) * ((-1) ^ D β * Lad.sg S (D β) (φ β)) / (6 * 3 ^ D β * (D β).factorial) * (1 / (1 - (κ : ℝ) / (κ + 3 : ℕ)) ^ (D β + 1))) := by
  have hn : 0 < κ + 3 := by omega
  have hn0 : ((κ + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have a1 : ∀ β i, ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β)))) * (D β).factorial = (κ : ℝ) ^ i * (D β + i).factorial * Lad.sg S (D β) (φ β) := fun β i => h.val1 _ _ _
  have a2 : ∀ β ∈ B, ∀ i, ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β)))) * (D β).factorial = (3 : ℝ) ^ i * (D β + i).factorial * ((-1) ^ D β * Lad.sg S (D β) (φ β)) :=
    fun β hβ i => h.val2 (hf.st β hβ).2.2.1 _ _
  refine colS (B := B) (D := D) (n := κ + 3) (R := (N : ℝ) / (κ + 3 : ℕ)) (fun β q i => ipP 1 (S q (TP 0 ((ZP ^ i) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ i) (φ β))))) fun β hβ => ?_
  exact tow_sum hn (a := fun i => ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β))))) (b := fun i => ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β))))) (a1 β) (a2 β hβ) (r := (κ : ℝ) / (κ + 3 : ℕ)) (by field_simp) (ratios hκ hκ3).1
set_option maxHeartbeats 1600000 in
theorem col2 (h : Lad S Sd κ) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hf : Few N (κ + 3) M ψ B φ D) :
    HasSum (fun q => cw 3 6 q * ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S q (TP 0 ((ZP ^ (q - D β)) (φ β))))) else 0))
      ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, Lad.sg S (D β) (φ β) * Lad.sg S (D β) (φ β) / (6 * 3 ^ D β * (D β).factorial) * (1 / (1 - (κ : ℝ) * κ / (3 * (κ + 3 : ℕ))) ^ (D β + 1))) := by
  have hn : 0 < κ + 3 := by omega
  have hn0 : ((κ + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have a1 : ∀ β i, ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β)))) * (D β).factorial = (κ : ℝ) ^ i * (D β + i).factorial * Lad.sg S (D β) (φ β) := fun β i => h.val1 _ _ _
  have a2 : ∀ β ∈ B, ∀ i, ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β)))) * (D β).factorial = (3 : ℝ) ^ i * (D β + i).factorial * ((-1) ^ D β * Lad.sg S (D β) (φ β)) :=
    fun β hβ i => h.val2 (hf.st β hβ).2.2.1 _ _
  refine colS (B := B) (D := D) (n := κ + 3) (R := (N : ℝ) / (κ + 3 : ℕ)) (fun β q i => ipP 1 (S q (TP 0 ((ZP ^ i) (φ β)))) * ipP 1 (S q (TP 0 ((ZP ^ i) (φ β))))) fun β hβ => ?_
  exact tow_sum hn (a := fun i => ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β))))) (b := fun i => ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β))))) (a1 β) (a1 β) (r := (κ : ℝ) * κ / (3 * (κ + 3 : ℕ))) (by field_simp) (ratios hκ hκ3).2.1
set_option maxHeartbeats 1600000 in
theorem col3 (h : Lad S Sd κ) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hf : Few N (κ + 3) M ψ B φ D) :
    HasSum (fun q => cw 3 6 q * ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, if D β ≤ q then wm (κ + 3) (q - D β) *
      (ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ (q - D β)) (φ β))))) else 0))
      ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, ((-1) ^ D β * Lad.sg S (D β) (φ β)) * ((-1) ^ D β * Lad.sg S (D β) (φ β)) / (6 * 3 ^ D β * (D β).factorial) * (1 / (1 - (3 : ℝ) / (κ + 3 : ℕ)) ^ (D β + 1))) := by
  have hn : 0 < κ + 3 := by omega
  have hn0 : ((κ + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have a1 : ∀ β i, ipP 1 (S (D β + i) (TP 0 ((ZP ^ i) (φ β)))) * (D β).factorial = (κ : ℝ) ^ i * (D β + i).factorial * Lad.sg S (D β) (φ β) := fun β i => h.val1 _ _ _
  have a2 : ∀ β ∈ B, ∀ i, ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β)))) * (D β).factorial = (3 : ℝ) ^ i * (D β + i).factorial * ((-1) ^ D β * Lad.sg S (D β) (φ β)) :=
    fun β hβ i => h.val2 (hf.st β hβ).2.2.1 _ _
  refine colS (B := B) (D := D) (n := κ + 3) (R := (N : ℝ) / (κ + 3 : ℕ)) (fun β q i => ipP 1 (S 0 (TP q ((ZP ^ i) (φ β)))) * ipP 1 (S 0 (TP q ((ZP ^ i) (φ β))))) fun β hβ => ?_
  exact tow_sum hn (a := fun i => ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β))))) (b := fun i => ipP 1 (S 0 (TP (D β + i) ((ZP ^ i) (φ β))))) (a2 β hβ) (a2 β hβ) (r := (3 : ℝ) / (κ + 3 : ℕ)) (by field_simp) (ratios hκ hκ3).2.2
set_option maxHeartbeats 1600000 in
/-- **The cross term of one block of `H²`**, averaged over the centre of mass. -/
theorem cross (h : Lad S Sd κ) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hf : Few N (κ + 3) M ψ B φ D) (hM : WtP ψ M) :
    HasSum (fun m => ∑ q ∈ range (M + m + 1), cw 3 6 q * (wm N m * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ)))))
      ((N : ℝ) / (κ + 3 : ℕ) * ∑ β ∈ B, Lad.sg S (D β) (φ β) * ((-1) ^ D β * Lad.sg S (D β) (φ β)) / (6 * 3 ^ D β * (D β).factorial) *
        (1 / (1 - (κ : ℝ) / (κ + 3 : ℕ)) ^ (D β + 1))) := by
  have t := three h hf
  have s1 := col1 h hκ hκ3 hf
  have s2 := col2 h hκ hκ3 hf
  have s3 := col3 h hκ hκ3 hf
  have hT : ∀ m, HasSum (fun q => cw 3 6 q * (wm N m * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ)))))
      (∑ q ∈ range (M + m + 1), cw 3 6 q * (wm N m * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ))))) := fun m => by
    refine hasSum_sum_of_ne_finset_zero fun q hq => ?_
    have hq' : M + m < q := by have := mt mem_range.2 hq; omega
    rw [lad3.big (wt_Zp hM m) hq', map_zero, map_zero, mul_zero, mul_zero]
  have hp : ∀ q m, |2 * ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ)))| ≤ ipP (S q (TP 0 ((ZP ^ m) ψ))) (S q (TP 0 ((ZP ^ m) ψ))) +
      ipP (S 0 (TP q ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ))) := fun q m => (plane_osc 0).two_ip _ _
  have c0 : ∀ q, 0 ≤ cw 3 6 q := cw_nonneg 3 (by norm_num)
  have i1 : ∀ q m, 0 ≤ ipP (S q (TP 0 ((ZP ^ m) ψ))) (S q (TP 0 ((ZP ^ m) ψ))) := fun q m => ip_nonneg _
  have i2 : ∀ q m, 0 ≤ ipP (S 0 (TP q ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ))) := fun q m => ip_nonneg _
  exact exch2 (w := wm N) (c := cw 3 6) (p := fun q m => ipP (S q (TP 0 ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ))))
    (s := fun q m => ipP (S q (TP 0 ((ZP ^ m) ψ))) (S q (TP 0 ((ZP ^ m) ψ)))) (t := fun q m => ipP (S 0 (TP q ((ZP ^ m) ψ))) (S 0 (TP q ((ZP ^ m) ψ))))
    (wm_nonneg N) c0 i1 i2 hp (fun q => (t q).1) (fun q => (t q).2.1) (fun q => (t q).2.2) s1 s2 s3 hT
end Cross
end Cert
end MooreReadGap
