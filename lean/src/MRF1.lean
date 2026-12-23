/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRTarget
import Mathlib.Analysis.Real.Sqrt

/-! (F1) of the paper as one inequality between operators on the Fock space of the plane, and its reduction to the 63 blocks. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

/-! ### The target vectors `w*_{n,D}` of the paper, equations (8.1), (8.2) -/
/-- `T_p† = T̃_p† / √(6·3^p p!)`: three bosons in the normalised state `v*_p`. -/
noncomputable def vst (p : ℕ) : Module.End ℝ Pl := (1 / √(6 * 3 ^ p * p.factorial)) • TPd p
/-- One boson in `z^q/√q!`. -/
noncomputable def est (q : ℕ) : Pl := (1 / √(q.factorial)) • cP q 1
/-- Two bosons in `(z_4+z_5)^q/√(2^q q!)`. -/
noncomputable def pst (q : ℕ) : Pl := (1 / √(2 * 2 ^ q * q.factorial)) • ∑ i ∈ range (q + 1), (q.choose i : ℝ) • cP i (cP (q - i) 1)
/-- `w*_{n,D}`, `n = 4, 5, 6`; the sum over `q = D - p`. -/
noncomputable def wpl (n D : ℕ) : Pl :=
  if n = 4 then ∑ q ∈ range (D + 1), ((-1) ^ q * √(D.choose q * (1 / 4) ^ (D - q) * (3 / 4) ^ q)) • vst (D - q) (est q)
  else if n = 5 then ∑ q ∈ range (D + 1), ((-1) ^ q * √(D.choose q * (2 / 5) ^ (D - q) * (3 / 5) ^ q)) • vst (D - q) (pst q)
  else ∑ q ∈ range (D + 1), ((-1) ^ q * √(D.choose q * (1 / 2) ^ D)) • vst (D - q) (vst q 1)
/-- The square of the factor between `wvec` and `wpl`. -/
noncomputable def nw (n D : ℕ) : ℝ :=
  if n = 4 then 6 * (D.factorial : ℝ) * (4 / 3) ^ D * (3 ^ D) ^ 2
  else if n = 5 then 12 * (D.factorial : ℝ) * (5 / 6) ^ D * (6 ^ D) ^ 2
  else 36 * 6 ^ D * (D.factorial : ℝ)
theorem nw_pos (n D : ℕ) : 0 < nw n D := by rw [nw]; split_ifs <;> positivity

theorem sg_eq (q n : ℕ) : ((sg q n : ℤ) : ℝ) = (-1) ^ q * n := by
  rcases Nat.even_or_odd q with h | h
  · rw [sg, Nat.even_iff.mp h, h.neg_one_pow]; simp
  · rw [sg, Nat.odd_iff.mp h, h.neg_one_pow]; show ((Int.subNatNat 0 n : ℤ) : ℝ) = _; rw [snn0]; simp

theorem wvec4 (D : ℕ) : wvec 1 D = ∑ q ∈ range (D + 1), ((-1) ^ q * ((D.choose q : ℝ) * 3 ^ q)) • TPd (D - q) (cP q 1) := by
  rw [wvec, wlist, if_pos rfl, List.map_map, lr]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≤ D := by have := mem_range.mp hq; omega
  simp only [Function.comp, sg_eq, bin_eq hq', List.sum_cons, List.sum_nil, add_zero, wd_cons]
  push_cast; simp [wd]
theorem wvec5 (D : ℕ) : wvec 2 D = ∑ q ∈ range (D + 1), ((-1) ^ q * ((D.choose q : ℝ) * 3 ^ q * 2 ^ (D - q))) •
    TPd (D - q) (∑ i ∈ range (q + 1), (q.choose i : ℝ) • cP i (cP (q - i) 1)) := by
  rw [wvec, wlist, if_neg (by omega), if_pos rfl, fm, lr]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≤ D := by have := mem_range.mp hq; omega
  rw [List.map_map, lr, map_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ q := by have := mem_range.mp hi; omega
  simp only [Function.comp, sg_eq, bin_eq hq', bin_eq hi', List.sum_cons, List.sum_nil, add_zero, wd_cons, show i + (q - i) = q by omega,
    map_smul, smul_smul]
  congr 1
  · push_cast; ring
theorem wvec6 (D : ℕ) : wvec 3 D = ∑ q ∈ range (D + 1), ((-1) ^ q * (D.choose q : ℝ)) • TPd (D - q) (TPd q 1) := by
  rw [wvec, wlist, if_neg (by omega), if_neg (by omega), fm, lr]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≤ D := by have := mem_range.mp hq; omega
  rw [TPd_tri q, tri, fm, fm, lr, lr, LinearMap.sum_apply, map_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ q := by have := mem_range.mp hi; omega
  rw [List.map_map, List.map_map, lr, lr, LinearMap.sum_apply, map_sum, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ q - i := by have := mem_range.mp hj; omega
  simp only [Function.comp, sg_eq, bin_eq hq', bin_eq hi', bin_eq hj', List.sum_cons, List.sum_nil, add_zero, show i + (j + (q - i - j)) = q by omega,
    LinearMap.smul_apply, map_smul, smul_smul]
  congr 1
  push_cast; ring

theorem sq3 {A B C E F : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E) (hF : 0 ≤ F) (h : A * E = F ^ 2 * (B * C)) :
    √A * ((1 / √B) * (1 / √C)) = 1 / √E * F := by
  have h1 : √A * √E = F * (√B * √C) := by
    rw [← Real.sqrt_mul hA, h, Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF, Real.sqrt_mul hB.le]
  have b := Real.sqrt_pos.mpr hB
  have c := Real.sqrt_pos.mpr hC
  have e := Real.sqrt_pos.mpr hE
  field_simp
  linear_combination h1

theorem wpl_eq {n s : ℕ} (hn : n = s + 3) (hs : s = 1 ∨ s = 2 ∨ s = 3) (D : ℕ) : wpl n D = (1 / √(nw n D)) • wvec s D := by
  have hf : ∀ q ∈ range (D + 1), ∃ p, D = p + q ∧ D - q = p ∧ (D.factorial : ℝ) = D.choose q * q.factorial * p.factorial := fun q hq => by
    have hq' : q ≤ D := by have := mem_range.mp hq; omega
    exact ⟨D - q, by omega, rfl, by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hq').symm⟩
  have hE := nw_pos n D
  rcases hs with rfl | rfl | rfl <;> subst hn
  · rw [wpl, if_pos rfl, wvec4, smul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨p, hD, hp, hfac⟩ := hf q hq
    rw [hp, vst, est, LinearMap.smul_apply, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have key := sq3 (A := D.choose q * (1 / 4) ^ p * (3 / 4) ^ q) (B := 6 * 3 ^ p * p.factorial) (C := q.factorial) (F := D.choose q * 3 ^ q)
      (by positivity) (by positivity) (by positivity) hE (by positivity) (by
        rw [nw, if_pos rfl, hfac]
        generalize (D.choose q : ℝ) = c
        rw [hD, pow_add, pow_add]
        have h1 : (1 / 4 : ℝ) ^ p * (4 / 3) ^ p * (3 ^ p) ^ 2 = 3 ^ p := by rw [← pow_mul, mul_comm p 2, pow_mul, ← mul_pow, ← mul_pow]; norm_num
        have h2 : (3 / 4 : ℝ) ^ q * (4 / 3) ^ q = 1 := by rw [← mul_pow]; norm_num
        linear_combination (6 * c ^ 2 * q.factorial * p.factorial * (3 ^ q) ^ 2) * (((3 / 4 : ℝ) ^ q * (4 / 3) ^ q) * h1 + 3 ^ p * h2))
    linear_combination ((-1 : ℝ) ^ q) * key
  · rw [wpl, if_neg (by omega), if_pos rfl, wvec5, smul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨p, hD, hp, hfac⟩ := hf q hq
    rw [hp, vst, pst, LinearMap.smul_apply, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have key := sq3 (A := D.choose q * (2 / 5) ^ p * (3 / 5) ^ q) (B := 6 * 3 ^ p * p.factorial) (C := 2 * 2 ^ q * q.factorial)
      (F := D.choose q * 3 ^ q * 2 ^ p) (by positivity) (by positivity) (by positivity) hE (by positivity) (by
        rw [nw, if_neg (by omega), if_pos rfl, hfac]
        generalize (D.choose q : ℝ) = c
        rw [hD, pow_add, pow_add]
        have h1 : (2 / 5 : ℝ) ^ p * (5 / 6) ^ p * (6 ^ p) ^ 2 = (2 ^ p) ^ 2 * 3 ^ p := by
          rw [← pow_mul, ← pow_mul, mul_comm p 2, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        have h2 : (3 / 5 : ℝ) ^ q * (5 / 6) ^ q * (6 ^ q) ^ 2 = (3 ^ q) ^ 2 * 2 ^ q := by
          rw [← pow_mul, ← pow_mul, mul_comm q 2, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num
        linear_combination (12 * c ^ 2 * q.factorial * p.factorial) * (((3 / 5 : ℝ) ^ q * (5 / 6) ^ q * (6 ^ q) ^ 2) * h1 + (2 ^ p) ^ 2 * 3 ^ p * h2))
    linear_combination ((-1 : ℝ) ^ q) * key
  · rw [wpl, if_neg (by omega), if_neg (by omega), wvec6, smul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨p, hD, hp, hfac⟩ := hf q hq
    rw [hp, vst, vst, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have key := sq3 (A := D.choose q * (1 / 2) ^ D) (B := 6 * 3 ^ p * p.factorial) (C := 6 * 3 ^ q * q.factorial)
      (F := D.choose q) (by positivity) (by positivity) (by positivity) hE (by positivity) (by
        rw [nw, if_neg (by omega), if_neg (by omega), hfac]
        generalize (D.choose q : ℝ) = c
        have h1 : (1 / 2 : ℝ) ^ D * 6 ^ D = 3 ^ p * 3 ^ q := by rw [← mul_pow, ← pow_add, ← hD]; norm_num
        linear_combination (36 * c ^ 2 * q.factorial * p.factorial) * h1)
    linear_combination ((-1 : ℝ) ^ q) * key
theorem wpl_sq {n s : ℕ} (hn : n = s + 3) (hs : s = 1 ∨ s = 2 ∨ s = 3) (D : ℕ) (ψ : Pl) :
    ipP (wpl n D) ψ ^ 2 = ipP (wvec s D) ψ ^ 2 / nw n D := by
  rw [wpl_eq hn hs, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt (nw_pos n D).le]; ring

/-! ### The operators `F_ρ` -/
/-- `F_ρ†` is the adjoint of `F_ρ`. -/
theorem F_adj (l : List Term) (r : List ℤ) (x y : Pl) : ipP x (Fdg aP cP TPd l r y) = ipP (Fop aP cP TP l r x) y := by
  have h1 : ∀ (L : List ℕ) (u v : Pl), ipP (wd cP L u) v = ipP u (wd aP L v) := fun L u v => by
    rw [ipP_comm, ip_wd plane_heis plane_adj, ipP_comm]
  induction l generalizing r with
  | nil => simp [Fdg, Fop, zs]
  | cons q l ih => cases r with
    | nil => simp [Fdg, Fop, zs]
    | cons c r =>
      have h2 := ih r
      simp only [Fdg, Fop, zs] at h2 ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons, LinearMap.add_apply, map_add, h2, LinearMap.smul_apply, map_smul, Module.End.mul_apply, h1,
        plane_adj.T, ip_wd plane_heis plane_adj]
/-- `∑_ρ F_ρ† F_ρ` with the scaling `2^(-160)` of the integer data. -/
noncomputable def SqF (fs : List Fam) : Module.End ℝ Pl :=
  (1 / 2 ^ 160 : ℝ) • (fs.map fun f => (f.R.map fun r => Fdg aP cP TPd f.terms r * Fop aP cP TP f.terms r).sum).sum
/-- All terms have `|I| - |J| = i - j`, `|J| ≤ m` and `|I| ≤ 3 - m`. -/
def Fam.chk (f : Fam) (i j m : ℕ) : Bool := f.grps.all fun g => g.ops.all fun o =>
  Nat.beq (g.I.length + j) (i + o.1.length) && Nat.ble o.1.length m && Nat.ble (g.I.length + m) 3
/-- The shapes (A), (B), (C) of the paper: `T, c†cT`; `cT, c†ccT`; `c†T, c†c†cT`. -/
def Fam.shp (f : Fam) : Bool := f.chk 0 0 1 || f.chk 0 1 2 || f.chk 1 0 1
theorem Fam.chk_spec {f : Fam} {i j m : ℕ} (h : f.chk i j m = true) : ∀ a ∈ f.terms, ∀ b ∈ f.terms,
    a.I.length + b.J.length = b.I.length + a.J.length ∧ a.J.length + b.I.length ≤ 3 := by
  simp only [Fam.chk, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  have h1 : ∀ a ∈ f.terms, a.I.length + j = i + a.J.length ∧ a.J.length ≤ m ∧ a.I.length + m ≤ 3 := by
    intro a ha
    simp only [Fam.terms, Fam.prs, List.mem_map, List.mem_flatMap] at ha
    obtain ⟨_, ⟨g, hg, o, ho, rfl⟩, rfl⟩ := ha
    obtain ⟨⟨h2, h3⟩, h4⟩ := h g hg o ho
    exact ⟨h2, h3, h4⟩
  intro a ha b hb
  have := h1 a ha
  have := h1 b hb
  omega
theorem Fam.shp_spec {f : Fam} (h : f.shp = true) : ∀ a ∈ f.terms, ∀ b ∈ f.terms,
    a.I.length + b.J.length = b.I.length + a.J.length ∧ a.J.length + b.I.length ≤ 3 := by
  simp only [Fam.shp, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> exact Fam.chk_spec h
theorem contr_len (a : ℕ) (x : List ℕ) : ∀ y ∈ Cert.contr a x, y.length + 1 = x.length := by
  induction x with
  | nil => simp [Cert.contr]
  | cons b x ih =>
    intro y hy
    rw [Cert.contr, List.mem_append] at hy
    rcases hy with hy | hy
    · split_ifs at hy
      · rw [List.mem_singleton.mp hy]; rfl
      · simp at hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      simp [ih z hz]
theorem mat_len (A B : List ℕ) : ∀ q ∈ mat A B, ∃ μ, q.2.1.length + μ = B.length ∧ q.2.2.length + μ = A.length := by
  induction A with
  | nil => intro q hq; rw [mat, List.mem_singleton] at hq; subst hq; exact ⟨0, rfl, rfl⟩
  | cons a A ih =>
    intro q hq
    rw [mat, List.mem_flatMap] at hq
    obtain ⟨t, ht, hq⟩ := hq
    obtain ⟨μ, h1, h2⟩ := ih t ht
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨μ, h1, by simp only [List.length_cons]; omega⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      have := contr_len a _ x hx
      exact ⟨μ + 1, by simp only; omega, by simp only [List.length_cons]; omega⟩
theorem zs_sum {α : Type} (S : Finset ℕ) (l : List α) (r : List ℤ) (F : ℕ → α → Module.End ℝ Pl) :
    ∑ s ∈ S, zs l r (F s) = zs l r fun a => ∑ s ∈ S, F s a := by
  induction l generalizing r with
  | nil => simp [zs]
  | cons b l ih => cases r with
    | nil => simp [zs]
    | cons c r => have := ih r
                  simp only [zs] at this ⊢
                  simp only [List.zipWith_cons_cons, List.sum_cons, sum_add_distrib, this, smul_sum]
theorem zs_congr {α : Type} (l : List α) (r : List ℤ) {F G : α → Module.End ℝ Pl} (h : ∀ a ∈ l, F a = G a) : zs l r F = zs l r G := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih => cases r with
    | nil => rfl
    | cons c r => have := ih r fun a ha => h a (by simp [ha])
                  simp only [zs] at this ⊢
                  rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons, this, h b (by simp)]
/-- **Normal ordering**: `∑_ρ F_ρ† F_ρ` is the sum of its three-, four-, five- and six-body parts `Xop fs 0, …, Xop fs 3`. -/
theorem SqF_eq (fs : List Fam) (h : ∀ f ∈ fs, f.shp = true) : SqF fs = ∑ s ∈ range 4, Xop fs s := by
  simp only [SqF, Xop, ← smul_sum]
  congr 1
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih fun g hg => h g (by simp [hg])]
    congr 1
    have hf := Fam.shp_spec (h f (by simp))
    induction f.R with
    | nil => simp
    | cons r R ihR =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← ihR]
      congr 1
      rw [Fdg_mul_Fop plane_heis, zs_sum]
      refine zs_congr _ _ fun a ha => ?_
      rw [zs_sum]
      refine zs_congr _ _ fun b hb => ?_
      obtain ⟨h1, h2⟩ := hf a ha b hb
      have h3 := mat_len a.I b.I
      simp only [Nop, Nops]
      revert h3
      generalize mat a.I b.I = L
      induction L with
      | nil => intro _; simp
      | cons m L ihL =>
        intro h3
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← ihL fun q hq => h3 q (by simp [hq])]
        congr 1
        obtain ⟨μ, h4, h5⟩ := h3 m (by simp)
        rw [sum_eq_single (m.2.1.length + a.J.length)]
        · rw [if_pos ⟨rfl, by omega⟩]
        · intro s _ hs; rw [if_neg fun h => hs h.1.symm]
        · intro hs; exact absurd (mem_range.mpr (by omega)) hs

/-! ### (F1) -/
/-- **One block of (F1)** (the paper's inequality on `E_{n,D}`, stated on all highest vectors): for every state `ψ` of `n` bosons and degree `D`
that is killed by the lowering operator,
`(3/n) ∑_k (n^k k!)⁻¹ ⟨Z^k ψ | X_n Z^k ψ⟩ ≤ τ ⟨w*_{n,D}|ψ⟩² + δ ⟨ψ|H ψ⟩`, `X_n` the `n`-body part of `∑_ρ F_ρ† F_ρ`. -/
def F1op (fs : List Fam) (n D K : ℕ) (τ δ : ℝ) : Prop := ∀ ψ : Pl, ψ.IsHomogeneous n → IsWeightedHomogeneous (fun i : ℕ => i) ψ D → LP ψ = 0 →
  3 / (n : ℝ) * ∑ k ∈ range (K + 1), 1 / ((n : ℝ) ^ k * (k.factorial : ℝ)) * ipP ((ZP ^ k) ψ) (Xop fs (n - 3) ((ZP ^ k) ψ))
    ≤ τ * ipP (wpl n D) ψ ^ 2 + δ * Hq D ψ

theorem F1op_iff_aux (fs : List Fam) {n s D K : ℕ} (hn : n = s + 3) (hs : s = 1 ∨ s = 2 ∨ s = 3) {κ τ δ : ℝ} (hκ : κ = τ / nw n D) {ψ : Pl}
    (h : ψ.IsHomogeneous n) (hD : Deg D (ovP ψ)) (h0 : 0 ≤ F1 fs s D K κ δ (ovP ψ)) :
    3 / (n : ℝ) * ∑ k ∈ range (K + 1), 1 / ((n : ℝ) ^ k * (k.factorial : ℝ)) * ipP ((ZP ^ k) ψ) (Xop fs (n - 3) ((ZP ^ k) ψ))
      ≤ τ * ipP (wpl n D) ψ ^ 2 + δ * Hq D ψ := by
  subst hn
  rw [F1_op fs hs K κ δ h hD] at h0
  rw [wpl_sq rfl hs, Nat.add_sub_cancel]
  have e : τ * (ipP (wvec s D) ψ ^ 2 / nw (s + 3) D) = κ * ipP (wvec s D) ψ ^ 2 := by rw [hκ]; ring
  rw [e]; push_cast; linarith

/-- A block from its three kernel results: positivity on the span of the columns, and the span. -/
theorem F1op_block {fs : List Fam} {n s D K r : ℕ} (c : ℕ → List ℕ → ℝ) {κ τ δ : ℝ} (hn : n = s + 3) (hs : s = 1 ∨ s = 2 ∨ s = 3)
    (hF : ∀ t : Ov, Deg D t → ∀ x : ℕ → ℝ, (∀ L : List ℕ, L.length = s → L.sum ≤ D → t (D - L.sum) L = ∑ i ∈ range r, x i * c i L) →
      0 ≤ F1 fs s D K κ δ t)
    (hsp : ∀ t : Ov, HW s D t → ∃ x : ℕ → ℝ, ∀ L : List ℕ, L.length = s → L.sum ≤ D → t (D - L.sum) L = ∑ i ∈ range r, x i * c i L)
    (hκ : κ = τ / nw n D) : F1op fs n D K τ δ := by
  intro ψ h1 h2 h3
  have hD := ov_deg (isDeg_of_weighted h2)
  obtain ⟨x, hx⟩ := hsp _ (hw_ov h3)
  exact F1op_iff_aux fs hn hs hκ h1 hD (hF _ hD x hx)

/-- `D = 1`: there are no highest vectors with overlaps, the inequality is `0 ≤ 0`. -/
theorem F1op_one (fs : List Fam) {n s : ℕ} (hn : n = s + 3) (hs : s = 1 ∨ s = 2 ∨ s = 3) (K : ℕ) (τ δ : ℝ) : F1op fs n 1 K τ δ := by
  intro ψ h1 h2 h3
  have hD := ov_deg (isDeg_of_weighted h2)
  have h4 := hw_one hs (hw_ov h3) hD
  have h5 : ∀ p, TP p ψ = 0 := by
    intro p
    ext m
    obtain ⟨A, _, rfl⟩ := mono_ex m
    by_contra hc
    have hc' : (TP p ψ).coeff (mono A) ≠ 0 := by simpa using hc
    have hl : A.length = s := by
      have := (hom_T (hn ▸ h1) p) hc'
      rw [← mono_deg, Finsupp.degree_eq_weight_one]; exact this
    have := ov_coeff ψ p A
    rw [h4 p A hl] at this
    exact mul_ne_zero hc' (nrm_pos _).ne' this.symm
  have h6 : ovP ψ = ovP 0 := by funext p L; rw [ovP, ovP, h5]; simp
  refine F1op_iff_aux fs hn hs rfl h1 hD ?_
  have h7 : (0 : Pl).IsHomogeneous (s + 3) := isHomogeneous_zero _ _ _
  rw [h6, F1_op fs hs K _ δ h7 (h6 ▸ hD)]
  simp [Hq]

/-- Value of a table at `D`, 0 where nothing is listed. -/
noncomputable def tab (l : List (ℕ × ℝ)) (D : ℕ) : ℝ := (l.map fun e => if e.1 = D then e.2 else 0).sum

end Cert
end MooreReadGap
