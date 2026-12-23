/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRObs

/-! Preparation of the prices (the theorem `price` is in MRPrice). A family `G q` of observables of the spectators, a thermal bound for it, and the localisation
`∑_d x^d` of the average over the centre of mass give a bound of `∑_β x^(D_β) E(φ_β)` by `h` and `c6`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

namespace Obs
variable {n d : ℕ} {F : Pl → ℝ}
theorem at0 (h : Obs n d F) : F 0 = 0 := by
  obtain ⟨l, _, h2⟩ := h
  rw [h2]; simp
theorem big (h : Obs n d F) {y : Pl} {e : ℕ} (hy : WtP y e) (he : e < d) : F y = 0 := by
  obtain ⟨l, h1, h2⟩ := h
  rw [h2]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rw [ctr_wt0 (h1 a ha).2.2 hy he]; simp
theorem few (h : Obs n d F) {y : Pl} {N : ℕ} (hy : y.IsHomogeneous N) (hN : N < n) : F y = 0 := by
  obtain ⟨l, h1, h2⟩ := h
  rw [h2]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rw [ctr_wt0 (w := 1) (h1 a ha).2.1 hy hN]; simp
end Obs

theorem cutS {f : ℕ → ℝ} {e : ℕ} (h0 : ∀ d, 0 ≤ f d) (h : ∀ d, e < d → f d = 0) (K : ℕ) : ∑ d ∈ range K, f d ≤ ∑ d ∈ range (e + 1), f d := by
  calc _ ≤ ∑ d ∈ range (max K (e + 1)), f d := sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun d _ _ => h0 d
    _ = _ := (sum_subset (range_mono (le_max_right _ _)) fun d _ hd => h d (by simpa using hd)).symm

/-! ### A contact triple and its spectators -/
/-- `∑_(p+q=d) t(p) G_q(T_p y)`. -/
noncomputable def FT (G : ℕ → Pl → ℝ) (d : ℕ) (y : Pl) : ℝ := ∑ x ∈ antidiagonal d, cw 3 6 x.1 * G x.2 (TP x.1 y)
/-- One cluster of the ladder `S`. -/
noncomputable def Gl (S : ℕ → Module.End ℝ Pl) (κ : ℕ) (ν : ℝ) (q : ℕ) (y : Pl) : ℝ := cw κ ν q * ipP (S q y) (S q y)
theorem Gl_obs {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ} (h : Lad S Sd κ) {ν : ℝ} (hν : 0 ≤ ν) (q : ℕ) : Obs κ q (Gl S κ ν q) := by
  have := (Obs.single (h.h q) (h.w q)).smul (cw_nonneg κ hν q)
  have e : (fun y => cw κ ν q * ipP (ctr (Sd q 1) y) (ctr (Sd q 1) y)) = Gl S κ ν q := funext fun y => by rw [h.c]; rfl
  rwa [e] at this
theorem FT_obs {G : ℕ → Pl → ℝ} {k : ℕ} (hG : ∀ q, Obs k q (G q)) (d : ℕ) : Obs (k + 3) d (FT G d) := by
  refine Obs.sum _ fun x hx => ?_
  have := (lad3.obs (hG x.2) x.1).smul (cw_nonneg 3 (by norm_num : (0 : ℝ) ≤ 6) x.1)
  rwa [add_comm x.2, HasAntidiagonal.mem_antidiagonal.1 hx] at this

/-- The observable `G` of `k` particles is the form of an operator that commutes with the centre of mass. -/
structure Inv (k : ℕ) (G : ℕ → Pl → ℝ) (X : ℕ → Module.End ℝ Pl) : Prop where
  val : ∀ K q χ, χ.IsHomogeneous k → WtP χ q → q ≤ K → G q χ = ipP χ (X K χ)
  Z : ∀ K y e, WtP y e → e < K → X K (ZP y) = ZP (X K y)

theorem zero_body {y : Pl} (hy : y.IsHomogeneous 0) {e : ℕ} (he : WtP y e) (h : 0 < e) : y = 0 := by
  ext m
  by_contra hc
  have h1 : m.degree = 0 := by
    have := hy (by simpa using hc)
    rw [Finsupp.degree_eq_weight_one]; exact this
  have h2 : m = 0 := (Finsupp.degree_eq_zero_iff m).1 h1
  have h3 := he (by simpa using hc)
  rw [h2, map_zero] at h3; omega
theorem Gl_inv {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ} (h : Lad S Sd κ) (hκ : 0 < κ) (ν : ℝ) : Inv κ (Gl S κ ν) (Lad.Cx S Sd κ ν 1) where
  val K q χ h1 h2 hq := by
    rw [h.Cx_ip, sum_eq_single q]
    · rfl
    · intro p _ hp
      rcases Nat.lt_or_ge q p with h3 | h3
      · rw [h.big h2 h3]; simp
      · rw [zero_body (h.hom (n := 0) h1 p) (h.wt' h2 p) (by omega)]; simp
    · intro h3; exact absurd (mem_range.2 (by omega)) h3
  Z K y e hy he := h.Cx_Z hκ ν hy he fun _ => rfl
theorem FT_val {G : ℕ → Pl → ℝ} {X : ℕ → Module.End ℝ Pl} {k : ℕ} (hI : Inv k G X) {d K : ℕ} {y : Pl} (hy : y.IsHomogeneous (k + 3)) (hd : WtP y d) (hK : d ≤ K) :
    FT G d y = ipP y (Lad.Cx TP TPd 3 6 (X K) K y) := by
  rw [lad3.Cx_ip, FT, Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => cw 3 6 p * G q (TP p y))]
  refine (sum_congr rfl fun p hp => ?_).trans (sum_subset (range_mono (by omega : d + 1 ≤ K + 1)) fun p _ hp => ?_)
  · have := mem_range.1 hp
    rw [hI.val K _ _ (lad3.hom (by rw [add_comm]; exact hy) p) (lad3.wt' hd p) (by omega)]
  · rw [lad3.big hd (by simpa using hp)]; simp
theorem FT_inv {G : ℕ → Pl → ℝ} {X : ℕ → Module.End ℝ Pl} {k : ℕ} (hI : Inv k G X) {D : ℕ} {φ : Pl} (hφ : φ.IsHomogeneous (k + 3)) (hD : WtP φ D) (h0 : LP φ = 0)
    (j : ℕ) : FT G (D + j) ((ZP ^ j) φ) = ((k + 3 : ℕ) : ℝ) ^ j * j.factorial * FT G D φ := by
  rw [FT_val hI (hom_Z hφ j) (wt_Zp hD j) le_rfl, FT_val hI hφ hD (by omega : D ≤ D + j)]
  exact tower_form hφ h0 hD (fun y e hy he => lad3.Cx_Z (by norm_num) 6 hy he fun p => hI.Z _ _ _ (lad3.wt' hy p) (by omega)) le_rfl

section Avg
variable {N M n : ℕ} {ψ : Pl}
/-- Data of `dens'`: the highest `n`-body states `φ_β` of `ψ`. -/
structure Few (N n M : ℕ) (ψ : Pl) (S : Finset (ℕ × (ℕ →₀ ℕ))) (φ : ℕ × (ℕ →₀ ℕ) → Pl) (D : ℕ × (ℕ →₀ ℕ) → ℕ) : Prop where
  st : ∀ β ∈ S, (φ β).IsHomogeneous n ∧ WtP (φ β) (D β) ∧ LP (φ β) = 0 ∧ D β ≤ M
  sum : ∀ (d : ℕ) (u v : Pl), u.IsHomogeneous n → v.IsHomogeneous n → WtP u d → WtP v d →
        HasSum (fun m => wm N m * ipP (ctr u ((ZP ^ m) ψ)) (ctr v ((ZP ^ m) ψ))) ((N : ℝ) / n * ∑ β ∈ S, if D β ≤ d then
          wm n (d - D β) * (ipP u ((ZP ^ (d - D β)) (φ β)) * ipP v ((ZP ^ (d - D β)) (φ β))) else 0)
theorem few_ex (hn : 0 < n) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) : ∃ S φ D, Few N n M ψ S φ D := by
  obtain ⟨S, φ, D, h1, h2⟩ := dens' hn hN hM h0
  exact ⟨S, φ, D, h1, h2⟩

variable {S : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ}
/-- The average of a triple with spectators, localised at total degree `d`. -/
theorem loc {k : ℕ} {G : ℕ → Pl → ℝ} {X : ℕ → Module.End ℝ Pl} (hf : Few N (k + 3) M ψ S φ D) (hG : ∀ q, Obs k q (G q)) (hI : Inv k G X) (d : ℕ) :
    HasSum (fun m => wm N m * FT G d ((ZP ^ m) ψ)) ((N : ℝ) / (k + 3 : ℕ) * ∑ β ∈ S, if D β ≤ d then FT G (D β) (φ β) else 0) := by
  convert Obs.dens (fun β hβ => (hf.st β hβ).1) hf.sum (FT_obs hG d) using 2
  refine sum_congr rfl fun β hβ => ?_
  obtain ⟨h1, h2, h3, _⟩ := hf.st β hβ
  split_ifs with h
  · have e := FT_inv hI h1 h2 h3 (d - D β)
    rw [Nat.add_sub_cancel' h] at e
    have : ((k + 3 : ℕ) : ℝ) ^ (d - D β) * (d - D β).factorial ≠ 0 := by positivity
    rw [e, wm, ← mul_assoc, one_div_mul_cancel this, one_mul]
  · rfl

theorem geo_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (P : ℕ) : ∑ i ∈ range P, x ^ i ≤ 1 / (1 - x) := by
  rw [one_div]; exact sum_le_hasSum _ (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 h1)
theorem geo_tail {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (E : ℝ) (D : ℕ) : HasSum (fun d : ℕ => x ^ d * (if D ≤ d then E else 0)) (x ^ D * E / (1 - x)) := by
  rw [← hasSum_nat_add_iff' D]
  have z : ∑ i ∈ range D, x ^ i * (if D ≤ i then E else 0) = 0 := sum_eq_zero fun i hi => by rw [ite_eq_right (by simpa using mem_range.1 hi)]; simp
  rw [z, sub_zero]
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (x ^ D * E)
  rw [← div_eq_mul_inv] at this
  convert this using 1
  funext i
  rw [ite_eq_left (by omega), pow_add]; ring

theorem tq_eq (q : ℕ) (y : Pl) : tq q y = Gl TP 3 6 q y := by
  rw [tq, Gl, cw]; push_cast; ring
theorem Gl_nonneg (S : ℕ → Module.End ℝ Pl) (κ : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (q : ℕ) (y : Pl) : 0 ≤ Gl S κ ν q y := mul_nonneg (cw_nonneg _ hν _) (ip_nonneg _)

theorem regroupF {G : ℕ → Pl → ℝ} {k : ℕ} (hG : ∀ q, Obs k q (G q)) {y : Pl} {e : ℕ} (hy : WtP y e) (x : ℝ) :
    ∑ d ∈ range (e + 1), x ^ d * FT G d y = ∑ p ∈ range (e + 1), ∑ q ∈ range (e + 1), x ^ p * cw 3 6 p * (x ^ q * G q (TP p y)) := by
  rw [regroup le_rfl (fun p q => x ^ p * cw 3 6 p * (x ^ q * G q (TP p y))) fun p q h => ?_]
  · refine sum_congr rfl fun d _ => ?_
    rw [FT, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [← HasAntidiagonal.mem_antidiagonal.1 ha, pow_add]; ring
  · rcases Nat.lt_or_ge e p with h1 | h1
    · rw [lad3.big hy h1, (hG q).at0]; simp
    · rw [(hG q).big (lad3.wt' hy p) (by omega)]; simp

end Avg
end Cert
end MooreReadGap
