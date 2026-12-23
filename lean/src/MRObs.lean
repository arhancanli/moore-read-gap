/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRMom
import MRDens3

/-! Few-body observables on a highest state: sums of squares of contractions, their average over the centre of mass (`Obs.dens`),
the ladders `S_p` = one boson, contact pair, contact triple of momentum `p`, and the invariance under the centre of mass (`Lad.inv`). -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

/-! ### Observables -/
/-- `F y = ∑ c_a ‖u_a(∂) y‖²` with finitely many `n`-body states `u_a` of degree `d` and `c_a ≥ 0`. -/
def Obs (n d : ℕ) (F : Pl → ℝ) : Prop := ∃ l : List (ℝ × Pl), (∀ a ∈ l, 0 ≤ a.1 ∧ a.2.IsHomogeneous n ∧ WtP a.2 d) ∧
  ∀ y, F y = (l.map fun a => a.1 * ipP (ctr a.2 y) (ctr a.2 y)).sum
namespace Obs
variable {n d : ℕ} {F G : Pl → ℝ}
theorem nonneg (h : Obs n d F) (y : Pl) : 0 ≤ F y := by
  obtain ⟨l, h1, h2⟩ := h
  rw [h2]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (h1 a ha).1 (ip_nonneg _)
theorem single {u : Pl} (h : u.IsHomogeneous n) (hd : WtP u d) : Obs n d fun y => ipP (ctr u y) (ctr u y) :=
  ⟨[(1, u)], by simpa using ⟨h, hd⟩, fun y => by simp⟩
theorem zero (n d : ℕ) : Obs n d fun _ => 0 := ⟨[], by simp, by simp⟩
theorem add (h : Obs n d F) (h' : Obs n d G) : Obs n d fun y => F y + G y := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h1', h2'⟩ := h'
  exact ⟨l ++ l', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), fun y => by simp [h2, h2']⟩
theorem smul (h : Obs n d F) {r : ℝ} (hr : 0 ≤ r) : Obs n d fun y => r * F y := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map fun a => (r * a.1, a.2), fun a ha => ?_, fun y => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨mul_nonneg hr (h1 b hb).1, (h1 b hb).2⟩
  · show r * F y = _
    rw [h2, ← List.sum_map_mul_left, List.map_map]
    congr 1; exact List.map_congr_left fun a _ => by simp [mul_assoc]
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Pl → ℝ} (h : ∀ i ∈ s, Obs n d (F i)) : Obs n d fun y => ∑ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n d
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem comp (h : Obs n d F) {g : Pl} {k e : ℕ} (hg : g.IsHomogeneous k) (he : WtP g e) : Obs (n + k) (d + e) fun y => F (ctr g y) := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map fun a => (a.1, a.2 * g), fun a ha => ?_, fun y => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨(h1 b hb).1, (h1 b hb).2.1.mul hg, (h1 b hb).2.2.mul he⟩
  · show F (ctr g y) = _
    rw [h2, List.map_map]
    congr 1; exact List.map_congr_left fun a _ => by simp only [Function.comp, ctr_mul]
end Obs

theorem one_one : ipP 1 1 = 1 := by rw [ip_one]; simp [epsP]
/-- On an `n`-body state an `n`-body contraction is a number. -/
theorem ctr_self {u y : Pl} {n : ℕ} (hu : u.IsHomogeneous n) (hy : y.IsHomogeneous n) : ctr u y = ipP u y • (1 : Pl) := by
  have h0 : (ctr u y).IsHomogeneous 0 := ctr_wt hu hy
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ctr u y = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)⟩
  have h2 : ipP 1 (ctr u y) = ipP u y := by rw [← ip_ctr, mul_one]
  have e : (C c : Pl) = c • 1 := by rw [smul_eq_C_mul, mul_one]
  rw [hc, e, map_smul, one_one, smul_eq_mul, mul_one] at h2
  rw [hc, e, h2]
theorem ctr_self_sq {u v y : Pl} {n : ℕ} (hu : u.IsHomogeneous n) (hv : v.IsHomogeneous n) (hy : y.IsHomogeneous n) :
    ipP (ctr u y) (ctr v y) = ipP u y * ipP v y := by
  rw [ctr_self hu hy, ctr_self hv hy]; simp [one_one, mul_comm]

section Dens
variable {N M n : ℕ} {ψ : Pl}
/-- `dens` for all particle numbers (empty sum if `N < n`). -/
theorem dens' (hn : 0 < n) (hN : ψ.IsHomogeneous N) (hM : WtP ψ M) (h0 : LP ψ = 0) :
    ∃ (S : Finset (ℕ × (ℕ →₀ ℕ))) (φ : ℕ × (ℕ →₀ ℕ) → Pl) (D : ℕ × (ℕ →₀ ℕ) → ℕ),
      (∀ β ∈ S, (φ β).IsHomogeneous n ∧ WtP (φ β) (D β) ∧ LP (φ β) = 0 ∧ D β ≤ M) ∧
      ∀ (d : ℕ) (u v : Pl), u.IsHomogeneous n → v.IsHomogeneous n → WtP u d → WtP v d →
        HasSum (fun m => wm N m * ipP (ctr u ((ZP ^ m) ψ)) (ctr v ((ZP ^ m) ψ))) ((N : ℝ) / n * ∑ β ∈ S, if D β ≤ d then
          wm n (d - D β) * (ipP u ((ZP ^ (d - D β)) (φ β)) * ipP v ((ZP ^ (d - D β)) (φ β))) else 0) := by
  rcases Nat.lt_or_ge N n with h | h
  · refine ⟨∅, fun _ => 0, fun _ => 0, by simp, fun d u v hu _ _ _ => ?_⟩
    have : ∀ m, ctr u ((ZP ^ m) ψ) = 0 := fun m => ctr_wt0 (w := 1) hu (hom_Z hN m) h
    simpa [this] using hasSum_zero
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h
    exact dens hn hN hM h0

/-- The average of an observable. -/
theorem Obs.dens {S : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ} (hS : ∀ β ∈ S, (φ β).IsHomogeneous n)
    (hd : ∀ (d : ℕ) (u v : Pl), u.IsHomogeneous n → v.IsHomogeneous n → WtP u d → WtP v d →
        HasSum (fun m => wm N m * ipP (ctr u ((ZP ^ m) ψ)) (ctr v ((ZP ^ m) ψ))) ((N : ℝ) / n * ∑ β ∈ S, if D β ≤ d then
          wm n (d - D β) * (ipP u ((ZP ^ (d - D β)) (φ β)) * ipP v ((ZP ^ (d - D β)) (φ β))) else 0)) {d : ℕ} {F : Pl → ℝ} (hF : Obs n d F) :
    HasSum (fun m => wm N m * F ((ZP ^ m) ψ)) ((N : ℝ) / n * ∑ β ∈ S, if D β ≤ d then wm n (d - D β) * F ((ZP ^ (d - D β)) (φ β)) else 0) := by
  obtain ⟨l, h1, h2⟩ := hF
  simp only [h2]
  clear h2
  induction l with
  | nil => simpa using hasSum_zero
  | cons a l ih =>
    have ha := h1 a (by simp)
    have h3 := ((hd d a.2 a.2 ha.2.1 ha.2.1 ha.2.2 ha.2.2).mul_left a.1).add (ih fun b hb => h1 b (by simp [hb]))
    convert h3 using 1
    · funext m; simp only [List.map_cons, List.sum_cons]; ring
    · rw [mul_left_comm, ← mul_add]
      congr 1
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun β hβ => ?_
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        rw [ctr_self_sq ha.2.1 ha.2.1 (hom_Z (hS β hβ) _)]; ring
      · simp
end Dens

/-! ### Ladders -/
/-- `S p` removes a contact cluster of `κ` bosons of momentum `p`; `Sd p 1` is the cluster. -/
structure Lad (S Sd : ℕ → Module.End ℝ Pl) (κ : ℕ) : Prop where
  Z : ∀ p, S p * ZP = ZP * S p + ((κ : ℝ) * p) • S (p - 1)
  L : ∀ p, S p * LP = LP * S p + S (p + 1)
  c : ∀ p y, ctr (Sd p 1) y = S p y
  h : ∀ p, (Sd p 1).IsHomogeneous κ
  w : ∀ p, WtP (Sd p 1) p

theorem ml_cs (i : ℕ) (u x : Pl) : cs i (u * x) = cs i u * x := by
  simp only [cs, cP, LinearMap.smul_apply, LinearMap.mulLeft_apply, smul_mul_assoc, mul_assoc]
theorem ml_conv {f g : ℕ → Module.End ℝ Pl} (hf : ∀ i u x, f i (u * x) = f i u * x) (hg : ∀ i u x, g i (u * x) = g i u * x) (p : ℕ) (u x : Pl) :
    conv f g p (u * x) = conv f g p u * x := by simp only [conv, LinearMap.sum_apply, Module.End.mul_apply, hg, hf, sum_mul]
theorem hom_cs {b : ℕ} {w : Pl} (h : w.IsHomogeneous b) (i : ℕ) : (cs i w).IsHomogeneous (b + 1) := by
  rw [cs, LinearMap.smul_apply, add_comm]; exact wt_smul _ ((isHomogeneous_X ℝ i).mul h)
theorem wt_convd {f g : ℕ → Module.End ℝ Pl} (hf : ∀ i w d, WtP w d → WtP (f i w) (i + d)) (hg : ∀ i w d, WtP w d → WtP (g i w) (i + d)) (p : ℕ) (w : Pl) (d : ℕ)
    (h : WtP w d) : WtP (conv f g p w) (p + d) := by
  rw [conv, LinearMap.sum_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have := hf x.1 _ _ (hg x.2 _ _ h)
  rwa [← add_assoc, mem_antidiagonal.1 hx] at this
theorem ctr_of {S Sd : Module.End ℝ Pl} (hm : ∀ u x, Sd (u * x) = Sd u * x) (ha : ∀ x y, ipP x (Sd y) = ipP (S x) y) (y : Pl) : ctr (Sd 1) y = S y :=
  ip_ext fun x => by rw [← ip_ctr, ← hm, one_mul, ipP_comm, ha, ipP_comm]

/-- Contact pairs. -/
noncomputable def PP (q : ℕ) : Module.End ℝ Pl := (q.factorial : ℝ) • conv dP dP q
noncomputable def PPd (q : ℕ) : Module.End ℝ Pl := (q.factorial : ℝ) • conv cs cs q
theorem PP_Z (p : ℕ) : PP p * ZP = ZP * PP p + (2 * p : ℝ) • PP (p - 1) := by
  rw [PP, smul_mul_assoc, conv_op dP_Z dP_Z, conv_shl, conv_shr, smul_add, mul_smul_comm]
  rcases p with _ | p
  · simp [sh]
  · simp only [sh, PP, Nat.add_sub_cancel, smul_smul, Nat.factorial_succ, Nat.cast_mul]; push_cast; module
theorem PP_L (p : ℕ) : PP p * LP = LP * PP p + PP (p + 1) := by
  rw [PP, smul_mul_assoc, conv_op dP_L dP_L, conv_dl, smul_add, mul_smul_comm, dl, smul_smul, PP, Nat.factorial_succ]; push_cast; rw [mul_comm ((p : ℝ) + 1)]

theorem lad1 : Lad aP cP 1 where
  Z p := by rw [aP_Z]; simp
  L := aP_L
  c p y := by rw [show cP p 1 = X p by simp [cP], ctr_X]
  h p := by rw [show cP p 1 = X p by simp [cP]]; exact isHomogeneous_X _ _
  w p := by rw [show cP p 1 = X p by simp [cP]]; exact wt_X p
theorem lad2 : Lad PP PPd 2 where
  Z p := by rw [PP_Z]; norm_num
  L := PP_L
  c p := ctr_of (fun u x => by simp only [PPd, LinearMap.smul_apply, ml_conv ml_cs ml_cs, smul_mul_assoc]) fun x y => by
    rw [PPd, LinearMap.smul_apply, map_smul, PP, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, ip_conv ip_cs ip_cs dP_comm]
  h p := by
    rw [PPd, LinearMap.smul_apply]
    exact wt_smul _ (hom_conv (b := 1) (fun i ψ h => hom_cs h i) (fun i ψ h => hom_cs h i) p (isHomogeneous_one _ _))
  w p := by
    rw [PPd, LinearMap.smul_apply]
    exact wt_smul _ (wt_convd (fun i _ _ h => wt_cs h i) (fun i _ _ h => wt_cs h i) p 1 0 (isWeightedHomogeneous_one _ _))
theorem lad3 : Lad TP TPd 3 where
  Z p := by rw [TP_Z]; norm_num
  L := TP_L
  c p := ctr_of (fun u x => by simp only [TPd, D3, LinearMap.smul_apply, ml_conv ml_cs (ml_conv ml_cs ml_cs), smul_mul_assoc]) fun x y => plane_adj.T p x y
  h p := by
    rw [TPd, LinearMap.smul_apply]
    exact wt_smul _ (hom_conv (b := 2) (fun i ψ h => hom_cs h i) (fun q ψ h => hom_conv (b := 1) (fun i ψ h => hom_cs h i) (fun i ψ h => hom_cs h i) q h) p
      (isHomogeneous_one _ _))
  w p := by
    rw [TPd, LinearMap.smul_apply]
    exact wt_smul _ (wt_convd (fun i _ _ h => wt_cs h i) (wt_convd (fun i _ _ h => wt_cs h i) (fun i _ _ h => wt_cs h i)) p 1 0 (isWeightedHomogeneous_one _ _))

theorem ip_Z (x y : Pl) : ipP x (ZP y) = ipP (LP x) y := by rw [ipP_comm, ZP_adj, ipP_comm]
/-- The weight of a cluster of momentum `p`: `1/(ν κ^p p!)`. -/
noncomputable def cw (κ : ℕ) (ν : ℝ) (p : ℕ) : ℝ := 1 / (ν * (κ : ℝ) ^ p * p.factorial)
theorem cw_succ {κ : ℕ} (hκ : 0 < κ) (ν : ℝ) (p : ℕ) : cw κ ν (p + 1) * (κ * (p + 1)) = cw κ ν p := by
  have h : (κ : ℝ) ≠ 0 := by positivity
  unfold cw; rw [Nat.factorial_succ, pow_succ]; push_cast
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  · field_simp
theorem cw_nonneg (κ : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (p : ℕ) : 0 ≤ cw κ ν p := by unfold cw; positivity

namespace Lad
variable {S Sd : ℕ → Module.End ℝ Pl} {κ : ℕ}
theorem ip1 (h : Lad S Sd κ) (p : ℕ) (x : Pl) : ipP x (Sd p 1) = ipP 1 (S p x) := by rw [ipP_comm, ← h.c, ← ip_ctr, mul_one]
theorem Zu (h : Lad S Sd κ) (p : ℕ) : ZP (Sd p 1) = Sd (p + 1) 1 := ip_ext fun x => by
  have e := LinearMap.congr_fun (h.L p) x
  simp only [Module.End.mul_apply, LinearMap.add_apply] at e
  rw [ip_Z, h.ip1, h.ip1, e, map_add, ← ZP_adj, show ZP 1 = 0 from ZP_C 1]; simp
theorem L0 (h : Lad S Sd κ) : LP (Sd 0 1) = 0 := ip_ext fun x => by
  have e := LinearMap.congr_fun (h.Z 0) x
  simp only [Module.End.mul_apply, LinearMap.add_apply, Nat.cast_zero, mul_zero, zero_smul, LinearMap.zero_apply, add_zero] at e
  rw [← ZP_adj, h.ip1, e, ip_Z, show LP 1 = 0 from LP_C 1]; simp
theorem Zp (h : Lad S Sd κ) (p : ℕ) : (ZP ^ p) (Sd 0 1) = Sd p 1 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [pow_succ', Module.End.mul_apply, ih, h.Zu]
theorem big (h : Lad S Sd κ) {y : Pl} {e p : ℕ} (hy : WtP y e) (hp : e < p) : S p y = 0 := by rw [← h.c]; exact ctr_wt0 (h.w p) hy hp
theorem wt (h : Lad S Sd κ) {y : Pl} {e p : ℕ} (hy : WtP y (p + e)) : WtP (S p y) e := by rw [← h.c]; exact ctr_wt (h.w p) hy
theorem wt' (h : Lad S Sd κ) {y : Pl} {e : ℕ} (hy : WtP y e) (p : ℕ) : WtP (S p y) (e - p) := by
  rcases Nat.lt_or_ge e p with h1 | h1
  · rw [h.big hy h1]; exact isWeightedHomogeneous_zero _ _ _
  · exact h.wt (by rwa [Nat.add_sub_cancel' h1])
theorem hom (h : Lad S Sd κ) {y : Pl} {n : ℕ} (hy : y.IsHomogeneous (κ + n)) (p : ℕ) : (S p y).IsHomogeneous n := by rw [← h.c]; exact ctr_wt (h.h p) hy
theorem obs (h : Lad S Sd κ) {n d : ℕ} {F : Pl → ℝ} (hF : Obs n d F) (p : ℕ) : Obs (n + κ) (d + p) fun y => F (S p y) := by
  have := hF.comp (h.h p) (h.w p)
  simpa only [h.c] using this

/-- `C(X) = ∑_(p<=K) S_p† X S_p / (ν κ^p p!)`. -/
noncomputable def Cx (S Sd : ℕ → Module.End ℝ Pl) (κ : ℕ) (ν : ℝ) (X : Module.End ℝ Pl) (K : ℕ) : Module.End ℝ Pl :=
  ∑ p ∈ range (K + 1), cw κ ν p • (LinearMap.mulLeft ℝ (Sd p 1) * X * S p)
theorem Cx_ap (ν : ℝ) (X : Module.End ℝ Pl) (K : ℕ) (y : Pl) : Cx S Sd κ ν X K y = ∑ p ∈ range (K + 1), cw κ ν p • (Sd p 1 * X (S p y)) := by
  simp only [Cx, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
theorem Cx_ip (h : Lad S Sd κ) (ν : ℝ) (X : Module.End ℝ Pl) (K : ℕ) (x y : Pl) :
    ipP x (Cx S Sd κ ν X K y) = ∑ p ∈ range (K + 1), cw κ ν p * ipP (S p x) (X (S p y)) := by
  rw [Cx_ap, map_sum]
  exact sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, ipP_comm x, ip_ctr, h.c, ipP_comm]
/-- `C(X)` commutes with the raising operator of the centre of mass if `X` does. -/
theorem Cx_Z (h : Lad S Sd κ) (hκ : 0 < κ) (ν : ℝ) {X : Module.End ℝ Pl} {K e : ℕ} {y : Pl} (hy : WtP y e) (he : e < K)
    (hX : ∀ p, X (ZP (S p y)) = ZP (X (S p y))) : Cx S Sd κ ν X K (ZP y) = ZP (Cx S Sd κ ν X K y) := by
  have e1 : ∀ p, S p (ZP y) = ZP (S p y) + ((κ : ℝ) * p) • S (p - 1) y := fun p => LinearMap.congr_fun (h.Z p) y
  rw [Cx_ap, Cx_ap, map_sum]
  have l1 : ∀ p, cw κ ν p • (Sd p 1 * X (S p (ZP y))) = cw κ ν p • (Sd p 1 * ZP (X (S p y))) + (cw κ ν p * (κ * p)) • (Sd p 1 * X (S (p - 1) y)) := fun p => by
    rw [e1, map_add, hX, map_smul, mul_add, smul_add, mul_smul_comm, smul_smul]
  have l2 : ∀ p, ZP (cw κ ν p • (Sd p 1 * X (S p y))) = cw κ ν p • (Sd p 1 * ZP (X (S p y))) + cw κ ν p • (Sd (p + 1) 1 * X (S p y)) := fun p => by
    rw [map_smul, ZP_mul, h.Zu, smul_add, add_comm]
  rw [sum_congr rfl fun p _ => l1 p, sum_congr rfl fun p _ => l2 p, sum_add_distrib, sum_add_distrib]
  congr 1
  rw [sum_range_succ', sum_range_succ _ K, h.big hy he]
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, map_zero, smul_zero]
  exact sum_congr rfl fun p _ => by rw [Nat.add_sub_cancel]; push_cast; rw [cw_succ hκ]
end Lad

theorem LZ {n : ℕ} {φ : Pl} (h : φ.IsHomogeneous n) (h0 : LP φ = 0) (j : ℕ) : (LP ^ j) ((ZP ^ j) φ) = ((n : ℝ) ^ j * j.factorial) • φ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, (plane_osc n).a_bpow j (homS h), h0, map_zero, zero_add, map_smul, ih, smul_smul, Nat.factorial_succ]
    congr 1; push_cast; ring
/-- The form of an operator that commutes with the centre of mass, on a tower. -/
theorem tower_form {n D K : ℕ} {φ : Pl} (h : φ.IsHomogeneous n) (h0 : LP φ = 0) (hD : WtP φ D) {X : Module.End ℝ Pl}
    (hX : ∀ y e, WtP y e → e < K → X (ZP y) = ZP (X y)) {j : ℕ} (hj : D + j ≤ K) :
    ipP ((ZP ^ j) φ) (X ((ZP ^ j) φ)) = (n : ℝ) ^ j * j.factorial * ipP φ (X φ) := by
  have e : ∀ i, D + i ≤ K → X ((ZP ^ i) φ) = (ZP ^ i) (X φ) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [pow_succ', Module.End.mul_apply, hX _ _ (wt_Zp hD i) (by omega), ih (by omega)]; rfl
  rw [e j hj, ipP_comm, ← ip_Lp, LZ h h0, map_smul, smul_eq_mul, ipP_comm]
end Cert
end MooreReadGap
