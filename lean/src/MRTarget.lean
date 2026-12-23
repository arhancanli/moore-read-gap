/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRSpan

/-! The numbers `wval`, `Hval`, `Fam.X` of the form (F1) are `⟨w|ψ⟩`, `⟨ψ|H ψ⟩`, `⟨ψ|X_n ψ⟩` in the Fock space of the plane, and
the overlaps of a highest vector satisfy the relations `HW`. -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial

/-! ### Highest vectors -/
theorem wd_perm {L L' : List ℕ} (h : L.Perm L') : wd aP L = wd aP L' := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [wd_cons, wd_cons, ih]
  | swap i j l => rw [wd_cons, wd_cons, wd_cons, wd_cons, ← mul_assoc, ← mul_assoc, plane_heis.aa]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem bin_eq {n k : ℕ} (h : k ≤ n) : bin n k = n.choose k := by rw [bin, Nat.choose_eq_factorial_div_factorial h]

/-- `p! ∑_{i+j+k=p} d_i d_j d_k = ∑ p!/(i!j!k!) x_i x_j x_k` for `x_i = i! d_i`. -/
theorem D3_tri {d x : ℕ → Module.End ℝ Pl} (h : ∀ i, x i = (i.factorial : ℝ) • d i) (p : ℕ) :
    (p.factorial : ℝ) • D3 d p = ((tri p).map fun e => (e.1 : ℝ) • wd x e.2).sum := by
  rw [tri, fm]
  simp only [List.map_map, Function.comp_def]
  rw [lr, D3, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p := by have := mem_range.mp hi; omega
  rw [lr, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p - i := by have := mem_range.mp hj; omega
  rw [bin_eq hi', bin_eq hj']
  simp only [wd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, h, smul_mul_smul_comm, smul_smul]
  congr 1
  have e1 : (p.choose i : ℝ) * i.factorial * (p - i).factorial = p.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have e2 : ((p - i).choose j : ℝ) * j.factorial * (p - i - j).factorial = (p - i).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  rw [← e1, ← e2]; push_cast; ring
/-- `T̃_p = ∑ p!/(i!j!k!) a_i a_j a_k`. -/
theorem TP_tri (p : ℕ) : TP p = ((tri p).map fun e => (e.1 : ℝ) • wd aP e.2).sum := D3_tri (fun _ => rfl) p
/-- `T̃_p† = ∑ p!/(i!j!k!) a†_i a†_j a†_k`. -/
theorem TPd_tri (p : ℕ) : TPd p = ((tri p).map fun e => (e.1 : ℝ) • wd cP e.2).sum := D3_tri (fun i => by
  have h : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [cs, smul_smul, mul_one_div_cancel h, one_smul]) p

theorem ov_low {ψ : Pl} (h : LP ψ = 0) (p : ℕ) (L : List ℕ) : ovP ψ (p + 1) L + incS (ovP ψ p) L = 0 := by
  have hw : ∀ (L : List ℕ) (W : Module.End ℝ Pl) (x : Pl), epsP (W (wd aP L (LP x))) = epsP (W (LP (wd aP L x))) + incS (fun B => epsP (W (wd aP B x))) L := by
    intro L
    induction L with
    | nil => intro W x; simp [wd, incS]
    | cons i L ih =>
      intro W x
      have h1 := ih (W * aP i) x
      simp only [Module.End.mul_apply] at h1
      have h2 : aP i (LP (wd aP L x)) = LP (aP i (wd aP L x)) + aP (i + 1) (wd aP L x) := by
        simpa using LinearMap.congr_fun (aP_L i) (wd aP L x)
      simp only [wd_cons, Module.End.mul_apply, incS, h1, h2, map_add]; ring
  have h3 : LP (TP p ψ) = -TP (p + 1) ψ := by
    have : TP p (LP ψ) = LP (TP p ψ) + TP (p + 1) ψ := by simpa using LinearMap.congr_fun (TP_L p) ψ
    rw [h, map_zero] at this; exact eq_neg_of_add_eq_zero_left this.symm
  have h4 := hw L 1 (TP p ψ)
  simp only [Module.End.one_apply, eps_L, zero_add, h3, map_neg] at h4
  have h5 : incS (ovP ψ p) L = incS (fun B => epsP (wd aP B (TP p ψ))) L := rfl
  rw [h5, ← h4, ovP]; ring

theorem T_one : aP 0 * TP 1 = (3 : ℝ) • (aP 1 * TP 0) := by
  have c := dP_comm 1 0
  have e1 : D3 dP 1 = (3 : ℝ) • (dP 1 * (dP 0 * dP 0)) := by
    simp only [D3, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero]
    rw [← c, mul_add, ← mul_assoc (dP 0) (dP 1), ← c, mul_assoc]; module
  have e2 : D3 dP 0 = dP 0 * (dP 0 * dP 0) := by simp [D3, conv]
  simp only [TP, aP, e1, e2, Nat.factorial, Nat.cast_one, one_smul, zero_add, mul_one, mul_smul_comm]
  rw [← mul_assoc (dP 0) (dP 1), ← c, mul_assoc]

/-- **The overlaps of a highest vector satisfy the relations.** -/
theorem hw_ov {s D : ℕ} {ψ : Pl} (h : LP ψ = 0) : HW s D (ovP ψ) where
  sym L L' hp _ _ := by rw [ovP, ovP, wd_perm hp]
  r1 p L _ _ := ov_low h p L
  r2 M _ _ := by
    have h1 := ov_low h 0 (0 :: M)
    have h2 : ovP ψ 1 (0 :: M) = 3 * ovP ψ 0 (1 :: M) := by
      have e : wd aP (0 :: M) * TP 1 = (3 : ℝ) • (wd aP (1 :: M) * TP 0) := by
        rw [wd_cons, ← plane_heis.comm_wd, mul_assoc, T_one, wd_cons, ← plane_heis.comm_wd, mul_smul_comm, mul_assoc]
      have := congrArg epsP (LinearMap.congr_fun e ψ)
      simpa [ovP] using this
    rw [zero_add, h2, incS] at h1
    simp only [zero_add] at h1
    linarith
  r3 _ hD := by
    let S : ℕ → ℕ → ℝ := fun p q => epsP (TP q (TP p ψ))
    have h1 : ∀ p q, S (p + 1) q = -S p (q + 1) := by
      intro p q
      have h2 : LP (TP p ψ) = -TP (p + 1) ψ := by
        have : TP p (LP ψ) = LP (TP p ψ) + TP (p + 1) ψ := by simpa using LinearMap.congr_fun (TP_L p) ψ
        rw [h, map_zero] at this; exact eq_neg_of_add_eq_zero_left this.symm
      have h3 : TP q (LP (TP p ψ)) = LP (TP q (TP p ψ)) + TP (q + 1) (TP p ψ) := by simpa using LinearMap.congr_fun (TP_L q) (TP p ψ)
      have h4 := congrArg epsP h3
      rw [h2, map_add, eps_L, zero_add, map_neg, map_neg] at h4
      show epsP (TP q (TP (p + 1) ψ)) = -epsP (TP (q + 1) (TP p ψ))
      linarith
    have h2 : ∀ q p, S p q = (-1) ^ q * S (p + q) 0 := by
      intro q
      induction q with
      | zero => intro p; simp
      | succ q ih => intro p
                     have := h1 p q
                     rw [ih (p + 1), show p + 1 + q = p + (q + 1) by ring] at this
                     rw [pow_succ]; linarith
    have h3 : S 0 D = S D 0 := by
      show epsP (TP D (TP 0 ψ)) = epsP (TP 0 (TP D ψ))
      rw [← Module.End.mul_apply, TP_comm, Module.End.mul_apply]
    have h4 := h2 D 0
    rw [zero_add, (Nat.odd_iff.mpr hD).neg_one_pow, ← h3] at h4
    have h5 : S 0 D = 0 := by linarith
    have h6 : ∀ T : List (ℕ × List ℕ), epsP ((T.map fun e => (e.1 : ℝ) • wd aP e.2).sum (TP 0 ψ)) = (T.map fun e => (e.1 : ℝ) * ovP ψ 0 e.2).sum := by
      intro T
      induction T with
      | nil => simp
      | cons e T ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih, LinearMap.smul_apply, map_smul, smul_eq_mul, ovP]
    rw [← h6, ← TP_tri]; exact h5

/-- There is no state of degree 1: its overlaps vanish. -/
theorem hw_one {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) {t : Ov} (h : HW s 1 t) (hd : Deg 1 t) : ∀ p L, L.length = s → t p L = 0 := by
  intro p L hL
  by_cases hp : p + L.sum = 1
  · refine h.zero hs [] (fun L hL hs1 h1 => absurd ?_ h1) p L hL hp
    clear hL
    induction L with
    | nil => simp at hs1
    | cons a L ih =>
      rcases a with _ | a
      · simp only [List.mem_cons, not_or] at h1 ⊢
        exact Or.inr (ih (by simpa using hs1) h1.2)
      · simp only [List.sum_cons] at hs1
        rw [show a = 0 by omega]; simp
  · exact hd p L hp

/-! ### The target -/
/-- `w_{n,D}` before normalisation, `n = s + 3`. -/
noncomputable def wvec (s D : ℕ) : Pl := ((wlist s D).map fun e => (e.1 : ℝ) • TPd (D - e.2.sum) (wd cP e.2 1)).sum
theorem ip_ov (ψ : Pl) (p : ℕ) (L : List ℕ) : ipP (TPd p (wd cP L 1)) ψ = ovP ψ p L := by
  rw [ipP_comm, plane_adj.T, ip_wd plane_heis plane_adj, ipP_comm, ip_one]; rfl
theorem wval_eq (s D : ℕ) (ψ : Pl) : ipP (wvec s D) ψ = wval s D (ovP ψ) := by
  rw [wvec, wval]
  generalize wlist s D = T
  induction T with
  | nil => simp
  | cons e T ih => simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, ih, map_smul, LinearMap.smul_apply, ip_ov, smul_eq_mul]

/-! ### The Hamiltonian -/
/-- Occupation numbers of a list of modes. -/
noncomputable def mono (A : List ℕ) : ℕ →₀ ℕ := (A.map fun i => Finsupp.single i 1).sum
theorem mono_cons (i : ℕ) (A : List ℕ) : mono (i :: A) = Finsupp.single i 1 + mono A := by simp [mono]
theorem mono_count (A : List ℕ) (i : ℕ) : mono A i = A.count i := by
  induction A with
  | nil => simp [mono]
  | cons a A ih => rw [mono_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]; simp [add_comm]
theorem mono_inj {A B : List ℕ} (hA : A.Pairwise (· ≤ ·)) (hB : B.Pairwise (· ≤ ·)) (h : mono A = mono B) : A = B :=
  (List.perm_iff_count.mpr fun i => by rw [← mono_count, ← mono_count, h]).eq_of_pairwise' hA hB
theorem mono_deg (A : List ℕ) : (mono A).degree = A.length := by
  induction A with
  | nil => simp [mono]
  | cons a A ih => rw [mono_cons, map_add, ih, Finsupp.degree_single, List.length_cons, add_comm]
theorem mono_ex (m : ℕ →₀ ℕ) : ∃ A : List ℕ, A.Pairwise (· ≤ ·) ∧ mono A = m := by
  refine ⟨(Finsupp.toMultiset m).sort (· ≤ ·), Multiset.pairwise_sort _ _, ?_⟩
  ext i
  rw [mono_count, ← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
theorem coeff_wd (A : List ℕ) (φ : Pl) (k : ℕ →₀ ℕ) : (wd aP A φ).coeff k * nrm k = φ.coeff (k + mono A) * nrm (k + mono A) := by
  induction A generalizing k with
  | nil => simp [wd, mono]
  | cons i A ih =>
    rw [wd_cons, Module.End.mul_apply]
    show ((i.factorial : ℝ) • pderiv i (wd aP A φ)).coeff k * nrm k = _
    rw [coeff_smul, coeff_pderiv, smul_eq_mul, mono_cons, ← add_assoc, ← ih (k + Finsupp.single i 1), nrm_add]; ring
theorem ov_coeff (ψ : Pl) (p : ℕ) (A : List ℕ) : ovP ψ p A = (TP p ψ).coeff (mono A) * nrm (mono A) := by
  have h := coeff_wd A (TP p ψ) 0
  rw [zero_add, nrm_zero, mul_one] at h
  rw [← h]; rfl

theorem nrm_nrmL {A : List ℕ} (hA : A.Pairwise (· ≤ ·)) (hl : A.length = 1 ∨ A.length = 2 ∨ A.length = 3) : nrm (mono A) = nrmL A := by
  have h0 : ∀ a, nrm (Finsupp.single a 1) = a.factorial := fun a => by
    have := nrm_add a 0; rw [zero_add, nrm_zero] at this; simpa using this
  have h2 : ∀ a b, nrm (Finsupp.single a 1 + Finsupp.single b 1) = a.factorial * ((if b = a then 1 else 0) + 1) * b.factorial := fun a b => by
    rw [add_comm, nrm_add, h0, Finsupp.single_apply]; push_cast; rfl
  rcases hl with hl | hl | hl
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [mono, h0, nrmL]
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    simp only [mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2, nrmL]
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    have hbc : a = c → a = b := by
      intro h; simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA; omega
    simp only [mono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nrmL]
    rw [add_comm, nrm_add, h2, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = b
    · subst h
      by_cases h' : a = c
      · subst h'; simp; ring
      · simp [h', Ne.symm h']; ring
    · have h3 : ¬a = c := fun h' => h (hbc h')
      by_cases h' : b = c
      · subst h'; simp [h, Ne.symm h]; ring
      · simp [h, h', h3, Ne.symm h, Ne.symm h', Ne.symm h3]; ring

theorem nodup_fm {l : List ℕ} (hl : l.Nodup) {g : ℕ → List (List ℕ)} (key : List ℕ → ℕ) (h : ∀ i, (g i).Nodup)
    (hk : ∀ i, ∀ x ∈ g i, key x = i) : (l.flatMap g).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => h i, hl.imp fun {i j} hij => ?_⟩
  intro x hx hx'
  exact hij ((hk i x hx).symm.trans (hk j x hx'))
theorem hlist_nodup (s D : ℕ) : (hlist s D).Nodup := by
  have hr : ∀ n, (List.range n).Nodup := fun n => List.nodup_range
  rw [hlist]
  split_ifs
  · exact (hr _).map fun a b h => by simpa using h
  · refine nodup_fm (hr _) (fun x => x.getD 0 0) (fun i => ((hr _).filter _).map fun a b h => by simpa using h) fun i x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; rfl
  · refine nodup_fm (hr _) (fun x => x.getD 0 0) (fun i => ?_) fun i x hx => ?_
    · refine nodup_fm ((hr _).filter _) (fun x => x.getD 1 0) (fun j => ((hr _).filter _).map fun a b h => by simpa using h) fun j x hx => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; rfl
    · obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; rfl
theorem mem_hlist {s D : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) (A : List ℕ) :
    A ∈ hlist s D ↔ A.length = s ∧ A.sum ≤ D ∧ A.Pairwise (· ≤ ·) := by
  rcases hs with rfl | rfl | rfl
  · simp only [hlist, if_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; simp; omega
    · rintro ⟨h1, h2, _⟩; obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      simp only [List.sum_cons, List.sum_nil] at h2; exact ⟨a, by omega, rfl⟩
  · simp only [hlist, show ¬(2 = 1) by omega, if_false, if_true, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, Nat.ble_eq]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩; simp; omega
    · rintro ⟨h1, h2, h3⟩; obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h1
      simp only [List.sum_cons, List.sum_nil] at h2
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h3
      exact ⟨a, by omega, b, ⟨by omega, h3.1⟩, rfl⟩
  · simp only [hlist, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, if_false, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, Nat.ble_eq]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hij⟩, k, ⟨hk, hjk⟩, rfl⟩; simp; omega
    · rintro ⟨h1, h2, h3⟩; obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h1
      simp only [List.sum_cons, List.sum_nil] at h2
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h3
      exact ⟨a, by omega, b, ⟨by omega, h3.1.1⟩, c, ⟨by omega, h3.2.1⟩, rfl⟩

/-- `⟨ψ|H ψ⟩ = ∑_p ‖T_p ψ‖²` with `T_p = T̃_p / √(6·3^p p!)`; the terms with `p > D` vanish on states of degree `D` (`TP_big`). -/
noncomputable def Hq (D : ℕ) (ψ : Pl) : ℝ := ∑ p ∈ range (D + 1), ipP (TP p ψ) (TP p ψ) / (6 * 3 ^ p * p.factorial)

/-- **`Hval` is `⟨ψ|H ψ⟩`.** -/
theorem Hval_eq {s D : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) {ψ : Pl} (h : ψ.IsHomogeneous (s + 3)) (hD : Deg D (ovP ψ)) :
    Hval s D (ovP ψ) (ovP ψ) = Hq D ψ := by
  classical
  rw [Hval, ← List.sum_toFinset _ (hlist_nodup s D), Hq,
    ← sum_fiberwise_of_maps_to (s := (hlist s D).toFinset) (t := range (D + 1)) (g := fun A => D - A.sum)
      (fun A _ => mem_range.mpr (by omega))]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p ≤ D := by have := mem_range.mp hp; omega
  set S := (hlist s D).toFinset.filter fun A => D - A.sum = p with hS
  have hmem : ∀ A ∈ S, A.length = s ∧ A.sum ≤ D ∧ A.Pairwise (· ≤ ·) ∧ D - A.sum = p := fun A hA => by
    rw [hS, mem_filter, List.mem_toFinset, mem_hlist hs] at hA; tauto
  have h1 : ipP (TP p ψ) (TP p ψ) = ∑ A ∈ S, (TP p ψ).coeff (mono A) * (TP p ψ).coeff (mono A) * nrm (mono A) := by
    show ipF _ _ = _
    have hi : Set.InjOn mono (S : Set (List ℕ)) := fun A hA B hB hAB => mono_inj (hmem A hA).2.2.1 (hmem B hB).2.2.1 hAB
    refine Eq.trans (ipF_eq _ _ (s := S.image mono) fun m hm => ?_) (sum_image hi)
    obtain ⟨A, hA, rfl⟩ := mono_ex m
    have hc := mem_support_iff.mp hm
    have h2 : ovP ψ p A ≠ 0 := by rw [ov_coeff]; exact mul_ne_zero hc (nrm_pos _).ne'
    have h3 : p + A.sum = D := by by_contra h4; exact h2 (hD p A h4)
    have h4 : A.length = s := by
      have := (hom_T h p) hc
      rw [← mono_deg, Finsupp.degree_eq_weight_one]; exact this
    refine mem_image_of_mem _ ?_
    rw [hS, mem_filter, List.mem_toFinset, mem_hlist hs]
    exact ⟨⟨h4, by omega, hA⟩, by omega⟩
  rw [h1, sum_div]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨l1, l2, l3, l4⟩ := hmem A hA
  have h5 := nrm_nrmL l3 (by rw [l1]; exact hs)
  have h6 := nrm_pos (mono A)
  rw [l4, ov_coeff, hden, l4]
  push_cast
  rw [← h5]
  have h7 : (p.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem TP_big {D p : ℕ} {ψ : Pl} (hD : Deg D (ovP ψ)) (hp : D < p) : TP p ψ = 0 := by
  ext m
  obtain ⟨A, _, rfl⟩ := mono_ex m
  have h := ov_coeff ψ p A
  rw [hD p A (by omega)] at h
  have := (mul_eq_zero.mp h.symm).resolve_right (nrm_pos _).ne'
  rw [this]; simp

/-! ### The squares -/
/-- The `(s+3)`-body part of `∑_ρ F_ρ† F_ρ` (scaling `2^(-160)` of the integer data included). -/
noncomputable def Xop (fs : List Fam) (s : ℕ) : Module.End ℝ Pl := (1 / 2 ^ 160 : ℝ) • (fs.map fun f =>
  (f.R.map fun r => zs f.terms r fun q => zs f.terms r fun q' => Nops aP cP TP TPd s q q').sum).sum
theorem Xop_eq (fs : List Fam) {s : ℕ} {ψ : Pl} (h : ψ.IsHomogeneous (s + 3)) :
    ipP ψ (Xop fs s ψ) = 1 / 2 ^ 160 * (fs.map fun f => f.X s (ovP ψ) (ovP ψ)).sum := by
  rw [Xop, LinearMap.smul_apply, map_smul, smul_eq_mul]
  congr 1
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih]
    congr 1
    exact X_eq_ip plane_heis plane_adj (by rw [ip_one]; simp [epsP]) (plane_ov h) (plane_ov h) f

/-- **The form (F1) as operators on states with `s + 3` bosons.** -/
theorem F1_op (fs : List Fam) {s D : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) (K : ℕ) (κ δ : ℝ) {ψ : Pl} (h : ψ.IsHomogeneous (s + 3)) (hD : Deg D (ovP ψ)) :
    F1 fs s D K κ δ (ovP ψ) = κ * ipP (wvec s D) ψ ^ 2 + δ * Hq D ψ
      - 3 / ((s : ℝ) + 3) * ∑ k ∈ range (K + 1), 1 / (((s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * ipP ((ZP ^ k) ψ) (Xop fs s ((ZP ^ k) ψ)) := by
  have e : ∑ k ∈ range (K + 1), 1 / (((s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * ipP ((ZP ^ k) ψ) (Xop fs s ((ZP ^ k) ψ))
      = 1 / 2 ^ 160 * ∑ k ∈ range (K + 1), 1 / (((s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * (fs.map fun f => f.X s (up^[k] (ovP ψ)) (up^[k] (ovP ψ))).sum := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Xop_eq fs (hom_Z h k), ov_iter]; ring
  rw [F1, wval_eq, Hval_eq hs h hD, e]; ring

end Cert
end MooreReadGap
