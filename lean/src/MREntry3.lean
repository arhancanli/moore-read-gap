/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntry2

/-! The packed value of a block is linear in both states, its entries are bounded, hence it determines them. -/

namespace MooreReadGap
namespace Cert
open Finset

/-! ### Linearity -/
theorem decS_lin (u v : List ℕ → ℝ) (c : ℝ) (A : List ℕ) : decS (fun B => u B + c * v B) A = decS u A + c * decS v A := by
  induction A generalizing u v with
  | nil => simp [decS]
  | cons a A ih => rw [decS, decS, decS, ih (fun B => u (a :: B)) (fun B => v (a :: B))]; ring
theorem up_lin (u v : Ov) (c : ℝ) : up (fun p A => u p A + c * v p A) = fun p A => up u p A + c * up v p A := by
  funext p A
  rw [up, up, up, decS_lin (u p) (v p)]; ring
theorem iter_lin (u v : Ov) (c : ℝ) (k : ℕ) : up^[k] (fun p A => u p A + c * v p A) = fun p A => up^[k] u p A + c * up^[k] v p A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, up_lin, Function.iterate_succ_apply', Function.iterate_succ_apply']
theorem sum_lin {α : Type} (l : List α) (F G : α → ℝ) (c : ℝ) :
    (l.map fun a => F a + c * G a).sum = (l.map F).sum + c * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
theorem zr_lin {α : Type} (l : List α) (x : List ℤ) (F G : α → ℝ) (c : ℝ) :
    zr l x (fun a => F a + c * G a) = zr l x F + c * zr l x G := by
  induction l generalizing x with
  | nil => simp [zr]
  | cons a l ih => cases x with
    | nil => simp [zr]
    | cons b x =>
      have := ih x
      simp only [zr] at this ⊢
      simp only [List.zipWith_cons_cons, List.sum_cons, this]; ring
theorem hh_linl (s : ℕ) (u v t' : Ov) (c : ℝ) (a b : Term) :
    hh s (fun p A => u p A + c * v p A) t' a b = hh s u t' a b + c * hh s v t' a b := by
  rw [hh, hh, hh, ← sum_lin]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  split_ifs <;> ring
theorem hh_linr (s : ℕ) (u v t : Ov) (c : ℝ) (a b : Term) :
    hh s t (fun p A => u p A + c * v p A) a b = hh s t u a b + c * hh s t v a b := by
  rw [hh, hh, hh, ← sum_lin]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  split_ifs <;> ring
theorem XX_linl (s K : ℕ) (f : Fam) (u v t' : Ov) (c : ℝ) :
    f.XX s K (fun p A => u p A + c * v p A) t' = f.XX s K u t' + c * f.XX s K v t' := by
  simp only [Fam.XX, Fam.X, iter_lin, hh_linl, zr_lin, sum_lin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
theorem XX_linr (s K : ℕ) (f : Fam) (u v t : Ov) (c : ℝ) :
    f.XX s K t (fun p A => u p A + c * v p A) = f.XX s K t u + c * f.XX s K t v := by
  simp only [Fam.XX, Fam.X, iter_lin, hh_linr, zr_lin, sum_lin, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
theorem lin_sum (Q : Ov → ℝ) (hQ : ∀ (u v : Ov) (c : ℝ), Q (fun p A => u p A + c * v p A) = Q u + c * Q v)
    (n : ℕ) (c : ℕ → ℝ) (t : ℕ → Ov) : Q (fun p A => ∑ i ∈ range n, c i * t i p A) = ∑ i ∈ range n, c i * Q (t i) := by
  induction n with
  | zero =>
    have := hQ (fun _ _ => 0) (fun _ _ => 0) 1
    simp only [mul_zero, add_zero, sum_range_zero, one_mul] at this ⊢
    linarith
  | succ n ih => simp only [sum_range_succ]; rw [hQ, ih]

/-! ### Only overlaps with `s` spectators matter -/
def Agree (s : ℕ) (t u : Ov) : Prop := ∀ p A, A.length = s → t p A = u p A
theorem decS_congr (u v : List ℕ → ℝ) (A : List ℕ) (h : ∀ B : List ℕ, B.length = A.length → u B = v B) : decS u A = decS v A := by
  induction A generalizing u v with
  | nil => rfl
  | cons a A ih =>
    rw [decS, decS, h _ (by simp), ih (fun B => u (a :: B)) (fun B => v (a :: B)) fun B hB => h _ (by simp [hB])]
theorem Agree.up {s : ℕ} {t u : Ov} (h : Agree s t u) : Agree s (up t) (up u) := by
  intro p A hA
  rw [Cert.up, Cert.up, h _ _ hA, decS_congr (t p) (u p) A fun B hB => h _ _ (hB.trans hA)]
theorem Agree.iter {s : ℕ} {t u : Ov} (h : Agree s t u) (k : ℕ) : Agree s (Cert.up^[k] t) (Cert.up^[k] u) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.up
theorem X_congr {s : ℕ} {t t' u u' : Ov} (h : Agree s t u) (h' : Agree s t' u') (f : Fam) : f.X s t t' = f.X s u u' := by
  have : ∀ a b, hh s t t' a b = hh s u u' a b := by
    intro a b
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    split_ifs with hq
    · rw [h _ _ (by simp; omega), h' _ _ (by simp; omega)]
    · rfl
  simp only [Fam.X, this]

/-! ### Bounds -/
theorem getD_mapr' {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) : ((List.range n).map f).getD i d = if i < n then f i else d := by
  split_ifs with h
  · exact getD_mapr f n i d h
  · exact List.getD_eq_default _ _ (by simp; omega)
theorem build_abs {s M : ℕ} {F : ℕ → ℕ → ℕ → ℤ} {u : ℤ} (h0 : 0 ≤ u) (h : ∀ a b c, a + b + c ≤ M → |F a b c| ≤ u) (a b c : ℕ) :
    |nth3 (build s M F) a b c| ≤ u := by
  have e : nth3 (build s M F) a b c = if a < M + 1 then (if b < (if s < 2 then 1 else M + 1 - a) then
      (if c < (if s < 3 then 1 else M + 1 - a - b) then F a b c else 0) else 0) else 0 := by
    simp only [nth3, build, nth_eq]
    rw [getD_mapr']
    by_cases h1 : a < M + 1
    · rw [if_pos h1, if_pos h1, getD_mapr']
      by_cases h2 : b < (if s < 2 then 1 else M + 1 - a)
      · rw [if_pos h2, if_pos h2, getD_mapr']
      · rw [if_neg h2, if_neg h2]; rfl
    · rw [if_neg h1, if_neg h1]; rfl
  rw [e]
  by_cases h1 : a < M + 1
  · rw [if_pos h1]
    by_cases h2 : b < (if s < 2 then 1 else M + 1 - a)
    · rw [if_pos h2]
      by_cases h3 : c < (if s < 3 then 1 else M + 1 - a - b)
      · rw [if_pos h3]
        refine h _ _ _ ?_
        split_ifs at h2 h3 <;> omega
      · rw [if_neg h3]; simpa using h0
    · rw [if_neg h2]; simpa using h0
  · rw [if_neg h1]; simpa using h0
theorem nxt_abs {s M : ℕ} {T : Nest} {u : ℤ} (h0 : 0 ≤ u) (h : ∀ a b c, |nth3 T a b c| ≤ u) (a b c : ℕ) :
    |nth3 (nxt s M T) a b c| ≤ 3 * M * u := by
  refine build_abs (by positivity) (fun a b c hM => ?_) a b c
  simp only [iadd_eq, tim_eq]
  have m : ∀ (n : ℕ) (v : ℤ), |v| ≤ u → |(n : ℤ) * v| ≤ n * u := fun n v hv => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]; exact mul_le_mul_of_nonneg_left hv (by positivity)
  have e : ((3 * (M - (a + b + c)) : ℕ) : ℤ) = 3 * (M - (a + b + c)) := by push_cast [Nat.cast_sub hM]; ring
  have a1 := m (3 * (M - (a + b + c))) _ (h a b c)
  have a2 := m a _ (h (a - 1) b c)
  have a3 := m b _ (h a (b - 1) c)
  have a4 := m c _ (h a b (c - 1))
  rw [e] at a1 ⊢
  refine (abs_add_le _ _).trans (le_trans (add_le_add a1 ((abs_add_le _ _).trans (add_le_add a2 ((abs_add_le _ _).trans (add_le_add a3 a4))))) ?_)
  nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ a + b + c) h0]
theorem nth3_nil (a b c : ℕ) : nth3 [] a b c = 0 := by simp [nth3, nth_eq]
theorem levs_abs (s D K j : ℕ) (T : Nest) (u : ℕ) (h : ∀ a b c, |nth3 T a b c| ≤ (u : ℤ)) (k a b c : ℕ) :
    |nth3 (nth [] (levs s K (D + j) T) k) a b c| ≤ ((nth 0 (bdU D K j u) k : ℕ) : ℤ) := by
  induction K generalizing j T u k with
  | zero => cases k with
    | zero => exact h a b c
    | succ k => simp [nth_eq, levs, bdU, nth3_nil]
  | succ K ih => cases k with
    | zero => exact h a b c
    | succ k =>
      have := ih (j + 1) (nxt s (D + j + 1) T) (3 * (D + j + 1) * u) (by
        intro a b c
        have := nxt_abs (s := s) (M := D + j + 1) (by positivity) h a b c
        push_cast at this ⊢; exact this) k
      exact this

theorem lsumN_eq {α : Type} (f : α → ℕ) (l : List α) : lsumN f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.add (f a) (lsumN f l) = _; rw [ih]; simp

/-- Weighted number of matchings of two groups in the block, with the bounds of the overlaps. -/
noncomputable def bet (b : Blk) (g h : Grp) : ℕ := lsumN (fun t => cond (Nat.ble b.D t.2.2.2)
    (Nat.mul (t.1 * nth 0 (wtsL (b.s + 3) b.K) (t.2.2.2 - b.D)) (Nat.pow (nth 0 (bdU b.D b.K 0 b.Bt) (t.2.2.2 - b.D)) 2)) 0) (skel b.s g h)

theorem bd_eq (f : Fam) (b : Blk) (d : Grp × (List ℕ × ℕ)) :
    ∑ i ∈ range f.m, ∑ j ∈ range f.m, bet b (f.prs.getD i d).1 (f.prs.getD j d).1 = f.bd b := by
  have h1 : ∀ (l : List (Grp × (List ℕ × ℕ))) (F : Grp × (List ℕ × ℕ) → ℕ), ∑ i ∈ range l.length, F (l.getD i d) = (l.map F).sum := by
    intro l F
    induction l with
    | nil => simp
    | cons a l ih => rw [List.length_cons, sum_range_succ']; simp only [List.getD_cons_succ, List.getD_cons_zero, ih]; simp [add_comm]
  have h2 : ∀ (l : List Grp) (F : Grp → ℕ), ((l.flatMap fun g => g.ops.map fun o => (g, o)).map fun q => F q.1).sum
      = (l.map fun g => g.ops.length * F g).sum := by
    intro l F
    induction l with
    | nil => simp
    | cons g l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
  have h3 : ∀ q, ∑ j ∈ range f.m, bet b q (f.prs.getD j d).1 = (f.grps.map fun g => g.ops.length * bet b q g).sum := by
    intro q; rw [← prs_len, h1 f.prs fun x => bet b q x.1, Fam.prs, h2 f.grps fun g => bet b q g]
  simp only [h3]
  rw [← prs_len, h1 f.prs fun x => (f.grps.map fun g => g.ops.length * bet b x.1 g).sum, Fam.prs,
    h2 f.grps fun q => (f.grps.map fun g => g.ops.length * bet b q g).sum]
  simp only [Fam.bd, Fam.sk, lsumN_eq, List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [bet, lsumN_eq, Nat.mul_eq]; ring

/-- Every entry is at most `2^175` times the computed bound. -/
theorem val_abs {f : Fam} (hw : f.wf = true) (b : Blk) (φ χ : List ℤ → ℤ) {t t' : Ov} (H : LevOK (b.lev φ χ) b.K t t')
    (h1 : ∀ x y z, |φ (b.cols x y z)| ≤ (b.Bt : ℤ)) (h2 : ∀ x y z, |χ (b.cols x y z)| ≤ (b.Bt : ℤ)) :
    |f.val (b.lev φ χ)| ≤ (f.bd b * 2 ^ 175 : ℕ) := by
  let d : Grp × (List ℕ × ℕ) := (⟨[], 0, []⟩, ([], 0))
  obtain ⟨w1, w2⟩ := wf_grp hw
  have lb : ∀ (ψ : List ℤ → ℤ), (∀ x y z, |ψ (b.cols x y z)| ≤ (b.Bt : ℤ)) → ∀ k A,
      |(look (nth [] (levs b.s b.K b.D (b.T0 ψ)) k) A : ℝ)| ≤ ((nth 0 (bdU b.D b.K 0 b.Bt) k : ℕ) : ℝ) := by
    intro ψ hψ k A
    have := levs_abs b.s b.D b.K 0 (b.T0 ψ) b.Bt (build_abs (by positivity) fun a b c _ => hψ a b c) k (nth 0 A 0) (nth 0 A 1) (nth 0 A 2)
    rw [add_zero] at this
    show |((nth3 (nth [] (levs b.s b.K b.D (b.T0 ψ)) k) (nth 0 A 0) (nth 0 A 1) (nth 0 A 2) : ℤ) : ℝ)| ≤ _
    exact_mod_cast this
  have pb : ∀ q ∈ f.prs, ∀ q' ∈ f.prs, |Phi (b.lev φ χ).s b.K t t' (q.1.term q.2) (q'.1.term q'.2)| ≤ (bet b q.1 q'.1 : ℝ) * 2 ^ 80 := by
    intro q hq q' hq'
    obtain ⟨g1, o1⟩ := prs_mem hq
    obtain ⟨g2, o2⟩ := prs_mem hq'
    rw [Phi, ← key H (w2 _ g1) (w2 _ g2) o1 o2, bet, lsumN_eq, sum_filter]
    show |(List.map _ (skel b.s q.1 q'.1)).sum| ≤ _
    generalize skel b.s q.1 q'.1 = l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans ?_
      push_cast at ih ⊢
      rw [add_mul]
      refine add_le_add ?_ ih
      cases h : Nat.ble b.D a.2.2.2 with
      | false => rw [if_neg (by rw [show (b.lev φ χ).D.ble a.2.2.2 = false from h]; simp)]; simp
      | true =>
        rw [if_pos (show (b.lev φ χ).D.ble a.2.2.2 = true from h)]
        have u1 := lb φ h1 (a.2.2.2 - b.D) (q.2.1 ++ a.2.1)
        have u2 := lb χ h2 (a.2.2.2 - b.D) (q'.2.1 ++ a.2.2.1)
        have p1 : (2 : ℝ) ^ q.2.2 ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) ((w2 _ g1).e _ o1)
        have p2 : (2 : ℝ) ^ q'.2.2 ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) ((w2 _ g2).e _ o2)
        simp only [cond_true, Nat.mul_eq, Nat.pow_eq]
        push_cast
        have wn : (0 : ℝ) ≤ (a.1 : ℝ) * ((nth 0 (wtsL (b.s + 3) b.K) (a.2.2.2 - b.D) : ℕ) : ℝ) := by positivity
        have u0 : (0 : ℝ) ≤ ((nth 0 (bdU b.D b.K 0 b.Bt) (a.2.2.2 - b.D) : ℕ) : ℝ) := by positivity
        show |((a.1 : ℝ) * ((nth 0 (wtsL (b.s + 3) b.K) (a.2.2.2 - b.D) : ℕ) : ℝ) * 2 ^ q.2.2 * (look (nth [] (levs b.s b.K b.D (b.T0 φ)) (a.2.2.2 - b.D)) (q.2.1 ++ a.2.1) : ℝ))
          * (2 ^ q'.2.2 * (look (nth [] (levs b.s b.K b.D (b.T0 χ)) (a.2.2.2 - b.D)) (q'.2.1 ++ a.2.2.1) : ℝ))| ≤ _
        rw [abs_mul, abs_mul, abs_mul, abs_mul (2 ^ q'.2.2 : ℝ), abs_of_nonneg wn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ q.2.2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ q'.2.2)]
        calc _ ≤ ((a.1 : ℝ) * ((nth 0 (wtsL (b.s + 3) b.K) (a.2.2.2 - b.D) : ℕ) : ℝ) * 2 ^ 40 * ((nth 0 (bdU b.D b.K 0 b.Bt) (a.2.2.2 - b.D) : ℕ) : ℝ))
            * (2 ^ 40 * ((nth 0 (bdU b.D b.K 0 b.Bt) (a.2.2.2 - b.D) : ℕ) : ℝ)) := by gcongr
          _ = _ := by ring
  have hm : ∀ i ∈ range f.m, f.prs.getD i d ∈ f.prs := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by rw [prs_len]; exact mem_range.mp hi)]; exact List.getElem_mem _
  have e : |(f.val (b.lev φ χ) : ℝ)| ≤ (f.bd b * 2 ^ 175 : ℕ) := by
    rw [val_sum hw H d, ← bd_eq f b d]
    push_cast
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have g1 : |((f.gr i).getD j 0 : ℝ)| ≤ 2 ^ 95 := by
      rw [Fam.gr, getD_mapr _ _ _ _ (mem_range.mp hj)]
      have := (gr_abs w1 i j).le
      exact_mod_cast this
    rw [abs_mul]
    calc _ ≤ (2 : ℝ) ^ 95 * ((bet b (f.prs.getD i d).1 (f.prs.getD j d).1 : ℝ) * 2 ^ 80) :=
          mul_le_mul g1 (pb _ (hm i hi) _ (hm j hj)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact_mod_cast e

end Cert
end MooreReadGap
