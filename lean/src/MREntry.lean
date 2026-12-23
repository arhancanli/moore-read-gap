/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntryDefs
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The function of `MREntryDefs` computes the quadratic forms of (F1), i.e. the normal-ordered squares of the
operators `F_ρ`, raised level by level and evaluated on overlaps. -/

namespace MooreReadGap
namespace Cert

/-! ### The kernel arithmetic is ordinary arithmetic -/
theorem iadd_eq (a b : ℤ) : iadd a b = a + b := by cases a <;> cases b <;> rfl
theorem snn0 (k : ℕ) : Int.subNatNat 0 k = -(k : ℤ) := by rw [Int.subNatNat_eq_coe]; simp
theorem imul_eq (a b : ℤ) : imul a b = a * b := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => rfl
    | negSucc n =>
      show Int.subNatNat 0 (m * (n + 1)) = _
      rw [snn0, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
  | negSucc m => cases b with
    | ofNat n =>
      show Int.subNatNat 0 ((m + 1) * n) = _
      rw [snn0, Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_natCast]; ring
    | negSucc n =>
      show Int.ofNat ((m + 1) * (n + 1)) = _
      rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring

theorem lsum_eq {α : Type} (f : α → ℤ) (l : List α) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => show iadd (f a) (lsum f l) = _; rw [iadd_eq, ih]; simp
theorem zsum_eq {α β : Type} (f : α → β → ℤ) (l : List α) (l' : List β) : zsum f l l' = (List.zipWith f l l').sum := by
  induction l generalizing l' with
  | nil => rfl
  | cons a l ih => cases l' with
    | nil => rfl
    | cons b l' => show iadd (f a b) (zsum f l l') = _; rw [iadd_eq, ih]; simp
theorem dotP_eq (l v : List ℤ) (p n : ℕ) : dotP l v p n = (p : ℤ) - n + (List.zipWith (· * ·) l v).sum := by
  induction l generalizing v p n with
  | nil => show Int.subNatNat p n = _; rw [Int.subNatNat_eq_coe]; simp
  | cons a l ih => cases v with
    | nil => show Int.subNatNat p n = _; rw [Int.subNatNat_eq_coe]; simp
    | cons b v => cases a with
      | ofNat x => cases b with
        | ofNat y =>
          show dotP l v (p + x * y) n = _
          rw [ih]; simp only [List.zipWith_cons_cons, List.sum_cons, Int.ofNat_eq_natCast]; push_cast; ring
        | negSucc y =>
          show dotP l v p (n + x * (y + 1)) = _
          rw [ih]; simp only [List.zipWith_cons_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
      | negSucc x => cases b with
        | ofNat y =>
          show dotP l v p (n + (x + 1) * y) = _
          rw [ih]; simp only [List.zipWith_cons_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
        | negSucc y =>
          show dotP l v (p + (x + 1) * (y + 1)) n = _
          rw [ih]; simp only [List.zipWith_cons_cons, List.sum_cons, Int.negSucc_eq]; push_cast; ring
theorem nth_eq {α : Type} (d : α) (l : List α) (n : ℕ) : nth d l n = l.getD n d := by
  induction l generalizing n with
  | nil => simp [nth]
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => show nth d l n = _; rw [ih]; simp
theorem tim_eq (a : ℕ) (v : ℤ) : tim a v = a * v := by
  cases a with
  | zero => simp [tim]
  | succ k => show imul (Int.ofNat (k + 1)) v = _; rw [imul_eq]; rfl

/-! ### Overlap functions and the raising operator -/
/-- An overlap function: `t p A` stands for `⟨0| a_A T_p |ψ⟩`. -/
abbrev Ov := ℕ → List ℕ → ℝ
/-- `∑_j A_j u(A - e_j)`. -/
def decS : (List ℕ → ℝ) → List ℕ → ℝ
  | _, [] => 0
  | u, a :: A => a * u ((a - 1) :: A) + decS (fun B => u (a :: B)) A
/-- Overlaps of the raised state. -/
def up (t : Ov) : Ov := fun p A => 3 * p * t (p - 1) A + decS (t p) A
/-- `t` belongs to a state of degree `D`. -/
def Deg (D : ℕ) (t : Ov) : Prop := ∀ p A, p + A.sum ≠ D → t p A = 0

theorem decS_zero (u : List ℕ → ℝ) (A : List ℕ) (h : ∀ B : List ℕ, B.sum + 1 = A.sum → u B = 0) : decS u A = 0 := by
  induction A generalizing u with
  | nil => rfl
  | cons a A ih =>
    rw [decS, ih _ fun B hB => h _ (by simp only [List.sum_cons]; omega)]
    rcases a with _ | a
    · simp
    · rw [h _ (by simp only [List.sum_cons]; omega)]; simp
theorem Deg.up {D : ℕ} {t : Ov} (h : Deg D t) : Deg (D + 1) (up t) := by
  intro p A hp
  rw [Cert.up, decS_zero _ _ fun B hB => h _ _ (by omega)]
  rcases p with _ | p
  · simp
  · rw [h _ _ (by omega)]; simp
theorem Deg.iter {D : ℕ} {t : Ov} (h : Deg D t) (k : ℕ) : Deg (D + k) (Cert.up^[k] t) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.up

/-! ### Tables -/
/-- The table `T` holds the overlaps `t` of total degree `M` with `s` spectators. -/
def TabOK (s M : ℕ) (T : Nest) (t : Ov) : Prop := ∀ A : List ℕ, A.length = s → A.sum ≤ M → (look T A : ℝ) = t (M - A.sum) A

theorem getD_mapr {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD, h]

theorem look_build {s M : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) (F : ℕ → ℕ → ℕ → ℤ) {A : List ℕ} (hA : A.length = s) (hM : A.sum ≤ M) :
    look (build s M F) A = F (A.getD 0 0) (A.getD 1 0) (A.getD 2 0) := by
  rcases hs with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hA
    simp only [List.sum_cons, List.sum_nil] at hM
    simp only [look, nth3, build, nth_eq]
    rw [getD_mapr _ _ _ _ (by simpa using by omega), getD_mapr _ _ _ _ (by simp), getD_mapr _ _ _ _ (by simp)]
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hA
    simp only [List.sum_cons, List.sum_nil] at hM
    simp only [look, nth3, build, nth_eq]
    rw [getD_mapr _ _ _ _ (by simpa using by omega), getD_mapr _ _ _ _ (by simp; omega), getD_mapr _ _ _ _ (by simp)]
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hA
    simp only [List.sum_cons, List.sum_nil] at hM
    simp only [look, nth3, build, nth_eq]
    rw [getD_mapr _ _ _ _ (by simpa using by omega), getD_mapr _ _ _ _ (by simp; omega), getD_mapr _ _ _ _ (by simp; omega)]

theorem TabOK.nxt {s M : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) {T : Nest} {t : Ov} (h : TabOK s M T t) :
    TabOK s (M + 1) (nxt s (M + 1) T) (Cert.up t) := by
  have key : ∀ A : List ℕ, A.length = s → A.sum ≤ M + 1 →
      ((3 * (M + 1 - A.sum) : ℕ) : ℝ) * (look T A : ℝ) = 3 * ((M + 1 - A.sum : ℕ) : ℝ) * t (M + 1 - A.sum - 1) A := by
    intro A hA hM
    by_cases h1 : A.sum ≤ M
    · rw [h A hA h1, show M + 1 - A.sum - 1 = M - A.sum by omega]; push_cast; ring
    · rw [show M + 1 - A.sum = 0 by omega]; simp
  have dec : ∀ (a S : ℕ) (A A' : List ℕ), A'.length = s → S ≤ M + 1 → (a ≠ 0 → A'.sum + 1 = S) →
      (a : ℝ) * (look T A' : ℝ) = a * t (M + 1 - S) A' := by
    intro a S A A' hA' hS h1
    rcases a with _ | a
    · simp
    · have := h1 (by omega)
      rw [h A' hA' (by omega), show M + 1 - S = M - A'.sum by omega]
  intro A hA hM
  rw [Cert.nxt, look_build hs _ hA hM]
  simp only [iadd_eq, tim_eq]
  have k1 := key A hA hM
  rcases hs with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hA
    have d1 := dec a _ [a] [a - 1] rfl hM (by simp; omega)
    simp only [look, nth_eq, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.sum_cons, List.sum_nil, add_zero] at k1 d1 hM ⊢
    simp only [Cert.up, decS, List.sum_cons, List.sum_nil, add_zero]
    push_cast at k1 ⊢
    rw [k1, d1]; ring
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hA
    have d1 := dec a _ [a, b] [a - 1, b] rfl hM (by simp; omega)
    have d2 := dec b _ [a, b] [a, b - 1] rfl hM (by simp; omega)
    simp only [look, nth_eq, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.sum_cons, List.sum_nil, add_zero] at k1 d1 d2 hM ⊢
    simp only [Cert.up, decS, List.sum_cons, List.sum_nil, add_zero]
    push_cast at k1 ⊢
    rw [k1, d1, d2]; ring
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hA
    have d1 := dec a _ [a, b, c] [a - 1, b, c] rfl hM (by simp; omega)
    have d2 := dec b _ [a, b, c] [a, b - 1, c] rfl hM (by simp; omega)
    have d3 := dec c _ [a, b, c] [a, b, c - 1] rfl hM (by simp; omega)
    simp only [look, nth_eq, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at k1 d1 d2 d3 hM ⊢
    simp only [Cert.up, decS, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    push_cast at k1 ⊢
    rw [k1, d1, d2, d3]

theorem levs_ok {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) (K : ℕ) {M : ℕ} {T : Nest} {t : Ov} (h : TabOK s M T t) :
    ∀ k ≤ K, TabOK s (M + k) (nth [] (levs s K M T) k) (Cert.up^[k] t) := by
  induction K generalizing M T t with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact h
  | succ K ih =>
    intro k hk
    rcases k with _ | k
    · exact h
    · have := ih (h.nxt hs) k (by omega)
      rw [nth_eq] at this ⊢
      rw [levs, List.getD_cons_succ, Function.iterate_succ_apply, show M + (k + 1) = M + 1 + k by omega]
      exact this
theorem levs_len (s K M : ℕ) (T : Nest) : (levs s K M T).length = K + 1 := by
  induction K generalizing M T with
  | zero => rfl
  | succ K ih => simp [levs, ih]

end Cert
end MooreReadGap
