/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRPlane
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Ring.Parity

/-! The listed columns span the overlaps of all highest vectors.

Intuition.  A highest vector is a symmetric translation invariant polynomial `ψ(z_1..z_n)`; its overlaps are the values of `ψ` where three
points coincide, a symmetric function `g(w)` of the other `s = n - 3` points.  Three facts hold for `g` and its Taylor coefficients
`t(p,L)`: translation invariance (`r1`), the first-order condition where a fourth point meets the triple (`r2`), and, for six
points, `g(w,w,w) = g(-w,-w,-w)` (`r3`).  These relations determine `g` from its coefficients at the labels without a mode 1 (and, for odd `D`
and six points, without the label `(2,2,D-4)`): `HW.zero`.  The listed columns satisfy the same relations and are independent on
those labels, which a kernel check modulo a prime shows. -/

namespace MooreReadGap
namespace Cert
open Finset

/-! ### Lists and sums -/
theorem lr {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem fm {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- `∑_j u(L + e_j)`. -/
def incS : (List ℕ → ℝ) → List ℕ → ℝ
  | _, [] => 0
  | u, a :: A => u ((a + 1) :: A) + incS (fun B => u (a :: B)) A
theorem incS_lin {ι : Type*} (S : Finset ι) (c : ι → ℝ) (v : ι → List ℕ → ℝ) (u : List ℕ → ℝ) (L : List ℕ) :
    incS (fun A => u A - ∑ i ∈ S, c i * v i A) L = incS u L - ∑ i ∈ S, c i * incS (v i) L := by
  induction L generalizing u v with
  | nil => simp [incS]
  | cons a A ih => rw [incS, incS, ih (fun i B => v i (a :: B)) fun B => u (a :: B)]; simp only [incS, mul_add, sum_add_distrib]; ring
theorem incS_zero (u : List ℕ → ℝ) (L : List ℕ) (h : ∀ B : List ℕ, B.length = L.length → B.sum = L.sum + 1 → u B = 0) : incS u L = 0 := by
  induction L generalizing u with
  | nil => rfl
  | cons a A ih =>
    rw [incS, h _ (by simp) (by simp only [List.sum_cons]; omega), ih _ fun B hB hs => h _ (by simp [hB]) (by simp only [List.sum_cons]; omega), add_zero]

/-- `D!/(i!j!k!)` with its label `[i,j,k]`, over `i + j + k = D`. -/
def tri (D : ℕ) : List (ℕ × List ℕ) := (List.range (D + 1)).flatMap fun i => (List.range (D - i + 1)).map fun j =>
  (bin D i * bin (D - i) j, [i, j, D - i - j])

/-! ### The relations of highest vectors -/
structure HW (s D : ℕ) (t : Ov) : Prop where
  sym : ∀ L L' : List ℕ, L.Perm L' → L.length = s → L.sum = D → t 0 L = t 0 L'
  r1 : ∀ p L, L.length = s → p + 1 + L.sum = D → t (p + 1) L + incS (t p) L = 0
  r2 : ∀ M, M.length + 1 = s → M.sum + 1 = D → 4 * t 0 (1 :: M) + incS (fun B => t 0 (0 :: B)) M = 0
  r3 : s = 3 → D % 2 = 1 → ((tri D).map fun e => (e.1 : ℝ) * t 0 e.2).sum = 0

theorem HW.sub {ι : Type*} {s D : ℕ} {t : Ov} (h : HW s D t) (S : Finset ι) (c : ι → ℝ) {v : ι → Ov} (hv : ∀ i ∈ S, HW s D (v i)) :
    HW s D fun p L => t p L - ∑ i ∈ S, c i * v i p L where
  sym L L' hp hl hs := by
    show t 0 L - _ = t 0 L' - _
    rw [h.sym L L' hp hl hs, sum_congr rfl fun i hi => by rw [(hv i hi).sym L L' hp hl hs]]
  r1 p L hl hs := by
    rw [incS_lin S c (fun i => v i p) (t p)]
    have h1 := h.r1 p L hl hs
    have h2 : ∑ i ∈ S, c i * v i (p + 1) L + ∑ i ∈ S, c i * incS (v i p) L = 0 := by
      rw [← sum_add_distrib]; exact sum_eq_zero fun i hi => by rw [← mul_add, (hv i hi).r1 p L hl hs, mul_zero]
    linarith
  r2 M hl hs := by
    rw [incS_lin S c (fun i B => v i 0 (0 :: B)) fun B => t 0 (0 :: B)]
    have h1 := h.r2 M hl hs
    have h2 : ∑ i ∈ S, c i * (4 * v i 0 (1 :: M)) + ∑ i ∈ S, c i * incS (fun B => v i 0 (0 :: B)) M = 0 := by
      rw [← sum_add_distrib]; exact sum_eq_zero fun i hi => by rw [← mul_add, (hv i hi).r2 M hl hs, mul_zero]
    have h3 : ∑ i ∈ S, c i * (4 * v i 0 (1 :: M)) = 4 * ∑ i ∈ S, c i * v i 0 (1 :: M) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    linarith
  r3 hs hD := by
    have h1 := h.r3 hs hD
    have h2 : ∑ i ∈ S, c i * ((tri D).map fun e => (e.1 : ℝ) * v i 0 e.2).sum = 0 :=
      sum_eq_zero fun i hi => by rw [(hv i hi).r3 hs hD, mul_zero]
    generalize tri D = T at h1 h2 ⊢
    have h3 : (T.map fun e => (e.1 : ℝ) * (t 0 e.2 - ∑ i ∈ S, c i * v i 0 e.2)).sum
        = (T.map fun e => (e.1 : ℝ) * t 0 e.2).sum - ∑ i ∈ S, c i * (T.map fun e => (e.1 : ℝ) * v i 0 e.2).sum := by
      clear h1 h2
      induction T with
      | nil => simp
      | cons e T ih =>
        have h5 : ∑ i ∈ S, c i * ((e.1 : ℝ) * v i 0 e.2) = e.1 * ∑ i ∈ S, c i * v i 0 e.2 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib, h5]; ring
    rw [h3, h1, h2, sub_zero]

/-- The relations determine everything from the labels without a mode 1, one of which (`e`, all modes at least 2) may be left out
for odd `D` and six particles. -/
theorem HW.zero {s D : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 3) {y : Ov} (h : HW s D y) (e : List ℕ)
    (h0 : ∀ L, L.length = s → L.sum = D → 1 ∉ L → (s = 3 ∧ D % 2 = 1 ∧ 0 ∉ L ∧ L.Perm e) ∨ y 0 L = 0) :
    ∀ p L, L.length = s → p + L.sum = D → y p L = 0 := by
  -- labels with a mode 0
  have a0 : ∀ B : List ℕ, B.length + 1 = s → B.sum = D → y 0 (0 :: B) = 0 := by
    have n0 : ∀ B : List ℕ, B.length + 1 = s → B.sum = D → 1 ∉ B → y 0 (0 :: B) = 0 := by
      intro B hB hsB h1
      rcases h0 (0 :: B) (by simp [hB]) (by simp [hsB]) (by simp [h1]) with h2 | h2
      · exact absurd (by simp) h2.2.2.1
      · exact h2
    intro B hB hsB
    by_cases h1 : 1 ∈ B
    · rcases hs with rfl | rfl | rfl
      · rw [List.length_eq_zero_iff.mp (by omega : B.length = 0)] at h1; exact absurd h1 (by simp)
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : B.length = 1)
        simp only [List.mem_singleton] at h1; subst h1
        simp only [List.sum_cons, List.sum_nil] at hsB
        have h2 := h.r2 [0] rfl (by simpa using hsB)
        simp only [incS] at h2
        rw [h.sym [1, 0] [0, 1] (List.Perm.swap _ _ _) rfl (by simpa using hsB)] at h2
        norm_num at h2; linarith
      · obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp (by omega : B.length = 2)
        simp only [List.sum_cons, List.sum_nil] at hsB
        -- the label (0,1,c)
        have key : ∀ c, 1 + c = D → y 0 [0, 1, c] = 0 := by
          intro c hc
          have h2 := h.r2 [0, c] rfl (by simp; omega)
          simp only [incS] at h2
          rw [h.sym [1, 0, c] [0, 1, c] (List.Perm.swap _ _ _) rfl (by simp; omega)] at h2
          have h3 : y 0 [0, 0, c + 1] = 0 ∨ c = 0 := by
            by_cases hc0 : c = 0
            · exact Or.inr hc0
            · exact Or.inl (n0 [0, c + 1] rfl (by simp; omega) (by simp; omega))
          rcases h3 with h3 | h3
          · rw [h3] at h2; norm_num at h2; linarith
          · subst h3
            rw [h.sym [0, 0, 0 + 1] [0, 1, 0] ((List.Perm.swap _ _ _).cons 0) rfl (by simp; omega)] at h2
            norm_num at h2; linarith
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1
        · subst h1; exact key c (by omega)
        · subst h1
          rw [h.sym [0, b, 1] [0, 1, b] ((List.Perm.swap _ _ _).cons 0) rfl (by simp; omega)]; exact key b (by omega)
    · exact n0 B hB hsB h1
  -- labels with a mode 1
  have a1 : ∀ B : List ℕ, B.length + 1 = s → B.sum + 1 = D → y 0 (1 :: B) = 0 := by
    intro B hB hsB
    have h2 := h.r2 B hB hsB
    rw [incS_zero _ B fun B' hB' hs' => a0 B' (by omega) (by omega)] at h2
    linarith
  have a2 : ∀ L : List ℕ, L.length = s → L.sum = D → (0 ∈ L ∨ 1 ∈ L) → y 0 L = 0 := by
    intro L hL hsL h1
    rcases h1 with h1 | h1
    · have hp := List.perm_cons_erase h1
      have l1 := hp.length_eq
      have l2 := hp.sum_eq
      simp only [List.length_cons, List.sum_cons] at l1 l2
      rw [h.sym L _ hp hL hsL]; exact a0 _ (by omega) (by omega)
    · have hp := List.perm_cons_erase h1
      have l1 := hp.length_eq
      have l2 := hp.sum_eq
      simp only [List.length_cons, List.sum_cons] at l1 l2
      rw [h.sym L _ hp hL hsL]; exact a1 _ (by omega) (by omega)
  -- the label left out
  have a3 : ∀ L : List ℕ, L.length = s → L.sum = D → y 0 L = 0 := by
    intro L hL hsL
    by_cases h1 : 0 ∈ L ∨ 1 ∈ L
    · exact a2 L hL hsL h1
    · push Not at h1
      rcases h0 L hL hsL h1.2 with ⟨h3, hD, _, he⟩ | h2
      · have hr := h.r3 h3 hD
        have b1 : ∀ q ∈ tri D, 0 < q.1 ∧ q.2.length = s ∧ q.2.sum = D := by
          intro q hq
          simp only [tri, List.mem_flatMap, List.mem_range, List.mem_map] at hq
          obtain ⟨i, hi, j, hj, rfl⟩ := hq
          refine ⟨?_, by rw [h3]; rfl, by simp only [List.sum_cons, List.sum_nil]; omega⟩
          have e1 : bin D i = D.choose i := by rw [bin, Nat.choose_eq_factorial_div_factorial (by omega)]
          have e2 : bin (D - i) j = (D - i).choose j := by rw [bin, Nat.choose_eq_factorial_div_factorial (by omega)]
          exact Nat.mul_pos (e1 ▸ Nat.choose_pos (by omega)) (e2 ▸ Nat.choose_pos (by omega))
        have b2 : ∃ q ∈ tri D, q.2 = L := by
          obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.mp (hL.trans h3)
          simp only [List.sum_cons, List.sum_nil] at hsL
          refine ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
          simp only [List.cons.injEq, and_true, true_and]; omega
        classical
        have b3 : ∀ q ∈ tri D, y 0 q.2 = if q.2.Perm L then y 0 L else 0 := by
          intro q hq
          obtain ⟨_, l1, l2⟩ := b1 q hq
          split_ifs with hp
          · exact h.sym _ _ hp l1 l2
          · by_cases h4 : 0 ∈ q.2 ∨ 1 ∈ q.2
            · exact a2 _ l1 l2 h4
            · push Not at h4
              rcases h0 q.2 l1 l2 h4.2 with ⟨_, _, _, h5⟩ | h5
              · exact absurd (h5.trans he.symm) hp
              · exact h5
        have b4 : ((tri D).map fun q => (q.1 : ℝ) * y 0 q.2).sum = ((tri D).map fun q => if q.2.Perm L then (q.1 : ℝ) else 0).sum * y 0 L := by
          rw [← List.sum_map_mul_right]
          exact congrArg List.sum (List.map_congr_left fun q hq => by rw [b3 q hq]; split_ifs <;> simp)
        have b5 : 0 < ((tri D).map fun q => if q.2.Perm L then (q.1 : ℝ) else 0).sum := by
          obtain ⟨q, hq, hqL⟩ := b2
          have c1 : ∀ x ∈ (tri D).map fun q => if q.2.Perm L then (q.1 : ℝ) else 0, 0 ≤ x := by
            intro x hx
            obtain ⟨q', _, rfl⟩ := List.mem_map.mp hx
            split_ifs <;> simp
          have c2 := List.single_le_sum c1 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
          rw [if_pos (by rw [hqL])] at c2
          exact lt_of_lt_of_le (by exact_mod_cast (b1 q hq).1) c2
        rw [b4] at hr
        exact (mul_eq_zero.mp hr).resolve_left b5.ne'
      · exact h2
  intro p
  induction p with
  | zero => intro L hL hsL; exact a3 L hL (by omega)
  | succ p ih =>
    intro L hL hsL
    have h1 := h.r1 p L hL (by omega)
    rwa [incS_zero _ L fun B hB hs' => ih B (by omega) (by omega), add_zero] at h1

/-! ### Independence modulo a number -/
/-- If `W A ≡ 1` modulo `N ≥ 2`, then the integer matrix `A` is invertible over `ℝ`. -/
theorem solve_mod {r N : ℕ} (hN : 1 < N) (A W : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i j, ((W * A) i j - (1 : Matrix (Fin r) (Fin r) ℤ) i j) % N = 0) (v : Fin r → ℝ) : ∃ x : Fin r → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j = v i := by
  have hd : A.det ≠ 0 := by
    intro h0
    have h1 : (W * A).map (Int.castRingHom (ZMod N)) = 1 := by
      ext i j
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (Int.dvd_of_emod_eq_zero (h i j))
      rw [Int.cast_sub, sub_eq_zero] at this
      show (((W * A) i j : ℤ) : ZMod N) = _
      rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have h2 := RingHom.map_det (Int.castRingHom (ZMod N)) (W * A)
    rw [RingHom.mapMatrix_apply, h1, Matrix.det_one, Matrix.det_mul, h0, mul_zero, map_zero] at h2
    haveI : Fact (1 < N) := ⟨hN⟩
    exact zero_ne_one h2
  let B : Matrix (Fin r) (Fin r) ℝ := A.map (Int.castRingHom ℝ)
  have hB : IsUnit B.det := by
    have : B.det = ((A.det : ℤ) : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
    rw [this]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd)
  refine ⟨B⁻¹.mulVec v, fun i => ?_⟩
  have h3 : B.mulVec (B⁻¹.mulVec v) = v := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  exact congrFun h3 i

/-! ### The kernel check of one block -/
noncomputable def incZ : (List ℕ → ℤ) → List ℕ → ℤ
  | _, [] => Int.ofNat 0
  | u, a :: A => iadd (u ((a + 1) :: A)) (incZ (fun B => u (a :: B)) A)
theorem incZ_eq (u : List ℕ → ℤ) (L : List ℕ) : (incZ u L : ℝ) = incS (fun B => (u B : ℝ)) L := by
  induction L generalizing u with
  | nil => simp [incZ, incS]
  | cons a A ih => rw [incZ, incS, iadd_eq, Int.cast_add, ih]
/-- All lists of length `s` with sum `D`. -/
def alls : ℕ → ℕ → List (List ℕ)
  | 0, D => cond (Nat.beq D 0) [[]] []
  | s + 1, D => (List.range (D + 1)).flatMap fun a => (alls s (D - a)).map (a :: ·)
theorem mem_alls {s D : ℕ} {L : List ℕ} (hl : L.length = s) (hs : L.sum = D) : L ∈ alls s D := by
  induction s generalizing D L with
  | zero => rw [List.length_eq_zero_iff.mp hl] at hs ⊢; rw [← hs]; simp [alls]
  | succ s ih =>
    rcases L with _ | ⟨a, L⟩
    · simp at hl
    · simp only [List.length_cons, List.sum_cons] at hl hs
      exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨L, ih (by omega) (by omega), rfl⟩⟩
/-- Entry `i` of the columns at `L`. -/
noncomputable def Blk.en (b : Blk) (i : ℕ) (L : List ℕ) : ℤ := nth 0 (b.co L) i
def srt (L : List ℕ) : List ℕ := L.insertionSort (· ≤ ·)
/-- Row by row sums of columns of integers. -/
noncomputable def zadd (l l' : List ℤ) : List ℤ := List.zipWith iadd l l'
noncomputable def Blk.inc (b : Blk) (k : List ℕ) : List ℕ → List ℤ
  | [] => List.replicate b.r 0
  | a :: A => zadd (b.co (k ++ (a + 1) :: A)) (b.inc (k ++ [a]) A)

noncomputable def spanOK (b : Blk) (e : List ℕ) (P : List (List ℕ)) (N : ℕ) (W : List (List ℤ)) : Bool :=
  (Nat.beq b.s 1 || Nat.beq b.s 2 || Nat.beq b.s 3) && Nat.ble 2 N && Nat.beq P.length b.r &&
  -- the columns are symmetric at `p = 0`
  ((alls b.s b.D).all fun L => decide (look0 b.s b.T (nth 0 L 0) (nth 0 L 1) (nth 0 L 2)
    = look0 b.s b.T (nth 0 (srt L) 0) (nth 0 (srt L) 1) (nth 0 (srt L) 2))) &&
  -- translation invariance
  ((List.range b.D).all fun S => (alls b.s S).all fun L => (zadd (b.co L) (b.inc [] L)).all fun x => decide (x = 0)) &&
  ((alls (b.s - 1) (b.D - 1)).all fun M => Nat.beq b.D 0 || (List.range b.r).all fun i =>
    decide (iadd (imul 4 (b.en i (1 :: M))) (incZ (fun B => b.en i (0 :: B)) M) = 0)) &&
  (!(Nat.beq b.s 3 && Nat.beq (b.D % 2) 1) || (List.range b.r).all fun i => decide (lsum (fun q => imul (Int.ofNat q.1) (b.en i q.2)) (tri b.D) = 0)) &&
  -- the labels `P` are enough
  (P.all fun L => Nat.beq L.length b.s && Nat.beq L.sum b.D) &&
  ((alls b.s b.D).all fun L => L.contains 1 || P.contains (srt L) ||
    (Nat.beq b.s 3 && Nat.beq (b.D % 2) 1 && !L.contains 0 && decide (srt L = e))) &&
  -- independence
  Nat.beq W.length b.r && (List.range b.r).all fun i => (List.range b.r).all fun j =>
    decide ((zsum (fun w L => imul w (b.en j L)) (nth [] W i) P - (if i = j then 1 else 0)) % (N : ℤ) = 0) && Nat.beq (nth [] W i).length b.r

theorem srt_perm (L : List ℕ) : (srt L).Perm L := List.perm_insertionSort _ _

theorem co_len (b : Blk) (L : List ℕ) : (b.co L).length = b.r := digs_len _ _ _ _
theorem inc_en (b : Blk) (A k : List ℕ) (i : ℕ) (hi : i < b.r) : nth 0 (b.inc k A) i = incZ (fun B => b.en i (k ++ B)) A ∧ (b.inc k A).length = b.r := by
  induction A generalizing k with
  | nil => constructor
           · simp [Blk.inc, incZ, nth_eq, hi]
           · simp [Blk.inc]
  | cons a A ih =>
    obtain ⟨h1, h2⟩ := ih (k ++ [a])
    have h3 := co_len b (k ++ (a + 1) :: A)
    constructor
    · rw [Blk.inc, incZ, zadd, nth_eq, List.getD_eq_getElem _ _ (by simp [h2, h3, hi]), List.getElem_zipWith]
      simp only [List.append_assoc, List.singleton_append] at h1
      rw [← h1, Blk.en, nth_eq, nth_eq, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    · simp [Blk.inc, zadd, h2, h3]

/-- **The listed columns span.**  If the kernel accepts the check of the block, the overlaps of every state that satisfies the relations of highest vectors
are a real combination of the listed columns. -/
theorem span_of_check {b : Blk} {e : List ℕ} {P : List (List ℕ)} {N : ℕ} {W : List (List ℤ)} (h : spanOK b e P N W = true) {t : Ov}
    (ht : HW b.s b.D t) : ∃ x : ℕ → ℝ, ∀ L : List ℕ, L.length = b.s → L.sum ≤ b.D →
      t (b.D - L.sum) L = ∑ i ∈ range b.r, x i * (col i (b.co L) : ℝ) := by
  simp only [spanOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, iadd_eq,
    imul_eq, Bool.not_eq_true', List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hN⟩, hP⟩, c1⟩, c2⟩, c3⟩, c4⟩, cP⟩, c5⟩, cW⟩, c6⟩ := h
  have hs' : b.s = 1 ∨ b.s = 2 ∨ b.s = 3 := by tauto
  have hcol : ∀ i L, L.length = b.s → ∀ p, p + L.sum = b.D → tc b (col i) p L = (b.en i L : ℝ) := by
    intro i L hL p hp
    rw [tc, if_pos ⟨hp, hL⟩]; rfl
  have hinc : ∀ (u v : List ℕ → ℝ) (L : List ℕ), (∀ B : List ℕ, B.length = L.length → B.sum = L.sum + 1 → u B = v B) → incS u L = incS v L := by
    intro u v L
    induction L generalizing u v with
    | nil => intro _; rfl
    | cons a A ih =>
      intro huv
      rw [incS, incS, huv _ (by simp) (by simp only [List.sum_cons]; omega),
        ih _ _ fun B hB hs => huv _ (by simp [hB]) (by simp only [List.sum_cons]; omega)]
  have hc : ∀ i ∈ range b.r, HW b.s b.D (tc b (col i)) := by
    intro i hi
    have hi' := mem_range.mp hi
    have c1' : ∀ L : List ℕ, L.length = b.s → L.sum = b.D → b.co L = b.co (srt L) := fun L hL hsL => by
      rw [Blk.co, Blk.co, Blk.cols, Blk.cols, c1 L (mem_alls hL hsL)]
    refine ⟨fun L L' hp hL hsL => ?_, fun p L hL hsL => ?_, fun M hM hsM => ?_, fun h3 hD => ?_⟩
    · have e : srt L = srt L' := (((srt_perm L).trans hp).trans (srt_perm L').symm).eq_of_pairwise'
        (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      rw [hcol i L hL 0 (by omega), hcol i L' (hp.length_eq ▸ hL) 0 (by rw [← hp.sum_eq]; omega), Blk.en, Blk.en, c1' L hL hsL,
        c1' L' (hp.length_eq ▸ hL) (hp.sum_eq ▸ hsL), e]
    · have h1 := c2 L.sum (by omega) L (mem_alls hL rfl)
      obtain ⟨h2, h3⟩ := inc_en b L [] i hi'
      have h4 := co_len b L
      have h5 : nth 0 (zadd (b.co L) (b.inc [] L)) i = b.en i L + incZ (b.en i) L := by
        rw [zadd, nth_eq, List.getD_eq_getElem _ _ (by simp [h3, h4, hi']), List.getElem_zipWith, iadd_eq, ← show _ = incZ (b.en i) L from h2, Blk.en,
          nth_eq, nth_eq, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      have h6 : nth 0 (zadd (b.co L) (b.inc [] L)) i = 0 := by
        rw [nth_eq, List.getD_eq_getElem _ _ (by simp [zadd, h3, h4, hi'])]
        exact h1 _ (List.getElem_mem _)
      rw [h5] at h6
      rw [hcol i L hL _ (by omega), hinc _ (fun B => (b.en i B : ℝ)) L fun B hB hs => hcol i B (by omega) p (by omega), ← incZ_eq]
      exact_mod_cast h6
    · have h1 := (c3 M (mem_alls (by omega) (by omega))).resolve_left (by omega) i hi'
      rw [hcol i _ (by simp [hM]) 0 (by simp only [List.sum_cons]; omega),
        hinc _ (fun B => (b.en i (0 :: B) : ℝ)) M fun B hB hs => hcol i _ (by simp [hB, hM]) 0 (by simp only [List.sum_cons]; omega), ← incZ_eq]
      exact_mod_cast h1
    · rcases c4 with c4 | c4
      · simp only [h3, hD] at c4; exact absurd c4 (by decide)
      · have h1 := c4 i hi'
        rw [lsum_eq] at h1
        have h2 : ((tri b.D).map fun e => (e.1 : ℝ) * tc b (col i) 0 e.2).sum = (((tri b.D).map fun q => (Int.ofNat q.1) * b.en i q.2).sum : ℤ) := by
          rw [sum_cast]
          refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
          simp only [tri, List.mem_flatMap, List.mem_range, List.mem_map] at hq
          obtain ⟨k, hk, j, hj, rfl⟩ := hq
          rw [hcol i _ (by rw [h3]; rfl) 0 (by simp only [List.sum_cons, List.sum_nil]; omega)]
          rw [Int.cast_mul]; rfl
        rw [h2]
        exact_mod_cast h1
  -- solve on the labels `P`
  have hP' : ∀ i : Fin b.r, P.getD i [] ∈ P := fun i => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨x, hx⟩ := solve_mod (r := b.r) (N := N) (by omega) (Matrix.of fun i j => b.en j (P.getD i []))
    (Matrix.of fun i k => (nth [] W i).getD k 0) (fun i j => by
    have h1 := c6 i i.2 j j.2
    have h2 : (nth [] W i).length = P.length := by rw [h1.2, hP]
    have h3 : ((Matrix.of fun i k : Fin b.r => (nth [] W i).getD k 0) * (Matrix.of fun i j : Fin b.r => b.en j (P.getD i [])) : Matrix (Fin b.r) (Fin b.r) ℤ) i j
        = zsum (fun w L => w * b.en j L) (nth [] W i) P := by
      rw [Matrix.mul_apply, zsum_eq]
      simp only [Matrix.of_apply]
      have h4 : ∀ (w : List ℤ) (Q : List (List ℕ)), w.length = Q.length → (List.zipWith (fun w L => w * b.en j L) w Q).sum
          = ∑ k ∈ range Q.length, w.getD k 0 * b.en j (Q.getD k []) := by
        intro w Q
        induction w generalizing Q with
        | nil => intro hl; rw [← hl]; simp
        | cons c w ih => cases Q with
          | nil => intro hl; simp at hl
          | cons q Q => intro hl
                        rw [List.zipWith_cons_cons, List.sum_cons, ih Q (by simpa using hl), List.length_cons, sum_range_succ', add_comm]; simp
      rw [h4 _ _ h2, hP, ← Fin.sum_univ_eq_sum_range (fun k => (nth [] W i).getD k 0 * b.en j (P.getD k []))]
    rw [h3, Matrix.one_apply]
    simp only [Fin.ext_iff]
    exact h1.1) fun i => t 0 (P.getD i [])
  let x' : ℕ → ℝ := fun i => if hi : i < b.r then x ⟨i, hi⟩ else 0
  have hy := (ht.sub (range b.r) x' hc).zero hs' e (by
    intro L hL hsL h1
    rcases c5 L (mem_alls hL hsL) with (h2 | h2) | h2
    · exact absurd h2 h1
    · right
      show t 0 L - _ = 0
      obtain ⟨k, hk, hkL⟩ := List.getElem_of_mem h2
      have hk' : k < b.r := by omega
      have h3 := hx ⟨k, hk'⟩
      have h4 : P.getD k [] = srt L := by rw [List.getD_eq_getElem _ _ hk, hkL]
      simp only [Matrix.of_apply, h4] at h3
      have hls : (srt L).length = b.s := (srt_perm L).length_eq.trans hL
      have hss : (srt L).sum = b.D := (srt_perm L).sum_eq.trans hsL
      rw [ht.sym L (srt L) (srt_perm L).symm hL hsL, ← h3, sub_eq_zero, ← Fin.sum_univ_eq_sum_range (fun i => x' i * tc b (col i) 0 L)]
      refine sum_congr rfl fun i _ => ?_
      rw [(hc i (mem_range.mpr i.2)).sym L (srt L) (srt_perm L).symm hL hsL, hcol _ _ hls 0 (by omega)]
      simp only [x', dif_pos i.2]; ring
    · obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h2
      exact Or.inl ⟨h3, h4, by simpa using h5, h6 ▸ (srt_perm L).symm⟩)
  refine ⟨x', fun L hL hsL => ?_⟩
  have h1 := hy (b.D - L.sum) L hL (by omega)
  rw [sub_eq_zero.mp h1]
  exact sum_congr rfl fun i _ => by rw [hcol i L hL _ (by omega)]; rfl

end Cert
end MooreReadGap
