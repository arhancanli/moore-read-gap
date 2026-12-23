/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntry3
import MRCert
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Cast.Field

/-! The form (F1) of a block, and the theorem that turns the kernel checks into its positivity. -/

namespace MooreReadGap
namespace Cert
open Finset

/-! ### The target, the prices and the form (F1) -/
/-- `(-1)^q n`. -/
def sg (q n : ℕ) : ℤ := cond (Nat.beq (q % 2) 0) (Int.ofNat n) (Int.subNatNat 0 n)
/-- The binomial coefficient, by factorials (faster in the kernel). -/
def bin (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)
/-- `w_{n,D}` up to normalisation, as a functional on the overlaps: `(z_4 - Z/3)^D`, `((z_4+z_5)/2 - Z/3)^D` (times `3^D`, `6^D`)
and `(Z' - Z)^D` for two triples. -/
def wlist (s D : ℕ) : List (ℤ × List ℕ) :=
  if s = 1 then (List.range (D + 1)).map fun q => (sg q (bin D q * 3 ^ q), [q])
  else if s = 2 then (List.range (D + 1)).flatMap fun q => (List.range (q + 1)).map fun i =>
    (sg q (bin D q * 3 ^ q * 2 ^ (D - q) * bin q i), [i, q - i])
  else (List.range (D + 1)).flatMap fun q => (List.range (q + 1)).flatMap fun i => (List.range (q - i + 1)).map fun j =>
    (sg q (bin D q * bin q i * bin (q - i) j), [i, j, q - i - j])
/-- Sorted spectator modes with sum at most `D`. -/
def hlist (s D : ℕ) : List (List ℕ) :=
  if s = 1 then (List.range (D + 1)).map fun i => [i]
  else if s = 2 then (List.range (D + 1)).flatMap fun i => ((List.range (D + 1 - i)).filter (Nat.ble i ·)).map fun j => [i, j]
  else (List.range (D + 1)).flatMap fun i => ((List.range (D + 1 - i)).filter (Nat.ble i ·)).flatMap fun j =>
    ((List.range (D + 1 - i - j)).filter (Nat.ble j ·)).map fun k => [i, j, k]
/-- `‖a†_A|0⟩‖²` for sorted `A` with at most three modes. -/
def nrmL : List ℕ → ℕ
  | [a] => a.factorial
  | [a, b] => a.factorial * b.factorial * if a = b then 2 else 1
  | [a, b, c] => a.factorial * b.factorial * c.factorial * if a = b then (if b = c then 6 else 2) else if b = c then 2 else 1
  | _ => 1
/-- `‖a†_A|0⟩‖² ‖T_p†|0⟩‖²`, `p = D - ∑ A`. -/
def hden (D : ℕ) (A : List ℕ) : ℕ := nrmL A * (6 * 3 ^ (D - A.sum) * (D - A.sum).factorial)

noncomputable def wval (s D : ℕ) (t : Ov) : ℝ := ((wlist s D).map fun e => (e.1 : ℝ) * t (D - e.2.sum) e.2).sum
/-- `⟨φ|H_n ψ⟩` in terms of overlaps. -/
noncomputable def Hval (s D : ℕ) (t t' : Ov) : ℝ :=
  ((hlist s D).map fun A => (1 / (hden D A : ℝ)) * (t (D - A.sum) A * t' (D - A.sum) A)).sum
/-- The quadratic form of (F1), `n = s + 3`: `κ |⟨w|ψ⟩|² + δ ⟨ψ|H_n ψ⟩ - (3/n) ∑_k (n^k k!)⁻¹ ⟨Z^k ψ| X_n |Z^k ψ⟩`, with `X_n` the
`n`-body part of `∑_ρ F_ρ† F_ρ`; the factor `2^(-160)` undoes the integer scaling of the `F_ρ`. -/
noncomputable def F1 (fs : List Fam) (s D K : ℕ) (κ δ : ℝ) (t : Ov) : ℝ :=
  κ * wval s D t ^ 2 + δ * Hval s D t t - 3 / ((s : ℝ) + 3) * (1 / 2 ^ 160) *
    ∑ k ∈ range (K + 1), 1 / (((s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * (fs.map fun f => f.X s (up^[k] t) (up^[k] t)).sum

/-! ### The final check of a block -/
noncomputable def Blk.co (b : Blk) (A : List ℕ) : List ℤ := b.cols (nth 0 A 0) (nth 0 A 1) (nth 0 A 2)
noncomputable def Blk.ws (b : Blk) (i : ℕ) : ℤ := lsum (fun e => imul e.1 (nth 0 (b.co e.2) i)) (wlist b.s b.D)
noncomputable def Blk.hs (b : Blk) (qd i j : ℕ) : ℤ := cond (Nat.beq qd 0) 0
  (lsum (fun A => imul (Int.ofNat (qd / hden b.D A)) (imul (nth 0 (b.co A) i) (nth 0 (b.co A) j))) (hlist b.s b.D))
/-- The entries `∑_f` of the block, read off from the packed total. -/
noncomputable def Blk.ks (b : Blk) (tot : ℤ) : List ℤ :=
  digs b.B (b.B / 2) (b.r * b.r) (Int.toNat (iadd tot (Int.ofNat (b.B / 2 * rep b.B (b.r * b.r)))))
noncomputable def finOK (b : Blk) (tot : ℤ) (bt : ℕ) (q1 : ℤ) (qd q3 ν : ℕ) (A : List (List ℤ)) : Bool :=
  (Nat.beq b.s 1 || Nat.beq b.s 2 || Nat.beq b.s 3) && Nat.beq b.Bt (2 * (b.Bt / 2)) && Nat.ble 1 (b.Bt / 2) &&
  Nat.beq b.B (2 * (b.B / 2)) && Nat.ble (bt * 2 ^ 175 + 1) (b.B / 2) &&
  ((wlist b.s b.D).all fun e => Nat.beq e.2.length b.s && Nat.ble e.2.sum b.D) &&
  ((hlist b.s b.D).all fun L => Nat.beq L.length b.s && Nat.ble L.sum b.D && Nat.beq (qd % hden b.D L) 0) &&
  Nat.beq A.length b.r && (A.all fun l => Nat.beq l.length b.r) &&
  (List.range b.r).all fun i => (List.range b.r).all fun j => decide
    (iadd (imul q1 (imul (b.ws i) (b.ws j))) (b.hs qd i j)
      = iadd (imul (Int.ofNat q3) (nth 0 (b.ks tot) (b.r * i + j))) (imul (Int.ofNat ν) (nth 0 (nth [] A i) j)))

/-! ### Proof -/
/-- Overlaps given by a functional of the columns. -/
noncomputable def tc (b : Blk) (φ : List ℤ → ℤ) : Ov := fun p A =>
  if p + A.sum = b.D ∧ A.length = b.s then ((φ (b.co A) : ℤ) : ℝ) else 0
noncomputable def col (i : ℕ) (l : List ℤ) : ℤ := nth 0 l i

theorem lev_ok {b : Blk} (hs : b.s = 1 ∨ b.s = 2 ∨ b.s = 3) (φ χ : List ℤ → ℤ) : LevOK (b.lev φ χ) b.K (tc b φ) (tc b χ) := by
  have h : ∀ ψ, TabOK b.s b.D (b.T0 ψ) (tc b ψ) := by
    intro ψ A hA hM
    rw [Blk.T0, look_build hs _ hA hM, tc, if_pos ⟨by omega, hA⟩, Blk.co]
    simp only [nth_eq]
  have hd : ∀ ψ, Deg b.D (tc b ψ) := fun ψ p A hp => if_neg fun h => hp h.1
  exact ⟨hs, levs_ok hs b.K (h φ), levs_ok hs b.K (h χ), rfl, hd φ, hd χ⟩

theorem pk_sum (B : ℕ) (l : List ℤ) : (pk B l : ℝ) = ∑ i ∈ range l.length, (B : ℝ) ^ i * ((nth 0 l i : ℤ) : ℝ) := by
  induction l with
  | nil => simp [pk]
  | cons a l ih =>
    rw [pk_cons, List.length_cons, sum_range_succ']; push_cast
    rw [ih, mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by
        rw [show nth 0 (a :: l) (i + 1) = nth 0 l i from rfl]; ring
    · simp [nth_eq]

theorem tc_pk (b : Blk) (B : ℕ) : tc b (pk B) = fun p A => ∑ i ∈ range b.r, (B : ℝ) ^ i * tc b (col i) p A := by
  funext p A
  by_cases h : p + A.sum = b.D ∧ A.length = b.s
  · simp only [tc, if_pos h, pk_sum, col]
    rw [show (b.co A).length = b.r from digs_len _ _ _ _]
  · simp only [tc, if_neg h, mul_zero, sum_const_zero]

noncomputable def Ks (fs : List Fam) (b : Blk) (i j : ℕ) : ℤ := (fs.map fun f => f.val (b.lev (col i) (col j))).sum

theorem Ks_eq {fs : List Fam} (hw : ∀ f ∈ fs, f.wf = true) {b : Blk} (hs : b.s = 1 ∨ b.s = 2 ∨ b.s = 3) (i j : ℕ) :
    (Ks fs b i j : ℝ) = (fs.map fun f => f.XX b.s b.K (tc b (col i)) (tc b (col j))).sum := by
  rw [Ks, sum_cast]
  exact congrArg List.sum (List.map_congr_left fun f hf => val_eq (hw f hf) (lev_ok hs _ _))

theorem XXs_bil (fs : List Fam) (s K n : ℕ) (c c' : ℕ → ℝ) (t : ℕ → Ov) :
    (fs.map fun f => f.XX s K (fun p A => ∑ i ∈ range n, c i * t i p A) (fun p A => ∑ i ∈ range n, c' i * t i p A)).sum
      = ∑ i ∈ range n, c i * ∑ j ∈ range n, c' j * (fs.map fun f => f.XX s K (t i) (t j)).sum := by
  have h1 : ∀ f : Fam, f.XX s K (fun p A => ∑ i ∈ range n, c i * t i p A) (fun p A => ∑ i ∈ range n, c' i * t i p A)
      = ∑ i ∈ range n, c i * ∑ j ∈ range n, c' j * f.XX s K (t i) (t j) := by
    intro f
    rw [lin_sum (fun u => f.XX s K u _) (fun u v c => XX_linl s K f u v _ c)]
    refine sum_congr rfl fun i _ => ?_
    rw [lin_sum (fun u => f.XX s K (t i) u) (fun u v c => XX_linr s K f u v _ c)]
  simp only [h1, ← sum_swap, List.sum_map_mul_left]

theorem sum_blocks (r m : ℕ) (F : ℕ → ℝ) : ∑ n ∈ range (r * m), F n = ∑ i ∈ range m, ∑ j ∈ range r, F (r * i + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem tot_eq {fs : List Fam} (hw : ∀ f ∈ fs, f.wf = true) {b : Blk} (hs : b.s = 1 ∨ b.s = 2 ∨ b.s = 3) :
    lsum (fun f => f.val b.pkd) fs = pk b.B ((List.range (b.r * b.r)).map fun n => Ks fs b (n / b.r) (n % b.r)) := by
  have h : ((lsum (fun f => f.val b.pkd) fs : ℤ) : ℝ)
      = ((pk b.B ((List.range (b.r * b.r)).map fun n => Ks fs b (n / b.r) (n % b.r)) : ℤ) : ℝ) := by
    rw [lsum_eq, sum_cast, pk_sum, List.length_map, List.length_range, sum_blocks]
    refine (congrArg List.sum (List.map_congr_left fun f hf =>
      val_eq (hw f hf) (lev_ok hs (pk (Nat.pow b.B b.r)) (pk b.B)))).trans ?_
    show (fs.map fun f => f.XX b.s b.K (tc b (pk (Nat.pow b.B b.r))) (tc b (pk b.B))).sum = _
    rw [tc_pk, tc_pk, XXs_bil]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hi' := mem_range.mp hi
    have hlt : b.r * i + j < b.r * b.r := by nlinarith
    rw [nth_eq, getD_mapr _ _ _ _ hlt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj', add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj',
      Ks_eq hw hs, Nat.pow_eq]
    push_cast; ring
  exact_mod_cast h

theorem Ks_abs {fs : List Fam} (hw : ∀ f ∈ fs, f.wf = true) {b : Blk} (hs : b.s = 1 ∨ b.s = 2 ∨ b.s = 3)
    (hB : b.Bt = 2 * (b.Bt / 2)) (hB0 : 0 < b.Bt / 2) (i j : ℕ) : |Ks fs b i j| ≤ (lsumN (fun f => f.bd b) fs * 2 ^ 175 : ℕ) := by
  have hc : ∀ i x y z, |col i (b.cols x y z)| ≤ (b.Bt : ℤ) := by
    intro i x y z
    rw [col, nth_eq]
    refine (getD_abs (by positivity) (digs_abs hB hB0 _ _) i).trans ?_
    exact_mod_cast Nat.div_le_self _ _
  rw [Ks, lsumN_eq]
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have h1 := ih fun f hf => hw f (by simp [hf])
    have h2 := val_abs (hw f (by simp)) b (col i) (col j) (lev_ok hs _ _) (hc i) (hc j)
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    push_cast; ring

theorem XX_level (fs : List Fam) (s K : ℕ) (t : Ov) : (fs.map fun f => f.XX s K t t).sum
    = ((s : ℝ) + 3) ^ K * (K.factorial : ℝ) * ∑ k ∈ range (K + 1), 1 / (((s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * (fs.map fun f => f.X s (up^[k] t) (up^[k] t)).sum := by
  simp only [Fam.XX]
  rw [← sum_swap, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [List.sum_map_mul_left, ← mul_assoc]
  congr 1
  have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le K k)
  rw [Nat.sub_sub_self hk'] at h1
  have h2 : (k.factorial : ℝ) * (K.descFactorial (K - k) : ℝ) = K.factorial := by exact_mod_cast h1
  have h3 : ((s : ℝ) + 3) ^ K = (s + 3) ^ (K - k) * (s + 3) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
  have h4 : (0 : ℝ) < (s : ℝ) + 3 := by positivity
  rw [Wt, h3, ← h2]; push_cast
  field_simp

/-- The two kernel checks give the hypotheses of the main theorem. -/
theorem blk_sound {ps : List (Fam × List ℕ)} (hg : ∀ p ∈ ps, gOK p = true) {b : Blk} {tot : ℤ} {bt : ℕ} (h : blkOK ps b tot bt = true) :
    lsum (fun f => f.val b.pkd) (ps.map Prod.fst) = tot ∧ lsumN (fun f => f.bd b) (ps.map Prod.fst) ≤ bt := by
  simp only [blkOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [lsum_eq] at h1 ⊢
  rw [lsumN_eq] at h2 ⊢
  rw [List.map_map, List.map_map]
  refine ⟨?_, h2⟩
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have h3 := of_decide_eq_true (hg p hp)
  simp only [Function.comp, valL, Fam.val, ← h3, Fam.G, List.map_map]
  rfl

/-- The same for a list of parts, each checked by its own kernel theorem. -/
theorem parts_sound {b : Blk} (parts : List (List (Fam × List ℕ) × ℤ × ℕ)) (hg : ∀ q ∈ parts, ∀ p ∈ q.1, gOK p = true)
    (h : ∀ q ∈ parts, blkOK q.1 b q.2.1 q.2.2 = true) :
    lsum (fun f => f.val b.pkd) ((parts.flatMap fun q => q.1).map Prod.fst) = (parts.map fun q => q.2.1).sum
      ∧ lsumN (fun f => f.bd b) ((parts.flatMap fun q => q.1).map Prod.fst) ≤ (parts.map fun q => q.2.2).sum := by
  induction parts with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons q parts ih =>
    obtain ⟨a1, a2⟩ := ih (fun q' hq => hg q' (by simp [hq])) fun q' hq => h q' (by simp [hq])
    obtain ⟨b1, b2⟩ := blk_sound (hg q (by simp)) (h q (by simp))
    rw [lsum_eq] at a1 b1 ⊢
    rw [lsumN_eq] at a2 b2 ⊢
    rw [List.flatMap_cons, List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, a1, b1]
    exact ⟨rfl, add_le_add b2 a2⟩

/-- **From the kernel checks to (F1).**  If the kernel has checked the packed total `tot` of the families and the final comparison with
the matrix `A`, and `A` is positive semidefinite, then the form (F1) is non-negative at every state of degree `D` whose overlaps
are a real combination of the listed columns. -/
theorem F1_nonneg {fs : List Fam} (hw : ∀ f ∈ fs, f.wf = true) {b : Blk} {tot : ℤ} {bt : ℕ}
    (htot : lsum (fun f => f.val b.pkd) fs = tot) (hbd : lsumN (fun f => f.bd b) fs ≤ bt)
    {q1 : ℤ} {qd q3 ν : ℕ} {A : List (List ℤ)} (hfin : finOK b tot bt q1 qd q3 ν A = true) (hA : ∀ x, 0 ≤ bil A x x)
    {κ δ lam : ℝ} (hl : 0 < lam) (e1 : lam * κ = q1) (e2 : lam * δ = qd)
    (e3 : lam * (3 / ((b.s : ℝ) + 3) * (1 / 2 ^ 160)) = q3 * (((b.s : ℝ) + 3) ^ b.K * (b.K.factorial : ℝ)))
    {t : Ov} (ht : Deg b.D t) (x : ℕ → ℝ)
    (hx : ∀ L : List ℕ, L.length = b.s → L.sum ≤ b.D → t (b.D - L.sum) L = ∑ i ∈ range b.r, x i * (col i (b.co L) : ℝ)) :
    0 ≤ F1 fs b.s b.D b.K κ δ t := by
  simp only [finOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, iadd_eq, imul_eq, Int.ofNat_eq_natCast] at hfin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, c1⟩, c2⟩, c3⟩, c4⟩, cw⟩, ch⟩, cA⟩, cA'⟩, cm⟩ := hfin
  have hs' : b.s = 1 ∨ b.s = 2 ∨ b.s = 3 := by tauto
  set r := b.r with hr
  -- the entries of the packed total
  have hK : ∀ i < r, ∀ j < r, nth 0 (b.ks tot) (r * i + j) = Ks fs b i j := by
    intro i hi j hj
    set l := (List.range (b.r * b.r)).map fun n => Ks fs b (n / b.r) (n % b.r) with hldef
    have hll : l.length = b.r * b.r := by simp [hldef]
    have hb : ∀ a ∈ l, 0 ≤ a + ((b.B / 2 : ℕ) : ℤ) ∧ a + ((b.B / 2 : ℕ) : ℤ) < (b.B : ℤ) := by
      intro a ha
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
      have h1 := Ks_abs hw hs' c1 c2 (n / b.r) (n % b.r)
      have h2 : lsumN (fun f => f.bd b) fs * 2 ^ 175 ≤ bt * 2 ^ 175 := Nat.mul_le_mul_right _ hbd
      have h3 : |Ks fs b (n / b.r) (n % b.r)| < ((b.B / 2 : ℕ) : ℤ) := by
        refine lt_of_le_of_lt h1 ?_
        exact_mod_cast lt_of_le_of_lt h2 c4
      have := abs_lt.mp h3
      have c3' : (b.B : ℤ) = 2 * ((b.B / 2 : ℕ) : ℤ) := by exact_mod_cast c3
      constructor <;> linarith [this.1, this.2]
    have h4 := pk_PN b.B (b.B / 2) l fun a ha => (hb a ha).1
    have hlt : r * i + j < b.r * b.r := by rw [← hr]; nlinarith
    have h5 : b.ks tot = l := by
      have h6 := (PN_digs (by omega) l hb l.length le_rfl).1
      rw [List.take_length, hll] at h6
      rw [hll] at h4
      rw [Blk.ks, ← htot, tot_eq hw hs', iadd_eq, Int.ofNat_eq_natCast, Nat.cast_mul, ← hldef, h4, Int.toNat_natCast, h6]
    rw [h5, nth_eq, hldef, getD_mapr _ _ _ _ hlt, ← hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj]
  -- replace the state by the combination of the columns
  let u : Ov := fun p L => ∑ i ∈ range r, x i * tc b (col i) p L
  have hag : Agree b.s t u := by
    intro p L hL
    by_cases hp : p + L.sum = b.D
    · have := hx L hL (by omega)
      rw [show b.D - L.sum = p by omega] at this
      rw [this]
      exact sum_congr rfl fun i _ => by rw [tc, if_pos ⟨hp, hL⟩]
    · rw [ht p L hp]
      exact (sum_eq_zero fun i _ => by rw [tc, if_neg fun h => hp h.1, mul_zero]).symm
  have hv : ∀ L : List ℕ, L.length = b.s → L.sum ≤ b.D → t (b.D - L.sum) L = ∑ i ∈ range r, x i * ((nth 0 (b.co L) i : ℤ) : ℝ) := hx
  have w1 : wval b.s b.D t = ∑ i ∈ range r, x i * (b.ws i : ℝ) := by
    simp only [wval, Blk.ws, lsum_eq, sum_cast, ← List.sum_map_mul_left]
    rw [sum_swap]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    rw [hv _ (cw e he).1 (cw e he).2, mul_sum]
    exact sum_congr rfl fun i _ => by rw [imul_eq]; push_cast; ring
  have w2 : (qd : ℝ) * Hval b.s b.D t t = ∑ i ∈ range r, ∑ j ∈ range r, x i * x j * (b.hs qd i j : ℝ) := by
    have hh1 : ∀ i j, (b.hs qd i j : ℝ) = ((hlist b.s b.D).map fun L => ((qd / hden b.D L : ℕ) : ℝ) * (((nth 0 (b.co L) i : ℤ) : ℝ) * ((nth 0 (b.co L) j : ℤ) : ℝ))).sum := by
      intro i j
      rw [Blk.hs]
      by_cases h0 : qd = 0
      · subst h0; simp
      · rw [show Nat.beq qd 0 = false by cases qd with | zero => exact absurd rfl h0 | succ n => rfl, cond_false, lsum_eq, sum_cast]
        refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
        rw [imul_eq, imul_eq, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    simp only [hh1, Hval, ← List.sum_map_mul_left, sum_swap]
    refine congrArg List.sum (List.map_congr_left fun L hL => ?_)
    obtain ⟨⟨l1, l2⟩, l3⟩ := ch L hL
    have h6 : ((qd / hden b.D L : ℕ) : ℝ) = (qd : ℝ) * (1 / (hden b.D L : ℝ)) := by
      rw [Nat.cast_div_charZero (Nat.dvd_of_mod_eq_zero l3)]; ring
    rw [hv L l1 l2, sum_mul_sum, h6, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have w3 : (fs.map fun f => f.XX b.s b.K t t).sum = ∑ i ∈ range r, ∑ j ∈ range r, x i * x j * (Ks fs b i j : ℝ) := by
    have : ∀ f : Fam, f.XX b.s b.K t t = f.XX b.s b.K u u := fun f =>
      sum_congr rfl fun k _ => by rw [X_congr (hag.iter k) (hag.iter k)]
    simp only [this]
    rw [XXs_bil fs b.s b.K r x x fun i => tc b (col i)]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [Ks_eq hw hs']; ring
  have w4 : bil A x x = ∑ i ∈ range r, ∑ j ∈ range r, x i * x j * ((nth 0 (nth [] A i) j : ℤ) : ℝ) := by
    rw [bil_eq, cA]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < A.length := by rw [cA]; exact mem_range.mp hi
    have : A.getD i [] ∈ A := by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    rw [dot_eq, cA' _ this, mul_sum]
    exact sum_congr rfl fun j _ => by rw [nth_eq, nth_eq]; ring
  have fin : lam * F1 fs b.s b.D b.K κ δ t = ν * bil A x x := by
    have h7 := XX_level fs b.s b.K t
    rw [w3] at h7
    set S := ∑ k ∈ range (b.K + 1), 1 / (((b.s : ℝ) + 3) ^ k * (k.factorial : ℝ)) * (fs.map fun f => f.X b.s (up^[k] t) (up^[k] t)).sum with hS
    have h8 : lam * F1 fs b.s b.D b.K κ δ t = q1 * wval b.s b.D t ^ 2 + qd * Hval b.s b.D t t
        - q3 * ∑ i ∈ range r, ∑ j ∈ range r, x i * x j * (Ks fs b i j : ℝ) := by
      rw [F1, ← hS, h7, ← e1, ← e2]
      linear_combination (-S) * e3
    rw [h8, w2, w1, w4, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h9 := cm i (mem_range.mp hi) j (mem_range.mp hj)
    rw [hK i (mem_range.mp hi) j (mem_range.mp hj)] at h9
    have h10 : (q1 : ℝ) * ((b.ws i : ℝ) * (b.ws j : ℝ)) + (b.hs qd i j : ℝ)
        = q3 * (Ks fs b i j : ℝ) + ν * ((nth 0 (nth [] A i) j : ℤ) : ℝ) := by exact_mod_cast h9
    linear_combination (x i * x j) * h10
  have h11 : 0 ≤ lam * F1 fs b.s b.D b.K κ δ t := by rw [fin]; exact mul_nonneg (by positivity) (hA x)
  exact nonneg_of_mul_nonneg_right h11 hl

end Cert
end MooreReadGap
