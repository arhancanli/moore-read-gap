/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntry

/-! `Fam.val` is the quadratic form of the normal-ordered squares of a family. -/

namespace MooreReadGap
namespace Cert
open Finset

/-! ### The forms -/
/-- One term `2^e a†_I a_J T_p` of an operator `F_ρ`. -/
structure Term where
  I : List ℕ
  J : List ℕ
  p : ℕ
  e : ℕ
def Grp.term (g : Grp) (o : List ℕ × ℕ) : Term := ⟨g.I, o.1, g.m0 - o.1.sum, o.2⟩
def Fam.prs (f : Fam) : List (Grp × (List ℕ × ℕ)) := f.grps.flatMap fun g => g.ops.map fun o => (g, o)
def Fam.terms (f : Fam) : List Term := f.prs.map fun q => q.1.term q.2
/-- `∑ x_i F(l_i)`. -/
def zr {α : Type} (l : List α) (x : List ℤ) (F : α → ℝ) : ℝ := (List.zipWith (fun a (c : ℤ) => (c : ℝ) * F a) l x).sum
/-- The part with `s` spectators of `⟨a φ | b ψ⟩` for two terms, after normal ordering. -/
def hh (s : ℕ) (t t' : Ov) (a b : Term) : ℝ :=
  ((mat a.I b.I).map fun q => if q.2.1.length + a.J.length = s ∧ q.2.2.length + b.J.length = s then
    (q.1 : ℝ) * 2 ^ a.e * 2 ^ b.e * t a.p (a.J ++ q.2.1) * t' b.p (b.J ++ q.2.2) else 0).sum
/-- `∑_ρ` of the parts with `s` spectators of `⟨F_ρ φ | F_ρ ψ⟩`; `t, t'` are the overlaps of `φ, ψ`. -/
def Fam.X (s : ℕ) (f : Fam) (t t' : Ov) : ℝ :=
  (f.R.map fun r => zr f.terms r fun a => zr f.terms r fun b => hh s t t' a b).sum
/-- Weight of level `k`: `n^K K!` times `1/(n^k k!)`. -/
def Wt (n K k : ℕ) : ℕ := n ^ (K - k) * K.descFactorial (K - k)
def Fam.XX (s K : ℕ) (f : Fam) (t t' : Ov) : ℝ :=
  ∑ k ∈ range (K + 1), (Wt (s + 3) K k : ℝ) * f.X s (up^[k] t) (up^[k] t')

/-! ### Lists -/
theorem zw_app {α β : Type} (F : α → β → ℝ) (a b : List α) (x : List β) : List.zipWith F (a ++ b) x
    = List.zipWith F a (x.take a.length) ++ List.zipWith F b (x.drop a.length) := by
  induction a generalizing x with
  | nil => simp
  | cons c a ih => cases x with
    | nil => simp
    | cons d x => simp [ih]
theorem zw_cut {α β γ : Type} (T : γ → List α) (F : α → β → ℝ) (gs : List γ) (x : List β) :
    (List.zipWith (fun g seg => (List.zipWith F (T g) seg).sum) gs (cut (gs.map fun g => (T g).length) x)).sum
      = (List.zipWith F (gs.flatMap T) x).sum := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => rw [List.map_cons, cut, List.zipWith_cons_cons, List.sum_cons, ih, List.flatMap_cons, zw_app, List.sum_append]
theorem zw_congr {α β : Type} {F G : α → β → ℝ} (l : List α) (x : List β) (h : ∀ a ∈ l, ∀ b, F a b = G a b) :
    List.zipWith F l x = List.zipWith G l x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => cases x with
    | nil => simp
    | cons b x => rw [List.zipWith_cons_cons, List.zipWith_cons_cons, h a (by simp), ih x fun c hc => h c (by simp [hc])]
theorem zw_cast {α β : Type} (f : α → β → ℤ) (l : List α) (x : List β) :
    (((List.zipWith f l x).sum : ℤ) : ℝ) = (List.zipWith (fun a b => (f a b : ℝ)) l x).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => cases x with
    | nil => simp
    | cons b x => simp [ih]
theorem sum_cast {α : Type} (f : α → ℤ) (l : List α) : (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
theorem zw_mapl {α β γ : Type} (φ : α → γ) (F : γ → β → ℝ) (l : List α) (x : List β) :
    List.zipWith F (l.map φ) x = List.zipWith (fun a b => F (φ a) b) l x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => cases x with
    | nil => simp
    | cons b x => simp [ih]
/-- A zipped sum as a sum over indices. -/
theorem zw_range {α β : Type} (F : α → β → ℝ) (d : α) (d' : β) (l : List α) (x : List β) (h : x.length = l.length) :
    (List.zipWith F l x).sum = ∑ i ∈ range l.length, F (l.getD i d) (x.getD i d') := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => cases x with
    | nil => simp at h
    | cons b x =>
      simp only [List.length_cons, add_left_inj] at h
      rw [List.zipWith_cons_cons, List.sum_cons, ih x h, List.length_cons, sum_range_succ']
      simp [add_comm]
theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a = true <;> simp [List.filter_cons, h, ih]
theorem sum_swap {α : Type} (l : List α) (n : ℕ) (F : ℕ → α → ℝ) :
    ∑ k ∈ range n, (l.map (F k)).sum = (l.map fun a => ∑ k ∈ range n, F k a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [sum_add_distrib, ih]
theorem sum_zw {α β : Type} (E : List α) (A : α → ℝ) (φ : α → β → ℝ) (l : List β) (x : List ℤ) :
    (E.map fun e => A e * (List.zipWith (fun o (c : ℤ) => (c : ℝ) * φ e o) l x).sum).sum
      = (List.zipWith (fun o (c : ℤ) => (c : ℝ) * (E.map fun e => A e * φ e o).sum) l x).sum := by
  induction l generalizing x with
  | nil => simp
  | cons b l ih => cases x with
    | nil => simp
    | cons c x =>
      simp only [List.zipWith_cons_cons, List.sum_cons, ← ih]
      induction E with
      | nil => simp
      | cons e E ihE =>
        simp only [List.map_cons, List.sum_cons]
        have h2 : (E.map fun e => A e * (c * φ e b + (List.zipWith (fun o (c : ℤ) => (c : ℝ) * φ e o) l x).sum)).sum
          = c * (E.map fun e => A e * φ e b).sum + (E.map fun e => A e * (List.zipWith (fun o (c : ℤ) => (c : ℝ) * φ e o) l x).sum).sum := by
          clear ihE ih
          induction E with
          | nil => simp
          | cons e E ihE => simp only [List.map_cons, List.sum_cons, ihE]; ring
        rw [h2]; ring

/-! ### One row of a family -/
/-- Hypotheses on the level data of a block: tables of overlaps of the raised states, and the weights. -/
structure LevOK (b : Lev) (K : ℕ) (t t' : Ov) : Prop where
  s : b.s = 1 ∨ b.s = 2 ∨ b.s = 3
  U : ∀ k ≤ K, TabOK b.s (b.D + k) (nth [] b.U k) (up^[k] t)
  V : ∀ k ≤ K, TabOK b.s (b.D + k) (nth [] b.V k) (up^[k] t')
  w : b.wts = wtsL (b.s + 3) K
  dt : Deg b.D t
  dt' : Deg b.D t'

theorem wts_nth (n K k : ℕ) : nth 0 (wtsL n K) k = if k ≤ K then Wt n K k else 0 := by
  rw [nth_eq, wtsL]
  split_ifs with h
  · rw [getD_mapr _ _ _ _ (by omega)]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

structure GrpOK (g : Grp) : Prop where
  sum : ∀ o ∈ g.ops, o.1.sum ≤ g.m0
  len : ∀ o ∈ g.ops, o.1.length = (nth [] (g.ops.map Prod.fst) 0).length
  e : ∀ o ∈ g.ops, o.2 ≤ 40

theorem skel_eq (s : ℕ) (g h : Grp) : skel s g h = skel0 s g h := by
  rw [skel]
  cases h1 : Nat.ble (nth [] (g.ops.map Prod.fst) 0).length s with
  | false =>
    rw [cond_false, skel0, List.filter_eq_nil_iff.mpr, List.map_nil]
    intro a _ ha
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    have h3 : Nat.ble (nth [] (g.ops.map Prod.fst) 0).length s = true := Nat.ble_eq.mpr (by omega)
    rw [h1] at h3; exact absurd h3 (by simp)
  | true =>
    cases h2 : Nat.ble (nth [] (h.ops.map Prod.fst) 0).length s with
    | false =>
      rw [cond_true, cond_false, skel0, List.filter_eq_nil_iff.mpr, List.map_nil]
      intro a _ ha
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      have h3 : Nat.ble (nth [] (h.ops.map Prod.fst) 0).length s = true := Nat.ble_eq.mpr (by omega)
      rw [h2] at h3; exact absurd h3 (by simp)
    | true => rfl

theorem key {b : Lev} {K : ℕ} {t t' : Ov} (H : LevOK b K t t') {g h : Grp} (hg : GrpOK g) (hh' : GrpOK h)
    {o o' : List ℕ × ℕ} (ho : o ∈ g.ops) (ho' : o' ∈ h.ops) :
    (((skel b.s g h).filter fun t => Nat.ble b.D t.2.2.2).map fun q =>
      (((q.1 * nth 0 b.wts (q.2.2.2 - b.D) : ℕ) : ℝ) * 2 ^ o.2 * (look (nth [] b.U (q.2.2.2 - b.D)) (o.1 ++ q.2.1) : ℝ))
        * (2 ^ o'.2 * (look (nth [] b.V (q.2.2.2 - b.D)) (o'.1 ++ q.2.2.1) : ℝ))).sum
      = ∑ k ∈ range (K + 1), (Wt (b.s + 3) K k : ℝ) * hh b.s (up^[k] t) (up^[k] t') (g.term o) (h.term o') := by
  simp only [hh, ← List.sum_map_mul_left]
  rw [sum_swap, sum_filter, skel_eq, skel0, List.map_map, sum_filter]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  obtain ⟨c, x, y⟩ := q
  have e1 := hg.sum o ho
  have e2 := hh'.sum o' ho'
  simp only [Function.comp, ← hg.len o ho, ← hh'.len o' ho', Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
  show _ = ∑ k ∈ range (K + 1), (Wt (b.s + 3) K k : ℝ) * (if x.length + o.1.length = b.s ∧ y.length + o'.1.length = b.s then
    (c : ℝ) * 2 ^ o.2 * 2 ^ o'.2 * up^[k] t (g.m0 - o.1.sum) (o.1 ++ x) * up^[k] t' (h.m0 - o'.1.sum) (o'.1 ++ y) else 0)
  by_cases hl : x.length + o.1.length = b.s ∧ y.length + o'.1.length = b.s
  swap
  · rw [if_neg (by tauto)]; simp only [if_neg hl, mul_zero, sum_const_zero]
  simp only [if_pos hl, H.w, wts_nth]
  have hA : (o.1 ++ x).length = b.s := by simp; omega
  have hB : (o'.1 ++ y).length = b.s := by simp; omega
  have sA : (o.1 ++ x).sum = o.1.sum + x.sum := by simp
  have sB : (o'.1 ++ y).sum = o'.1.sum + y.sum := by simp
  have van : ∀ k, (g.m0 + x.sum ≠ b.D + k ∨ h.m0 + y.sum ≠ b.D + k) →
      up^[k] t (g.m0 - o.1.sum) (o.1 ++ x) * up^[k] t' (h.m0 - o'.1.sum) (o'.1 ++ y) = 0 := by
    rintro k (hk | hk)
    · rw [H.dt.iter k _ _ (by omega), zero_mul]
    · rw [H.dt'.iter k _ _ (by omega), mul_zero]
  have van' : ∀ k, (g.m0 + x.sum ≠ b.D + k ∨ h.m0 + y.sum ≠ b.D + k) → (Wt (b.s + 3) K k : ℝ) *
      ((c : ℝ) * 2 ^ o.2 * 2 ^ o'.2 * up^[k] t (g.m0 - o.1.sum) (o.1 ++ x) * up^[k] t' (h.m0 - o'.1.sum) (o'.1 ++ y)) = 0 := by
    intro k hk
    have := van k hk
    calc _ = (Wt (b.s + 3) K k : ℝ) * ((c : ℝ) * 2 ^ o.2 * 2 ^ o'.2) *
        (up^[k] t (g.m0 - o.1.sum) (o.1 ++ x) * up^[k] t' (h.m0 - o'.1.sum) (o'.1 ++ y)) := by ring
      _ = 0 := by rw [this, mul_zero]
  by_cases hM : g.m0 + x.sum = h.m0 + y.sum
  swap
  · rw [if_neg (by tauto), sum_eq_zero fun k _ => van' k (by omega)]
  rw [if_pos ⟨by omega, hM⟩]
  by_cases hD : b.D ≤ g.m0 + x.sum
  swap
  · rw [if_neg hD, sum_eq_zero fun k _ => van' k (by omega)]
  rw [if_pos hD]
  by_cases hK : g.m0 + x.sum - b.D ≤ K
  · rw [if_pos hK, sum_eq_single (g.m0 + x.sum - b.D) (fun k _ hk => van' k (by omega)) (fun hk => absurd (mem_range.mpr (by omega)) hk),
      H.U _ hK _ hA (by omega), H.V _ hK _ hB (by omega),
      show b.D + (g.m0 + x.sum - b.D) - (o.1 ++ x).sum = g.m0 - o.1.sum by omega,
      show b.D + (g.m0 + x.sum - b.D) - (o'.1 ++ y).sum = h.m0 - o'.1.sum by omega]
    push_cast; ring
  · rw [if_neg hK, sum_eq_zero fun k hk => van' k (by have := mem_range.mp hk; omega)]
    simp

/-- The form collected over the levels, for two terms. -/
def Phi (s K : ℕ) (t t' : Ov) (a b : Term) : ℝ := ∑ k ∈ range (K + 1), (Wt (s + 3) K k : ℝ) * hh s (up^[k] t) (up^[k] t') a b

theorem rowV_eq {b : Lev} {K : ℕ} {t t' : Ov} (H : LevOK b K t t') {f : Fam} (hf : ∀ g ∈ f.grps, GrpOK g) {g : Grp} (hg : g ∈ f.grps)
    {o : List ℕ × ℕ} (ho : o ∈ g.ops) (x : List ℤ) :
    (rowV (plan b (f.grps.map fun h => (h, skel b.s g h))) (cut f.lens x) o : ℝ)
      = zr f.prs x fun q => Phi b.s K t t' (g.term o) (q.1.term q.2) := by
  have hl : f.lens = f.grps.map fun h => ((h.ops.map fun o => (h, o)) : List (Grp × (List ℕ × ℕ))).length := by simp [Fam.lens]
  rw [rowV, zsum_eq, zw_cast, plan, List.map_map, zw_mapl, zr, Fam.prs, hl, ← zw_cut]
  refine congrArg List.sum (zw_congr _ _ fun h hh1 seg => ?_)
  simp only [Function.comp, lsum_eq, List.map_map, sum_cast, imul_eq, dotP_eq]
  rw [zw_mapl]
  rw [zw_congr (G := fun o' (c : ℤ) => (c : ℝ) * (((skel b.s g h).filter fun t => Nat.ble b.D t.2.2.2).map fun q =>
      (((q.1 * nth 0 b.wts (q.2.2.2 - b.D) : ℕ) : ℝ) * 2 ^ o.2 * (look (nth [] b.U (q.2.2.2 - b.D)) (o.1 ++ q.2.1) : ℝ))
        * (2 ^ o'.2 * (look (nth [] b.V (q.2.2.2 - b.D)) (o'.1 ++ q.2.2.1) : ℝ))).sum) h.ops seg
      fun o' ho' c => by rw [key H (hf g hg) (hf h hh1) ho ho', Phi]]
  rw [← sum_zw]
  refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
  simp only [ent1, imul_eq, Nat.pow_eq]
  have e : ∀ (l : List (List ℕ × ℕ)) (sg : List ℤ) (ψ : List ℕ × ℕ → ℤ),
      (((List.zipWith (· * ·) sg (l.map fun o => Int.ofNat (2 ^ o.2) * ψ o)).sum : ℤ) : ℝ)
        = (List.zipWith (fun o (c : ℤ) => (c : ℝ) * (2 ^ o.2 * (ψ o : ℝ))) l sg).sum := by
    intro l sg ψ
    induction l generalizing sg with
    | nil => cases sg <;> simp
    | cons a l ih => cases sg with
      | nil => simp
      | cons c sg =>
        rw [List.map_cons, List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons, Int.cast_add, ih,
          Int.ofNat_eq_natCast]
        push_cast; ring
  rw [Nat.cast_zero, sub_self, zero_add, Int.cast_mul, e]
  simp only [Int.ofNat_eq_natCast]
  push_cast; ring

/-! ### The Gram matrix -/
theorem digs_len (B o m N : ℕ) : (digs B o m N).length = m := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih => simp [digs, ih]
theorem digs_abs {B o : ℕ} (hB : B = 2 * o) (ho : 0 < o) (m N : ℕ) : ∀ a ∈ digs B o m N, |a| ≤ (o : ℤ) := by
  induction m generalizing N with
  | zero => simp [digs]
  | succ m ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · rw [Int.subNatNat_eq_coe, abs_le]
      have : N.mod B < 2 * o := hB ▸ Nat.mod_lt _ (by omega)
      constructor <;> omega
    · exact ih _ a h
theorem getD_abs {l : List ℤ} {o : ℤ} (ho : 0 ≤ o) (h : ∀ a ∈ l, |a| ≤ o) (i : ℕ) : |l.getD i 0| ≤ o := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simpa

theorem pk_cons (B : ℕ) (a : ℤ) (l : List ℤ) : pk B (a :: l) = a + B * pk B l := by
  show iadd a (imul (Int.ofNat B) (pk B l)) = _
  rw [iadd_eq, imul_eq]; rfl
theorem pk_lin {α : Type} (B : ℕ) (a : ℤ) (l : List α) (f g : α → ℤ) :
    pk B (l.map f) + a * pk B (l.map g) = pk B (l.map fun x => f x + a * g x) := by
  induction l with
  | nil => simp [pk]
  | cons x l ih => simp only [List.map_cons, pk_cons, ← ih]; ring
theorem list_map_getD (r : List ℤ) : (List.range r.length).map (fun i => r.getD i 0) = r := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]
theorem gacc_eq (B m : ℕ) (R : List (List ℤ)) (hR : ∀ r ∈ R, r.length = m) (c : ℕ → ℕ → ℤ) :
    gacc B R ((List.range m).map fun i => pk B ((List.range m).map (c i)))
      = (List.range m).map fun i => pk B ((List.range m).map fun j => c i j + (R.map fun r => r.getD i 0 * r.getD j 0).sum) := by
  induction R generalizing c with
  | nil => simp [gacc]
  | cons r R ih =>
    have hr := hR r (by simp)
    have e : List.zipWith (fun a d => iadd a (imul d (pk B r))) ((List.range m).map fun i => pk B ((List.range m).map (c i))) r
        = (List.range m).map fun i => pk B ((List.range m).map fun j => c i j + r.getD i 0 * r.getD j 0) := by
      have h1 := list_map_getD r
      rw [hr] at h1
      calc _ = List.zipWith (fun a d => iadd a (imul d (pk B r))) ((List.range m).map fun i => pk B ((List.range m).map (c i)))
            ((List.range m).map fun i => r.getD i 0) := by rw [h1]
        _ = _ := by
          rw [List.zipWith_map, List.zipWith_self]
          refine List.map_congr_left fun i _ => ?_
          rw [iadd_eq, imul_eq, ← pk_lin, h1]
    rw [gacc, e, ih (fun r' h => hR r' (by simp [h]))]
    refine List.map_congr_left fun i _ => ?_
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [List.map_cons, List.sum_cons]; ring

/-- The number with digits `x_i + o`. -/
def PN (B o : ℕ) : List ℤ → ℕ
  | [] => 0
  | a :: x => (a + o).toNat + B * PN B o x
theorem pk_PN (B o : ℕ) (x : List ℤ) (h : ∀ a ∈ x, 0 ≤ a + o) : pk B x + o * rep B x.length = PN B o x := by
  induction x with
  | nil => simp [pk, rep, PN]
  | cons a x ih =>
    have h1 := ih fun b hb => h b (by simp [hb])
    rw [pk_cons, PN, List.length_cons, rep]
    push_cast
    rw [← h1, Int.toNat_of_nonneg (h a (by simp))]; ring
theorem PN_digs {B o : ℕ} (hB : 0 < B) (x : List ℤ) (h : ∀ a ∈ x, 0 ≤ a + o ∧ a + o < B) (l : ℕ) (hl : l ≤ x.length) :
    digs B o l (PN B o x) = x.take l ∧ PN B o x / B ^ l = PN B o (x.drop l) := by
  induction l generalizing x with
  | zero => simp [digs]
  | succ l ih => cases x with
    | nil => simp at hl
    | cons a x =>
      obtain ⟨h1, h2⟩ := h a (by simp)
      have h3 : (a + o).toNat < B := by omega
      have m1 : (PN B o (a :: x)).mod B = (a + o).toNat := by
        show ((a + o).toNat + B * PN B o x) % B = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      have m2 : (PN B o (a :: x)).div B = PN B o x := by
        show ((a + o).toNat + B * PN B o x) / B = _
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h3, zero_add]
      have i1 := ih x (fun b hb => h b (by simp [hb])) (by simpa using hl)
      refine ⟨?_, ?_⟩
      · rw [digs, m1, m2, i1.1, Int.subNatNat_eq_coe, Int.toNat_of_nonneg h1]; simp
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : PN B o (a :: x) / B = PN B o x := m2
        rw [this, i1.2, List.drop_succ_cons]
theorem segs_PN {B o : ℕ} (hB : 0 < B) (ls : List ℕ) (x : List ℤ) (h : ∀ a ∈ x, 0 ≤ a + o ∧ a + o < B) (hl : ls.sum ≤ x.length) :
    segs B o ls (PN B o x) = cut ls x := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.sum_cons] at hl
    obtain ⟨h1, h2⟩ := PN_digs hB x h l (by omega)
    have h3 : Nat.div (PN B o x) (Nat.pow B l) = PN B o (x.drop l) := h2
    rw [segs, cut, h1, h3, ih _ (fun a ha => h a (List.mem_of_mem_drop ha)) (by rw [List.length_drop]; omega)]

/-- Entry `(i,j)` of `Rᵀ R`. -/
def Fam.gr (f : Fam) (i : ℕ) : List ℤ := (List.range f.m).map fun j => (f.R.map fun r => r.getD i 0 * r.getD j 0).sum
theorem R_mem {f : Fam} {r : List ℤ} (hr : r ∈ f.R) : r.length = f.m ∧ ∀ i, |r.getD i 0| ≤ 2 ^ 43 := by
  obtain ⟨N, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨digs_len _ _ _ _, getD_abs (by norm_num) fun a ha => ?_⟩
  have := digs_abs (B := BR) (o := oR) (by norm_num [BR, oR]) (by norm_num [oR]) _ _ a ha
  simpa [oR] using this
theorem gr_abs {f : Fam} (h : f.rows.length ≤ 511) (i j : ℕ) : |(f.R.map fun r => r.getD i 0 * r.getD j 0).sum| < 2 ^ 95 := by
  have h1 : ∀ R : List (List ℤ), (∀ r ∈ R, r ∈ f.R) → |(R.map fun r => r.getD i 0 * r.getD j 0).sum| ≤ R.length * 2 ^ 86 := by
    intro R hR
    induction R with
    | nil => simp
    | cons r R ih =>
      have h2 := ih fun r hr => hR r (by simp [hr])
      have h3 := (R_mem (hR r (by simp))).2
      have h4 : |r.getD i 0 * r.getD j 0| ≤ 2 ^ 43 * 2 ^ 43 := by
        rw [abs_mul]; exact mul_le_mul (h3 i) (h3 j) (abs_nonneg _) (by norm_num)
      rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
      refine (abs_add_le _ _).trans ?_
      linarith
  have h5 := h1 f.R fun _ h => h
  have h6 : (f.R.length : ℤ) ≤ 511 := by rw [Fam.R, List.length_map]; exact_mod_cast h
  refine lt_of_le_of_lt h5 ?_
  nlinarith

theorem cut_map {α β : Type} (φ : α → β) (ls : List ℕ) (x : List α) : cut ls (x.map φ) = (cut ls x).map (List.map φ) := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih => rw [cut, cut, ← List.map_take, ← List.map_drop, ih]; rfl

theorem G_eq {f : Fam} (h : f.rows.length ≤ 511) : f.G = cut f.lens ((List.range f.m).map fun i => cut f.lens (f.gr i)) := by
  have e0 : List.replicate f.m (0 : ℤ) = (List.range f.m).map fun i => pk BG ((List.range f.m).map ((fun _ _ => 0 : ℕ → ℕ → ℤ) i)) := by
    have : ∀ l : List ℕ, pk BG (l.map fun _ => (0 : ℤ)) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, pk_cons, ih]; simp
    simp only [this]; simp
  rw [Fam.G, e0, gacc_eq BG f.m f.R fun r hr => (R_mem hr).1, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hb : ∀ a ∈ f.gr i, 0 ≤ a + (oG : ℤ) ∧ a + (oG : ℤ) < (BG : ℤ) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    have := abs_lt.mp (gr_abs h i j)
    simp only [oG, BG]; push_cast
    constructor <;> linarith [this.1, this.2]
  have hl : (f.gr i).length = f.m := by simp [Fam.gr]
  have e1 : (fun j => (0 : ℤ) + (f.R.map fun r => r.getD i 0 * r.getD j 0).sum) = fun j => (f.R.map fun r => r.getD i 0 * r.getD j 0).sum := by
    funext j; rw [zero_add]
  have e2 := pk_PN BG oG (f.gr i) fun a ha => (hb a ha).1
  rw [hl] at e2
  have e3 : iadd (pk BG (f.gr i)) (Int.ofNat (Nat.mul oG (rep BG f.m))) = PN BG oG (f.gr i) := by
    rw [iadd_eq, ← e2, Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; ring
  simp only [Function.comp, e1]
  show segs BG oG f.lens (Int.toNat (iadd (pk BG (f.gr i)) (Int.ofNat (Nat.mul oG (rep BG f.m))))) = _
  rw [e3, Int.toNat_natCast, segs_PN (by norm_num [BG]) _ _ hb (by rw [hl]; rfl)]

/-! ### The contribution of a family -/
theorem prs_mem {f : Fam} {q : Grp × (List ℕ × ℕ)} (h : q ∈ f.prs) : q.1 ∈ f.grps ∧ q.2 ∈ q.1.ops := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
  exact ⟨hg, ho⟩
theorem prs_len (f : Fam) : f.prs.length = f.m := by simp [Fam.prs, Fam.m, Fam.lens, List.length_flatMap]
theorem wf_grp {f : Fam} (h : f.wf = true) : f.rows.length ≤ 511 ∧ ∀ g ∈ f.grps, GrpOK g := by
  simp only [Fam.wf, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, beq_iff_eq] at h
  exact ⟨h.1, fun g hg => ⟨fun o ho => (h.2 g hg o ho).1.1, fun o ho => (h.2 g hg o ho).1.2, fun o ho => (h.2 g hg o ho).2⟩⟩

theorem val_sum {f : Fam} (hw : f.wf = true) {b : Lev} {K : ℕ} {t t' : Ov} (H : LevOK b K t t') (d : Grp × (List ℕ × ℕ)) :
    (f.val b : ℝ) = ∑ i ∈ range f.m, ∑ j ∈ range f.m, ((f.gr i).getD j 0 : ℝ)
      * Phi b.s K t t' ((f.prs.getD i d).1.term (f.prs.getD i d).2) ((f.prs.getD j d).1.term (f.prs.getD j d).2) := by
  obtain ⟨h1, h2⟩ := wf_grp hw
  have hl : f.lens = f.grps.map fun h => ((h.ops.map fun o => (h, o)) : List (Grp × (List ℕ × ℕ))).length := by simp [Fam.lens]
  have hzr : ∀ (x : List ℤ), x.length = f.m → ∀ F : Grp × (List ℕ × ℕ) → ℝ,
      zr f.prs x F = ∑ j ∈ range f.m, (x.getD j 0 : ℝ) * F (f.prs.getD j d) := by
    intro x hx F
    rw [zr, zw_range _ d 0 _ _ (by rw [prs_len, hx]), prs_len]
  have hg : ∀ i, (f.gr i).length = f.m := fun i => by simp [Fam.gr]
  rw [Fam.val, zsum_eq, zw_cast, Fam.sk, zw_mapl, G_eq h1]
  simp only [zsum_eq, zw_cast]
  have := zw_cut (fun g : Grp => g.ops.map fun o => (g, o)) (fun (q : Grp × (List ℕ × ℕ)) sg =>
    (rowV (plan b (f.grps.map fun h => (h, skel b.s q.1 h))) sg q.2 : ℝ)) f.grps ((List.range f.m).map fun i => cut f.lens (f.gr i))
  rw [← hl] at this
  simp only [zw_mapl] at this
  rw [this]
  show (List.zipWith _ f.prs _).sum = _
  rw [zw_range _ d [] _ _ (by simp [prs_len]), prs_len]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hm : f.prs.getD i d ∈ f.prs := by
    rw [List.getD_eq_getElem _ _ (by rw [prs_len]; exact hi')]; exact List.getElem_mem _
  rw [getD_mapr _ _ _ _ hi', rowV_eq H h2 (prs_mem hm).1 (prs_mem hm).2, hzr _ (hg i)]

/-- **The computed number is the quadratic form**: `∑_ρ ⟨F_ρ φ_k | F_ρ ψ_k⟩` (parts with `s` spectators) summed over the
levels `k` with the weights `n^(K-k) K!/k!`. -/
theorem val_eq {f : Fam} (hw : f.wf = true) {b : Lev} {K : ℕ} {t t' : Ov} (H : LevOK b K t t') : (f.val b : ℝ) = f.XX b.s K t t' := by
  let d : Grp × (List ℕ × ℕ) := (⟨[], 0, []⟩, ([], 0))
  have hzr : ∀ (x : List ℤ), x.length = f.m → ∀ F : Grp × (List ℕ × ℕ) → ℝ,
      zr f.prs x F = ∑ j ∈ range f.m, (x.getD j 0 : ℝ) * F (f.prs.getD j d) := by
    intro x hx F
    rw [zr, zw_range _ d 0 _ _ (by rw [prs_len, hx]), prs_len]
  have e1 := val_sum hw H d
  have e2 : f.XX b.s K t t' = (f.R.map fun r => ∑ i ∈ range f.m, ∑ j ∈ range f.m, ((r.getD i 0 : ℝ) * (r.getD j 0 : ℝ))
      * Phi b.s K t t' ((f.prs.getD i d).1.term (f.prs.getD i d).2) ((f.prs.getD j d).1.term (f.prs.getD j d).2)).sum := by
    simp only [Fam.XX, Fam.X, ← List.sum_map_mul_left]
    rw [sum_swap]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have hr' := (R_mem hr).1
    have hz : ∀ F : Term → ℝ, zr f.terms r F = ∑ j ∈ range f.m, (r.getD j 0 : ℝ) * F ((f.prs.getD j d).1.term (f.prs.getD j d).2) := by
      intro F
      rw [← hzr r hr' fun q => F (q.1.term q.2), zr, zr, Fam.terms, zw_mapl]
    simp only [hz, Phi, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have e3 : ∀ (R : List (List ℤ)) (Ψ : ℕ → ℕ → ℝ), (R.map fun r => ∑ i ∈ range f.m, ∑ j ∈ range f.m, ((r.getD i 0 : ℝ) * (r.getD j 0 : ℝ)) * Ψ i j).sum
      = ∑ i ∈ range f.m, ∑ j ∈ range f.m, (((R.map fun r => r.getD i 0 * r.getD j 0).sum : ℤ) : ℝ) * Ψ i j := by
    intro R Ψ
    induction R with
    | nil => simp
    | cons r R ih =>
      rw [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [List.map_cons, List.sum_cons]; push_cast; ring
  rw [e1, e2, e3 f.R fun i j => Phi b.s K t t' ((f.prs.getD i d).1.term (f.prs.getD i d).2) ((f.prs.getD j d).1.term (f.prs.getD j d).2)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [Fam.gr, getD_mapr _ _ _ _ (mem_range.mp hj)]

end Cert
end MooreReadGap
