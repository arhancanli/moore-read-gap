/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREntry4
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! The meaning of the checks: the form `Fam.X` is the matrix element of the `n`-body part of `∑_ρ F_ρ† F_ρ` between `n`-particle
states of the plane, and `up` is the action of the raising operator on overlaps. -/

namespace MooreReadGap
namespace Cert
open Finset

section Wick
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Bosons with `[a_i, a†_j] = i! δ_ij` (`a_m = √(m!) c_m`). -/
structure Heis (a c : ℕ → A) : Prop where
  ac : ∀ i j, a i * c j = c j * a i + (if i = j then (i.factorial : ℝ) else 0) • 1
  aa : ∀ i j, a i * a j = a j * a i
def wd (x : ℕ → A) (l : List ℕ) : A := (l.map x).prod
variable {a c : ℕ → A}
theorem wd_cons (x : ℕ → A) (i : ℕ) (l : List ℕ) : wd x (i :: l) = x i * wd x l := by simp [wd]
theorem wd_app (x : ℕ → A) (l l' : List ℕ) : wd x (l ++ l') = wd x l * wd x l' := by simp [wd]
theorem Heis.comm_wd (h : Heis a c) (i : ℕ) (l : List ℕ) : wd a l * a i = a i * wd a l := by
  induction l with
  | nil => simp [wd]
  | cons j l ih => rw [wd_cons, mul_assoc, ih, ← mul_assoc, h.aa j i, mul_assoc]
theorem Heis.wd_comm (h : Heis a c) (l l' : List ℕ) : wd a l * wd a l' = wd a l' * wd a l := by
  induction l with
  | nil => simp [wd]
  | cons j l ih => rw [wd_cons, mul_assoc, ih, ← mul_assoc, ← h.comm_wd, mul_assoc]

theorem Heis.contr (h : Heis a c) (i : ℕ) (x : List ℕ) :
    a i * wd c x = wd c x * a i + (i.factorial : ℝ) • ((Cert.contr i x).map (wd c)).sum := by
  induction x with
  | nil => simp [wd, Cert.contr]
  | cons b x ih =>
    have e : ∀ l : List (List ℕ), ((l.map (b :: ·)).map (wd c)).sum = c b * (l.map (wd c)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih => simp only [List.map_cons, List.sum_cons, ih, wd_cons, mul_add]
    rw [wd_cons, ← mul_assoc, h.ac, add_mul, mul_assoc, ih, Cert.contr, List.map_append, List.sum_append, e, mul_add, mul_smul_comm, smul_add,
      ← mul_assoc]
    by_cases hb : i = b
    · subst hb; simp only [if_true, beq_self_eq_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, smul_mul_assoc, one_mul]
      abel
    · simp only [if_neg hb, beq_iff_eq, List.map_nil, List.sum_nil, zero_smul, zero_mul, smul_zero, zero_add, add_zero]

/-- **Wick's rule for lists**: `a_I a†_{I'} = ∑ c a†_x a_y`, the sum over `mat I I'`. -/
theorem Heis.wick (h : Heis a c) (I I' : List ℕ) :
    wd a I * wd c I' = ((mat I I').map fun q => (q.1 : ℝ) • (wd c q.2.1 * wd a q.2.2)).sum := by
  induction I with
  | nil => simp [mat, wd]
  | cons i I ih =>
    rw [wd_cons, mul_assoc, ih, mat]
    generalize mat I I' = L
    induction L with
    | nil => simp
    | cons q L ihL =>
      have e : ((((Cert.contr i q.2.1).map fun x => (q.1 * i.factorial, x, q.2.2)).map fun q => (q.1 : ℝ) • (wd c q.2.1 * wd a q.2.2)).sum : A)
          = (q.1 : ℝ) • ((i.factorial : ℝ) • ((Cert.contr i q.2.1).map (wd c)).sum * wd a q.2.2) := by
        generalize Cert.contr i q.2.1 = l
        induction l with
        | nil => simp
        | cons y l ih =>
          simp only [List.map_cons, List.sum_cons, ih, smul_add, add_mul, smul_mul_assoc, smul_smul, Nat.cast_mul]
      rw [List.map_cons, List.sum_cons, mul_add, ihL, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, e]
      congr 1
      rw [mul_smul_comm, ← mul_assoc, h.contr, add_mul, smul_add, wd_cons, mul_assoc]

/-- `∑ x_i y_i` in the algebra. -/
def zs {α : Type} (l : List α) (x : List ℤ) (F : α → A) : A := (List.zipWith (fun a (r : ℤ) => (r : ℝ) • F a) l x).sum
theorem mul_zs {α : Type} (l : List α) (x : List ℤ) (F : α → A) (y : A) : y * zs l x F = zs l x fun a => y * F a := by
  induction l generalizing x with
  | nil => simp [zs]
  | cons b l ih => cases x with
    | nil => simp [zs]
    | cons r x => have := ih x; simp only [zs] at this ⊢; simp only [List.zipWith_cons_cons, List.sum_cons, mul_add, this, mul_smul_comm]
theorem zs_mul {α : Type} (l : List α) (x : List ℤ) (F : α → A) (y : A) : zs l x F * y = zs l x fun a => F a * y := by
  induction l generalizing x with
  | nil => simp [zs]
  | cons b l ih => cases x with
    | nil => simp [zs]
    | cons r x => have := ih x; simp only [zs] at this ⊢; simp only [List.zipWith_cons_cons, List.sum_cons, add_mul, this, smul_mul_assoc]

/-- `F_ρ = ∑ r 2^e a†_I a_J T_p` (integer scaling). -/
def Fop (a c T : ℕ → A) (l : List Term) (r : List ℤ) : A := zs l r fun q => (2 ^ q.e : ℝ) • (wd c q.I * wd a q.J * T q.p)
/-- `F_ρ† = ∑ r 2^e T_p† a†_J a_I`. -/
def Fdg (a c T' : ℕ → A) (l : List Term) (r : List ℤ) : A := zs l r fun q => (2 ^ q.e : ℝ) • (T' q.p * wd c q.J * wd a q.I)
/-- Normal-ordered product of two terms, all numbers of spectators. -/
def Nop (a c T T' : ℕ → A) (q q' : Term) : A := ((mat q.I q'.I).map fun m => ((m.1 : ℝ) * 2 ^ q.e * 2 ^ q'.e) •
  (T' q.p * wd c (q.J ++ m.2.1) * wd a (q'.J ++ m.2.2) * T q'.p)).sum

/-- **Normal ordering of the squares**: `F_ρ† F_ρ = ∑_{i,j} r_i r_j ∑_matchings T† a†_{J x} a_{J' y} T`. -/
theorem Fdg_mul_Fop (h : Heis a c) (T T' : ℕ → A) (l : List Term) (r : List ℤ) :
    Fdg a c T' l r * Fop a c T l r = zs l r fun q => zs l r fun q' => Nop a c T T' q q' := by
  rw [Fdg, Fop, zs_mul]
  congr 1; funext q
  rw [mul_zs]
  congr 1; funext q'
  have e1 : (2 ^ q.e : ℝ) • (T' q.p * wd c q.J * wd a q.I) * (2 ^ q'.e : ℝ) • (wd c q'.I * wd a q'.J * T q'.p)
      = ((2 : ℝ) ^ q.e * 2 ^ q'.e) • (T' q.p * wd c q.J * (wd a q.I * wd c q'.I) * (wd a q'.J * T q'.p)) := by
    rw [smul_mul_smul_comm]; congr 1; simp only [mul_assoc]
  rw [e1, h.wick, Nop]
  generalize mat q.I q'.I = L
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, add_mul, smul_add, ih]
    congr 1
    rw [wd_app, wd_app, h.wd_comm q'.J m.2.2, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    · ring
    · simp only [mul_assoc]
end Wick

/-! ### Matrix elements -/
section Elements
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An inner product for which `a†_i` is adjoint to `a_i` and `T_p†` to `T_p`. -/
structure Adj (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a c T T' : ℕ → Module.End ℝ V) : Prop where
  c : ∀ i x y, ip x (c i y) = ip (a i x) y
  T : ∀ p x y, ip x (T' p y) = ip (T p x) y
/-- `ψ` has `s + 3` particles and overlaps `t`: removing `s + 3` particles leaves a multiple of the vacuum. -/
def HasOv (a T : ℕ → Module.End ℝ V) (vac : V) (s : ℕ) (ψ : V) (t : Ov) : Prop :=
  ∀ p L, L.length = s → wd a L (T p ψ) = t p L • vac
/-- The part with `s` spectators of `Nop`, i.e. its `(s+3)`-body part. -/
noncomputable def Nops (a c T T' : ℕ → Module.End ℝ V) (s : ℕ) (q q' : Term) : Module.End ℝ V := ((mat q.I q'.I).map fun m =>
  if m.2.1.length + q.J.length = s ∧ m.2.2.length + q'.J.length = s then ((m.1 : ℝ) * 2 ^ q.e * 2 ^ q'.e) •
    (T' q.p * wd c (q.J ++ m.2.1) * wd a (q'.J ++ m.2.2) * T q'.p) else 0).sum

theorem ip_wd {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a c T T' : ℕ → Module.End ℝ V} (h : Heis a c) (H : Adj ip a c T T') (L : List ℕ) (x y : V) :
    ip x (wd c L y) = ip (wd a L x) y := by
  induction L generalizing x with
  | nil => simp [wd]
  | cons i L ih =>
    rw [wd_cons, Module.End.mul_apply, H.c, ih, ← Module.End.mul_apply, h.comm_wd, wd_cons]

theorem Nops_ip {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a c T T' : ℕ → Module.End ℝ V} (h : Heis a c) (H : Adj ip a c T T') {vac : V}
    (hv : ip vac vac = 1) {s : ℕ} {φ ψ : V} {t t' : Ov} (h1 : HasOv a T vac s φ t) (h2 : HasOv a T vac s ψ t') (q q' : Term) :
    ip φ (Nops a c T T' s q q' ψ) = hh s t t' q q' := by
  rw [Nops, hh]
  generalize mat q.I q'.I = L
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih]
    congr 1
    split_ifs with hm
    · rw [LinearMap.smul_apply, map_smul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, H.T, ip_wd h H,
        h1 _ _ (by simp; omega), h2 _ _ (by simp; omega)]
      simp only [map_smul, LinearMap.smul_apply, hv, smul_eq_mul]; ring
    · simp

/-- **`Fam.X` is a matrix element**: `X_n(φ,ψ) = ⟨φ | (n-body part of ∑_ρ F_ρ† F_ρ) ψ⟩` for states with `n = s + 3` particles. -/
theorem X_eq_ip {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {a c T T' : ℕ → Module.End ℝ V} (h : Heis a c) (H : Adj ip a c T T') {vac : V}
    (hv : ip vac vac = 1) {s : ℕ} {φ ψ : V} {t t' : Ov} (h1 : HasOv a T vac s φ t) (h2 : HasOv a T vac s ψ t') (f : Fam) :
    ip φ ((f.R.map fun r => zs f.terms r fun q => zs f.terms r fun q' => Nops a c T T' s q q').sum ψ) = f.X s t t' := by
  have e : ∀ (l : List Term) (r : List ℤ) (F : Term → Module.End ℝ V) (G : Term → ℝ), (∀ q, ip φ (F q ψ) = G q) →
      ip φ (zs l r F ψ) = zr l r G := by
    intro l r F G hF
    induction l generalizing r with
    | nil => simp [zs, zr]
    | cons b l ih => cases r with
      | nil => simp [zs, zr]
      | cons x r =>
        have := ih r
        simp only [zs, zr] at this ⊢
        simp only [List.zipWith_cons_cons, List.sum_cons, LinearMap.add_apply, map_add, this, LinearMap.smul_apply, map_smul, hF, smul_eq_mul]
  rw [Fam.X]
  generalize f.R = R
  induction R with
  | nil => simp
  | cons r R ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, map_add, ih]
    congr 1
    exact e _ _ _ _ fun q => e _ _ _ _ fun q' => Nops_ip h H hv h1 h2 q q'

/-- **`up` is the raising operator**: if `[a_i, Z] = i a_{i-1}`, `[T_p, Z] = 3p T_{p-1}` and `Z ψ'` never has a vacuum part, the
overlaps `ε(a_L T_p ψ)` of `Z ψ` are `up` of those of `ψ`. -/
theorem up_eq {a T : ℕ → Module.End ℝ V} {Z : Module.End ℝ V} {ε : V →ₗ[ℝ] ℝ} (ha : ∀ i, a i * Z = Z * a i + (i : ℝ) • a (i - 1))
    (hT : ∀ p, T p * Z = Z * T p + (3 * p : ℝ) • T (p - 1)) (hε : ∀ x, ε (Z x) = 0) (ψ : V) :
    (fun p L => ε (wd a L (T p (Z ψ)))) = up fun p L => ε (wd a L (T p ψ)) := by
  have hw : ∀ (L : List ℕ) (W : Module.End ℝ V) (x : V), ε (W (wd a L (Z x))) = ε (W (Z (wd a L x))) + decS (fun B => ε (W (wd a B x))) L := by
    intro L
    induction L with
    | nil => intro W x; simp [wd, decS]
    | cons i L ih =>
      intro W x
      have h1 := ih (W * a i) x
      simp only [Module.End.mul_apply] at h1
      have h2 : a i (Z (wd a L x)) = Z (a i (wd a L x)) + (i : ℝ) • a (i - 1) (wd a L x) := by
        have := LinearMap.congr_fun (ha i) (wd a L x)
        simpa using this
      simp only [wd_cons, Module.End.mul_apply, decS, h1, h2, map_add, map_smul, smul_eq_mul]; ring
  funext p L
  have h3 : T p (Z ψ) = Z (T p ψ) + (3 * p : ℝ) • T (p - 1) ψ := by
    have := LinearMap.congr_fun (hT p) ψ
    simpa using this
  have h4 := hw L 1 (T p ψ)
  simp only [Module.End.one_apply, hε, zero_add] at h4
  rw [up, h3, map_add, map_add, h4, map_smul, map_smul, smul_eq_mul]; ring
end Elements

end Cert
end MooreReadGap
