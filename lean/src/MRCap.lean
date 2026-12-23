/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MRLoc
import MRF1

/-! The average of the `n`-body part `X_n` of the squares (`Bob.avg`), the degree cut-off as a check on the groups of a
family (`capOK`), and the three-body part `X_3`, whose average is `η · h` (`eta_avg`). -/

namespace MooreReadGap
namespace Cert
open Finset MvPolynomial Filter Topology

/-! ### `n`-body operators of bounded degree -/
/-- `Y` is an `n`-body operator with all few-body states of degree at most `cap`. -/
def Bob (n cap : ℕ) (Y : Module.End ℝ Pl) : Prop := ∃ l : List (ℝ × ℕ × Pl × Pl),
  (∀ a ∈ l, a.2.1 ≤ cap ∧ a.2.2.1.IsHomogeneous n ∧ a.2.2.2.IsHomogeneous n ∧ WtP a.2.2.1 a.2.1 ∧ WtP a.2.2.2 a.2.1) ∧
  ∀ y e, WtP y e → ipP y (Y y) = (l.map fun a => a.1 * ipP (ctr a.2.2.1 y) (ctr a.2.2.2 y)).sum
namespace Bob
variable {n cap : ℕ} {Y Y' : Module.End ℝ Pl}
theorem zero (n cap : ℕ) : Bob n cap 0 := ⟨[], by simp, by simp⟩
theorem add (h : Bob n cap Y) (h' : Bob n cap Y') : Bob n cap (Y + Y') := by
  obtain ⟨l, h1, h2⟩ := h; obtain ⟨l', h1', h2'⟩ := h'
  exact ⟨l ++ l', fun a ha => (List.mem_append.1 ha).elim (h1 a) (h1' a), fun y e hy => by
    rw [LinearMap.add_apply, map_add, h2 y e hy, h2' y e hy, List.map_append, List.sum_append]⟩
theorem smul (h : Bob n cap Y) (r : ℝ) : Bob n cap (r • Y) := by
  obtain ⟨l, h1, h2⟩ := h
  refine ⟨l.map fun a => (r * a.1, a.2), fun a ha => ?_, fun y e hy => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact h1 b hb
  · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, h2 y e hy, ← List.sum_map_mul_left, List.map_map]
    congr 1; exact List.map_congr_left fun a _ => by simp [mul_assoc]
theorem lsum {α : Type} (l : List α) {F : α → Module.End ℝ Pl} (h : ∀ a ∈ l, Bob n cap (F a)) : Bob n cap (l.map F).sum := by
  induction l with
  | nil => simpa using zero n cap
  | cons a l ih => rw [List.map_cons, List.sum_cons]; exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))
theorem zs {α : Type} (l : List α) (x : List ℤ) {F : α → Module.End ℝ Pl} (h : ∀ a ∈ l, Bob n cap (F a)) : Bob n cap (Cert.zs l x F) := by
  induction l generalizing x with
  | nil => simpa [Cert.zs] using zero n cap
  | cons a l ih => cases x with
    | nil => simpa [Cert.zs] using zero n cap
    | cons c x =>
      have h1 := ih x fun b hb => h b (by simp [hb])
      simp only [Cert.zs] at h1 ⊢
      rw [List.zipWith_cons_cons, List.sum_cons]
      exact ((h a (by simp)).smul _).add h1

/-- **The average of an `n`-body operator**: only the few-body states `Z^k φ_β` of degree at most `cap` occur. -/
theorem avg {N M : ℕ} {ψ : Pl} {S : Finset (ℕ × (ℕ →₀ ℕ))} {φ : ℕ × (ℕ →₀ ℕ) → Pl} {D : ℕ × (ℕ →₀ ℕ) → ℕ} (hf : Few N n M ψ S φ D) (hM : WtP ψ M)
    (h : Bob n cap Y) : HasSum (fun m => wm N m * ipP ((ZP ^ m) ψ) (Y ((ZP ^ m) ψ)))
      ((N : ℝ) / n * ∑ β ∈ S, ∑ k ∈ range (cap + 1 - D β), wm n k * ipP ((ZP ^ k) (φ β)) (Y ((ZP ^ k) (φ β)))) := by
  obtain ⟨l, h1, h2⟩ := h
  have e1 : ∀ m, ipP ((ZP ^ m) ψ) (Y ((ZP ^ m) ψ)) = _ := fun m => h2 _ _ (wt_Zp hM m)
  have e2 : ∀ β ∈ S, ∀ k, ipP ((ZP ^ k) (φ β)) (Y ((ZP ^ k) (φ β))) = _ := fun β hβ k => h2 _ _ (wt_Zp (hf.st β hβ).2.1 k)
  rw [sum_congr rfl fun β hβ => sum_congr rfl fun k _ => by rw [e2 β hβ k]]
  simp only [e1]
  clear e1 e2 h2
  induction l with
  | nil => simpa using hasSum_zero
  | cons a l ih =>
    obtain ⟨c1, c2, c3, c4, c5⟩ := h1 a (by simp)
    have h3 := ((hf.sum a.2.1 _ _ c2 c3 c4 c5).mul_left a.1).add (ih fun b hb => h1 b (by simp [hb]))
    convert h3 using 1
    · funext m; simp only [List.map_cons, List.sum_cons]; ring
    · rw [mul_left_comm, ← mul_add]
      congr 1
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun β hβ => ?_
      obtain ⟨s1, s2, _, _⟩ := hf.st β hβ
      have e3 : ∀ k, ipP (ctr a.2.2.1 ((ZP ^ k) (φ β))) (ctr a.2.2.2 ((ZP ^ k) (φ β))) = ipP a.2.2.1 ((ZP ^ k) (φ β)) * ipP a.2.2.2 ((ZP ^ k) (φ β)) :=
        fun k => ctr_self_sq c2 c3 (hom_Z s1 k)
      have e4 : ∑ k ∈ range (cap + 1 - D β), wm n k * (a.1 * ipP (ctr a.2.2.1 ((ZP ^ k) (φ β))) (ctr a.2.2.2 ((ZP ^ k) (φ β)))) =
          a.1 * if D β ≤ a.2.1 then wm n (a.2.1 - D β) * (ipP a.2.2.1 ((ZP ^ (a.2.1 - D β)) (φ β)) * ipP a.2.2.2 ((ZP ^ (a.2.1 - D β)) (φ β))) else 0 := by
        have z : ∀ k, D β + k ≠ a.2.1 → ipP a.2.2.1 ((ZP ^ k) (φ β)) = 0 := fun k hk => ip_wt c4 (wt_Zp s2 k) (Ne.symm hk)
        split_ifs with hd
        · rw [sum_eq_single (a.2.1 - D β)]
          · rw [e3]; ring
          · intro k _ hk; rw [e3, z k (by omega)]; ring
          · intro hk; exact absurd (mem_range.2 (by omega)) hk
        · rw [mul_zero]; exact sum_eq_zero fun k _ => by rw [e3, z k (by omega)]; ring
      rw [← e4, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by simp only [List.map_cons, List.sum_cons]; ring
end Bob

theorem ctr_wd (L : List ℕ) (y : Pl) : ctr (wd cP L 1) y = wd aP L y := by
  induction L with
  | nil => simp [wd]
  | cons i L ih => rw [wd_cons, wd_cons, Module.End.mul_apply, Module.End.mul_apply, ← ih, show cP i (wd cP L 1) = X i * wd cP L 1 from rfl, ctr_mul, ctr_X]
theorem wd_hom (L : List ℕ) : (wd cP L (1 : Pl)).IsHomogeneous L.length ∧ WtP (wd cP L (1 : Pl)) L.sum := by
  induction L with
  | nil => exact ⟨by simpa [wd] using isHomogeneous_one ℕ ℝ, by simpa [wd] using isWeightedHomogeneous_one ℝ (fun i : ℕ => i)⟩
  | cons i L ih =>
    rw [wd_cons, Module.End.mul_apply, show cP i (wd cP L 1) = X i * wd cP L 1 from rfl, List.length_cons, List.sum_cons, add_comm L.length]
    exact ⟨(isHomogeneous_X ℝ i).mul ih.1, (wt_X i).mul ih.2⟩
/-- One normal ordered product. -/
theorem nop_ip (p p' : ℕ) (L L' : List ℕ) (y : Pl) : ipP y ((TPd p * wd cP L * wd aP L' * TP p') y) = ipP (ctr (wd cP L 1 * TPd p 1) y) (ctr (wd cP L' 1 * TPd p' 1) y) := by
  rw [ctr_mul, ctr_mul, ctr_wd, ctr_wd, lad3.c, lad3.c]
  simp only [Module.End.mul_apply]
  rw [plane_adj.T, ip_wd plane_heis plane_adj]

/-! ### The cut-off -/
noncomputable def Fam.capOK (s c : ℕ) (f : Fam) : Bool := f.grps.all fun g => f.grps.all fun h => (mat g.I h.I).all fun m =>
  !(Nat.beq (m.2.1.length + (nth [] (g.ops.map Prod.fst) 0).length) s) || (!(Nat.beq (m.2.2.length + (nth [] (h.ops.map Prod.fst) 0).length) s) ||
    (!(Nat.beq (g.m0 + m.2.1.sum) (h.m0 + m.2.2.sum)) || Nat.ble (g.m0 + m.2.1.sum) c))
theorem nop_bob {s c p p' : ℕ} {A B : List ℕ} (lA : A.length = s) (lB : B.length = s) (hc : A.sum + p = B.sum + p' → A.sum + p ≤ c) :
    Bob (s + 3) c (TPd p * wd cP A * wd aP B * TP p') := by
  have u1 := wd_hom A; have u2 := wd_hom B
  rw [lA] at u1; rw [lB] at u2
  have y1 := u1.2.mul (lad3.w p); have y2 := u2.2.mul (lad3.w p')
  by_cases hd : A.sum + p = B.sum + p'
  · refine ⟨[(1, A.sum + p, wd cP A 1 * TPd p 1, wd cP B 1 * TPd p' 1)], ?_, fun y _ _ => ?_⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      rw [← hd] at y2
      exact ⟨hc hd, u1.1.mul (lad3.h p), u2.1.mul (lad3.h p'), y1, y2⟩
    · rw [List.map_singleton, List.sum_singleton, one_mul]; exact nop_ip p p' A B y
  · refine ⟨[], fun a ha => absurd ha List.not_mem_nil, fun y e hy => ?_⟩
    rw [nop_ip, List.map_nil, List.sum_nil]
    generalize wd cP A 1 * TPd p 1 = u at y1 ⊢
    generalize wd cP B 1 * TPd p' 1 = v at y2 ⊢
    generalize A.sum + p = i at y1 hd
    generalize B.sum + p' = j at y2 hd
    rcases Nat.lt_or_ge e i with q | q
    · rw [ctr_wt0 y1 hy q, map_zero, LinearMap.zero_apply]
    rcases Nat.lt_or_ge e j with q' | q'
    · rw [ctr_wt0 y2 hy q', map_zero]
    exact ip_wt (ctr_wt (b := e - i) y1 (by rwa [Nat.add_sub_cancel' q])) (ctr_wt (b := e - j) y2 (by rwa [Nat.add_sub_cancel' q'])) (by omega)
theorem mem_terms {f : Fam} {a : Term} (ha : a ∈ f.terms) : ∃ g ∈ f.grps, ∃ o ∈ g.ops, a = ⟨g.I, o.1, g.m0 - o.1.sum, o.2⟩ := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  obtain ⟨g, hg1, hg2⟩ := List.mem_flatMap.1 hq
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hg2
  exact ⟨g, hg1, o, ho, rfl⟩
theorem wf_spec {f : Fam} (hw : f.wf = true) {g : Grp} (hg : g ∈ f.grps) {o : List ℕ × ℕ} (ho : o ∈ g.ops) :
    o.1.sum ≤ g.m0 ∧ o.1.length = (nth [] (g.ops.map Prod.fst) 0).length := by
  simp only [Fam.wf, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, beq_iff_eq] at hw
  exact (hw.2 _ hg _ ho).1
theorem cap_spec {f : Fam} {s c : ℕ} (hc : f.capOK s c = true) {g h : Grp} (hg : g ∈ f.grps) (hh : h ∈ f.grps) {m : ℕ × List ℕ × List ℕ} (hm : m ∈ mat g.I h.I)
    (h1 : m.2.1.length + (nth [] (g.ops.map Prod.fst) 0).length = s) (h2 : m.2.2.length + (nth [] (h.ops.map Prod.fst) 0).length = s)
    (h3 : g.m0 + m.2.1.sum = h.m0 + m.2.2.sum) : g.m0 + m.2.1.sum ≤ c := by
  simp only [Fam.capOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
  rcases hc _ hg _ hh _ hm with q | q | q | q
  · exact absurd h1 (Nat.ne_of_beq_eq_false q)
  · exact absurd h2 (Nat.ne_of_beq_eq_false q)
  · exact absurd h3 (Nat.ne_of_beq_eq_false q)
  · exact q
theorem Nops_bob {f : Fam} {s c : ℕ} (hw : f.wf = true) (hc : f.capOK s c = true) {a b : Term} (ha : a ∈ f.terms) (hb : b ∈ f.terms) : Bob (s + 3) c (Nops aP cP TP TPd s a b) := by
  obtain ⟨g, hg, o, ho, rfl⟩ := mem_terms ha
  obtain ⟨h, hh, o', ho', rfl⟩ := mem_terms hb
  have w1 := wf_spec hw hg ho; have w2 := wf_spec hw hh ho'
  rw [Nops]
  refine Bob.lsum _ fun m hm => ?_
  by_cases hl : m.2.1.length + o.1.length = s ∧ m.2.2.length + o'.1.length = s
  · rw [ite_eq_left hl]
    refine Bob.smul (nop_bob (by rw [List.length_append]; dsimp only; omega) (by rw [List.length_append]; dsimp only; omega) fun hd => ?_) _
    rw [List.sum_append, List.sum_append] at hd
    rw [List.sum_append]
    dsimp only at hd ⊢
    have := cap_spec hc hg hh hm (by omega) (by omega) (by omega)
    omega
  · rw [ite_eq_right hl]; exact Bob.zero _ _
theorem Xop_bob {fs : List Fam} {s c : ℕ} (hw : ∀ f ∈ fs, f.wf = true) (hc : ∀ f ∈ fs, f.capOK s c = true) : Bob (s + 3) c (Xop fs s) := by
  rw [Xop]
  exact (Bob.lsum _ fun f hf => Bob.lsum _ fun r _ => Bob.zs _ _ fun a ha => Bob.zs _ _ fun b hb => Nops_bob (hw f hf) (hc f hf) ha hb).smul _

/-! ### Positivity of the squares -/
theorem SqF_nonneg (fs : List Fam) (y : Pl) : 0 ≤ ipP y (SqF fs y) := by
  have key : ∀ (l : List (Module.End ℝ Pl)), (∀ Y ∈ l, 0 ≤ ipP y (Y y)) → 0 ≤ ipP y (l.sum y) := fun l => by
    induction l with
    | nil => intro _; simp
    | cons Y l ih => intro h; rw [List.sum_cons, LinearMap.add_apply, map_add]; exact add_nonneg (h Y (by simp)) (ih fun Z hZ => h Z (by simp [hZ]))
  rw [SqF, LinearMap.smul_apply, map_smul, smul_eq_mul]
  refine mul_nonneg (by positivity) (key _ fun Y hY => ?_)
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 hY
  refine key _ fun Y hY => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.1 hY
  rw [Module.End.mul_apply, F_adj]; exact ip_nonneg _

/-! ### The three-body part -/
/-- Matrix element of two terms on contact triples, times `6·3^p p!`. -/
def hc (a b : Term) : ℤ := ((mat a.I b.I).map fun m => if (m.2.1.length + a.J.length = 0 ∧ m.2.2.length + b.J.length = 0) ∧ a.p = b.p then
  ((m.1 * 2 ^ a.e * 2 ^ b.e * (6 * 3 ^ a.p * a.p.factorial) : ℕ) : ℤ) else 0).sum
/-- `2^160 η`. -/
def etaS (fs : List Fam) : ℤ := (fs.map fun f => (f.R.map fun r => (List.zipWith (fun a x => x * (List.zipWith (fun b z => z * hc a b) f.terms r).sum) f.terms r).sum).sum).sum
section Eta
variable {N : ℕ} {ψ : Pl} {h : ℝ}
theorem eta_avg (h3 : ∀ p, HasSum (fun m => wm N m * tq p ((ZP ^ m) ψ)) (N / 3 * h)) {M : ℕ} (hM : WtP ψ M) (fs : List Fam) :
    HasSum (fun m => wm N m * ipP ((ZP ^ m) ψ) (Xop fs 0 ((ZP ^ m) ψ))) (N / 3 * h * (1 / 2 ^ 160 * (etaS fs : ℝ))) := by
  let Av : Module.End ℝ Pl → ℤ → Prop := fun Y v => HasSum (fun m => wm N m * ipP ((ZP ^ m) ψ) (Y ((ZP ^ m) ψ))) (N / 3 * h * (v : ℝ))
  have a0 : Av 0 0 := by simpa [Av] using hasSum_zero
  have aa : ∀ {Y Y' : Module.End ℝ Pl} {v v' : ℤ}, Av Y v → Av Y' v' → Av (Y + Y') (v + v') := fun {Y Y' v v'} q q' => by
    show HasSum _ _
    convert HasSum.add q q' using 1
    · funext m; rw [LinearMap.add_apply, map_add]; ring
    · push_cast; ring
  have as : ∀ {Y : Module.End ℝ Pl} {v : ℤ} (c : ℤ), Av Y v → Av ((c : ℝ) • Y) (c * v) := fun {Y v} c q => by
    show HasSum _ _
    convert HasSum.mul_left (c : ℝ) q using 1
    · funext m; rw [LinearMap.smul_apply, map_smul, smul_eq_mul]; ring
    · push_cast; ring
  have al : ∀ {α : Type} (l : List α) (F : α → Module.End ℝ Pl) (v : α → ℤ), (∀ a ∈ l, Av (F a) (v a)) → Av (l.map F).sum (l.map v).sum := fun {α} l F v => by
    induction l with
    | nil => intro _; simpa using a0
    | cons a l ih => intro q; rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]; exact aa (q a (by simp)) (ih fun b hb => q b (by simp [hb]))
  have az : ∀ {α : Type} (l : List α) (x : List ℤ) (F : α → Module.End ℝ Pl) (v : α → ℤ), (∀ a, Av (F a) (v a)) → Av (zs l x F) (List.zipWith (fun a c => c * v a) l x).sum :=
    fun {α} l x F v q => by
    induction l generalizing x with
    | nil => simpa [zs] using a0
    | cons a l ih => cases x with
      | nil => simpa [zs] using a0
      | cons c x =>
        have := ih x
        simp only [zs] at this ⊢
        rw [List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons, List.sum_cons]
        exact aa (as c (q a)) this
  have an : ∀ a b : Term, Av (Nops aP cP TP TPd 0 a b) (hc a b) := fun a b => by
    rw [Nops, hc]
    refine al _ _ _ fun m _ => ?_
    by_cases hl : m.2.1.length + a.J.length = 0 ∧ m.2.2.length + b.J.length = 0
    · rw [ite_eq_left hl]
      have j1 : a.J ++ m.2.1 = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
      have j2 : b.J ++ m.2.2 = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append]; omega)
      have e : ∀ y, ipP y (((((m.1 : ℝ) * 2 ^ a.e * 2 ^ b.e) • (TPd a.p * wd cP (a.J ++ m.2.1) * wd aP (b.J ++ m.2.2) * TP b.p)) : Module.End ℝ Pl) y) =
          (m.1 : ℝ) * 2 ^ a.e * 2 ^ b.e * ipP (TP a.p y) (TP b.p y) := fun y => by
        rw [LinearMap.smul_apply, map_smul, smul_eq_mul, nop_ip, j1, j2]; simp [wd, lad3.c]
      show HasSum _ _
      simp only [e]
      by_cases hp : a.p = b.p
      · rw [ite_eq_left ⟨hl, hp⟩, ← hp]
        convert (h3 a.p).mul_left ((m.1 : ℝ) * 2 ^ a.e * 2 ^ b.e * (6 * 3 ^ a.p * a.p.factorial)) using 1
        · funext k; rw [tq]; field_simp
        · push_cast; ring
      · rw [ite_eq_right fun q => hp q.2]
        convert hasSum_zero using 1
        · funext k
          have hy := wt_Zp hM k
          have : ipP (TP a.p ((ZP ^ k) ψ)) (TP b.p ((ZP ^ k) ψ)) = 0 := by
            rcases Nat.lt_or_ge (M + k) a.p with q | q
            · rw [lad3.big hy q]; simp
            rcases Nat.lt_or_ge (M + k) b.p with q' | q'
            · rw [lad3.big hy q']; simp
            exact ip_wt (lad3.wt' hy _) (lad3.wt' hy _) (by omega)
          rw [this]; ring
        · simp
    · rw [ite_eq_right hl, ite_eq_right fun q => hl q.1]; exact a0
  have ax : Av (fs.map fun f => (f.R.map fun r => zs f.terms r fun q => zs f.terms r fun q' => Nops aP cP TP TPd 0 q q').sum).sum (etaS fs) :=
    al _ _ _ fun f _ => al _ _ _ fun r _ => az _ _ _ _ fun a => az _ _ _ _ fun b => an a b
  convert HasSum.mul_left (1 / 2 ^ 160 : ℝ) ax using 1
  · funext m; rw [Xop, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring
  · ring
end Eta

/-! ### `η` family by family, for the kernel -/
/-- The terms without annihilator, with their coefficients. -/
def selT (ts : List Term) (r : List ℤ) : List (Term × ℤ) := (ts.zip r).filter fun q => q.1.J.isEmpty
noncomputable def etaF (f : Fam) : ℤ := lsum (fun r => lsum (fun q => imul (imul q.2 q.2) (hc q.1 q.1)) (selT f.terms r)) f.R
def Fam.dg (f : Fam) : Bool := decide (((f.terms.filter fun a => a.J.isEmpty).map Term.p).Nodup)
theorem hc_l {a b : Term} (h : a.J.isEmpty = false) : hc a b = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
  have : a.J.length ≠ 0 := fun q => by rw [List.length_eq_zero_iff.1 q] at h; simp at h
  exact ite_eq_right fun q => this (by omega)
theorem hc_r {a b : Term} (h : b.J.isEmpty = false) : hc a b = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
  have : b.J.length ≠ 0 := fun q => by rw [List.length_eq_zero_iff.1 q] at h; simp at h
  exact ite_eq_right fun q => this (by omega)
theorem hc_p {a b : Term} (h : a.p ≠ b.p) : hc a b = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right fun q => h q.2
theorem zsel (F : Term → ℤ) (h : ∀ a : Term, a.J.isEmpty = false → F a = 0) (ts : List Term) (r : List ℤ) :
    (List.zipWith (fun a x => x * F a) ts r).sum = ((selT ts r).map fun q => q.2 * F q.1).sum := by
  induction ts generalizing r with
  | nil => simp [selT]
  | cons a ts ih => cases r with
    | nil => simp [selT]
    | cons x r =>
      have := ih r
      simp only [selT] at this ⊢
      rw [List.zipWith_cons_cons, List.sum_cons, List.zip_cons_cons, List.filter_cons, this]
      cases hJ : a.J.isEmpty
      · simp [hJ, h a hJ]
      · simp [hJ]
theorem sel_sub (ts : List Term) (r : List ℤ) : ((selT ts r).map fun q => q.1.p).Sublist ((ts.filter fun a => a.J.isEmpty).map Term.p) := by
  induction ts generalizing r with
  | nil => simp [selT]
  | cons a ts ih => cases r with
    | nil => simp [selT]
    | cons x r =>
      have := ih r
      simp only [selT] at this ⊢
      rw [List.zip_cons_cons, List.filter_cons, List.filter_cons]
      cases hJ : a.J.isEmpty
      · simpa [hJ] using this
      · simpa [hJ] using this
theorem diag_l {α : Type} (k : α → ℕ) (g : α → α → ℤ) (hg : ∀ a b, k a ≠ k b → g a b = 0) (l : List α) (hl : (l.map k).Nodup) :
    (l.map fun a => (l.map fun b => g a b).sum).sum = (l.map fun a => g a a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have ne : ∀ b ∈ l, k a ≠ k b := fun b hb q => hl.1 (by rw [q]; exact List.mem_map_of_mem hb)
    have z1 : (l.map fun b => g a b).sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hg _ _ (ne b hb)
    have z2 : (l.map fun c => ((a :: l).map fun b => g c b).sum) = l.map fun c => (l.map fun b => g c b).sum := List.map_congr_left fun c hc => by
      rw [List.map_cons, List.sum_cons, hg c a (Ne.symm (ne c hc)), zero_add]
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, z1, z2, ih hl.2, add_zero]
theorem etaS_eq {fs : List Fam} (h : ∀ f ∈ fs, f.dg = true) : etaS fs = (fs.map etaF).sum := by
  rw [etaS]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  rw [etaF, lsum_eq]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have hd := of_decide_eq_true (h f hf)
  rw [lsum_eq, zsel (fun a => (List.zipWith (fun b z => z * hc a b) f.terms r).sum) (fun a ha => by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith, hc_l ha, mul_zero])]
  simp only [imul_eq]
  have e : ∀ q ∈ selT f.terms r, q.2 * (List.zipWith (fun b z => z * hc q.1 b) f.terms r).sum = ((selT f.terms r).map fun q' => q.2 * (q'.2 * hc q.1 q'.1)).sum := fun q _ => by
    rw [zsel (hc q.1) (fun a ha => hc_r ha), List.sum_map_mul_left]
  rw [List.map_congr_left e, diag_l (fun q : Term × ℤ => q.1.p) (fun q q' => q.2 * (q'.2 * hc q.1 q'.1)) (fun a b hab => by rw [hc_p hab]; ring) _ ((sel_sub _ _).nodup hd)]
  congr 1
  exact List.map_congr_left fun q _ => by ring
end Cert
end MooreReadGap
