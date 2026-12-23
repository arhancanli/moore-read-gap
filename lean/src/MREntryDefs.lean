/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Definitions: the entries of the blocks of (F1) as a function on integers that the kernel can run.
Nothing is proved here; `MREntry` proves that this function computes the quadratic forms of (F1).  Recursors are used directly
because the kernel runs them with fewer steps than compiled pattern matches. -/

noncomputable section
namespace MooreReadGap
namespace Cert

def iadd (a b : ℤ) : ℤ := Int.rec
  (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => Int.subNatNat m (Nat.succ n)) b)
  (fun m => Int.rec (fun n => Int.subNatNat n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a
def imul (a b : ℤ) : ℤ := Int.rec
  (fun m => Int.rec (fun n => Int.ofNat (Nat.mul m n)) (fun n => Int.subNatNat 0 (Nat.mul m (Nat.succ n))) b)
  (fun m => Int.rec (fun n => Int.subNatNat 0 (Nat.mul (Nat.succ m) n)) (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

/-- `∑ f a`. -/
def lsum {α : Type} (f : α → ℤ) (l : List α) : ℤ := List.rec (Int.ofNat 0) (fun a _ ih => iadd (f a) ih) l
/-- `∑ f a b` over the two lists in parallel. -/
def zsum {α β : Type} (f : α → β → ℤ) (l : List α) : List β → ℤ :=
  List.rec (fun _ => Int.ofNat 0) (fun a _ ih l' => List.rec (Int.ofNat 0) (fun b l' _ => iadd (f a b) (ih l')) l') l
/-- `p - n + ∑ a b`, positive and negative parts collected apart. -/
def dotP (l : List ℤ) : List ℤ → ℕ → ℕ → ℤ :=
  List.rec (fun _ p n => Int.subNatNat p n) (fun a _ ih v p n => List.rec (Int.subNatNat p n) (fun b v' _ =>
    Int.rec (fun x => Int.rec (fun y => ih v' (Nat.add p (Nat.mul x y)) n) (fun y => ih v' p (Nat.add n (Nat.mul x (Nat.succ y)))) b)
      (fun x => Int.rec (fun y => ih v' p (Nat.add n (Nat.mul (Nat.succ x) y)))
        (fun y => ih v' (Nat.add p (Nat.mul (Nat.succ x) (Nat.succ y))) n) b) a) v) l
def nth {α : Type} (d : α) (l : List α) : ℕ → α :=
  List.rec (fun _ => d) (fun a _ ih n => Nat.rec a (fun k _ => ih k) n) l

/-! ### Tables of overlaps, indexed by up to three modes (missing modes are 0) -/
abbrev Nest := List (List (List ℤ))
def nth3 (T : Nest) (a b c : ℕ) : ℤ := nth 0 (nth [] (nth [] T a) b) c
def look (T : Nest) (A : List ℕ) : ℤ := nth3 T (nth 0 A 0) (nth 0 A 1) (nth 0 A 2)
/-- Table of `f a b c` for `a + b + c ≤ M`, with `b = c = 0` for one mode and `c = 0` for two. -/
def build (s M : ℕ) (f : ℕ → ℕ → ℕ → ℤ) : Nest :=
  (List.range (M + 1)).map fun a => (List.range (if s < 2 then 1 else M + 1 - a)).map fun b =>
    (List.range (if s < 3 then 1 else M + 1 - a - b)).map fun c => f a b c
/-- `a * v`, without looking at `v` if `a = 0`. -/
def tim (a : ℕ) (v : ℤ) : ℤ := Nat.rec (Int.ofNat 0) (fun k _ => imul (Int.ofNat (Nat.succ k)) v) a
/-- One application of the raising operator, total degree `M`. -/
def nxt (s M : ℕ) (T : Nest) : Nest := build s M fun a b c =>
  iadd (tim (3 * (M - (a + b + c))) (nth3 T a b c)) (iadd (tim a (nth3 T (a - 1) b c))
    (iadd (tim b (nth3 T a (b - 1) c)) (tim c (nth3 T a b (c - 1)))))
/-- Tables for the degrees `M, M+1, …, M+K`. -/
def levs (s : ℕ) : ℕ → ℕ → Nest → List Nest
  | 0, _, T => [T]
  | K + 1, M, T => T :: levs s K (M + 1) (nxt s (M + 1) T)

/-! ### Packed data -/
/-- The first `m` digits of `N` in base `B`, minus `o`. -/
def digs (B o : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | m + 1, N => Int.subNatNat (Nat.mod N B) o :: digs B o m (Nat.div N B)
/-- `∑ l_i B^i`. -/
def pk (B : ℕ) (l : List ℤ) : ℤ := List.rec (Int.ofNat 0) (fun a _ ih => iadd a (imul (Int.ofNat B) ih)) l
/-- Row by row, `acc_i + ∑_ρ r_ρi * X_ρ` with `X_ρ` the packed row. -/
def gacc (B : ℕ) : List (List ℤ) → List ℤ → List ℤ
  | [], acc => acc
  | r :: R, acc => gacc B R (List.zipWith (fun a d => iadd a (imul d (pk B r))) acc r)
/-- Digits of `N`, cut into pieces of the given lengths. -/
def segs (B o : ℕ) : List ℕ → ℕ → List (List ℤ)
  | [], _ => []
  | l :: ls, N => digs B o l N :: segs B o ls (Nat.div N (Nat.pow B l))
def cut {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | l :: ls, x => x.take l :: cut ls (x.drop l)
/-- `∑_{i<m} B^i`. -/
def rep (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + B * rep B m

/-! ### Families of operators -/
/-- A group of terms `a†_I a_J T_p` with a common `I`; `p = m0 - ∑ J`; `e` is the power of two in front. -/
structure Grp where
  I : List ℕ
  m0 : ℕ
  ops : List (List ℕ × ℕ)
/-- A family: its terms, and one packed integer for each operator `F_ρ` (digits in base `2^44`, offset `2^43`). -/
structure Fam where
  grps : List Grp
  rows : List ℕ
def BR : ℕ := 2 ^ 44
def oR : ℕ := 2 ^ 43
def BG : ℕ := 2 ^ 96
def oG : ℕ := 2 ^ 95
def Fam.lens (f : Fam) : List ℕ := f.grps.map fun g => g.ops.length
def Fam.m (f : Fam) : ℕ := f.lens.sum
/-- The integer rows. -/
def Fam.R (f : Fam) : List (List ℤ) := f.rows.map (digs BR oR f.m)
/-- Shape of the data: fewer than 512 rows; in a group all `J` have the same length, `∑ J ≤ m0` and `e ≤ 40`. -/
def Fam.wf (f : Fam) : Bool := Nat.ble f.rows.length 511 && f.grps.all fun g => g.ops.all fun o =>
  Nat.ble o.1.sum g.m0 && o.1.length == (nth [] (g.ops.map Prod.fst) 0).length && Nat.ble o.2 40
/-- The Gram matrix `Rᵀ R`: for every group, for every term in it, the row cut by groups. -/
def Fam.G (f : Fam) : List (List (List (List ℤ))) :=
  cut f.lens ((gacc BG f.R (List.replicate f.m 0)).map fun x =>
    segs BG oG f.lens (Int.toNat (iadd x (Int.ofNat (Nat.mul oG (rep BG f.m))))))

/-! ### Normal ordering -/
/-- `x` with one occurrence of `a` removed, for every occurrence. -/
def contr (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: x => (if a == b then [x] else []) ++ (contr a x).map (b :: ·)
/-- `a_A a†_B = ∑ c a†_x a_y`. -/
def mat : List ℕ → List ℕ → List (ℕ × List ℕ × List ℕ)
  | [], B => [(1, B, [])]
  | a :: A, B => (mat A B).flatMap fun t => (t.1, t.2.1, a :: t.2.2) ::
      (contr a t.2.1).map fun x => (t.1 * a.factorial, x, t.2.2)
/-- The matchings of two groups that leave `s` spectators, with the total degree. -/
def skel0 (s : ℕ) (g h : Grp) : List (ℕ × List ℕ × List ℕ × ℕ) :=
  ((mat g.I h.I).filter fun t => t.2.1.length + (nth [] (g.ops.map Prod.fst) 0).length == s &&
    t.2.2.length + (nth [] (h.ops.map Prod.fst) 0).length == s &&
    g.m0 + t.2.1.sum == h.m0 + t.2.2.sum).map fun t => (t.1, t.2.1, t.2.2, g.m0 + t.2.1.sum)

/-- The same list; nothing is computed when a `J` is too long. -/
def skel (s : ℕ) (g h : Grp) : List (ℕ × List ℕ × List ℕ × ℕ) :=
  cond (Nat.ble (nth [] (g.ops.map Prod.fst) 0).length s) (cond (Nat.ble (nth [] (h.ops.map Prod.fst) 0).length s) (skel0 s g h) []) []

/-- Data of a block: `s = n - 3` spectators, relative degree `D`, `K` raisings, and the weights of the levels. -/
structure Lev where
  s : ℕ
  D : ℕ
  U : List Nest
  V : List Nest
  wts : List ℕ

/-- Vector of one pair of groups: `c * weight`, `x`, the left table, the right overlaps. -/
def ent1 (b : Lev) (h : Grp) (t : ℕ × List ℕ × List ℕ × ℕ) : ℤ × List ℕ × Nest × List ℤ :=
  (Int.ofNat (t.1 * nth 0 b.wts (t.2.2.2 - b.D)), t.2.1, nth [] b.U (t.2.2.2 - b.D),
    h.ops.map fun o => imul (Int.ofNat (Nat.pow 2 o.2)) (look (nth [] b.V (t.2.2.2 - b.D)) (o.1 ++ t.2.2.1)))
def plan (b : Lev) (sk : List (Grp × List (ℕ × List ℕ × List ℕ × ℕ))) : List (List (ℤ × List ℕ × Nest × List ℤ)) :=
  sk.map fun q => (q.2.filter fun t => Nat.ble b.D t.2.2.2).map (ent1 b q.1)
def rowV (pl : List (List (ℤ × List ℕ × Nest × List ℤ))) (sg : List (List ℤ)) (o : List ℕ × ℕ) : ℤ :=
  zsum (fun es seg => lsum (fun e => imul (imul (imul e.1 (Int.ofNat (Nat.pow 2 o.2))) (look e.2.2.1 (o.1 ++ e.2.1))) (dotP seg e.2.2.2 0 0)) es) pl sg
/-- Skeleton of a family for `s` spectators: independent of the block. -/
def Fam.sk (f : Fam) (s : ℕ) : List (Grp × List (Grp × List (ℕ × List ℕ × List ℕ × ℕ))) :=
  f.grps.map fun g => (g, f.grps.map fun h => (h, skel s g h))
/-- Contribution of one family to a block. -/
def Fam.val (f : Fam) (b : Lev) : ℤ :=
  zsum (fun g Gg => zsum (fun o sg => rowV (plan b g.2) sg o) g.1.ops Gg) (f.sk b.s) f.G

/-! ### Blocks -/
/-- `r` columns of overlaps at degree `D`, packed in base `Bt` with offset `Bt/2`, for sorted modes `a ≤ b ≤ c` at `[a][b-a][c-b]`. -/
structure Blk where
  s : ℕ
  D : ℕ
  K : ℕ
  r : ℕ
  Bt : ℕ
  B : ℕ
  T : List (List (List ℕ))
def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def look0 (s : ℕ) (T : List (List (List ℕ))) (a b c : ℕ) : ℕ :=
  if s < 2 then nth 0 (nth [] (nth [] T a) 0) 0 else
  if s < 3 then nth 0 (nth [] (nth [] T (mn a b)) (mx a b - mn a b)) 0 else
  let lo := mn a (mn b c); let hi := mx a (mx b c); let md := a + b + c - lo - hi
  nth 0 (nth [] (nth [] T lo) (md - lo)) (hi - md)
/-- The columns at one label. -/
def Blk.cols (b : Blk) (x y z : ℕ) : List ℤ := digs b.Bt (b.Bt / 2) b.r (look0 b.s b.T x y z)
/-- The table at degree `D` with the columns combined by `f`. -/
def Blk.T0 (b : Blk) (f : List ℤ → ℤ) : Nest := build b.s b.D fun x y z => f (b.cols x y z)
/-- Weights `K!/k! * n^(K-k)`, `k = 0..K`. -/
def wtsL (n K : ℕ) : List ℕ := (List.range (K + 1)).map fun k => Nat.mul (Nat.pow n (K - k)) (K.descFactorial (K - k))
def Blk.lev (b : Blk) (f g : List ℤ → ℤ) : Lev where
  s := b.s
  D := b.D
  U := levs b.s b.K b.D (b.T0 f)
  V := levs b.s b.K b.D (b.T0 g)
  wts := wtsL (b.s + 3) b.K
/-- Rows of the result in base `B`, columns in base `B^r`. -/
def Blk.pkd (b : Blk) : Lev := b.lev (pk (Nat.pow b.B b.r)) (pk b.B)

/-! ### Bounds (they make the packed equality an equality of entries) -/
/-- Bounds for the overlaps at the levels `0..K`. -/
def bdU (D : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, u => [u]
  | K + 1, k, u => u :: bdU D K (k + 1) (3 * (D + k + 1) * u)
def lsumN {α : Type} (f : α → ℕ) (l : List α) : ℕ := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
def Fam.bd (f : Fam) (b : Blk) : ℕ :=
  lsumN (fun g => lsumN (fun q => Nat.mul (Nat.mul g.1.ops.length q.1.ops.length) (lsumN (fun t => cond (Nat.ble b.D t.2.2.2)
    (Nat.mul (t.1 * nth 0 (wtsL (b.s + 3) b.K) (t.2.2.2 - b.D)) (Nat.pow (nth 0 (bdU b.D b.K 0 b.Bt) (t.2.2.2 - b.D)) 2)) 0) q.2)) g.2) (f.sk b.s)

/-! ### The check of one block, with the Gram matrices given as literals (one packed integer per row) -/
/-- The Gram matrices are the listed ones; checked once for every family. -/
def gOK (p : Fam × List ℕ) : Bool := decide ((gacc BG p.1.R (List.replicate p.1.m 0)).map
  (fun x => Int.toNat (iadd x (Int.ofNat (Nat.mul oG (rep BG p.1.m))))) = p.2)
/-- `Fam.val` with the listed Gram matrix. -/
def valL (p : Fam × List ℕ) (b : Lev) : ℤ :=
  zsum (fun g Gg => zsum (fun o sg => rowV (plan b g.2) sg o) g.1.ops Gg) (p.1.sk b.s) (cut p.1.lens (p.2.map (segs BG oG p.1.lens)))
/-- The packed total of all families is `tot`, and the bound is `bt`. -/
def blkOK (ps : List (Fam × List ℕ)) (b : Blk) (tot : ℤ) (bt : ℕ) : Bool :=
  decide (lsum (fun p => valL p b.pkd) ps = tot) && Nat.ble (lsumN (fun p => p.1.bd b) ps) bt

end Cert
end MooreReadGap
end
