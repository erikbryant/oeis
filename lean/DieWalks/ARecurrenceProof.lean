/- The proof of the recurrence of order 14 for `a(n)`.  Nothing here needs to be trusted.

By the restoration equation it is enough that `B(n)^2`, `W(n)` and `T(n)` each satisfy the recurrence.
Each of them has a shorter recurrence `R`.  Lean divides the recurrence of order 14 by `R` while this
file is compiled (`quotient`), and the kernel then checks that the multipliers found this way work. -/
import DieWalks.WSumProof
import DieWalks.TRecurrenceProof
namespace DieWalks

/-! ### Finding the multipliers -/

/-- Division of polynomials, when there is no remainder. -/
def divExact (p d : List Int) : List Int := Id.run do
  let mut r := p.toArray
  let d := d.toArray
  let m := d.size
  if r.size < m then return []
  let mut q := Array.replicate (r.size - m + 1) 0
  for i' in [0 : r.size - m + 1] do
    let i := r.size - m - i'
    let c := r[i + m - 1]! / d[m - 1]!
    q := q.set! i c
    for j in [0 : m] do
      r := r.set! (i + j) (r[i + j]! - c * d[j]!)
  return q.toList

/-- Polynomials `c_k` with `L(n) Σ Q_i(n) X(n+i) = Σ c_k(n) Σ R_i(n+k) X(n+k+i)`. -/
def quotient (L : List Int) (Q R : List (List Int)) : List (List Int) := Id.run do
  let r := R.length - 1
  let mut rem := (Q.map (pmul L)).toArray
  let mut cs := []
  for k' in [0 : Q.length - r] do
    let k := Q.length - r - 1 - k'
    let Rk := (R.map fun p => power pshift k p).toArray
    let c := divExact rem[k + r]! Rk[r]!
    cs := c :: cs
    for i in [0 : r + 1] do
      rem := rem.set! (k + i) (padd rem[k + i]! (pmul (pscale (-1) c) Rk[i]!))
  return cs

/-! ### Why the multipliers prove the recurrence -/

/-- `Σ P_j(z) X(n + j)`, from `j = k`. -/
def rec' (X : Nat → Int) (z : Int) (n : Nat) : Nat → List (List Int) → Int :=
  lsum fun j P => evalPoly P z * X (n + j)

/-- `Σ c_k(n) R_i(n + k)`, collected by `k + i`. -/
def combine : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | c :: cs, R => zipWith' padd (R.map (pmul c)) ([] :: combine cs (R.map pshift))

theorem rec_mul (X z n) (q : List Int) : ∀ k l, rec' X z n k (l.map (pmul q)) = evalPoly q z * rec' X z n k l
  | _, [] => by simp [rec', lsum]
  | k, P :: l => by
    have ih := rec_mul X z n q (k + 1) l
    unfold rec' at ih ⊢
    simp only [List.map_cons, lsum, ih, eval_pmul]; grind

theorem rec_shift (X z n) : ∀ k l, rec' X z n k (l.map pshift) = rec' X (z + 1) n k l
  | _, [] => rfl
  | k, P :: l => by
    have ih := rec_shift X z n (k + 1) l
    unfold rec' at ih ⊢
    simp only [List.map_cons, lsum, ih, eval_pshift]

theorem rec_next (X z n) : ∀ k l, rec' X z n (k + 1) l = rec' X z (n + 1) k l
  | _, [] => rfl
  | k, P :: l => by
    have ih := rec_next X z n (k + 1) l
    unfold rec' at ih ⊢
    simp only [lsum, ih]; rw [show n + (k + 1) = n + 1 + k by omega]

theorem rec_combine (X : Nat → Int) : ∀ (cs R : List (List Int)) (z : Int) (n : Nat),
    (∀ j : Nat, rec' X (z + j) (n + j) 0 R = 0) → rec' X z n 0 (combine cs R) = 0
  | [], _, _, _, _ => rfl
  | c :: cs, R, z, n, h => by
    have h0 := h 0
    rw [show z + ((0 : Nat) : Int) = z by omega, Nat.add_zero] at h0
    have ih := rec_combine X cs (R.map pshift) z (n + 1) fun j => by
      rw [rec_shift]
      have := h (j + 1)
      rw [show z + ((j + 1 : Nat) : Int) = z + j + 1 by omega, show n + (j + 1) = n + 1 + j by omega] at this
      exact this
    have split : rec' X z n 0 (combine (c :: cs) R) =
        rec' X z n 0 (R.map (pmul c)) + rec' X z n 0 ([] :: combine cs (R.map pshift)) :=
      lsum_zip _ _ (fun _ _ _ => by rw [eval_padd]; grind) 0 _ _
    have e : rec' X z n 0 ([] :: combine cs (R.map pshift)) = rec' X z n 1 (combine cs (R.map pshift)) := by
      unfold rec'; simp only [lsum, eval_nil, Nat.zero_add]; omega
    rw [split, rec_mul, h0, e, rec_next, ih]; simp

/-- The check for the coefficient of `X(n + i)`. -/
def coeffOk (L : List Int) (cs R : List (List Int)) (i : Nat) : Bool :=
  pzero (padd (pmul L (recurrenceA.getD i [])) (pscale (-1) ((combine cs R).getD i [])))

theorem lengthA : recurrenceA.length = 15 := by decide +kernel

theorem lsum_const {α : Type} (c : Int) (f : α → Int) (l : List α) : (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem implies (X : Nat → Int) (L : List Int) (cs R : List (List Int))
    (hR : ∀ n : Nat, rec' X n n 0 R = 0) (hL : ∀ n : Nat, evalPoly L n ≠ 0) (len : (combine cs R).length = 15)
    (ok : ∀ i, i < 15 → coeffOk L cs R i = true) (n : Nat) : rec' X n n 0 recurrenceA = 0 := by
  have h1 : rec' X n n 0 (combine cs R) = 0 := rec_combine X cs R n n fun j => by
    rw [show (n : Int) + (j : Int) = ((n + j : Nat) : Int) by omega]; exact hR (n + j)
  have h2 : evalPoly L n * rec' X n n 0 recurrenceA = rec' X n n 0 (combine cs R) := by
    unfold rec'
    rw [lsum_range, lsum_range, lengthA, len, ← lsum_const]
    congr 1; apply List.map_congr_left; intro i hi
    have := eval_pzero n _ (ok i (List.mem_range.mp hi))
    rw [eval_padd, eval_pmul, eval_pscale] at this
    have e : evalPoly L n * evalPoly (recurrenceA.getD i []) n = evalPoly ((combine cs R).getD i []) n := by omega
    rw [← e]; exact (Int.mul_assoc _ _ _).symm
  rw [h1] at h2
  exact (Int.mul_eq_zero.mp h2).resolve_left (hL n)

/-! ### The three shorter recurrences -/

def recurrenceB : List (List Int) := [[-4, -16, -16], [1, 2, 1]]
def recurrenceW : List (List Int) := [[-432, -1008, -720, -144], [696, 1104, 576, 96], [-236, -308, -133, -19], [18, 21, 8, 1]]

theorem b_rec (n : Nat) : rec' cb n n 0 recurrenceB = 0 := by
  have h := cb_succ n
  simp only [rec', recurrenceB, lsum, evalPoly, Nat.zero_add, Nat.add_zero]
  grind

theorem w_rec (n : Nat) : rec' W n n 0 recurrenceW = 0 := by
  have h := w_recurrence.2.2.2 n
  simp only [rec', recurrenceW, lsum, evalPoly, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
  grind

set_option maxRecDepth 20000

/-- What the multipliers have to be divided by. -/
def denB : List Int := [1]
def denW : List Int := [2520, 2754, 1175, 245, 25, 1]
/-- The large factor of the leading coefficient of the recurrence for `T(n)`, moved by one. -/
def factorT : List Int :=
    [105547576695828131770123680, 689579950539310404574460544, 2113558112321575902309392568,
    4050207919928412180185744364, 5453201483090472081242815544, 5493570551496275964467901793,
    4304144396544083058358991048, 2690529884928952551678986737, 1365497859006586415049681221,
    569460551587437566410593401, 196715991473522715368735541, 56562399639052803142528513,
    13565944756988283510906275, 2712732218443940608504610, 450851215377114050628775,
    61891224606798329380390, 6947337572759627192260, 627954482396528003200, 44653329349291968800,
    2409102974839507200, 92841932361484800, 2280537464832000, 26869708800000]
def denT : List (List Int) :=
  computed% [(List.range 7).foldl (fun p k => pmul (power pshift k factorT) p) [1]]

def multB : List (List Int) := computed% quotient denB recurrenceA recurrenceB
def multW : List (List Int) := computed% quotient denW recurrenceA recurrenceW
def multT : List (List Int) := computed% quotient (denT.getD 0 []) recurrenceA recurrenceT

/-! ### The check, one coefficient at a time -/

theorem bOk0 : coeffOk denB multB recurrenceB 0 = true := by decide +kernel
theorem bOk1 : coeffOk denB multB recurrenceB 1 = true := by decide +kernel
theorem bOk2 : coeffOk denB multB recurrenceB 2 = true := by decide +kernel
theorem bOk3 : coeffOk denB multB recurrenceB 3 = true := by decide +kernel
theorem bOk4 : coeffOk denB multB recurrenceB 4 = true := by decide +kernel
theorem bOk5 : coeffOk denB multB recurrenceB 5 = true := by decide +kernel
theorem bOk6 : coeffOk denB multB recurrenceB 6 = true := by decide +kernel
theorem bOk7 : coeffOk denB multB recurrenceB 7 = true := by decide +kernel
theorem bOk8 : coeffOk denB multB recurrenceB 8 = true := by decide +kernel
theorem bOk9 : coeffOk denB multB recurrenceB 9 = true := by decide +kernel
theorem bOk10 : coeffOk denB multB recurrenceB 10 = true := by decide +kernel
theorem bOk11 : coeffOk denB multB recurrenceB 11 = true := by decide +kernel
theorem bOk12 : coeffOk denB multB recurrenceB 12 = true := by decide +kernel
theorem bOk13 : coeffOk denB multB recurrenceB 13 = true := by decide +kernel
theorem bOk14 : coeffOk denB multB recurrenceB 14 = true := by decide +kernel

theorem bOk : ∀ i, i < 15 → coeffOk denB multB recurrenceB i = true
  | 0, _ => bOk0
  | 1, _ => bOk1
  | 2, _ => bOk2
  | 3, _ => bOk3
  | 4, _ => bOk4
  | 5, _ => bOk5
  | 6, _ => bOk6
  | 7, _ => bOk7
  | 8, _ => bOk8
  | 9, _ => bOk9
  | 10, _ => bOk10
  | 11, _ => bOk11
  | 12, _ => bOk12
  | 13, _ => bOk13
  | 14, _ => bOk14
  | i + 15, h => by omega

theorem wOk0 : coeffOk denW multW recurrenceW 0 = true := by decide +kernel
theorem wOk1 : coeffOk denW multW recurrenceW 1 = true := by decide +kernel
theorem wOk2 : coeffOk denW multW recurrenceW 2 = true := by decide +kernel
theorem wOk3 : coeffOk denW multW recurrenceW 3 = true := by decide +kernel
theorem wOk4 : coeffOk denW multW recurrenceW 4 = true := by decide +kernel
theorem wOk5 : coeffOk denW multW recurrenceW 5 = true := by decide +kernel
theorem wOk6 : coeffOk denW multW recurrenceW 6 = true := by decide +kernel
theorem wOk7 : coeffOk denW multW recurrenceW 7 = true := by decide +kernel
theorem wOk8 : coeffOk denW multW recurrenceW 8 = true := by decide +kernel
theorem wOk9 : coeffOk denW multW recurrenceW 9 = true := by decide +kernel
theorem wOk10 : coeffOk denW multW recurrenceW 10 = true := by decide +kernel
theorem wOk11 : coeffOk denW multW recurrenceW 11 = true := by decide +kernel
theorem wOk12 : coeffOk denW multW recurrenceW 12 = true := by decide +kernel
theorem wOk13 : coeffOk denW multW recurrenceW 13 = true := by decide +kernel
theorem wOk14 : coeffOk denW multW recurrenceW 14 = true := by decide +kernel

theorem wOk : ∀ i, i < 15 → coeffOk denW multW recurrenceW i = true
  | 0, _ => wOk0
  | 1, _ => wOk1
  | 2, _ => wOk2
  | 3, _ => wOk3
  | 4, _ => wOk4
  | 5, _ => wOk5
  | 6, _ => wOk6
  | 7, _ => wOk7
  | 8, _ => wOk8
  | 9, _ => wOk9
  | 10, _ => wOk10
  | 11, _ => wOk11
  | 12, _ => wOk12
  | 13, _ => wOk13
  | 14, _ => wOk14
  | i + 15, h => by omega

theorem tOk0 : coeffOk (denT.getD 0 []) multT recurrenceT 0 = true := by decide +kernel
theorem tOk1 : coeffOk (denT.getD 0 []) multT recurrenceT 1 = true := by decide +kernel
theorem tOk2 : coeffOk (denT.getD 0 []) multT recurrenceT 2 = true := by decide +kernel
theorem tOk3 : coeffOk (denT.getD 0 []) multT recurrenceT 3 = true := by decide +kernel
theorem tOk4 : coeffOk (denT.getD 0 []) multT recurrenceT 4 = true := by decide +kernel
theorem tOk5 : coeffOk (denT.getD 0 []) multT recurrenceT 5 = true := by decide +kernel
theorem tOk6 : coeffOk (denT.getD 0 []) multT recurrenceT 6 = true := by decide +kernel
theorem tOk7 : coeffOk (denT.getD 0 []) multT recurrenceT 7 = true := by decide +kernel
theorem tOk8 : coeffOk (denT.getD 0 []) multT recurrenceT 8 = true := by decide +kernel
theorem tOk9 : coeffOk (denT.getD 0 []) multT recurrenceT 9 = true := by decide +kernel
theorem tOk10 : coeffOk (denT.getD 0 []) multT recurrenceT 10 = true := by decide +kernel
theorem tOk11 : coeffOk (denT.getD 0 []) multT recurrenceT 11 = true := by decide +kernel
theorem tOk12 : coeffOk (denT.getD 0 []) multT recurrenceT 12 = true := by decide +kernel
theorem tOk13 : coeffOk (denT.getD 0 []) multT recurrenceT 13 = true := by decide +kernel
theorem tOk14 : coeffOk (denT.getD 0 []) multT recurrenceT 14 = true := by decide +kernel

theorem tOk : ∀ i, i < 15 → coeffOk (denT.getD 0 []) multT recurrenceT i = true
  | 0, _ => tOk0
  | 1, _ => tOk1
  | 2, _ => tOk2
  | 3, _ => tOk3
  | 4, _ => tOk4
  | 5, _ => tOk5
  | 6, _ => tOk6
  | 7, _ => tOk7
  | 8, _ => tOk8
  | 9, _ => tOk9
  | 10, _ => tOk10
  | 11, _ => tOk11
  | 12, _ => tOk12
  | 13, _ => tOk13
  | 14, _ => tOk14
  | i + 15, h => by omega

theorem den_ne (L : List Int) (h : L.all (fun c => decide (0 < c)) = true) (h' : L ≠ []) (n : Nat) : evalPoly L n ≠ 0 := by
  have := eval_pos n (by omega) L h h'; omega

theorem b_long : ∀ n : Nat, rec' cb n n 0 recurrenceA = 0 :=
  implies cb denB multB recurrenceB b_rec (den_ne _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) bOk
theorem w_long : ∀ n : Nat, rec' W n n 0 recurrenceA = 0 :=
  implies W denW multW recurrenceW w_rec (den_ne _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) wOk
theorem t_long : ∀ n : Nat, rec' T n n 0 recurrenceA = 0 :=
  implies T (denT.getD 0 []) multT recurrenceT dot_all (den_ne _ (by decide +kernel) (by decide +kernel))
    (by decide +kernel) tOk

theorem rec_lin (X Y Z U : Nat → Int) (h : ∀ m, 12 * X m = Y m + 2 * Z m + 3 * U m) (z n) :
    ∀ k l, 12 * rec' X z n k l = rec' Y z n k l + 2 * rec' Z z n k l + 3 * rec' U z n k l
  | _, [] => by simp [rec', lsum]
  | k, P :: l => by
    have ih := rec_lin X Y Z U h z n (k + 1) l
    have hm := h (n + k)
    unfold rec' at ih ⊢
    simp only [lsum]
    have e : 12 * (evalPoly P z * X (n + k)) = evalPoly P z * (12 * X (n + k)) := by grind
    rw [Int.mul_add, ih, e, hm]; grind

theorem a_long (n : Nat) : rec' (fun m => (a m : Int)) n n 0 recurrenceA = 0 := by
  have h := rec_lin (fun m => (a m : Int)) cb W T (fun m => restoration_equation m) n n 0 recurrenceA
  rw [b_long, w_long, t_long] at h
  omega

theorem eval_nonneg (z : Int) (hz : 0 ≤ z) : ∀ p : List Int, p.all (fun c => decide (0 ≤ c)) = true → 0 ≤ evalPoly p z
  | [], _ => Int.le_refl 0
  | c :: p, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons]
    have := Int.mul_nonneg hz (eval_nonneg z hz p h.2)
    omega

theorem eval_ne (n : Nat) : ∀ p : List Int, (decide (0 < p.headD 0) && p.all fun c => decide (0 ≤ c)) = true → evalPoly p n ≠ 0
  | [], h => by simp at h
  | c :: p, h => by
    simp only [List.headD_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons]
    have h1 : 0 < c := of_decide_eq_true h.1
    have h2 := Int.mul_nonneg (show (0 : Int) ≤ n by omega) (eval_nonneg n (by omega) p h.2.2)
    exact Int.ne_of_gt (Int.add_pos_of_pos_of_nonneg h1 h2)

/-- `a(n)` satisfies the recurrence of order 14 in the paper. -/
theorem a_recurrence : ARecurrence := by
  refine ⟨fun n => ?_, fun n => eval_ne n _ (by decide +kernel)⟩
  have h := a_long n
  unfold rec' at h
  rw [lsum_range, lengthA] at h
  simp only [Nat.zero_add] at h
  exact h

#print axioms a_recurrence
end DieWalks
