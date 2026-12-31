/- The proof that `W(n)` satisfies a recurrence of order 3.  Nothing here needs to be trusted.

The paper goes through an elliptic integral.  This proof is different: `Φ^n` is
a polynomial, and differentiating it relates its coefficients to each other.
The recurrence is a combination of eleven of those relations (`rec_certificate`).
The combination was found by computer algebra; Lean checks it. -/
import DieWalks.RestorationEquationProof
namespace DieWalks

/-! ### Coefficients of the powers of `Φ` -/

/-- `D m i j` is the coefficient of `ξ^i η^j` in `Φ^m`. -/
def D (m : Nat) : Laurent := power timesPhi m Laurent.one

theorem D_succ (m : Nat) (i j : Int) : D (m + 1) i j = timesPhi (D m) i j := rfl

theorem D_neg (m : Nat) : ∀ i j, D m (-i) j = D m i j := by
  induction m with
  | zero => intro i j; simp [D, power, Laurent.one, Int.neg_eq_zero]
  | succ m ih =>
    intro i j
    simp only [D_succ, timesPhi]
    rw [show -i - 2 = -(i + 2) by omega, show -i + 2 = -(i - 2) by omega,
      show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega]
    simp only [ih]; omega

theorem D_swap (m : Nat) : ∀ i j, D m i j = D m j i := by
  induction m with
  | zero => intro i j; simp [D, power, Laurent.one, and_comm]
  | succ m ih =>
    intro i j
    simp only [D_succ, timesPhi]
    rw [ih i j, ih (i - 2) j, ih (i + 2) j, ih i (j - 2), ih i (j + 2), ih (i - 1) (j - 1),
      ih (i - 1) (j + 1), ih (i + 1) (j - 1), ih (i + 1) (j + 1)]
    omega

/-- The coefficients have the eight symmetries of the square. -/
theorem D_red (m : Nat) (i j i' j' : Int)
    (h : (i.natAbs = i'.natAbs ∧ j.natAbs = j'.natAbs) ∨ (i.natAbs = j'.natAbs ∧ j.natAbs = i'.natAbs)) :
    D m i j = D m i' j' := by
  have n1 (a b c : Int) (h : a.natAbs = b.natAbs) : D m a c = D m b c := by
    rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
    · rw [h]
    · rw [h, D_neg]
  have n2 (a b c : Int) (h : a.natAbs = b.natAbs) : D m c a = D m c b := by
    rw [D_swap m c a, D_swap m c b, n1 a b c h]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [n1 _ _ _ h1, n2 _ _ _ h2]
  · rw [n1 _ _ _ h1, n2 _ _ _ h2, D_swap]

/-- Multiplication by the derivative `ξ dΦ/dξ`. -/
def dPhi (p : Laurent) (i j : Int) : Int :=
  2 * p (i - 2) j - 2 * p (i + 2) j - p (i - 1) (j - 1) - p (i - 1) (j + 1)
    + p (i + 1) (j - 1) + p (i + 1) (j + 1)

/-- `ξ d/dξ Φ^(m+1) = (m+1) Φ^m ξ dΦ/dξ`, coefficient by coefficient. -/
theorem euler (m : Nat) : ∀ i j : Int, i * D (m + 1) i j = (m + 1) * dPhi (D m) i j := by
  induction m with
  | zero =>
    have z : ∀ i j : Int, i * D 0 i j = 0 := by
      intro i j; simp only [D, power, Laurent.one]; split <;> simp_all
    intro i j
    have h0 := z i j
    have h1 := z (i - 2) j
    have h2 := z (i + 2) j
    have h3 := z i (j - 2)
    have h4 := z i (j + 2)
    have h5 := z (i - 1) (j - 1)
    have h6 := z (i - 1) (j + 1)
    have h7 := z (i + 1) (j - 1)
    have h8 := z (i + 1) (j + 1)
    simp only [D_succ, timesPhi, dPhi]
    grind
  | succ m ih =>
    intro i j
    have h0 := ih i j
    have h1 := ih (i - 2) j
    have h2 := ih (i + 2) j
    have h3 := ih i (j - 2)
    have h4 := ih i (j + 2)
    have h5 := ih (i - 1) (j - 1)
    have h6 := ih (i - 1) (j + 1)
    have h7 := ih (i + 1) (j - 1)
    have h8 := ih (i + 1) (j + 1)
    have comm : timesPhi (dPhi (D m)) i j = dPhi (D (m + 1)) i j := by
      have e : D (m + 1) = timesPhi (D m) := rfl
      rw [e]
      have a1 : ∀ z : Int, z - 1 - 1 = z - 2 := by omega
      have a2 : ∀ z : Int, z - 1 + 1 = z := by omega
      have a3 : ∀ z : Int, z + 1 - 1 = z := by omega
      have a4 : ∀ z : Int, z + 1 + 1 = z + 2 := by omega
      have a5 : ∀ z : Int, z - 1 - 2 = z - 3 := by omega
      have a6 : ∀ z : Int, z - 1 + 2 = z + 1 := by omega
      have a7 : ∀ z : Int, z + 1 - 2 = z - 1 := by omega
      have a8 : ∀ z : Int, z + 1 + 2 = z + 3 := by omega
      have b1 : ∀ z : Int, z - 2 - 1 = z - 3 := by omega
      have b2 : ∀ z : Int, z - 2 + 1 = z - 1 := by omega
      have b3 : ∀ z : Int, z + 2 - 1 = z + 1 := by omega
      have b4 : ∀ z : Int, z + 2 + 1 = z + 3 := by omega
      have b5 : ∀ z : Int, z - 2 + 2 = z := by omega
      have b6 : ∀ z : Int, z + 2 - 2 = z := by omega
      simp only [timesPhi, dPhi, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6]
      omega
    have split : i * D (m + 1 + 1) i j =
        timesPhi (fun i j => i * D (m + 1) i j) i j + dPhi (D (m + 1)) i j := by
      rw [D_succ]; simp only [timesPhi, dPhi]; grind
    have ih' : (fun i j => i * D (m + 1) i j) = fun i j => ((m : Int) + 1) * dPhi (D m) i j := by
      funext i j; exact ih i j
    have lin : timesPhi (fun i j => ((m : Int) + 1) * dPhi (D m) i j) i j =
        ((m : Int) + 1) * timesPhi (dPhi (D m)) i j := by
      simp only [timesPhi]; grind
    rw [split, ih', lin, comm]
    push_cast; grind

theorem s00 (m : Nat) : D (m + 1) 0 0 = 4 * D m 0 0 + (-4) * D m 1 1 + 4 * D m 2 0 := by
  have h0 : D m (-2) 0 = D m 2 0 := D_red m _ _ _ _ (by decide)
  have h1 : D m 0 2 = D m 2 0 := D_red m _ _ _ _ (by decide)
  have h2 : D m 0 (-2) = D m 2 0 := D_red m _ _ _ _ (by decide)
  have h3 : D m 1 (-1) = D m 1 1 := D_red m _ _ _ _ (by decide)
  have h4 : D m (-1) 1 = D m 1 1 := D_red m _ _ _ _ (by decide)
  have h5 : D m (-1) (-1) = D m 1 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 0 0 = timesPhi (D m) 0 0 := rfl
  simp [timesPhi] at e
  omega

theorem s11 (m : Nat) : D (m + 1) 1 1 = (-1) * D m 0 0 + 6 * D m 1 1 + (-2) * D m 2 0 + (-1) * D m 2 2 + 2 * D m 3 1 := by
  have h0 : D m (-1) 1 = D m 1 1 := D_red m _ _ _ _ (by decide)
  have h1 : D m 1 3 = D m 3 1 := D_red m _ _ _ _ (by decide)
  have h2 : D m 1 (-1) = D m 1 1 := D_red m _ _ _ _ (by decide)
  have h3 : D m 0 2 = D m 2 0 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 1 1 = timesPhi (D m) 1 1 := rfl
  simp [timesPhi] at e
  omega

theorem s20 (m : Nat) : D (m + 1) 2 0 = 1 * D m 0 0 + (-2) * D m 1 1 + 4 * D m 2 0 + 2 * D m 2 2 + (-2) * D m 3 1 + 1 * D m 4 0 := by
  have h0 : D m 2 (-2) = D m 2 2 := D_red m _ _ _ _ (by decide)
  have h1 : D m 3 (-1) = D m 3 1 := D_red m _ _ _ _ (by decide)
  have h2 : D m 1 (-1) = D m 1 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 2 0 = timesPhi (D m) 2 0 := rfl
  simp [timesPhi] at e
  omega

theorem s22 (m : Nat) : D (m + 1) 2 2 = (-1) * D m 1 1 + 2 * D m 2 0 + 4 * D m 2 2 + (-2) * D m 3 1 + (-1) * D m 3 3 + 2 * D m 4 2 := by
  have h0 : D m 0 2 = D m 2 0 := D_red m _ _ _ _ (by decide)
  have h1 : D m 2 4 = D m 4 2 := D_red m _ _ _ _ (by decide)
  have h2 : D m 1 3 = D m 3 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 2 2 = timesPhi (D m) 2 2 := rfl
  simp [timesPhi] at e
  omega

theorem s31 (m : Nat) : D (m + 1) 3 1 = 1 * D m 1 1 + (-1) * D m 2 0 + (-1) * D m 2 2 + 5 * D m 3 1 + 1 * D m 3 3 + (-1) * D m 4 0 + (-1) * D m 4 2 + 1 * D m 5 1 := by
  have h0 : D m 3 (-1) = D m 3 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 3 1 = timesPhi (D m) 3 1 := rfl
  simp [timesPhi] at e
  omega

theorem s33 (m : Nat) : D (m + 1) 3 3 = (-1) * D m 2 2 + 2 * D m 3 1 + 4 * D m 3 3 + (-2) * D m 4 2 + (-1) * D m 4 4 + 2 * D m 5 3 := by
  have h0 : D m 1 3 = D m 3 1 := D_red m _ _ _ _ (by decide)
  have h1 : D m 3 5 = D m 5 3 := D_red m _ _ _ _ (by decide)
  have h2 : D m 2 4 = D m 4 2 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 3 3 = timesPhi (D m) 3 3 := rfl
  simp [timesPhi] at e
  omega

theorem s40 (m : Nat) : D (m + 1) 4 0 = 1 * D m 2 0 + (-2) * D m 3 1 + 4 * D m 4 0 + 2 * D m 4 2 + (-2) * D m 5 1 + 1 * D m 6 0 := by
  have h0 : D m 4 (-2) = D m 4 2 := D_red m _ _ _ _ (by decide)
  have h1 : D m 5 (-1) = D m 5 1 := D_red m _ _ _ _ (by decide)
  have h2 : D m 3 (-1) = D m 3 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 4 0 = timesPhi (D m) 4 0 := rfl
  simp [timesPhi] at e
  omega

theorem s42 (m : Nat) : D (m + 1) 4 2 = 1 * D m 2 2 + (-1) * D m 3 1 + (-1) * D m 3 3 + 1 * D m 4 0 + 4 * D m 4 2 + 1 * D m 4 4 + (-1) * D m 5 1 + (-1) * D m 5 3 + 1 * D m 6 2 := by

  have e : D (m + 1) 4 2 = timesPhi (D m) 4 2 := rfl
  simp [timesPhi] at e
  omega

theorem s51 (m : Nat) : D (m + 1) 5 1 = 1 * D m 3 1 + (-1) * D m 4 0 + (-1) * D m 4 2 + 5 * D m 5 1 + 1 * D m 5 3 + (-1) * D m 6 0 + (-1) * D m 6 2 + 1 * D m 7 1 := by
  have h0 : D m 5 (-1) = D m 5 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 5 1 = timesPhi (D m) 5 1 := rfl
  simp [timesPhi] at e
  omega

theorem s60 (m : Nat) : D (m + 1) 6 0 = 1 * D m 4 0 + (-2) * D m 5 1 + 4 * D m 6 0 + 2 * D m 6 2 + (-2) * D m 7 1 + 1 * D m 8 0 := by
  have h0 : D m 6 (-2) = D m 6 2 := D_red m _ _ _ _ (by decide)
  have h1 : D m 7 (-1) = D m 7 1 := D_red m _ _ _ _ (by decide)
  have h2 : D m 5 (-1) = D m 5 1 := D_red m _ _ _ _ (by decide)
  have e : D (m + 1) 6 0 = timesPhi (D m) 6 0 := rfl
  simp [timesPhi] at e
  omega
/-- The recurrence, one step along, as a combination of the relations `f0`, ..., `f10`. -/
theorem rec_certificate (n : Nat) : ((n:Int) + 3) * (n + 4) ^ 2 * D (n + 4) 0 0 + (-144*n^3 - 1152*n^2 - 2880*n - 2304) * D (n + 1) 0 0 + (96*n^3 + 864*n^2 + 2544*n + 2472) * D (n + 2) 0 0 + (-19*n^3 - 190*n^2 - 631*n - 696) * D (n + 3) 0 0 = 0 := by
  have f0 : 1 * D (n + 1) 1 1 = (n + 1) * ((-1) * D n 0 0 + 2 * D n 1 1 + 1 * D n 2 2 + (-2) * D n 3 1) := by
    have e := euler n 1 1
    have h0 : D n 0 2 = D n 2 0 := D_red _ _ _ _ _ (by decide)
    have h1 : D n (-1) 1 = D n 1 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [Int.one_mul, e]; congr 1; omega
  have f1 : 1 * D (n + 1) 3 1 = (n + 1) * ((-1) * D n 2 0 + 1 * D n 2 2 + 2 * D n 3 1 + (-2) * D n 3 3 + (-1) * D n 4 0 + 1 * D n 4 2) := by
    have e := euler n 1 3
    have h0 : D n 2 4 = D n 4 2 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 0 2 = D n 2 0 := D_red _ _ _ _ _ (by decide)
    have h2 : D n 0 4 = D n 4 0 := D_red _ _ _ _ _ (by decide)
    have h3 : D n (-1) 3 = D n 3 1 := D_red _ _ _ _ _ (by decide)
    have h4 : D (n + 1) 1 3 = D (n + 1) 3 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1, h2, h3, h4] at e
    rw [Int.one_mul, e]; congr 1; omega
  have f2 : 1 * D (n + 1) 5 1 = (n + 1) * ((-1) * D n 4 0 + 1 * D n 4 2 + 2 * D n 5 1 + (-2) * D n 5 3 + (-1) * D n 6 0 + 1 * D n 6 2) := by
    have e := euler n 1 5
    have h0 : D n 2 4 = D n 4 2 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 0 4 = D n 4 0 := D_red _ _ _ _ _ (by decide)
    have h2 : D n 2 6 = D n 6 2 := D_red _ _ _ _ _ (by decide)
    have h3 : D (n + 1) 1 5 = D (n + 1) 5 1 := D_red _ _ _ _ _ (by decide)
    have h4 : D n (-1) 5 = D n 5 1 := D_red _ _ _ _ _ (by decide)
    have h5 : D n 3 5 = D n 5 3 := D_red _ _ _ _ _ (by decide)
    have h6 : D n 0 6 = D n 6 0 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1, h2, h3, h4, h5, h6] at e
    rw [Int.one_mul, e]; congr 1; omega
  have f3 : 2 * D (n + 1) 2 0 = (n + 1) * (2 * D n 0 0 + (-2) * D n 1 1 + 2 * D n 3 1 + (-2) * D n 4 0) := by
    have e := euler n 2 0
    have h0 : D n 3 (-1) = D n 3 1 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 1 (-1) = D n 1 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [e]; congr 1; omega
  have f4 : 2 * D (n + 1) 2 2 = (n + 1) * ((-1) * D n 1 1 + 2 * D n 2 0 + 1 * D n 3 3 + (-2) * D n 4 2) := by
    have e := euler n 2 2
    have h0 : D n 0 2 = D n 2 0 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 1 3 = D n 3 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [e]; congr 1; omega
  have f5 : 2 * D (n + 1) 4 2 = (n + 1) * ((-1) * D n 3 1 + 1 * D n 3 3 + 2 * D n 4 0 + (-2) * D n 4 4 + (-1) * D n 5 1 + 1 * D n 5 3) := by
    have e := euler n 2 4
    have h0 : D (n + 1) 2 4 = D (n + 1) 4 2 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 0 4 = D n 4 0 := D_red _ _ _ _ _ (by decide)
    have h2 : D n 1 5 = D n 5 1 := D_red _ _ _ _ _ (by decide)
    have h3 : D n 1 3 = D n 3 1 := D_red _ _ _ _ _ (by decide)
    have h4 : D n 3 5 = D n 5 3 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1, h2, h3, h4] at e
    rw [e]; congr 1; omega
  have f6 : 3 * D (n + 1) 3 1 = (n + 1) * (2 * D n 1 1 + (-1) * D n 2 0 + (-1) * D n 2 2 + 1 * D n 4 0 + 1 * D n 4 2 + (-2) * D n 5 1) := by
    have e := euler n 3 1
    simp [dPhi] at e
    rw [e]; congr 1; omega
  have f7 : 3 * D (n + 1) 3 3 = (n + 1) * ((-1) * D n 2 2 + 2 * D n 3 1 + 1 * D n 4 4 + (-2) * D n 5 3) := by
    have e := euler n 3 3
    have h0 : D n 2 4 = D n 4 2 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 1 3 = D n 3 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [e]; congr 1; omega
  have f8 : 4 * D (n + 1) 4 0 = (n + 1) * (2 * D n 2 0 + (-2) * D n 3 1 + 2 * D n 5 1 + (-2) * D n 6 0) := by
    have e := euler n 4 0
    have h0 : D n 3 (-1) = D n 3 1 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 5 (-1) = D n 5 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [e]; congr 1; omega
  have f9 : 4 * D (n + 1) 4 2 = (n + 1) * (2 * D n 2 2 + (-1) * D n 3 1 + (-1) * D n 3 3 + 1 * D n 5 1 + 1 * D n 5 3 + (-2) * D n 6 2) := by
    have e := euler n 4 2
    simp [dPhi] at e
    rw [e]; congr 1; omega
  have f10 : 6 * D (n + 1) 6 0 = (n + 1) * (2 * D n 4 0 + (-2) * D n 5 1 + 2 * D n 7 1 + (-2) * D n 8 0) := by
    have e := euler n 6 0
    have h0 : D n 7 (-1) = D n 7 1 := D_red _ _ _ _ _ (by decide)
    have h1 : D n 5 (-1) = D n 5 1 := D_red _ _ _ _ _ (by decide)
    simp [dPhi] at e
    simp only [h0, h1] at e
    rw [e]; congr 1; omega
  have key : ((n:Int) + 3) * (n + 4) ^ 2 * D (n + 4) 0 0 + (-144*n^3 - 1152*n^2 - 2880*n - 2304) * D (n + 1) 0 0 + (96*n^3 + 864*n^2 + 2544*n + 2472) * D (n + 2) 0 0 + (-19*n^3 - 190*n^2 - 631*n - 696) * D (n + 3) 0 0 + ((-28*n^3 - 180*n^2 - 224*n + 240) * (1 * D (n + 1) 1 1 - ((n:Int) + 1) * ((-1) * D n 0 0 + 2 * D n 1 1 + 1 * D n 2 2 + (-2) * D n 3 1)) + (164*n^2 + 1120*n + 1896) * (1 * D (n + 1) 3 1 - ((n:Int) + 1) * ((-1) * D n 2 0 + 1 * D n 2 2 + 2 * D n 3 1 + (-2) * D n 3 3 + (-1) * D n 4 0 + 1 * D n 4 2)) + (28*n^3 + 296*n^2 + 1036*n + 1200) * (1 * D (n + 1) 5 1 - ((n:Int) + 1) * ((-1) * D n 4 0 + 1 * D n 4 2 + 2 * D n 5 1 + (-2) * D n 5 3 + (-1) * D n 6 0 + 1 * D n 6 2)) + (-14*n^3 - 162*n^2 - 596*n - 684) * (2 * D (n + 1) 2 0 - ((n:Int) + 1) * (2 * D n 0 0 + (-2) * D n 1 1 + 2 * D n 3 1 + (-2) * D n 4 0)) + (28*n^3 + 180*n^2 + 224*n - 240) * (2 * D (n + 1) 2 2 - ((n:Int) + 1) * ((-1) * D n 1 1 + 2 * D n 2 0 + 1 * D n 3 3 + (-2) * D n 4 2)) + (-14*n^3 - 188*n^2 - 786*n - 1044) * (2 * D (n + 1) 4 2 - ((n:Int) + 1) * ((-1) * D n 3 1 + 1 * D n 3 3 + 2 * D n 4 0 + (-2) * D n 4 4 + (-1) * D n 5 1 + 1 * D n 5 3)) + (28*n^3 + 244*n^2 + 684*n + 624) * (3 * D (n + 1) 3 1 - ((n:Int) + 1) * (2 * D n 1 1 + (-1) * D n 2 0 + (-1) * D n 2 2 + 1 * D n 4 0 + 1 * D n 4 2 + (-2) * D n 5 1)) + (-28*n^3 - 188*n^2 - 304*n + 24) * (3 * D (n + 1) 3 3 - ((n:Int) + 1) * ((-1) * D n 2 2 + 2 * D n 3 1 + 1 * D n 4 4 + (-2) * D n 5 3)) + (-14*n^3 - 124*n^2 - 358*n - 336) * (4 * D (n + 1) 4 0 - ((n:Int) + 1) * (2 * D n 2 0 + (-2) * D n 3 1 + 2 * D n 5 1 + (-2) * D n 6 0)) + (14*n^3 + 108*n^2 + 250*n + 156) * (4 * D (n + 1) 4 2 - ((n:Int) + 1) * (2 * D n 2 2 + (-1) * D n 3 1 + (-1) * D n 3 3 + 1 * D n 5 1 + 1 * D n 5 3 + (-2) * D n 6 2)) + (-2*n^2 - 14*n - 24) * (6 * D (n + 1) 6 0 - ((n:Int) + 1) * (2 * D n 4 0 + (-2) * D n 5 1 + 2 * D n 7 1 + (-2) * D n 8 0))) = 0 := by
    simp only [s00, s11, s20, s22, s31, s33, s40, s42, s51, s60]
    clear f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
    grind
  simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, Int.sub_self, Int.mul_zero, Int.add_zero] at key
  exact key

/-- `W(n)` satisfies the recurrence in the paper. -/
theorem w_recurrence : WRecurrence := by
  have w0 : W 0 = 1 := by decide +kernel
  have w1 : W 1 = 4 := by decide +kernel
  have w2 : W 2 = 24 := by decide +kernel
  have w3 : W 3 = 184 := by decide +kernel
  refine ⟨w0, w1, w2, fun n => ?_⟩
  cases n with
  | zero => simp [w0, w1, w2, w3]
  | succ n =>
    have h : _ = (0 : Int) := rec_certificate n
    have e (k : Nat) : D k 0 0 = W k := rfl
    simp only [e] at h
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega]
    push_cast
    grind

#print axioms w_recurrence
end DieWalks
