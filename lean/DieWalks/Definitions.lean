/-
The definition of a(n), OEIS A403386, and the statements we want to prove about
a(n).  Everything in this file must be read and believed by a person; Lean
cannot check that it says what we mean.
-/
import DieWalks.RecurrenceCoefficients
import DieWalks.ARecurrenceCoefficients
namespace DieWalks

/-- The four ways to roll the die over a bottom edge. -/
inductive Roll where
  | north | south | east | west
  deriving DecidableEq, Repr

/-- A die on the grid: its square, and the number showing on each side. -/
structure Die where
  x : Int      -- squares east of the start
  y : Int      -- squares north of the start
  top : Nat
  bottom : Nat
  north : Nat
  south : Nat
  east : Nat
  west : Nat
  deriving DecidableEq, Repr

/-- The die before any roll.  Opposite sides add up to 7. -/
def start : Die :=
  { x := 0, y := 0, top := 1, bottom := 6, north := 2, south := 5, east := 3, west := 4 }

/-- One roll.  Rolling north moves the die one square north; the top side
becomes the north side, the north side the bottom, and so on.  The two sides
on the axis of the roll stay where they are. -/
def Die.roll (d : Die) : Roll → Die
  | .north => { d with y := d.y + 1, north := d.top, bottom := d.north, south := d.bottom, top := d.south }
  | .south => { d with y := d.y - 1, south := d.top, bottom := d.south, north := d.bottom, top := d.north }
  | .east  => { d with x := d.x + 1, east := d.top, bottom := d.east, west := d.bottom, top := d.west }
  | .west  => { d with x := d.x - 1, west := d.top, bottom := d.west, east := d.bottom, top := d.east }

/-- The die after a sequence of rolls, first roll first. -/
def after (w : List Roll) : Die := w.foldl Die.roll start

/-- The die is restored: same square, and the same number on every side. -/
def Restored (w : List Roll) : Prop := after w = start

instance (w : List Roll) : Decidable (Restored w) := inferInstanceAs (Decidable (_ = _))

/-- Every sequence of `m` rolls. -/
def walks : Nat → List (List Roll)
  | 0 => [[]]
  | m + 1 => [Roll.north, .south, .east, .west].flatMap fun r => (walks m).map (r :: ·)

/-- The sequence A403386: the number of sequences of `2n` rolls that restore the die. -/
def a (n : Nat) : Nat := (walks (2 * n)).countP fun w => Restored w

/-- The number of sequences of `2n` rolls that return the die to its starting
square, facing any way. -/
def returns (n : Nat) : Nat := (walks (2 * n)).countP fun w => (after w).x = 0 ∧ (after w).y = 0

/-- The proportion `a n / returns n` tends to 1/12.  In whole numbers: however
large `k` is, from some `n` on, `12 * a n` differs from `returns n` by at most
the fraction `1/k` of `returns n`.  Proved in `OneInTwelveProof.lean`. -/
def OneInTwelve : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, n ≥ N →
    k * (12 * (a n : Int) - returns n).natAbs ≤ returns n

/-! ### The restoration equation, 12 a(n) = B(n)^2 + 2 W(n) + 3 T(n)

The paper writes `W(n)` and `T(n)` as averages over two angles θ and φ.  Put
`ξ = e^{iθ}` and `η = e^{iφ}`.  Then the quantities averaged are polynomials in
`ξ, ξ⁻¹, η, η⁻¹`, and the average of such a polynomial is its constant term.
Here `W(n)` and `T(n)` are defined as those constant terms. -/

/-- A polynomial in `ξ, ξ⁻¹, η, η⁻¹`: `p i j` is the coefficient of `ξ^i η^j`. -/
abbrev Laurent := Int → Int → Int

def Laurent.zero : Laurent := fun _ _ => 0
def Laurent.one : Laurent := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Apply `f` to `x`, `n` times. -/
def power {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (power f n x)

/-- Multiplication by `Φ = 4cos²θ + 4cos²φ - 4cosθcosφ`, which is
`4 + ξ² + ξ⁻² + η² + η⁻² - ξη - ξη⁻¹ - ξ⁻¹η - ξ⁻¹η⁻¹`. -/
def timesPhi (p : Laurent) : Laurent := fun i j =>
  4 * p i j + p (i - 2) j + p (i + 2) j + p i (j - 2) + p i (j + 2)
    - p (i - 1) (j - 1) - p (i - 1) (j + 1) - p (i + 1) (j - 1) - p (i + 1) (j + 1)

/-- `W(n)`, the constant term of `Φ^n`. -/
def W (n : Nat) : Int := power timesPhi n Laurent.one 0 0

/-- A column of three polynomials. -/
structure Column where
  (u v w : Laurent)

/-- Multiplication by the paper's matrix `M`, whose rows are
`(2cosφ, 0, 2i sinθ)`, `(0, 2cosθ, 2i sinφ)`, `(-2i sinθ, -2i sinφ, 0)`.
Here `2cosθ = ξ + ξ⁻¹`, `2i sinθ = ξ - ξ⁻¹`, and the same for `φ` and `η`. -/
def timesM (c : Column) : Column where
  u i j := (c.u i (j - 1) + c.u i (j + 1)) + (c.w (i - 1) j - c.w (i + 1) j)
  v i j := (c.v (i - 1) j + c.v (i + 1) j) + (c.w i (j - 1) - c.w i (j + 1))
  w i j := - (c.u (i - 1) j - c.u (i + 1) j) - (c.v i (j - 1) - c.v i (j + 1))

/-- `T(n)`, the constant term of the trace of `M^(2n)`: each term takes one
column of the identity matrix, multiplies by `M` `2n` times, and reads the
diagonal entry. -/
def T (n : Nat) : Int :=
  (power timesM (2 * n) ⟨.one, .zero, .zero⟩).u 0 0 +
  (power timesM (2 * n) ⟨.zero, .one, .zero⟩).v 0 0 +
  (power timesM (2 * n) ⟨.zero, .zero, .one⟩).w 0 0

/-- Binomial coefficients, by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The restoration equation of the paper.  Proved in `RestorationEquationProof.lean`. -/
def RestorationEquation : Prop :=
  ∀ n : Nat, 12 * (a n : Int) = (binom (2 * n) n : Int) ^ 2 + 2 * W n + 3 * T n

/-- The recurrence for `W(n)`, with its starting values.  Proved in `WRecurrenceProof.lean`. -/
def WRecurrence : Prop :=
  W 0 = 1 ∧ W 1 = 4 ∧ W 2 = 24 ∧ ∀ n : Nat,
    ((n : Int) + 2) * (n + 3) ^ 2 * W (n + 3) =
      (n + 2) * (19 * n ^ 2 + 95 * n + 118) * W (n + 2)
        - 24 * (4 * n ^ 3 + 24 * n ^ 2 + 46 * n + 29) * W (n + 1)
        + 144 * (n + 1) ^ 2 * (n + 3) * W n

/-- `W(n)` as a single sum, over `m` from 0 to `n`.  The paper starts at `m = ⌈n/2⌉`;
the terms before that are 0, because `binom m (n - m) = 0` when `m < n - m`.
Proved in `WSumProof.lean`. -/
def WSum : Prop :=
  ∀ n : Nat, W n = ((List.range (n + 1)).map fun m =>
    (binom (2 * m) m : Int) ^ 2 * binom m (n - m) * (-3) ^ (n - m)).sum

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The super Catalan numbers, `(2j)! (2q)! / (j! q! (j+q)!)`. -/
def superCatalan (j q : Nat) : Rat :=
  (factorial (2 * j) * factorial (2 * q) : Nat) / (factorial j * factorial q * factorial (j + q) : Nat)

/-- All `(j, k, p, q)` with `j + k + p + q = n` and `j + k ≥ 1`. -/
def quadruples (n : Nat) : List (Nat × Nat × Nat × Nat) :=
  let r := List.range (n + 1)
  (r.flatMap fun j => r.flatMap fun k => r.flatMap fun p => r.map fun q => (j, k, p, q)).filter
    fun (j, k, p, q) => j + k + p + q = n ∧ j + k ≥ 1

/-- `T(n)` as an explicit sum.  In `r + m - 1` the subtraction stops at 0, so
`binom (r + m - 1) m` is 1 if `m = 0`, and is 0 if `r = 0 < m`, as the paper requires.
Proved in `TSumProof.lean`. -/
def TSum : Prop :=
  ∀ n : Nat, n ≥ 1 → (T n : Rat) = 2 * binom (2 * n) n + 2 * n *
    ((quadruples n).map fun (j, k, p, q) =>
      1 / ((j + k : Nat) : Rat) * binom (j + k) j * binom (j + 2 * p - 1) (2 * p)
        * binom (k + 2 * q - 1) (2 * q) * superCatalan j q * superCatalan k p).sum

/-- The value of a polynomial, given by its coefficients, constant term first. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: p, z => c + z * evalPoly p z

/-- The recurrence of order 7 for `T(n)`: `p_0(n) T(n) + ... + p_7(n) T(n+7) = 0`.  The leading
coefficient `p_7(n)` is never 0, so the recurrence determines `T(n+7)`.
Proved in `TRecurrenceProof.lean`. -/
def TRecurrence : Prop :=
  (∀ n : Nat, ((List.range 8).map fun i => evalPoly (recurrenceT.getD i []) n * T (n + i)).sum = 0) ∧
  ∀ n : Nat, evalPoly (recurrenceT.getD 7 []) n ≠ 0

/-- The recurrence of order 14 for `a(n)`: `q_0(n) a(n) + ... + q_14(n) a(n+14) = 0`.  The leading
coefficient `q_14(n)` is never 0.  Proved in `ARecurrenceProof.lean`. -/
def ARecurrence : Prop :=
  (∀ n : Nat, ((List.range 15).map fun i => evalPoly (recurrenceA.getD i []) n * (a (n + i) : Int)).sum = 0) ∧
  ∀ n : Nat, evalPoly (recurrenceA.getD 14 []) n ≠ 0

end DieWalks
