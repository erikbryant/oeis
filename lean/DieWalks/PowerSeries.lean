/- Formal power series over a commutative ring: just enough for the sum for `T(n)`.
Nothing here needs to be trusted. -/
namespace DieWalks
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

section Sums
variable {R : Type} [CommRing R]

/-- `f 0 + ... + f (N-1)`. -/
def rsum : Nat → (Nat → R) → R
  | 0, _ => 0
  | N + 1, f => rsum N f + f N

theorem rsum_congr (N) (f g : Nat → R) (h : ∀ i, i < N → f i = g i) : rsum N f = rsum N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [rsum]; rw [ih fun i hi => h i (by omega), h N (by omega)]

theorem rsum_add (N) (f g : Nat → R) : rsum N (fun i => f i + g i) = rsum N f + rsum N g := by
  induction N with
  | zero => simp only [rsum]; grind
  | succ N ih => simp only [rsum, ih]; grind

theorem rsum_mul (N) (c : R) (f : Nat → R) : rsum N (fun i => c * f i) = c * rsum N f := by
  induction N with
  | zero => simp only [rsum]; grind
  | succ N ih => simp only [rsum, ih]; grind

theorem rsum_mul_right (N) (c : R) (f : Nat → R) : rsum N (fun i => f i * c) = rsum N f * c := by
  induction N with
  | zero => simp only [rsum]; grind
  | succ N ih => simp only [rsum, ih]; grind

theorem rsum_zero (N) (f : Nat → R) (h : ∀ i, i < N → f i = 0) : rsum N f = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [rsum]; rw [ih fun i hi => h i (by omega), h N (by omega)]; grind

theorem rsum_front (N) (f : Nat → R) : rsum (N + 1) f = f 0 + rsum N fun i => f (i + 1) := by
  induction N with
  | zero => simp only [rsum]; grind
  | succ N ih => rw [rsum, ih]; simp only [rsum]; grind

theorem rsum_reverse (n) : ∀ f : Nat → R, rsum (n + 1) f = rsum (n + 1) fun i => f (n - i) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    have r : rsum (n + 1 + 1) (fun i => f (n + 1 - i)) =
        rsum (n + 1) (fun i => f (n + 1 - i)) + f (n + 1 - (n + 1)) := rfl
    rw [rsum_front, ih fun i => f (i + 1), r,
      rsum_congr (n + 1) (fun i => f (n - i + 1)) (fun i => f (n + 1 - i))
        fun i hi => by rw [show n - i + 1 = n + 1 - i by omega]]
    rw [show n + 1 - (n + 1) = 0 by omega]; grind

/-- Summing over a triangle by diagonals or by rows. -/
theorem rsum_triangle (F : Nat → Nat → R) (n) :
    rsum (n + 1) (fun i => rsum (i + 1) fun j => F j (i - j)) =
    rsum (n + 1) (fun j => rsum (n - j + 1) fun k => F j k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum, ih]
    have e : rsum (n + 1 + 1) (fun j => rsum (n + 1 - j + 1) fun k => F j k) =
        rsum (n + 1) (fun j => rsum (n - j + 1) (fun k => F j k) + F j (n + 1 - j)) + F (n + 1) 0 := by
      rw [rsum, rsum_congr (n + 1) _ (fun j => rsum (n - j + 1) (fun k => F j k) + F j (n + 1 - j))]
      · rw [show n + 1 - (n + 1) = 0 by omega]; simp only [rsum]; grind
      · intro j hj
        rw [show n + 1 - j + 1 = (n - j + 1) + 1 by omega, rsum, show n - j + 1 = n + 1 - j by omega]
    rw [e, rsum_add]
    simp only [rsum]
    rw [show n + 1 - (n + 1) = 0 by omega]; grind

end Sums

/-- A formal power series, given by its coefficients. -/
@[ext] structure PS (R : Type) where
  coeff : Nat → R

namespace PS
variable {R : Type} [CommRing R]

/-- A constant series. -/
def C (c : R) : PS R := ⟨fun n => if n = 0 then c else 0⟩
/-- The variable. -/
def X : PS R := ⟨fun n => if n = 1 then 1 else 0⟩

instance : Add (PS R) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
instance : Neg (PS R) := ⟨fun f => ⟨fun n => - f.coeff n⟩⟩
instance : Sub (PS R) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
instance : Mul (PS R) := ⟨fun f g => ⟨fun n => rsum (n + 1) fun i => f.coeff i * g.coeff (n - i)⟩⟩

theorem coeff_add (f g : PS R) (n) : (f + g).coeff n = f.coeff n + g.coeff n := rfl
theorem coeff_neg (f : PS R) (n) : (-f).coeff n = - f.coeff n := rfl
theorem coeff_sub (f g : PS R) (n) : (f - g).coeff n = f.coeff n - g.coeff n := rfl
theorem coeff_mul (f g : PS R) (n) :
    (f * g).coeff n = rsum (n + 1) fun i => f.coeff i * g.coeff (n - i) := rfl
theorem coeff_C (c : R) (n) : (C c).coeff n = if n = 0 then c else 0 := rfl

theorem mul_comm' (f g : PS R) : f * g = g * f := by
  ext n
  rw [coeff_mul, rsum_reverse, coeff_mul]
  apply rsum_congr; intro i hi
  rw [show n - (n - i) = i by omega]; grind

theorem coeff_C_mul (c : R) (f : PS R) (n) : (C c * f).coeff n = c * f.coeff n := by
  rw [coeff_mul, rsum_front, rsum_zero n]
  · simp only [coeff_C, ite_true, Nat.sub_zero]; grind
  · intro i hi; simp only [coeff_C, Nat.succ_ne_zero, ite_false]; grind

def pow (f : PS R) : Nat → PS R
  | 0 => C 1
  | n + 1 => pow f n * f

instance : CommRing (PS R) where
  natCast := ⟨fun n => C (n : R)⟩
  ofNat n := ⟨C (OfNat.ofNat n)⟩
  nsmul := ⟨fun n f => C (n : R) * f⟩
  npow := ⟨pow⟩
  intCast := ⟨fun z => C (z : R)⟩
  zsmul := ⟨fun z f => C (z : R) * f⟩
  add_zero f := by ext n; show f.coeff n + (C (0 : R)).coeff n = _; rw [coeff_C]; split <;> grind
  add_comm f g := by ext n; simp only [coeff_add]; grind
  add_assoc f g h := by ext n; simp only [coeff_add]; grind
  mul_assoc f g h := by
    ext n
    simp only [coeff_mul]
    have l := rsum_triangle (fun j k => f.coeff j * g.coeff k * h.coeff (n - (j + k))) n
    rw [rsum_congr (n + 1) _ (fun i => rsum (i + 1) fun j => f.coeff j * g.coeff (i - j) * h.coeff (n - (j + (i - j))))
      (fun i _ => by
        rw [← rsum_mul_right]; apply rsum_congr; intro j hj
        rw [show j + (i - j) = i by omega]), l]
    apply rsum_congr; intro j hj
    rw [← rsum_mul]; apply rsum_congr; intro k hk
    rw [show n - (j + k) = n - j - k by omega]; grind
  mul_one f := by rw [mul_comm']; ext n; exact (coeff_C_mul 1 f n).trans (by grind)
  one_mul f := by ext n; exact (coeff_C_mul 1 f n).trans (by grind)
  mul_comm := mul_comm'
  left_distrib f g h := by
    ext n; simp only [coeff_mul, coeff_add]; rw [← rsum_add]
    apply rsum_congr; intro i _; grind
  right_distrib f g h := by
    ext n; simp only [coeff_mul, coeff_add]; rw [← rsum_add]
    apply rsum_congr; intro i _; grind
  zero_mul f := by
    ext n; refine (coeff_C_mul 0 f n).trans ?_
    show _ = (C (0 : R)).coeff n; rw [coeff_C]; split <;> grind
  mul_zero f := by
    rw [mul_comm']; ext n; refine (coeff_C_mul 0 f n).trans ?_
    show _ = (C (0 : R)).coeff n; rw [coeff_C]; split <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ a := by
    ext n; show (C (OfNat.ofNat (a + 1) : R)).coeff n = (C (OfNat.ofNat a : R)).coeff n + (C (1 : R)).coeff n
    simp only [coeff_C]; split
    · exact Semiring.ofNat_succ a
    · grind
  ofNat_eq_natCast a := by
    show C (OfNat.ofNat a : R) = C (a : R); rw [Semiring.ofNat_eq_natCast]
  neg_add_cancel f := by
    ext n; show - f.coeff n + f.coeff n = (C (0 : R)).coeff n; rw [coeff_C]; split <;> grind
  sub_eq_add_neg f g := by ext n; simp only [coeff_sub, coeff_add, coeff_neg]; grind
  neg_zsmul z f := by
    ext n; show (C ((-z : Int) : R) * f).coeff n = - (C (z : R) * f).coeff n
    rw [coeff_C_mul, coeff_C_mul, Ring.intCast_neg]; grind
  zsmul_natCast_eq_nsmul a f := by
    show C (((a : Int)) : R) * f = C (a : R) * f; rw [Ring.intCast_natCast]
  intCast_ofNat a := by
    show C ((OfNat.ofNat a : Int) : R) = C (OfNat.ofNat a : R); rw [Ring.intCast_ofNat]
  intCast_neg z := by
    ext n; show (C ((-z : Int) : R)).coeff n = - (C (z : R)).coeff n
    simp only [coeff_C]; split
    · exact Ring.intCast_neg z
    · grind

theorem coeff_zero (n) : (0 : PS R).coeff n = 0 := by
  show (C (0 : R)).coeff n = 0; rw [coeff_C]; split <;> rfl
theorem coeff_one (n) : (1 : PS R).coeff n = if n = 0 then 1 else 0 := rfl

theorem coeff_X_mul_zero (f : PS R) : (X * f).coeff 0 = 0 := by
  rw [coeff_mul]; simp only [rsum, X]; simp only [Nat.zero_ne_one, ite_false]; grind
theorem coeff_X_mul (f : PS R) (n) : (X * f).coeff (n + 1) = f.coeff n := by
  rw [coeff_mul, rsum_front, rsum_front, rsum_zero n]
  · simp only [X, Nat.zero_ne_one, ite_false, Nat.zero_add, ite_true, show n + 1 - 1 = n by omega]; grind
  · intro i _; simp only [X, show ¬ i + 1 + 1 = 1 by omega, ite_false]; grind

theorem C_add (a b : R) : (C (a + b) : PS R) = C a + C b := by
  ext n; simp only [coeff_add, coeff_C]; split <;> grind
theorem C_mul (a b : R) : (C (a * b) : PS R) = C a * C b := by
  ext n; rw [coeff_C_mul]; simp only [coeff_C]; split <;> grind

/-- `X d/dX`. -/
def theta (f : PS R) : PS R := ⟨fun n => (n : R) * f.coeff n⟩

theorem theta_add (f g : PS R) : theta (f + g) = theta f + theta g := by
  ext n; simp only [theta, coeff_add]; grind
theorem theta_sub (f g : PS R) : theta (f - g) = theta f - theta g := by
  ext n; simp only [theta, coeff_sub]; grind
theorem theta_mul (f g : PS R) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  simp only [theta, coeff_mul, coeff_add]
  rw [← rsum_mul, ← rsum_add]
  apply rsum_congr; intro i hi
  have : (n : R) = (i : R) + ((n - i : Nat) : R) := by
    rw [← Semiring.natCast_add, show i + (n - i) = n by omega]
  rw [this]; grind
theorem theta_C (c : R) : theta (C c) = 0 := by
  ext n; rw [coeff_zero]; simp only [theta, coeff_C]; split
  · rename_i h; subst h; have : ((0 : Nat) : R) = 0 := Semiring.natCast_zero
    rw [this]; grind
  · grind
theorem theta_X : theta (X : PS R) = X := by
  ext n; simp only [theta, X]; split
  · rename_i h; subst h; have : ((1 : Nat) : R) = 1 := Semiring.natCast_one
    rw [this]; grind
  · grind

/-- A series can be cancelled if its constant term is 1. -/
theorem eq_zero_of_mul (d f : PS R) (hd : d.coeff 0 = 1) (N) (h : ∀ n, n < N → (d * f).coeff n = 0) :
    ∀ n, n < N → f.coeff n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    have := h n hn
    rw [coeff_mul, rsum_front, rsum_zero n] at this
    · rw [hd, Nat.sub_zero] at this; grind
    · intro i hi; rw [ih (n - (i + 1)) (by omega) (by omega)]; grind

end PS
end DieWalks
