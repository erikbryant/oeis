/- The proof that `T(n)` is the explicit sum in the paper.  Nothing here needs to be trusted.

It follows the paper.  `T(n)` is the average of `tr M^(2n)`, a polynomial in
`α = 2cosθ` and `β = 2cosφ`.  The determinant of `1 - xM` factors as
`(1 - xα)(1 - xβ)(1 - σ - τ)`, and the traces are the coefficients of its
logarithmic derivative (`log_deriv`).  Expanding `(σ + τ)^r` and averaging each
term gives the sum.  Working with `x s'/(1 - s)` in place of `-log(1 - s)` keeps
every coefficient a whole number until the last step. -/
import DieWalks.PowerSeries
import DieWalks.OneInTwelveProof
namespace DieWalks
open Lean.Grind PS

section InRing
attribute [local instance] Semiring.natCast Ring.intCast

/-! ### `T(n)` and polynomials in `α = 2cosθ` and `β = 2cosφ` -/

/-- Multiplication by `α = ξ + ξ⁻¹` and by `β = η + η⁻¹`. -/
def opA (p : Laurent) : Laurent := fun i j => p (i - 1) j + p (i + 1) j
def opB (p : Laurent) : Laurent := fun i j => p i (j - 1) + p i (j + 1)

theorem power_comm {α : Type} (f : α → α) (n : Nat) (x : α) : power f n (f x) = f (power f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, ih]

theorem opA_opB (p : Laurent) : opA (opB p) = opB (opA p) := by
  funext i j; simp only [opA, opB]; omega

theorem opA_powB (n : Nat) (p : Laurent) : power opB n (opA p) = opA (power opB n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power, ih, opA_opB]

/-- The constant term of `α^a β^b p`. -/
def ct (a b : Nat) (p : Laurent) : Int := power opA a (power opB b p) 0 0

theorem ct_A (a b p) : ct a b (opA p) = ct (a + 1) b p := by
  unfold ct; rw [opA_powB, power_comm]; rfl
theorem ct_B (a b p) : ct a b (opB p) = ct a (b + 1) p := by
  unfold ct; rw [power_comm]; rfl

theorem powA_lin (n : Nat) (c d : Int) (p q : Laurent) :
    power opA n (fun i j => c * p i j + d * q i j) =
    fun i j => c * power opA n p i j + d * power opA n q i j := by
  induction n with
  | zero => rfl
  | succ n ih => funext i j; simp only [power, ih, opA]; grind
theorem powB_lin (n : Nat) (c d : Int) (p q : Laurent) :
    power opB n (fun i j => c * p i j + d * q i j) =
    fun i j => c * power opB n p i j + d * power opB n q i j := by
  induction n with
  | zero => rfl
  | succ n ih => funext i j; simp only [power, ih, opB]; grind

theorem ct_lin (a b) (c d : Int) (p q : Laurent) :
    ct a b (fun i j => c * p i j + d * q i j) = c * ct a b p + d * ct a b q := by
  unfold ct; rw [powB_lin, powA_lin]

/-- The coefficients of `(ξ + ξ⁻¹)^m`. -/
def wk : Nat → Int → Int
  | 0, i => if i = 0 then 1 else 0
  | m + 1, i => wk m (i - 1) + wk m (i + 1)

/-- The average of `(2cosθ)^m`. -/
def av (m : Nat) : Int := wk m 0

theorem wk_ch (m : Nat) : ∀ k : Int, wk m (2 * k - m) = ch m k := by
  induction m with
  | zero => intro k; rw [ch_zero]; simp only [wk]; split <;> split <;> omega
  | succ m ih =>
    intro k
    rw [ch_succ, ← ih (k - 1), ← ih k]
    simp only [wk]
    rw [show 2 * k - ((m + 1 : Nat) : Int) - 1 = 2 * (k - 1) - m by omega,
      show 2 * k - ((m + 1 : Nat) : Int) + 1 = 2 * k - m by omega]

theorem wk_odd (m : Nat) : ∀ i : Int, (m + i) % 2 = 1 → wk m i = 0 := by
  induction m with
  | zero => intro i h; simp only [wk]; rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro i h; simp only [wk]
    rw [ih (i - 1) (by omega), ih (i + 1) (by omega)]; rfl

theorem av_even (q : Nat) : av (2 * q) = binom (2 * q) q := by
  have h := wk_ch (2 * q) q
  rw [show 2 * (q : Int) - ((2 * q : Nat) : Int) = 0 by omega] at h
  unfold av; rw [h]; simp [ch]
theorem av_odd (q : Nat) : av (2 * q + 1) = 0 := wk_odd _ _ (by omega)

theorem ct_one (a b : Nat) : ct a b Laurent.one = av a * av b := by
  have hB : ∀ b, power opB b Laurent.one = fun i j => wk 0 i * wk b j := by
    intro b
    induction b with
    | zero => funext i j; simp only [power, Laurent.one, wk]; by_cases hi : i = 0 <;> simp [hi]
    | succ b ih => funext i j; simp only [power, ih, opB, wk]; grind
  have hA : ∀ a, power opA a (power opB b Laurent.one) = fun i j => wk a i * wk b j := by
    intro a
    induction a with
    | zero => exact hB b
    | succ a ih => funext i j; simp only [power, ih, opA, wk]; grind
  unfold ct; rw [hA]; rfl

/-- The trace of `M^m`. -/
def trM (m : Nat) : Laurent := fun i j => (C1 m).u i j + (C2 m).v i j + (C3 m).w i j

/-- The characteristic polynomial of `M`, applied to a column. -/
theorem cayley (c : Column) (i j : Int) :
    let c1 := timesM c; let c2 := timesM c1; let c3 := timesM c2
    let f := fun (p0 p1 p2 p3 : Laurent) => p3 i j = opA p2 i j + opB p2 i j
      - (opA (opB p1) i j + opA (opA p1) i j + opB (opB p1) i j - 8 * p1 i j)
      + (opA (opA (opA p0)) i j + opB (opB (opB p0)) i j - 4 * opA p0 i j - 4 * opB p0 i j)
    f c.u c1.u c2.u c3.u ∧ f c.v c1.v c2.v c3.v ∧ f c.w c1.w c2.w c3.w := by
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
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [timesM, opA, opB, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4] <;> omega

theorem trM_rec (m : Nat) (i j : Int) : trM (m + 3) i j =
    opA (trM (m + 2)) i j + opB (trM (m + 2)) i j
      - (opA (opB (trM (m + 1))) i j + opA (opA (trM (m + 1))) i j + opB (opB (trM (m + 1))) i j - 8 * trM (m + 1) i j)
      + (opA (opA (opA (trM m))) i j + opB (opB (opB (trM m))) i j - 4 * opA (trM m) i j - 4 * opB (trM m) i j) := by
  have h1 := (cayley (C1 m) i j).1
  have h2 := (cayley (C2 m) i j).2.1
  have h3 := (cayley (C3 m) i j).2.2
  simp only [← C1_succ, ← C2_succ, ← C3_succ] at h1 h2 h3
  rw [show m + 1 + 1 = m + 2 by rfl, show m + 2 + 1 = m + 3 by rfl] at h1 h2 h3
  simp only [trM, h1, h2, h3, opA, opB]
  omega

theorem T_eq_ct (n : Nat) : T n = ct 0 0 (trM (2 * n)) := rfl

theorem ct_add (a b) (p q : Laurent) : ct a b (fun i j => p i j + q i j) = ct a b p + ct a b q := by
  have := ct_lin a b 1 1 p q; simpa using this
theorem ct_sub (a b) (p q : Laurent) : ct a b (fun i j => p i j - q i j) = ct a b p - ct a b q := by
  have := ct_lin a b 1 (-1) p q
  simp only [Int.one_mul, Int.neg_one_mul, ← Int.sub_eq_add_neg] at this; exact this
theorem ct_smul (a b) (c : Int) (p : Laurent) : ct a b (fun i j => c * p i j) = c * ct a b p := by
  have := ct_lin a b c 0 p p; simpa using this

theorem ct_rec (m a b : Nat) : ct a b (trM (m + 3)) =
    ct (a + 1) b (trM (m + 2)) + ct a (b + 1) (trM (m + 2))
      - (ct (a + 1) (b + 1) (trM (m + 1)) + ct (a + 2) b (trM (m + 1)) + ct a (b + 2) (trM (m + 1))
          - 8 * ct a b (trM (m + 1)))
      + (ct (a + 3) b (trM m) + ct a (b + 3) (trM m) - 4 * ct (a + 1) b (trM m) - 4 * ct a (b + 1) (trM m)) := by
  have e : trM (m + 3) = _ := funext fun i => funext fun j => trM_rec m i j
  rw [e]
  simp only [ct_add, ct_sub, ct_smul]
  have eA (a b p) : ct a b (fun i j => opA p i j) = ct (a + 1) b p := ct_A a b p
  have eB (a b p) : ct a b (fun i j => opB p i j) = ct a (b + 1) p := ct_B a b p
  have e0 (a b m) : ct a b (fun i j => trM m i j) = ct a b (trM m) := rfl
  simp only [eA, eB]

theorem trM_zero : trM 0 = fun i j => 3 * Laurent.one i j := by
  funext i j; show Laurent.one i j + Laurent.one i j + Laurent.one i j = _; omega
theorem trM_one : trM 1 = fun i j => opA Laurent.one i j + opB Laurent.one i j := by
  funext i j; simp only [trM, C1, C2, C3, power, timesM, Laurent.zero, opA, opB]; omega
theorem trM_two : trM 2 = fun i j => 16 * Laurent.one i j - opA (opA Laurent.one) i j - opB (opB Laurent.one) i j := by
  funext i j; simp only [trM, C1, C2, C3, power, timesM, Laurent.zero, opA, opB]
  have a1 : ∀ z : Int, z - 1 + 1 = z := by omega
  have a2 : ∀ z : Int, z + 1 - 1 = z := by omega
  simp only [a1, a2]
  omega

/-! ### The same traces in a ring of power series -/

/-- Series in `α`. -/
abbrev P1 := PS Int
/-- Series in `β` whose coefficients are series in `α`. -/
abbrev P2 := PS P1
/-- Series in `x` whose coefficients are series in `α` and `β`. -/
abbrev P3 := PS P2

def al : P2 := C X
def be : P2 := X

/-- `tr (M^m)`, by the characteristic polynomial. -/
def tr : Nat → P2
  | 0 => 3
  | 1 => al + be
  | 2 => 16 - al * al - be * be
  | m + 3 => (al + be) * tr (m + 2) - (al * be + al * al + be * be - 8) * tr (m + 1)
      + (al * al * al + be * be * be - 4 * al - 4 * be) * tr m

section Average
variable {R : Type} [CommRing R]

/-- Replace each power of the variable by its average.  Exact below degree `N`. -/
def avg (N : Nat) (f : PS R) : R := rsum N fun i => (av i : R) * f.coeff i

theorem avg_add (N) (f g : PS R) : avg N (f + g) = avg N f + avg N g := by
  unfold avg; rw [← rsum_add]; apply rsum_congr; intro i _; rw [coeff_add]; grind
theorem avg_C_mul (N) (c : R) (f : PS R) : avg N (C c * f) = c * avg N f := by
  unfold avg; rw [← rsum_mul]; apply rsum_congr; intro i _; rw [coeff_C_mul]; grind
theorem avg_sub (N) (f g : PS R) : avg N (f - g) = avg N f - avg N g := by
  have := avg_C_mul N (-1 : R) g
  have e : f - g = f + C (-1) * g := by
    ext n; rw [coeff_add, coeff_C_mul, coeff_sub]; grind
  rw [e, avg_add, this]; grind
theorem avg_int (N) (z : Int) (f : PS R) : avg N ((z : PS R) * f) = (z : R) * avg N f := avg_C_mul N _ f
theorem avg_nat (N) (z : Nat) (f : PS R) : avg N ((z : PS R) * f) = (z : R) * avg N f := avg_C_mul N _ f

theorem rsum_single (N k) (hk : k < N) (f : Nat → R) (h : ∀ i, i ≠ k → f i = 0) : rsum N f = f k := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [rsum]
    by_cases e : k = N
    · subst e; rw [rsum_zero k f fun i hi => h i (by omega)]; grind
    · rw [ih (by omega), h N (by omega)]; grind

theorem coeff_X_pow (k) : ∀ n, ((X : PS R) ^ k).coeff n = if n = k then 1 else 0 := by
  induction k with
  | zero => intro n; rw [Semiring.pow_zero]; rfl
  | succ k ih =>
    intro n
    rw [show (X : PS R) ^ (k + 1) = X * X ^ k from by
      rw [Semiring.pow_succ, CommSemiring.mul_comm]]
    cases n with
    | zero => rw [coeff_X_mul_zero]; rfl
    | succ n => rw [coeff_X_mul, ih]; by_cases h : n = k <;> simp [h]

theorem avg_X_pow (N k) (hk : k < N) : avg N ((X : PS R) ^ k) = (av k : R) := by
  unfold avg
  rw [rsum_single N k hk]
  · rw [coeff_X_pow]; simp only [ite_true]; grind
  · intro i hi; rw [coeff_X_pow, ite_eq_right hi]; grind

theorem C_pow (c : R) (k : Nat) : (C (c ^ k) : PS R) = C c ^ k := by
  induction k with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | succ k ih => rw [Semiring.pow_succ, Semiring.pow_succ, C_mul, ih]
end Average

/-- The average over both angles. -/
def Av (N : Nat) (f : P2) : Int := avg N (avg N f)

theorem Av_add (N f g) : Av N (f + g) = Av N f + Av N g := by unfold Av; rw [avg_add, avg_add]
theorem Av_sub (N f g) : Av N (f - g) = Av N f - Av N g := by unfold Av; rw [avg_sub, avg_sub]
theorem Av_int (N) (z : Int) (f) : Av N ((z : P2) * f) = z * Av N f := by
  unfold Av; rw [avg_int, avg_int]; rfl

/-- `α^a β^b`. -/
def mono (a b : Nat) : P2 := al ^ a * be ^ b

theorem mono_A (a b) : mono (a + 1) b = mono a b * al := by unfold mono; rw [Semiring.pow_succ]; grind
theorem mono_B (a b) : mono a (b + 1) = mono a b * be := by unfold mono; rw [Semiring.pow_succ]; grind

theorem Av_split (N) (p : P1) (f : P2) (z : Int) (h : avg N f = (z : P1)) : Av N (C p * f) = z * avg N p := by
  unfold Av; rw [avg_C_mul, h, CommSemiring.mul_comm, avg_int]; rfl

theorem Av_mono (N a b) (ha : a < N) (hb : b < N) : Av N (mono a b) = av a * av b := by
  have e : mono a b = C ((X : P1) ^ a) * (X : P2) ^ b := by unfold mono al be; rw [C_pow]
  rw [e, Av_split N _ _ (av b) (avg_X_pow N b hb), avg_X_pow N a ha]
  exact Int.mul_comm _ _

theorem Av_tr (N) (m : Nat) : ∀ a b, a + b + m < N → Av N (mono a b * tr m) = ct a b (trM m) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro a b h
    match m, ih, h with
    | 0, _, h =>
      rw [trM_zero, ct_smul, show ct a b (fun i j => Laurent.one i j) = _ from ct_one a b,
        show mono a b * tr 0 = ((3 : Int) : P2) * mono a b by simp only [tr]; grind,
        Av_int, Av_mono _ _ _ (by omega) (by omega)]
    | 1, _, h =>
      rw [trM_one, ct_add, show ct a b (fun i j => opA Laurent.one i j) = _ from ct_A a b _,
        show ct a b (fun i j => opB Laurent.one i j) = _ from ct_B a b _, ct_one, ct_one,
        show mono a b * tr 1 = mono (a + 1) b + mono a (b + 1) by rw [mono_A, mono_B]; simp only [tr]; grind,
        Av_add, Av_mono _ _ _ (by omega) (by omega), Av_mono _ _ _ (by omega) (by omega)]
    | 2, _, h =>
      rw [trM_two, ct_sub, ct_sub, ct_smul, show ct a b (fun i j => Laurent.one i j) = _ from ct_one a b,
        show ct a b (fun i j => opA (opA Laurent.one) i j) = _ from ct_A a b _,
        show ct a b (fun i j => opB (opB Laurent.one) i j) = _ from ct_B a b _, ct_A, ct_B, ct_one, ct_one,
        show mono a b * tr 2 = ((16 : Int) : P2) * mono a b - mono (a + 1 + 1) b - mono a (b + 1 + 1) by
          rw [mono_A, mono_A, mono_B, mono_B]; simp only [tr]; grind,
        Av_sub, Av_sub, Av_int, Av_mono _ _ _ (by omega) (by omega), Av_mono _ _ _ (by omega) (by omega),
        Av_mono _ _ _ (by omega) (by omega)]
    | m + 3, ih, h =>
      have i2 := ih (m + 2) (by omega)
      have i1 := ih (m + 1) (by omega)
      have i0 := ih m (by omega)
      rw [ct_rec, ← i2 (a + 1) b (by omega), ← i2 a (b + 1) (by omega), ← i1 (a + 1) (b + 1) (by omega),
        ← i1 (a + 2) b (by omega), ← i1 a (b + 2) (by omega), ← i1 a b (by omega),
        ← i0 (a + 3) b (by omega), ← i0 a (b + 3) (by omega), ← i0 (a + 1) b (by omega),
        ← i0 a (b + 1) (by omega)]
      rw [← Av_int N 8, ← Av_int N 4, ← Av_int N 4]
      simp only [← Av_add, ← Av_sub]
      congr 1
      simp only [mono_A, mono_B, tr]
      grind

theorem T_eq_Av (n N : Nat) (h : 2 * n < N) : T n = Av N (tr (2 * n)) := by
  have := Av_tr N (2 * n) 0 0 (by omega)
  rw [show mono 0 0 * tr (2 * n) = tr (2 * n) by unfold mono; rw [Semiring.pow_zero, Semiring.pow_zero]; grind] at this
  rw [this]; rfl


/-! ### The logarithmic derivative -/

section Order
variable {R : Type} [CommRing R]

/-- The first `k` coefficients are 0. -/
def Ord (k : Nat) (f : PS R) : Prop := ∀ n, n < k → f.coeff n = 0

theorem Ord.mul {k l : Nat} {f g : PS R} (hf : Ord k f) (hg : Ord l g) : Ord (k + l) (f * g) := by
  intro n hn
  rw [coeff_mul]; apply rsum_zero; intro i hi
  by_cases h : i < k
  · rw [hf i h]; grind
  · rw [hg (n - i) (by omega)]; grind

theorem Ord.any (f : PS R) : Ord 0 f := fun n hn => by omega

theorem Ord.pow {k : Nat} {f : PS R} (hf : Ord k f) (r : Nat) : Ord (k * r) (f ^ r) := by
  induction r with
  | zero => exact fun n hn => by omega
  | succ r ih => rw [Semiring.pow_succ, Nat.mul_succ]; exact ih.mul hf

theorem geometric (f : PS R) (r : Nat) : (1 - f) * rsum r (fun i => f ^ i) = 1 - f ^ r := by
  induction r with
  | zero => simp only [rsum]; rw [Semiring.pow_zero]; grind
  | succ r ih =>
    simp only [rsum]; rw [Semiring.left_distrib, ih, Semiring.pow_succ]; grind

theorem theta_pow (f : PS R) (r : Nat) :
    theta (f ^ (r + 1)) = ((r + 1 : Nat) : PS R) * (f ^ r * theta f) := by
  induction r with
  | zero =>
    rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul,
      show ((0 + 1 : Nat) : PS R) = 1 from Semiring.natCast_one]; grind
  | succ r ih =>
    rw [Semiring.pow_succ, theta_mul, ih, Semiring.natCast_add (r + 1) 1, Semiring.pow_succ,
      show ((1 : Nat) : PS R) = 1 from Semiring.natCast_one]
    generalize ((r + 1 : Nat) : PS R) = z
    generalize f ^ r = y
    grind
end Order

def x : P3 := X
def al' : P3 := C al
def be' : P3 := C be
/-- `1/(1 - xα)` and `1/(1 - xβ)`. -/
def ga : P3 := ⟨fun n => al ^ n⟩
def gb : P3 := ⟨fun n => be ^ n⟩

theorem geo_mul (c : P2) : (1 - x * C c) * (⟨fun n => c ^ n⟩ : P3) = 1 := by
  have e : (1 - x * C c) * (⟨fun n => c ^ n⟩ : P3) = ⟨fun n => c ^ n⟩ - X * (C c * ⟨fun n => c ^ n⟩) := by
    unfold x; grind
  rw [e]; ext1; funext n
  rw [coeff_sub, coeff_one]
  cases n with
  | zero => rw [coeff_X_mul_zero, ite_eq_left rfl]; show c ^ 0 - 0 = 1; rw [Semiring.pow_zero]; grind
  | succ n => rw [coeff_X_mul, coeff_C_mul, ite_eq_right (Nat.succ_ne_zero n)]; show c ^ (n + 1) - c * c ^ n = 0; rw [Semiring.pow_succ]; grind

theorem ga_mul : (1 - x * al') * ga = 1 := geo_mul al
theorem gb_mul : (1 - x * be') * gb = 1 := geo_mul be

/-- The paper's `σ` and `τ`. -/
def sig : P3 := x * x * ((4 - al' * al') * gb)
def tau : P3 := x * x * ((4 - be' * be') * ga)
def st : P3 := sig + tau

/-- `det(1 - xM)`. -/
def det : P3 := 1 - (al' + be') * x + (al' * be' + al' * al' + be' * be' - 8) * (x * x)
  - (al' * al' * al' + be' * be' * be' - 4 * al' - 4 * be') * (x * x * x)

def PP : P3 := x * x * (4 - al' * al') * (1 - x * al') + x * x * (4 - be' * be') * (1 - x * be')

theorem EE_st : (1 - x * al') * (1 - x * be') * st = PP := by
  have ha := ga_mul
  have hb := gb_mul
  unfold st sig tau PP
  calc _ = x * x * (4 - al' * al') * (1 - x * al') * ((1 - x * be') * gb)
        + x * x * (4 - be' * be') * (1 - x * be') * ((1 - x * al') * ga) := by grind
    _ = _ := by rw [ha, hb]; grind

/-- The factorization of the determinant in the paper. -/
theorem det_eq : det = (1 - x * al') * (1 - x * be') * (1 - st) := by
  have h := EE_st
  calc det = (1 - x * al') * (1 - x * be') - PP := by unfold det PP; grind
    _ = _ := by rw [← h]; grind

def trs : P3 := ⟨tr⟩

theorem det_trs : det * trs = 3 - 2 * (al' + be') * x + (al' * be' + al' * al' + be' * be' - 8) * (x * x) := by
  have cA : al' + be' = C (al + be) := by rw [C_add]; rfl
  have c8 : (8 : P3) = C 8 := rfl
  have c4 : (4 : P3) = C 4 := rfl
  have csub (p q : P2) : (C (p - q) : P3) = C p - C q := by
    ext1; funext n; simp only [coeff_sub, coeff_C]; split <;> grind
  have cB : al' * be' + al' * al' + be' * be' - 8 = C (al * be + al * al + be * be - 8) := by
    rw [csub, C_add, C_add, C_mul, C_mul, C_mul]; rfl
  have cK : al' * al' * al' + be' * be' * be' - 4 * al' - 4 * be' =
      C (al * al * al + be * be * be - 4 * al - 4 * be) := by
    rw [csub, csub, C_add, C_mul, C_mul, C_mul, C_mul, C_mul, C_mul]; rfl
  unfold det
  rw [cA, cB, cK]
  generalize hA : al + be = A
  generalize hB : al * be + al * al + be * be - 8 = B
  generalize hK : al * al * al + be * be * be - 4 * al - 4 * be = K
  have e1 : (1 - C A * x + C B * (x * x) - C K * (x * x * x)) * trs =
      trs - C A * (X * trs) + C B * (X * (X * trs)) - C K * (X * (X * (X * trs))) := by unfold x; grind
  have e2 : 3 - 2 * C A * x + C B * (x * x) =
      C 3 * 1 - C (2 * A) * (X * 1) + C B * (X * (X * 1)) := by
    rw [C_mul, show (C (2 : P2) : P3) = 2 from rfl, show (C (3 : P2) : P3) = 3 from rfl]; unfold x; grind
  rw [e1, e2]; ext1; funext n
  simp only [coeff_sub, coeff_add, coeff_C_mul]
  match n with
  | 0 => simp only [coeff_X_mul_zero, coeff_one, ite_true, trs, tr]; grind
  | 1 =>
    simp only [coeff_X_mul, coeff_X_mul_zero, coeff_one, ite_true, trs, tr, Nat.succ_ne_zero, ite_false]
    grind
  | 2 =>
    simp only [coeff_X_mul, coeff_X_mul_zero, coeff_one, ite_true, trs, tr, Nat.succ_ne_zero, ite_false]
    rw [← hA, ← hB]; clear hA hB hK e1 e2 cA cB cK; grind
  | n + 3 =>
    have h : tr (n + 3) = A * tr (n + 2) - B * tr (n + 1) + K * tr n := by
      rw [← hA, ← hB, ← hK]; rfl
    simp only [coeff_X_mul, coeff_one, trs, Nat.succ_ne_zero, ite_false, h]
    generalize tr (n + 2) = t2
    generalize tr (n + 1) = t1
    generalize tr n = t0
    grind

/-- `Σ s^r x s'` for `r < R`. -/
def logs (R : Nat) : P3 := rsum R fun r => st ^ r * theta st

theorem log_deriv (R : Nat) : det * (trs - (1 + ga + gb + logs R)) =
    (1 - x * al') * (1 - x * be') * theta st * st ^ R := by
  have hl : logs R = rsum R (fun r => st ^ r) * theta st := rsum_mul_right _ _ _
  have hg := geometric st R
  have hd := det_eq
  have ht := det_trs
  have ha := ga_mul
  have hb := gb_mul
  have hE := EE_st
  have ta : theta al' = 0 := theta_C _
  have tb : theta be' = 0 := theta_C _
  have tx : theta x = x := theta_X
  have t4 : theta (4 : P3) = 0 := theta_C _
  have t1 : theta (1 : P3) = 0 := theta_C _
  have hT : theta ((1 - x * al') * (1 - x * be')) * st + (1 - x * al') * (1 - x * be') * theta st = theta PP := by
    rw [← theta_mul, hE]
  have h1 : det * ga = (1 - x * be') * (1 - st) := by
    rw [hd]; calc _ = (1 - x * be') * (1 - st) * ((1 - x * al') * ga) := by grind
      _ = _ := by rw [ha]; grind
  have h2 : det * gb = (1 - x * al') * (1 - st) := by
    rw [hd]; calc _ = (1 - x * al') * (1 - st) * ((1 - x * be') * gb) := by grind
      _ = _ := by rw [hb]; grind
  have h3 : det * logs R = (1 - x * al') * (1 - x * be') * theta st * (1 - st ^ R) := by
    rw [hd, hl]
    calc _ = (1 - x * al') * (1 - x * be') * theta st * ((1 - st) * rsum R (fun r => st ^ r)) := by grind
      _ = _ := by rw [hg]
  have hP : theta PP = 2 * PP - x * x * x * ((4 - al' * al') * al' + (4 - be' * be') * be') := by
    unfold PP
    simp only [theta_mul, theta_add, theta_sub, ta, tb, tx, t4, t1]; grind
  have hQ : theta ((1 - x * al') * (1 - x * be')) = - (x * (al' + be')) + 2 * (x * x * al' * be') := by
    simp only [theta_mul, theta_sub, ta, tb, tx, t1]; grind
  have hD : det = (1 - x * al') * (1 - x * be') - PP := by rw [hd, ← hE]; grind
  have e : det * (trs - (1 + ga + gb + logs R)) = det * trs - det - det * ga - det * gb - det * logs R := by grind
  rw [e, ht, h1, h2, h3, hD]
  rw [hQ, hP] at hT
  generalize st ^ R = z
  generalize theta st = y at hT ⊢
  have hT' : (1 - x * al') * (1 - x * be') * y = 2 * PP - x * x * x * ((4 - al' * al') * al' + (4 - be' * be') * be')
      - (- (x * (al' + be')) + 2 * (x * x * al' * be')) * st := by rw [← hT]; grind
  have main : 3 - 2 * (al' + be') * x + (al' * be' + al' * al' + be' * be' - 8) * (x * x)
      - ((1 - x * al') * (1 - x * be') - PP) - (1 - x * be') * (1 - st) - (1 - x * al') * (1 - st)
      = (1 - x * al') * (1 - x * be') * y := by
    rw [hT']
    apply AddCommGroup.sub_eq_zero_iff.mp
    have split : ∀ q z : P3, 3 - 2 * (al' + be') * x + (al' * be' + al' * al' + be' * be' - 8) * (x * x)
        - ((1 - x * al') * (1 - x * be') - q) - (1 - x * be') * (1 - z) - (1 - x * al') * (1 - z)
        - (2 * q - x * x * x * ((4 - al' * al') * al' + (4 - be' * be') * be')
          - (- (x * (al' + be')) + 2 * (x * x * al' * be')) * z)
        = (1 - (al' + be') * x + (al' * be' + al' * al' + be' * be' - 8) * (x * x) - (1 - x * al') * (1 - x * be')
          - q + x * x * x * ((4 - al' * al') * al' + (4 - be' * be') * be'))
          + 2 * ((1 - x * al') * (1 - x * be') * z) := by intro q z; grind
    rw [split, hE]
    unfold PP
    grind
  rw [main]; grind

theorem st_ord : Ord 2 st := by
  intro n hn
  have e : st = X * (X * ((4 - al' * al') * gb + (4 - be' * be') * ga)) := by unfold st sig tau x; grind
  rw [e]
  match n, hn with
  | 0, _ => exact coeff_X_mul_zero _
  | 1, _ => rw [coeff_X_mul]; exact coeff_X_mul_zero _

theorem det_zero : det.coeff 0 = 1 := by
  have e : det = C 1 * 1 - X * (al' + be' - (al' * be' + al' * al' + be' * be' - 8) * x
      + (al' * al' * al' + be' * be' * be' - 4 * al' - 4 * be') * (x * x)) := by
    rw [show (C (1 : P2) : P3) = 1 from rfl]; unfold det x; grind
  rw [e, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_one, ite_eq_left rfl]; grind

/-- The coefficient of `x^n` in the logarithmic derivative. -/
theorem tr_eq (n R : Nat) (h : n < 2 * R) :
    tr n = (1 + ga + gb + logs R).coeff n := by
  have o : Ord (0 + 2 * R) (det * (trs - (1 + ga + gb + logs R))) := by
    rw [log_deriv]; exact (Ord.any _).mul (st_ord.pow R)
  have := eq_zero_of_mul det _ det_zero (2 * R) (fun n hn => o n (by omega)) n h
  rw [coeff_sub] at this
  show trs.coeff n = _
  grind


/-! ### Coefficients of the powers of `s` -/

theorem binom_lt : ∀ n k : Nat, n < k → binom n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by simp only [binom]; rw [binom_lt n k (by omega), binom_lt n (k + 1) (by omega)]

/-- The coefficient of `y^l` in `(1 - y)^(-j)`. -/
def mc (j l : Nat) : Nat := binom (j + l - 1) l

theorem mc_zero (j) : mc j 0 = 1 := by unfold mc; cases j + 0 - 1 <;> rfl
theorem mc_zero_succ (l) : mc 0 (l + 1) = 0 := binom_lt _ _ (by omega)
theorem mc_succ (j l) : mc (j + 1) (l + 1) = mc (j + 1) l + mc j (l + 1) := by
  unfold mc
  rw [show j + 1 + (l + 1) - 1 = j + l + 1 by omega, show j + 1 + l - 1 = j + l by omega,
    show j + (l + 1) - 1 = j + l by omega]; rfl

def gp (c : P2) (j : Nat) : P3 := ⟨fun l => (mc j l : P2) * c ^ l⟩

theorem gp_step (c : P2) (j : Nat) : (1 - x * C c) * gp c (j + 1) = gp c j := by
  have e : (1 - x * C c) * gp c (j + 1) = gp c (j + 1) - X * (C c * gp c (j + 1)) := by unfold x; grind
  rw [e]; ext1; funext n
  rw [coeff_sub]
  cases n with
  | zero => rw [coeff_X_mul_zero]; simp only [gp, mc_zero]; grind
  | succ n =>
    rw [coeff_X_mul, coeff_C_mul]
    simp only [gp, mc_succ]
    rw [Semiring.natCast_add, Semiring.pow_succ]; grind

theorem geo_pow (c : P2) (j : Nat) : (⟨fun n => c ^ n⟩ : P3) ^ j = gp c j := by
  induction j with
  | zero =>
    rw [Semiring.pow_zero]; ext1; funext n
    rw [coeff_one]
    cases n with
    | zero =>
      simp only [gp, mc_zero, ite_true]
      rw [Semiring.pow_zero, show ((1 : Nat) : P2) = 1 from Semiring.natCast_one]; grind
    | succ n =>
      simp only [gp, mc_zero_succ, Nat.succ_ne_zero, ite_false]
      rw [show ((0 : Nat) : P2) = 0 from Semiring.natCast_zero]; grind
  | succ j ih =>
    rw [Semiring.pow_succ, ih, ← gp_step]
    have h := geo_mul c
    calc _ = gp c (j + 1) * ((1 - x * C c) * ⟨fun n => c ^ n⟩) := by grind
      _ = _ := by rw [h]; grind

section Binomial
variable {R : Type} [CommRing R]

theorem mul_pow' (u v : R) (n : Nat) : (u * v) ^ n = u ^ n * v ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; grind

theorem pow_add' (u : R) (m n : Nat) : u ^ (m + n) = u ^ m * u ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, ih]; grind

theorem binomial (u v : R) (r : Nat) :
    (u + v) ^ r = rsum (r + 1) fun j => (binom r j : R) * (u ^ j * v ^ (r - j)) := by
  induction r with
  | zero =>
    simp only [rsum, binom]; rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero,
      show ((1 : Nat) : R) = 1 from Semiring.natCast_one]; grind
  | succ r ih =>
    have h1 : rsum (r + 1) (fun j => (binom r j : R) * (u ^ j * v ^ (r - j))) * u =
        rsum (r + 1) fun j => (binom r j : R) * (u ^ (j + 1) * v ^ (r - j)) := by
      rw [← rsum_mul_right]; apply rsum_congr; intro j _; rw [Semiring.pow_succ]; grind
    have h2 : rsum (r + 1) (fun j => (binom r j : R) * (u ^ j * v ^ (r - j))) * v =
        v ^ (r + 1) + rsum (r + 1) fun j => (binom r (j + 1) : R) * (u ^ (j + 1) * v ^ (r - j)) := by
      rw [rsum_front, rsum, binom_lt r (r + 1) (by omega), Semiring.right_distrib, ← rsum_mul_right,
        rsum_congr r (fun i => (binom r (i + 1) : R) * (u ^ (i + 1) * v ^ (r - (i + 1))) * v)
          (fun j => (binom r (j + 1) : R) * (u ^ (j + 1) * v ^ (r - j)))]
      · rw [show binom r 0 = 1 by cases r <;> rfl, show ((1 : Nat) : R) = 1 from Semiring.natCast_one,
          show ((0 : Nat) : R) = 0 from Semiring.natCast_zero, Semiring.pow_zero, Nat.sub_zero, Semiring.pow_succ]
        grind
      · intro j hj; rw [show r - j = r - (j + 1) + 1 by omega, Semiring.pow_succ]; grind
    have h3 : rsum (r + 1) (fun j => (binom (r + 1) (j + 1) : R) * (u ^ (j + 1) * v ^ (r + 1 - (j + 1)))) =
        rsum (r + 1) (fun j => (binom r j : R) * (u ^ (j + 1) * v ^ (r - j))) +
        rsum (r + 1) fun j => (binom r (j + 1) : R) * (u ^ (j + 1) * v ^ (r - j)) := by
      rw [← rsum_add]; apply rsum_congr; intro j _
      rw [show r + 1 - (j + 1) = r - j by omega]
      simp only [binom]; rw [Semiring.natCast_add]; grind
    rw [Semiring.pow_succ, ih, Semiring.left_distrib, h1, h2, rsum_front (r + 1), h3, show binom (r + 1) 0 = 1 by rfl, show ((1 : Nat) : R) = 1 from Semiring.natCast_one,
      Semiring.pow_zero, Nat.sub_zero]
    grind
end Binomial

def U4 : P2 := 4 - al * al
def V4 : P2 := 4 - be * be

theorem coeff_XX (r : Nat) (f : P3) (m : Nat) : ((x * x) ^ r * f).coeff (2 * r + m) = f.coeff m := by
  induction r with
  | zero => rw [Semiring.pow_zero, Nat.mul_zero, Nat.zero_add, Semiring.one_mul]
  | succ r ih =>
    rw [Semiring.pow_succ, show (x * x) ^ r * (x * x) * f = X * (X * ((x * x) ^ r * f)) by unfold x; grind,
      show 2 * (r + 1) + m = 2 * r + m + 1 + 1 by omega, coeff_X_mul, coeff_X_mul, ih]

theorem sig_tau (j k m : Nat) : (sig ^ j * tau ^ k).coeff (2 * (j + k) + m) =
    rsum (m + 1) fun l => ((mc j l * mc k (m - l) : Nat) : P2) * ((U4 ^ j * al ^ (m - l)) * (V4 ^ k * be ^ l)) := by
  have e1 : sig = x * x * (C U4 * gb) := by
    unfold sig U4 al'; congr 2; ext1; funext n
    rw [coeff_sub, show (C al * C al : P3) = C (al * al) from (C_mul _ _).symm,
      show (4 : P3) = C 4 from rfl]
    simp only [coeff_C]; split <;> grind
  have e2 : tau = x * x * (C V4 * ga) := by
    unfold tau V4 be'; congr 2; ext1; funext n
    rw [coeff_sub, show (C be * C be : P3) = C (be * be) from (C_mul _ _).symm,
      show (4 : P3) = C 4 from rfl]
    simp only [coeff_C]; split <;> grind
  have e3 : sig ^ j * tau ^ k = (x * x) ^ (j + k) * (C (U4 ^ j * V4 ^ k) * (gp be j * gp al k)) := by
    rw [e1, e2, mul_pow' (x * x) (C U4 * gb) j, mul_pow' (C U4) gb j, mul_pow' (x * x) (C V4 * ga) k,
      mul_pow' (C V4) ga k, pow_add', C_mul, C_pow, C_pow,
      show gb ^ j = gp be j from geo_pow be j, show ga ^ k = gp al k from geo_pow al k]
    generalize (x * x) ^ j = p1
    generalize (x * x) ^ k = p2
    generalize (C U4 : P3) ^ j = p3
    generalize (C V4 : P3) ^ k = p4
    grind
  rw [e3, coeff_XX, coeff_C_mul, coeff_mul, ← rsum_mul]
  apply rsum_congr; intro l _
  simp only [gp]; rw [Semiring.natCast_mul]
  generalize U4 ^ j = p1
  generalize V4 ^ k = p2
  generalize be ^ l = p3
  generalize al ^ (m - l) = p4
  grind

/-! ### Averages of the terms: super Catalan numbers -/

/-- The average of `(4 - α²)^k α^l`. -/
def Sc : Nat → Nat → Int
  | 0, l => av l
  | k + 1, l => 4 * Sc k l - Sc k (l + 2)

theorem avg_Sc {R : Type} [CommRing R] (N k : Nat) : ∀ l, 2 * k + l < N →
    avg N ((4 - X * X : PS R) ^ k * (X : PS R) ^ l) = (Sc k l : R) := by
  induction k with
  | zero => intro l h; rw [Semiring.pow_zero, Semiring.one_mul, avg_X_pow N l (by omega)]; rfl
  | succ k ih =>
    intro l h
    have e : (4 - X * X : PS R) ^ (k + 1) * (X : PS R) ^ l =
        ((4 : Int) : PS R) * ((4 - X * X : PS R) ^ k * (X : PS R) ^ l) - (4 - X * X : PS R) ^ k * (X : PS R) ^ (l + 2) := by
      rw [Semiring.pow_succ, show (X : PS R) ^ (l + 2) = X ^ l * X * X by rw [Semiring.pow_succ, Semiring.pow_succ],
        show (((4 : Int)) : PS R) = 4 from Ring.intCast_ofNat 4]
      generalize (4 - X * X : PS R) ^ k = q
      generalize (X : PS R) ^ l = r
      grind
    rw [e, avg_sub, avg_int, ih l (by omega), ih (l + 2) (by omega)]
    simp only [Sc]; rw [Ring.intCast_sub, Ring.intCast_mul]

theorem Av_term (N j k p l : Nat) (h1 : 2 * j + p < N) (h2 : 2 * k + l < N) :
    Av N ((U4 ^ j * al ^ p) * (V4 ^ k * be ^ l)) = Sc j p * Sc k l := by
  have e : U4 ^ j * al ^ p = C ((4 - X * X : P1) ^ j * (X : P1) ^ p) := by
    rw [C_mul, C_pow, C_pow]; unfold U4 al; congr 2
    rw [← C_mul]; ext1; funext n; rw [coeff_sub, show (4 : P2) = C 4 from rfl]
    simp only [coeff_C]; split <;> grind
  rw [e, Av_split N _ (V4 ^ k * be ^ l) (Sc k l) (avg_Sc N k l h2), avg_Sc N j p h1]
  exact Int.mul_comm _ _

theorem Sc_odd (k : Nat) : ∀ q, Sc k (2 * q + 1) = 0 := by
  induction k with
  | zero => exact av_odd
  | succ k ih =>
    intro q; simp only [Sc]
    rw [ih q, show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega, ih]; rfl

theorem Av_rsum (N M : Nat) (f : Nat → P2) : Av N (rsum M f) = rsum M fun i => Av N (f i) := by
  induction M with
  | zero =>
    show Av N 0 = 0
    have := Av_int N 0 0
    rw [show (((0 : Int)) : P2) * 0 = 0 by grind] at this; omega
  | succ M ih => simp only [rsum]; rw [Av_add, ih]

theorem rsum_evens {R : Type} [CommRing R] (f : Nat → R) (h : ∀ q, f (2 * q + 1) = 0) (n : Nat) :
    rsum (2 * n + 1) f = rsum (n + 1) fun p => f (2 * p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, rsum, rsum, ih, h n]
    simp only [rsum]; rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; grind

/-- The average of the coefficient of `x^(2n)` in `s^r`, for `r ≤ n`. -/
def G (n r : Nat) : Int := rsum (r + 1) fun j => (binom r j : Int) * rsum (n - r + 1) fun p =>
  ((mc j (2 * p) * mc (r - j) (2 * (n - r - p)) : Nat) : Int) * (Sc j (2 * (n - r - p)) * Sc (r - j) (2 * p))

theorem coeff_rsum {R : Type} [CommRing R] (M n : Nat) (f : Nat → PS R) :
    (rsum M f).coeff n = rsum M fun i => (f i).coeff n := by
  induction M with
  | zero => exact coeff_zero n
  | succ M ih => simp only [rsum]; rw [coeff_add, ih]

theorem Av_st (n r : Nat) (h : r ≤ n) : Av (2 * n + 1) ((st ^ r).coeff (2 * n)) = G n r := by
  unfold st G
  rw [binomial, coeff_rsum, Av_rsum]
  apply rsum_congr; intro j hj
  rw [show ((binom r j : P3) * (sig ^ j * tau ^ (r - j))).coeff (2 * n) =
      ((binom r j : Nat) : P2) * (sig ^ j * tau ^ (r - j)).coeff (2 * n) from coeff_C_mul _ _ _]
  have an (z : Nat) (f : P2) : Av (2 * n + 1) ((z : P2) * f) = (z : Int) * Av (2 * n + 1) f := by
    unfold Av; rw [avg_nat, avg_nat]
  rw [an]
  have e : 2 * n = 2 * (j + (r - j)) + 2 * (n - r) := by omega
  congr 1
  rw [congrArg (fun m => (sig ^ j * tau ^ (r - j)).coeff m) e, sig_tau, Av_rsum]
  rw [rsum_congr (2 * (n - r) + 1) _ (fun l => ((mc j l * mc (r - j) (2 * (n - r) - l) : Nat) : Int) *
    (Sc j (2 * (n - r) - l) * Sc (r - j) l))]
  · rw [rsum_evens]
    · apply rsum_congr; intro p hp
      rw [show 2 * (n - r) - 2 * p = 2 * (n - r - p) by omega]
    · intro q; rw [Sc_odd]; grind
  · intro l hl
    rw [an, Av_term _ _ _ _ _ (by omega) (by omega)]

/-- `T(n)` as a sum over `r`, before dividing. -/
theorem T_logs (n : Nat) (h : 1 ≤ n) : ∃ z : Nat → Int,
    T n = 2 * av (2 * n) + rsum n z ∧ ∀ r, r < n → ((r : Int) + 1) * z r = 2 * n * G n (r + 1) := by
  refine ⟨fun r => Av (2 * n + 1) ((st ^ r * theta st).coeff (2 * n)), ?_, ?_⟩
  all_goals
    have rel (r : Nat) : ((r : Int) + 1) * Av (2 * n + 1) ((st ^ r * theta st).coeff (2 * n)) =
        2 * n * Av (2 * n + 1) ((st ^ (r + 1)).coeff (2 * n)) := by
      have ht := congrArg (fun f : P3 => Av (2 * n + 1) (f.coeff (2 * n))) (theta_pow st r)
      have an (z : Nat) (f : P2) : Av (2 * n + 1) ((z : P2) * f) = (z : Int) * Av (2 * n + 1) f := by
        unfold Av; rw [avg_nat, avg_nat]
      have e1 : (theta (st ^ (r + 1))).coeff (2 * n) = ((2 * n : Nat) : P2) * (st ^ (r + 1)).coeff (2 * n) := rfl
      have e2 : (((r + 1 : Nat) : P3) * (st ^ r * theta st)).coeff (2 * n) =
        ((r + 1 : Nat) : P2) * (st ^ r * theta st).coeff (2 * n) := coeff_C_mul _ _ _
      simp only [e1, e2, an] at ht
      have c1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      have c2 : ((2 * n : Nat) : Int) = 2 * (n : Int) := by omega
      have ht' : ((2 * n : Nat) : Int) * Av (2 * n + 1) ((st ^ (r + 1)).coeff (2 * n)) =
        ((r + 1 : Nat) : Int) * Av (2 * n + 1) ((st ^ r * theta st).coeff (2 * n)) := ht
      rw [c1, c2] at ht'; exact ht'.symm
  · rw [T_eq_Av n (2 * n + 1) (by omega), tr_eq (2 * n) (n + 1) (by omega)]
    rw [coeff_add, coeff_add, coeff_add, coeff_one, ite_eq_right (show ¬ 2 * n = 0 by omega)]
    rw [show ga.coeff (2 * n) = mono (2 * n) 0 by unfold mono; rw [Semiring.pow_zero, Semiring.mul_one]; rfl,
      show gb.coeff (2 * n) = mono 0 (2 * n) by unfold mono; rw [Semiring.pow_zero, Semiring.one_mul]; rfl]
    have z0 : Av (2 * n + 1) 0 = 0 := by
      have := Av_int (2 * n + 1) 0 0
      rw [show (((0 : Int)) : P2) * 0 = 0 by grind] at this; omega
    have last : Av (2 * n + 1) ((st ^ n * theta st).coeff (2 * n)) = 0 := by
      have o := st_ord.pow (n + 1) (2 * n) (by omega)
      have := rel n
      rw [o, z0, Int.mul_zero] at this
      exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
    unfold logs
    rw [Av_add, Av_add, Av_add, z0, Av_mono _ _ _ (by omega) (by omega), Av_mono _ _ _ (by omega) (by omega),
      coeff_rsum, Av_rsum, rsum, last, show av 0 = 1 from rfl]
    omega
  · intro r hr
    dsimp only
    rw [rel, Av_st n (r + 1) (by omega)]
end InRing

/-! ### The sum in the paper -/

theorem binom_fact : ∀ a b : Nat, binom (a + b) a * (factorial a * factorial b) = factorial (a + b)
  | 0, b => by
    rw [show binom (0 + b) 0 = 1 by cases b <;> rfl, Nat.zero_add]; simp [factorial]
  | a + 1, b => by
    have h := absorb (a + b) a
    have ih := binom_fact a b
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [factorial]
    calc _ = ((a + 1) * binom (a + b + 1) (a + 1)) * (factorial a * factorial b) := by grind
      _ = (a + b + 1) * (binom (a + b) a * (factorial a * factorial b)) := by rw [h]; grind
      _ = _ := by rw [ih]

theorem Sc_fact (j : Nat) : ∀ q, Sc j (2 * q) * ((factorial j * factorial q * factorial (j + q) : Nat) : Int) =
    ((factorial (2 * j) * factorial (2 * q) : Nat) : Int) := by
  induction j with
  | zero =>
    intro q
    have h := binom_fact q q
    rw [show q + q = 2 * q by omega] at h
    simp only [Sc]; rw [av_even, ← h, Nat.zero_add]
    simp only [factorial]; push_cast; grind
  | succ j ih =>
    intro q
    have h1 := ih q
    have h2 := ih (q + 1)
    rw [show 2 * (q + 1) = 2 * q + 2 by omega] at h2
    have f1 : factorial (2 * q + 2) = (2 * q + 2) * ((2 * q + 1) * factorial (2 * q)) := rfl
    have f2 : factorial (2 * (j + 1)) = (2 * j + 2) * ((2 * j + 1) * factorial (2 * j)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega]; rfl
    have f3 : factorial (j + (q + 1)) = (j + q + 1) * factorial (j + q) := rfl
    have f4 : factorial (j + 1 + q) = (j + q + 1) * factorial (j + q) := by
      rw [show j + 1 + q = j + q + 1 by omega]; rfl
    have f5 : factorial (j + 1) = (j + 1) * factorial j := rfl
    have f6 : factorial (q + 1) = (q + 1) * factorial q := rfl
    rw [f1, f3, f6] at h2
    rw [f2, f4, f5]
    simp only [Sc]
    apply Int.eq_of_mul_eq_mul_left (show ((q : Int) + 1) ≠ 0 by omega)
    push_cast at h1 h2 ⊢
    generalize (factorial j : Int) = a at *
    generalize (factorial q : Int) = b at *
    generalize (factorial (j + q) : Int) = c at *
    generalize (factorial (2 * j) : Int) = d at *
    generalize (factorial (2 * q) : Int) = e at *
    generalize Sc j (2 * q) = u at *
    generalize Sc j (2 * q + 2) = v at *
    calc _ = 4 * (q + 1) * (j + 1) * (j + q + 1) * (u * (a * b * c))
          - (j + 1) * (v * (a * ((q + 1) * b) * ((j + q + 1) * c))) := by grind
      _ = _ := by rw [h1, h2]; grind

theorem factorial_pos : ∀ n, 0 < factorial n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (factorial_pos n)

theorem Sc_super (j q : Nat) : (Sc j (2 * q) : Rat) = superCatalan j q := by
  have h := Sc_fact j q
  have h' : (Sc j (2 * q) : Rat) * ((factorial j * factorial q * factorial (j + q) : Nat) : Rat) =
    ((factorial (2 * j) * factorial (2 * q) : Nat) : Rat) := by exact_mod_cast h
  have pos : ((factorial j * factorial q * factorial (j + q) : Nat) : Rat) ≠ 0 := by
    have := Nat.mul_pos (Nat.mul_pos (factorial_pos j) (factorial_pos q)) (factorial_pos (j + q))
    exact_mod_cast Nat.ne_of_gt this
  unfold superCatalan
  rw [← h', Rat.mul_div_cancel pos]

theorem rsum_cast (N : Nat) (f : Nat → Int) : ((rsum N f : Int) : Rat) = rsum N fun i => (f i : Rat) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [rsum]; rw [← ih]; push_cast; rfl

/-- One term of the sum. -/
def term (j k p q : Nat) : Rat :=
  1 / ((j + k : Nat) : Rat) * binom (j + k) j * binom (j + 2 * p - 1) (2 * p)
    * binom (k + 2 * q - 1) (2 * q) * superCatalan j q * superCatalan k p

theorem T_terms (n : Nat) (h : 1 ≤ n) : (T n : Rat) = 2 * binom (2 * n) n + 2 * n *
    rsum n fun r => rsum (r + 2) fun j => rsum (n - (r + 1) + 1) fun p =>
      term j (r + 1 - j) p (n - (r + 1) - p) := by
  obtain ⟨z, hT, hz⟩ := T_logs n h
  rw [hT, av_even]
  have e : ((rsum n z : Int) : Rat) = 2 * n * rsum n fun r => rsum (r + 2) fun j => rsum (n - (r + 1) + 1) fun p =>
      term j (r + 1 - j) p (n - (r + 1) - p) := by
    rw [rsum_cast, ← rsum_mul]
    apply rsum_congr; intro r hr
    have hr' := hz r hr
    have q : ((r : Rat) + 1) * (z r : Rat) = 2 * n * (G n (r + 1) : Rat) := by exact_mod_cast hr'
    have pos : ((r : Rat) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have g : rsum (r + 2) (fun j => rsum (n - (r + 1) + 1) fun p => term j (r + 1 - j) p (n - (r + 1) - p)) =
        1 / ((r : Rat) + 1) * (G n (r + 1) : Rat) := by
      unfold G
      rw [rsum_cast, ← rsum_mul]
      apply rsum_congr; intro j hj
      rw [Rat.intCast_mul, rsum_cast, ← Rat.mul_assoc, ← rsum_mul]
      apply rsum_congr; intro p hp
      unfold term mc
      rw [← Sc_super, ← Sc_super, show j + (r + 1 - j) = r + 1 by omega]
      push_cast
      grind
    rw [g]; grind
  rw [← e]; push_cast; rfl

theorem list_filter_sum {α : Type} (L : List α) (c : α → Bool) (F : α → Rat) :
    ((L.filter c).map F).sum = (L.map fun x => if c x then F x else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h : c x
    · simp [h, ih]
    · simp [h, ih, Rat.zero_add]

theorem list_flatMap_sum {α β : Type} (L : List α) (g : α → List β) (F : β → Rat) :
    ((L.flatMap g).map F).sum = (L.map fun x => ((g x).map F).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

theorem list_range_sum (N : Nat) (f : Nat → Rat) : ((List.range N).map f).sum = rsum N f := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [rsum, Rat.add_zero]

theorem rsum_more {R : Type} [CommRing R] (N k : Nat) (f : Nat → R) (h : ∀ i, N ≤ i → f i = 0) :
    rsum (N + k) f = rsum N f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc]; simp only [rsum]; rw [ih, h (N + k) (by omega)]; grind

/-- The sum over quadruples, arranged by `r = j + k - 1`, then `j`, then `p`. -/
theorem quadruples_sum (n : Nat) (F : Nat → Nat → Nat → Nat → Rat) :
    ((quadruples n).map fun (j, k, p, q) => F j k p q).sum =
    rsum n fun r => rsum (r + 2) fun j => rsum (n - (r + 1) + 1) fun p => F j (r + 1 - j) p (n - (r + 1) - p) := by
  unfold quadruples
  rw [list_filter_sum]
  simp only [list_flatMap_sum, List.map_map, Function.comp_def, list_range_sum]
  -- the sum over `p` and `q`, for given `j` and `k`
  let H (j k : Nat) : Rat := rsum (n + 1) fun p => rsum (n + 1) fun q =>
    if decide (j + k + p + q = n ∧ j + k ≥ 1) then F j k p q else 0
  have H0 (j k : Nat) (h : n < j + k ∨ j + k = 0) : H j k = 0 := by
    apply rsum_zero; intro p _; apply rsum_zero; intro q _
    rw [ite_eq_right]; simp; omega
  have H1 (j k : Nat) (h : j + k ≤ n) (h1 : 1 ≤ j + k) :
      H j k = rsum (n - (j + k) + 1) fun p => F j k p (n - (j + k) - p) := by
    show rsum (n + 1) _ = _
    rw [show n + 1 = n - (j + k) + 1 + (j + k) by omega, rsum_more]
    · apply rsum_congr; intro p hp
      rw [← show n + 1 = n - (j + k) + 1 + (j + k) by omega,
        rsum_single (n + 1) (n - (j + k) - p) (by omega)]
      · rw [ite_eq_left]; simp; omega
      · intro q hq; rw [ite_eq_right]; simp; omega
    · intro p hp; apply rsum_zero; intro q _
      rw [ite_eq_right]; simp; omega
  show rsum (n + 1) (fun j => rsum (n + 1) fun k => H j k) = _
  rw [rsum_congr (n + 1) _ (fun j => rsum (n - j + 1) fun k => H j k)]
  · rw [← rsum_triangle, rsum_front]
    have z : rsum (0 + 1) (fun j => H j (0 - j)) = 0 := by
      simp only [rsum]; rw [H0 0 (0 - 0) (by omega)]; exact Rat.zero_add 0
    rw [z, Rat.zero_add]
    apply rsum_congr; intro r hr
    apply rsum_congr; intro j hj
    rw [H1 j (r + 1 - j) (by omega) (by omega), show j + (r + 1 - j) = r + 1 by omega]
  · intro j hj
    rw [show n + 1 = n - j + 1 + j by omega, rsum_more]
    intro k hk; exact H0 j k (by omega)

/-- `T(n)` is the explicit sum in the paper. -/
theorem t_sum : TSum := by
  intro n hn
  rw [T_terms n hn, ← quadruples_sum n term]
  rfl

#print axioms t_sum
end DieWalks
