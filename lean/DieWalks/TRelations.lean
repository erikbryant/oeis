/- Linear relations between averages, for the recurrence for `T(n)`.  Nothing here needs to be trusted.

Let `D = det(1 - xM)` and let `at N m a b` be the average of the coefficient of `x^m`
in `α^a β^b / D²`.  Three families of relations connect these numbers:
`rel1` comes from integrating a derivative in `θ`, `rel2` from differentiating in `x`,
and `rel3` from `D² / D² = 1`.  `T_at` expresses `T(n)` in the same numbers. -/
import DieWalks.TSumProof
namespace DieWalks
open Lean.Grind PS

section InRing
attribute [local instance] Semiring.natCast Ring.intCast

/-! ### Derivatives -/

structure IsDer {R : Type} [CommRing R] (d : R → R) : Prop where
  add : ∀ a b, d (a + b) = d a + d b
  mul : ∀ a b, d (a * b) = d a * b + a * d b

namespace IsDer
variable {R : Type} [CommRing R] {d : R → R} (h : IsDer d)
include h
theorem zero : d 0 = 0 := by have := h.add 0 0; rw [show (0 : R) + 0 = 0 by grind] at this; grind
theorem one : d 1 = 0 := by have := h.mul 1 1; rw [show (1 : R) * 1 = 1 by grind] at this; grind
theorem neg (a : R) : d (-a) = - d a := by
  have := h.add a (-a); rw [show a + -a = 0 by grind, h.zero] at this; grind
theorem sub (a b : R) : d (a - b) = d a - d b := by
  rw [show a - b = a + -b by grind, h.add, h.neg]; grind
theorem nat (n : Nat) : d (n : R) = 0 := by
  induction n with
  | zero => rw [Semiring.natCast_zero, h.zero]
  | succ n ih => rw [Semiring.natCast_add, h.add, ih, Semiring.natCast_one, h.one]; grind
theorem sum (N : Nat) (f : Nat → R) : d (rsum N f) = rsum N fun i => d (f i) := by
  induction N with
  | zero => exact h.zero
  | succ N ih => simp only [rsum]; rw [h.add, ih]
theorem pow (a : R) (n : Nat) : d (a ^ n) = (n : R) * (a ^ (n - 1) * d a) := by
  induction n with
  | zero => rw [Semiring.pow_zero, h.one, Semiring.natCast_zero]; grind
  | succ n ih =>
    rw [Semiring.pow_succ, h.mul, ih, Semiring.natCast_add, Semiring.natCast_one, Nat.add_sub_cancel]
    cases n with
    | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; grind
    | succ n => rw [Nat.add_sub_cancel, Semiring.pow_succ]; grind
end IsDer

/-- Apply `d` to each coefficient. -/
def pmap {R : Type} (d : R → R) (f : PS R) : PS R := ⟨fun n => d (f.coeff n)⟩

theorem IsDer.pmap {R : Type} [CommRing R] {d : R → R} (h : IsDer d) : IsDer (pmap d) where
  add f g := by ext n; exact h.add _ _
  mul f g := by
    ext n
    show d ((f * g).coeff n) = _
    rw [coeff_mul, h.sum, coeff_add, coeff_mul, coeff_mul, ← rsum_add]
    apply rsum_congr; intro i _; rw [h.mul]; rfl

theorem pmap_C {R : Type} [CommRing R] {d : R → R} (h : IsDer d) (c : R) : pmap d (C c) = C (d c) := by
  ext n; show d ((C c).coeff n) = _; simp only [coeff_C]; split
  · rfl
  · exact h.zero

theorem pmap_X {R : Type} [CommRing R] {d : R → R} (h : IsDer d) : pmap d (X : PS R) = 0 := by
  ext n; rw [coeff_zero]; show d ((X : PS R).coeff n) = 0; simp only [X]; split
  · exact h.one
  · exact h.zero

/-- `d/dα`. -/
def d1 (f : P1) : P1 := ⟨fun n => ((n + 1 : Nat) : Int) * f.coeff (n + 1)⟩

theorem X_d1 (f : P1) : X * d1 f = theta f := by
  ext n
  cases n with
  | zero => rw [coeff_X_mul_zero]; simp [theta]
  | succ n => rw [coeff_X_mul]; rfl

theorem X_cancel {R : Type} [CommRing R] (f g : PS R) (h : X * f = X * g) : f = g := by
  ext n; rw [← coeff_X_mul f, ← coeff_X_mul g, h]

theorem d1_der : IsDer d1 where
  add f g := by ext n; simp only [d1, coeff_add]; grind
  mul f g := by
    apply X_cancel
    rw [X_d1, theta_mul, ← X_d1, ← X_d1]; grind

/-- `d/dα` on series in `β`, and on series in `x`. -/
def d2 : P2 → P2 := pmap d1
def d3 : P3 → P3 := pmap d2
theorem d2_der : IsDer d2 := d1_der.pmap
theorem d3_der : IsDer d3 := d2_der.pmap

theorem d2_al : d2 al = 1 := by
  unfold d2 al; rw [pmap_C d1_der, show d1 X = 1 from ?_]
  · rfl
  · apply X_cancel; rw [X_d1, theta_X]; grind
theorem d2_be : d2 be = 0 := pmap_X d1_der
theorem d3_al : d3 al' = 1 := by unfold d3 al'; rw [pmap_C d2_der, d2_al]; rfl
theorem d3_be : d3 be' = 0 := by
  unfold d3 be'; rw [pmap_C d2_der, d2_be]; ext n; rw [coeff_C, coeff_zero]; split <;> rfl
theorem d3_x : d3 x = 0 := pmap_X d2_der

theorem d2_mono (a b : Nat) : d2 (mono a b) = (a : P2) * mono (a - 1) b := by
  unfold mono; rw [d2_der.mul, d2_der.pow, d2_der.pow, d2_al, d2_be]; grind

/-! ### Integration by parts -/

theorem av_rec (i : Nat) : ((i : Int) + 2) * av (i + 2) = 4 * (i + 1) * av i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q := ⟨i / 2, by omega⟩
    have c := central_succ q
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, av_even, av_even]
    have c' : ((q : Int) + 1) * (binom (2 * (q + 1)) (q + 1) : Int) = 2 * ((2 * q + 1) * (binom (2 * q) q : Int)) := by
      exact_mod_cast c
    push_cast; grind
  · obtain ⟨q, rfl⟩ : ∃ q, i = 2 * q + 1 := ⟨i / 2, by omega⟩
    rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega, av_odd, av_odd]; simp

theorem parts1 (N : Nat) (f : P1) (h1 : f.coeff N = 0) (h2 : f.coeff (N + 1) = 0) :
    avg (N + 1) (X * f - (4 - X * X) * d1 f) = 0 := by
  have t : ∀ i : Nat, (X * f - (4 - X * X) * d1 f).coeff i =
      (if i = 0 then 0 else (i : Int) * f.coeff (i - 1)) - 4 * ((i : Int) + 1) * f.coeff (i + 1) := by
    intro i
    rw [show X * f - (4 - X * X) * d1 f = X * f - C 4 * d1 f + X * (X * d1 f) by
      rw [show (C 4 : P1) = 4 from rfl]; grind]
    rw [coeff_add, coeff_sub, coeff_C_mul, X_d1]
    cases i with
    | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero]; simp only [d1, ite_true]; push_cast; grind
    | succ i =>
      rw [coeff_X_mul, coeff_X_mul, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      simp only [d1, theta]
      rw [show ((i : Nat) : Int) = (i : Int) from rfl]; push_cast; grind
  have s : ∀ M : Nat, avg (M + 1) (X * f - (4 - X * X) * d1 f) =
      -4 * (((M : Int) + 1) * av M * f.coeff (M + 1) + (if M = 0 then 0 else (M : Int) * av (M - 1) * f.coeff M)) := by
    intro M
    induction M with
    | zero => unfold avg; simp only [rsum]; rw [t]; simp; grind
    | succ M ih =>
      unfold avg at ih ⊢
      rw [rsum, ih, t]
      rw [ite_eq_right (Nat.succ_ne_zero M), ite_eq_right (Nat.succ_ne_zero M), Nat.add_sub_cancel]
      show _ + av (M + 1) * _ = _
      cases M with
      | zero =>
        clear t h1 h2 ih
        have a1 : av 1 = 0 := by decide
        have a0 : av 0 = 1 := by decide
        simp [a1, a0]
      | succ M =>
        have r := av_rec M
        rw [ite_eq_right (Nat.succ_ne_zero M), Nat.add_sub_cancel, show M + 1 + 1 = M + 2 by rfl]
        push_cast at r ⊢
        have r' : ((M : Int) + 2) * av (M + 2) * f.coeff (M + 1) - 4 * (M + 1) * av M * f.coeff (M + 1) = 0 := by
          rw [r]; exact Int.sub_self _
        clear r ih t
        apply Int.sub_eq_zero.mp
        rw [← r']
        clear r'
        generalize av (M + 2) = u2
        generalize av (M + 1) = u1
        generalize av M = u0
        generalize f.coeff (M + 1) = f1
        generalize f.coeff (M + 2) = f2
        generalize f.coeff (M + 2 + 1) = f3
        grind
  rw [s, h1, h2]; split <;> simp

/-- All coefficients of `α^i` with `i > k` are 0. -/
def Low (k : Nat) (f : P2) : Prop := ∀ b a, k < a → (f.coeff b).coeff a = 0

theorem avg_d (N : Nat) (f : P2) : avg N (d2 f) = d1 (avg N f) := by
  unfold avg; rw [d1_der.sum]; apply rsum_congr; intro i _
  rw [d1_der.mul]
  have z : d1 ((av i : Int) : P1) = 0 := by
    ext n; rw [coeff_zero]; show ((n + 1 : Nat) : Int) * (C (av i) : P1).coeff (n + 1) = 0
    rw [coeff_C, ite_eq_right (Nat.succ_ne_zero n), Int.mul_zero]
  rw [z]
  show ((av i : Int) : P1) * d1 (f.coeff i) = 0 * f.coeff i + ((av i : Int) : P1) * d1 (f.coeff i)
  grind

theorem parts (N k : Nat) (f : P2) (h : Low k f) (hk : k < N) :
    Av (N + 1) (al * f - (4 - al * al) * d2 f) = 0 := by
  have e : al * f - (4 - al * al) * d2 f = C X * f - C (4 - X * X) * d2 f := by
    congr 2; ext1; funext n
    unfold al
    rw [← C_mul, coeff_sub, show (4 : P2) = C 4 from rfl]; simp only [coeff_C]; split <;> grind
  unfold Av
  rw [e, avg_sub, avg_C_mul, avg_C_mul, avg_d]
  apply parts1
  all_goals
    unfold avg; rw [coeff_rsum]; apply rsum_zero; intro i _
    rw [show ((av i : Int) : P1) = C (av i) from rfl, coeff_C_mul, h i _ (by omega)]
    exact Int.mul_zero _

/-! ### The series `1/D` and `1/D²` -/

def cA : P2 := al + be
def cB : P2 := al * be + al * al + be * be - 8
def cK : P2 := al * al * al + be * be * be - 4 * al - 4 * be

def hs : Nat → P2
  | 0 => 1
  | 1 => cA
  | 2 => cA * cA - cB
  | m + 3 => cA * hs (m + 2) - cB * hs (m + 1) + cK * hs m
def qs : Nat → P2
  | 0 => 1
  | 1 => cA * qs 0 + hs 1
  | 2 => cA * qs 1 - cB * qs 0 + hs 2
  | m + 3 => cA * qs (m + 2) - cB * qs (m + 1) + cK * qs m + hs (m + 3)

def hh : P3 := ⟨hs⟩
def qq : P3 := ⟨qs⟩

theorem det_shift (f : P3) : det * f = f - C cA * (X * f) + C cB * (X * (X * f)) - C cK * (X * (X * (X * f))) := by
  have csub (p q : P2) : (C (p - q) : P3) = C p - C q := by
    ext1; funext n; simp only [coeff_sub, coeff_C]; split <;> grind
  have e1 : (C cA : P3) = al' + be' := by unfold cA; rw [C_add]; rfl
  have e2 : (C cB : P3) = al' * be' + al' * al' + be' * be' - 8 := by
    unfold cB; rw [csub, C_add, C_add, C_mul, C_mul, C_mul]; rfl
  have e3 : (C cK : P3) = al' * al' * al' + be' * be' * be' - 4 * al' - 4 * be' := by
    unfold cK; rw [csub, csub, C_add, C_mul, C_mul, C_mul, C_mul, C_mul, C_mul]; rfl
  have e : det = 1 - C cA * x + C cB * (x * x) - C cK * (x * x * x) := by rw [e1, e2, e3]; rfl
  rw [e]; unfold x; grind

theorem det_hh : det * hh = 1 := by
  rw [det_shift]; ext1; funext n
  simp only [coeff_sub, coeff_add, coeff_C_mul]
  match n with
  | 0 => simp only [coeff_X_mul_zero, coeff_one, ite_true, hh, hs]; grind
  | 1 => simp only [coeff_X_mul, coeff_X_mul_zero, coeff_one, hh, hs, Nat.succ_ne_zero, ite_false]; grind
  | 2 => simp only [coeff_X_mul, coeff_X_mul_zero, coeff_one, hh, hs, Nat.succ_ne_zero, ite_false]; grind
  | n + 3 => simp only [coeff_X_mul, coeff_one, hh, hs, Nat.succ_ne_zero, ite_false]; grind

theorem det_qq : det * qq = hh := by
  rw [det_shift]; ext1; funext n
  simp only [coeff_sub, coeff_add, coeff_C_mul]
  match n with
  | 0 => simp only [coeff_X_mul_zero, hh, qq, hs, qs]; grind
  | 1 => simp only [coeff_X_mul, coeff_X_mul_zero, hh, qq, hs, qs]; grind
  | 2 => simp only [coeff_X_mul, coeff_X_mul_zero, hh, qq, hs, qs]; grind
  | n + 3 => simp only [coeff_X_mul, hh, qq, qs]; grind

theorem qq_eq : qq = hh * hh := by
  calc qq = (det * hh) * qq := by rw [det_hh]; grind
    _ = hh * (det * qq) := by grind
    _ = _ := by rw [det_qq]

/-- A derivative of `1/D`. -/
theorem deriv_hh (d : P3 → P3) (h : IsDer d) : d hh = - (d det * qq) := by
  have e := congrArg d det_hh
  rw [h.mul, h.one] at e
  calc d hh = (det * hh) * d hh := by rw [det_hh]; grind
    _ = hh * (d det * hh + det * d hh) - d det * (hh * hh) := by grind
    _ = _ := by rw [e, ← qq_eq]; grind

theorem theta_der : IsDer (theta : P3 → P3) := ⟨theta_add, theta_mul⟩

/-! ### Degrees and symmetry -/

theorem Low.mono {k l : Nat} {f : P2} (h : Low k f) (hl : k ≤ l) : Low l f := fun b a ha => h b a (by omega)
theorem Low.add {k : Nat} {f g : P2} (h : Low k f) (h' : Low k g) : Low k (f + g) := by
  intro b a ha; rw [coeff_add, coeff_add, h b a ha, h' b a ha]; rfl
theorem Low.sub {k : Nat} {f g : P2} (h : Low k f) (h' : Low k g) : Low k (f - g) := by
  intro b a ha; rw [coeff_sub, coeff_sub, h b a ha, h' b a ha]; rfl
theorem Low.al {k : Nat} {f : P2} (h : Low k f) : Low (k + 1) (al * f) := by
  intro b a ha
  unfold DieWalks.al; rw [coeff_C_mul]
  cases a with
  | zero => omega
  | succ a => rw [coeff_X_mul]; exact h b a (by omega)
theorem Low.be {k : Nat} {f : P2} (h : Low k f) : Low k (be * f) := by
  intro b a ha
  unfold DieWalks.be
  cases b with
  | zero => rw [coeff_X_mul_zero, coeff_zero]
  | succ b => rw [coeff_X_mul]; exact h b a ha
theorem Low.int {k : Nat} {f : P2} (z : Int) (h : Low k f) : Low k ((z : P2) * f) := by
  intro b a ha
  rw [show (z : P2) = C (C z) from rfl, coeff_C_mul, coeff_C_mul, h b a ha]; exact Int.mul_zero z
theorem Low.one : Low 0 (1 : P2) := by
  intro b a ha; rw [coeff_one]; split
  · rw [coeff_one, ite_eq_right (by omega)]
  · exact coeff_zero a

theorem cA_mul (f : P2) : cA * f = al * f + be * f := by unfold cA; grind
theorem cB_mul (f : P2) : cB * f = al * (be * f) + al * (al * f) + be * (be * f) - ((8 : Int) : P2) * f := by
  rw [show ((8 : Int) : P2) = 8 from Ring.intCast_ofNat 8]; unfold cB; grind
theorem cK_mul (f : P2) : cK * f = al * (al * (al * f)) + be * (be * (be * f)) - ((4 : Int) : P2) * (al * f)
    - ((4 : Int) : P2) * (be * f) := by
  rw [show ((4 : Int) : P2) = 4 from Ring.intCast_ofNat 4]; unfold cK; grind

theorem Low.cA {k f} (h : Low k f) : Low (k + 1) (cA * f) := by
  rw [cA_mul]; exact h.al.add (h.be.mono (by omega))
theorem Low.cB {k f} (h : Low k f) : Low (k + 2) (cB * f) := by
  rw [cB_mul]
  exact (((h.be.al.mono (by omega)).add h.al.al).add (h.be.be.mono (by omega))).sub ((h.int 8).mono (by omega))
theorem Low.cK {k f} (h : Low k f) : Low (k + 3) (cK * f) := by
  rw [cK_mul]
  exact (((h.al.al.al).add (h.be.be.be.mono (by omega))).sub ((h.al.int 4).mono (by omega))).sub
    ((h.be.int 4).mono (by omega))

theorem hs_low (m : Nat) : Low m (hs m) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => exact Low.one
    | 1, _ => rw [show hs 1 = cA * 1 by simp only [hs]; grind]; exact Low.one.cA
    | 2, _ =>
      rw [show hs 2 = cA * (cA * 1) - cB * 1 by simp only [hs]; grind]
      exact Low.one.cA.cA.sub Low.one.cB
    | m + 3, ih =>
      exact (((ih (m + 2) (by omega)).cA).sub (ih (m + 1) (by omega)).cB).add (ih m (by omega)).cK

theorem mono_low (a b : Nat) {k : Nat} {f : P2} (h : Low k f) : Low (a + k) (mono a b * f) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    induction b with
    | zero => rw [show mono 0 0 * f = f by unfold mono; rw [Semiring.pow_zero, Semiring.pow_zero]; grind]; exact h
    | succ b ih => rw [mono_B, show mono 0 b * be * f = be * (mono 0 b * f) by grind]; exact ih.be
  | succ a ih =>
    rw [mono_A, show mono a b * al * f = al * (mono a b * f) by grind, show a + 1 + k = a + k + 1 by omega]
    exact ih.al

/-- Exchange `α` and `β`. -/
def swap (f : P2) : P2 := ⟨fun b => ⟨fun a => (f.coeff a).coeff b⟩⟩

theorem swap_add (f g : P2) : swap (f + g) = swap f + swap g := rfl
theorem swap_sub (f g : P2) : swap (f - g) = swap f - swap g := rfl
theorem swap_al (f : P2) : swap (al * f) = be * swap f := by
  ext b a
  show ((al * f).coeff a).coeff b = _
  unfold al be; rw [coeff_C_mul]
  cases b with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_zero]
  | succ b => rw [coeff_X_mul, coeff_X_mul]; rfl
theorem swap_be (f : P2) : swap (be * f) = al * swap f := by
  ext b a
  show ((be * f).coeff a).coeff b = _
  unfold al be; rw [coeff_C_mul]
  cases a with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_zero]
  | succ a => rw [coeff_X_mul, coeff_X_mul]; rfl
theorem swap_int (z : Int) (f : P2) : swap ((z : P2) * f) = (z : P2) * swap f := by
  ext b a
  show (((z : P2) * f).coeff a).coeff b = _
  rw [show (z : P2) = C (C z) from rfl, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]; rfl
theorem swap_one : swap 1 = 1 := by
  ext b a
  show ((1 : P2).coeff a).coeff b = ((1 : P2).coeff b).coeff a
  rw [coeff_one, coeff_one]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ite_true, ite_false, coeff_one, coeff_zero]
theorem swap_cA (f) : swap (cA * f) = cA * swap f := by
  rw [cA_mul, cA_mul, swap_add, swap_al, swap_be]; grind
theorem swap_cB (f) : swap (cB * f) = cB * swap f := by
  rw [cB_mul, cB_mul]; simp only [swap_add, swap_sub, swap_al, swap_be, swap_int]; grind
theorem swap_cK (f) : swap (cK * f) = cK * swap f := by
  rw [cK_mul, cK_mul]; simp only [swap_add, swap_sub, swap_al, swap_be, swap_int]; grind

theorem swap_hs (m : Nat) : swap (hs m) = hs m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => exact swap_one
    | 1, _ => rw [show hs 1 = cA * 1 by simp only [hs]; grind, swap_cA, swap_one]
    | 2, _ =>
      rw [show hs 2 = cA * (cA * 1) - cB * 1 by simp only [hs]; grind, swap_sub, swap_cA, swap_cA, swap_cB, swap_one]
    | m + 3, ih =>
      simp only [hs]
      rw [swap_add, swap_sub, swap_cA, swap_cB, swap_cK, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
theorem swap_qs (m : Nat) : swap (qs m) = qs m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => exact swap_one
    | 1, ih => simp only [qs]; rw [swap_add, swap_cA, swap_one, swap_hs]
    | 2, ih =>
      rw [show qs 2 = cA * qs 1 - cB * qs 0 + hs 2 from rfl, swap_add, swap_sub, swap_cA, swap_cB, swap_hs,
        ih 1 (by omega), ih 0 (by omega)]
    | m + 3, ih =>
      rw [show qs (m + 3) = cA * qs (m + 2) - cB * qs (m + 1) + cK * qs m + hs (m + 3) from rfl,
        swap_add, swap_add, swap_sub, swap_cA, swap_cB, swap_cK, swap_hs, ih (m + 2) (by omega),
        ih (m + 1) (by omega), ih m (by omega)]

theorem swap_mono (a b : Nat) (f : P2) : swap (mono a b * f) = mono b a * swap f := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      have e : mono 0 0 = 1 := by unfold mono; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
      rw [e, Semiring.one_mul, Semiring.one_mul]
    | succ b ih =>
      rw [mono_B, show mono 0 b * be * f = be * (mono 0 b * f) by grind, swap_be, ih, mono_A]; grind
  | succ a ih =>
    rw [mono_A, show mono a b * al * f = al * (mono a b * f) by grind, swap_al, ih, mono_B]; grind

theorem rsum_swap (N M : Nat) (F : Nat → Nat → Int) :
    rsum N (fun i => rsum M fun j => F i j) = rsum M fun j => rsum N fun i => F i j := by
  induction N with
  | zero => simp only [rsum]; exact (rsum_zero M _ fun _ _ => rfl).symm
  | succ N ih => simp only [rsum]; rw [ih, ← rsum_add]

theorem Av_eq (N : Nat) (f : P2) :
    Av N f = rsum N fun a => rsum N fun b => av a * (av b * (f.coeff b).coeff a) := by
  unfold Av avg
  apply rsum_congr; intro a _
  rw [coeff_rsum, ← rsum_mul]
  apply rsum_congr; intro b _
  rw [show ((av b : Int) : P1) = C (av b) from rfl, coeff_C_mul]; rfl

theorem Av_swap (N : Nat) (f : P2) : Av N (swap f) = Av N f := by
  rw [Av_eq, Av_eq, rsum_swap]
  apply rsum_congr; intro a _; apply rsum_congr; intro b _
  show av b * (av a * (f.coeff b).coeff a) = _; grind

/-! ### The numbers `at N m a b` and their relations -/

def at' (N m a b : Nat) : Int := Av N (mono a b * qs m)

theorem at_swap (N m a b : Nat) : at' N m a b = at' N m b a := by
  unfold at'; rw [← Av_swap, swap_mono, swap_qs]

/-- `(i, j, e, c)` stands for `c α^i β^j x^e`. -/
abbrev Terms := List (Nat × Nat × Nat × Int)

def poly : Terms → P3
  | [] => 0
  | (i, j, e, c) :: L => (c : P3) * (C (mono i j) * x ^ e) + poly L

def value (N m a b : Nat) : Terms → Int
  | [] => 0
  | (i, j, e, c) :: L => c * at' N (m - e) (a + i) (b + j) + value N m a b L

theorem coeff_x_pow (e : Nat) (f : P3) : ∀ m, e ≤ m → (x ^ e * f).coeff m = f.coeff (m - e) := by
  induction e with
  | zero => intro m _; rw [Semiring.pow_zero, Semiring.one_mul, Nat.sub_zero]
  | succ e ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Semiring.pow_succ, show x ^ e * x * f = X * (x ^ e * f) by unfold x; grind, coeff_X_mul, ih m (by omega),
      show m + 1 - (e + 1) = m - e by omega]

theorem mono_mul (a b i j : Nat) : mono a b * mono i j = mono (a + i) (b + j) := by
  unfold mono; rw [pow_add', pow_add']; grind

theorem value_eq (N m a b : Nat) : ∀ L : Terms, (∀ t ∈ L, t.2.2.1 ≤ m) →
    Av N ((C (mono a b) * (poly L * qq)).coeff m) = value N m a b L := by
  intro L
  induction L with
  | nil =>
    intro _
    rw [show C (mono a b) * (poly [] * qq) = ((0 : Int) : P3) * 1 by
      simp only [poly]; rw [show ((0 : Int) : P3) = 0 from Ring.intCast_ofNat 0]; grind]
    rw [show (((0 : Int) : P3) * 1).coeff m = ((0 : Int) : P2) * (1 : P3).coeff m from coeff_C_mul _ _ _, Av_int]
    simp [value]
  | cons t L ih =>
    obtain ⟨i, j, e, c⟩ := t
    intro h
    have he : e ≤ m := h _ List.mem_cons_self
    simp only [poly, value]
    rw [show C (mono a b) * (((c : P3) * (C (mono i j) * x ^ e) + poly L) * qq) =
      (c : P3) * (x ^ e * (C (mono a b) * C (mono i j) * qq)) + C (mono a b) * (poly L * qq) by grind,
      coeff_add, Av_add, ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    congr 1
    rw [show ((c : P3) * (x ^ e * (C (mono a b) * C (mono i j) * qq))).coeff m =
      (c : P2) * (x ^ e * (C (mono a b) * C (mono i j) * qq)).coeff m from coeff_C_mul _ _ _, Av_int,
      coeff_x_pow e _ m he, ← C_mul, coeff_C_mul, mono_mul]
    rfl

/-- `D`, `x dD/dx` and `dD/dα`. -/
def tD : Terms := [(0,0,0,1), (1,0,1,-1), (0,1,1,-1), (1,1,2,1), (2,0,2,1), (0,2,2,1), (0,0,2,-8),
  (3,0,3,-1), (0,3,3,-1), (1,0,3,4), (0,1,3,4)]
def tX : Terms := [(1,0,1,-1), (0,1,1,-1), (1,1,2,2), (2,0,2,2), (0,2,2,2), (0,0,2,-16),
  (3,0,3,-3), (0,3,3,-3), (1,0,3,12), (0,1,3,12)]
def tA : Terms := [(0,0,1,-1), (0,1,2,1), (1,0,2,2), (2,0,3,-3), (0,0,3,4)]

theorem mono3 (i j : Nat) : (C (mono i j) : P3) = al' ^ i * be' ^ j := by unfold mono; rw [C_mul, C_pow, C_pow]; rfl

theorem p1 {R : Type} [CommRing R] (a : R) : a ^ 1 = a := by
  rw [show (1 : Nat) = 0 + 1 by rfl, Semiring.pow_succ, Semiring.pow_zero]; grind
theorem p2 {R : Type} [CommRing R] (a : R) : a ^ 2 = a * a := by
  rw [show (2 : Nat) = 1 + 1 by rfl, Semiring.pow_succ, p1]
theorem p3 {R : Type} [CommRing R] (a : R) : a ^ 3 = a * a * a := by
  rw [show (3 : Nat) = 2 + 1 by rfl, Semiring.pow_succ, p2]

theorem poly_D : poly tD = det := by
  simp only [poly, tD, mono3, p1, p2, p3, Semiring.pow_zero]; unfold det; grind
theorem poly_X : poly tX = theta det := by
  have t8 : theta (8 : P3) = 0 := theta_C _
  have t4 : theta (4 : P3) = 0 := theta_C _
  have t1 : theta (1 : P3) = 0 := theta_C _
  have ta : theta al' = 0 := theta_C _
  have tb : theta be' = 0 := theta_C _
  have tx : theta x = x := theta_X
  simp only [poly, tX, mono3, p1, p2, p3, Semiring.pow_zero]; unfold det
  simp only [theta_sub, theta_add, theta_mul, t8, t4, t1, ta, tb, tx]; grind
theorem poly_A : poly tA = d3 det := by
  have h := d3_der
  have n8 : d3 (8 : P3) = 0 := h.nat 8
  have n4 : d3 (4 : P3) = 0 := h.nat 4
  simp only [poly, tA, mono3, p1, p2, p3, Semiring.pow_zero]; unfold det
  simp only [h.sub, h.add, h.mul, n8, n4, h.one, d3_al, d3_be, d3_x]; grind

theorem qq_low (m : Nat) (k : Nat) (a b : Nat) (hk : a + m ≤ k) : Low k (mono a b * hs m) :=
  (mono_low a b (hs_low m)).mono hk

theorem coeff_Cmul (c : P2) (f : P3) (m : Nat) : (C c * f).coeff m = c * f.coeff m := coeff_C_mul c f m

theorem value_scale (N m a b : Nat) (z : Int) (L : Terms) :
    value N m a b (L.map fun t => (t.1, t.2.1, t.2.2.1, z * t.2.2.2)) = z * value N m a b L := by
  induction L with
  | nil => simp [value]
  | cons t L ih => simp only [List.map_cons, value, ih]; grind

/-- Differentiating `α^a β^b / D` in `x`. -/
theorem rel2 (N m a b : Nat) (hm : 3 ≤ m) : (m : Int) * value N m a b tD + value N m a b tX = 0 := by
  have hD : ∀ t ∈ tD, t.2.2.1 ≤ m := by
    intro t ht; have : t.2.2.1 ≤ 3 := by revert t; decide
    omega
  have hX : ∀ t ∈ tX, t.2.2.1 ≤ m := by
    intro t ht; have : t.2.2.1 ≤ 3 := by revert t; decide
    omega
  rw [← value_eq N m a b tD hD, ← value_eq N m a b tX hX, poly_D, poly_X, det_qq, ← Av_int, ← Av_add]
  have e : theta hh = - (theta det * qq) := deriv_hh theta theta_der
  rw [coeff_Cmul, coeff_Cmul]
  have e' : (theta det * qq).coeff m = - ((m : P2) * hh.coeff m) := by
    have := congrArg (fun f : P3 => f.coeff m) e
    simp only [coeff_neg] at this
    have t : (theta hh).coeff m = (m : P2) * hh.coeff m := rfl
    rw [← t, this]; grind
  rw [e', show ((m : Int) : P2) = (m : P2) from Ring.intCast_natCast m,
    show (m : P2) * (mono a b * hh.coeff m) + mono a b * - ((m : P2) * hh.coeff m) = ((0 : Int) : P2) * 0 by grind, Av_int]
  simp

/-- `D² / D² = 1`: a sum over two copies of the terms of `D`. -/
def value2 (N m a b : Nat) (L : Terms) : Terms → Int
  | [] => 0
  | (i, j, e, c) :: L' => c * value N (m - e) (a + i) (b + j) L + value2 N m a b L L'

theorem value2_eq (N m a b : Nat) (L : Terms) : ∀ L' : Terms, (∀ t ∈ L', ∀ s ∈ L, t.2.2.1 + s.2.2.1 ≤ m) →
    (∀ t ∈ L', t.2.2.1 ≤ m) →
    Av N ((C (mono a b) * (poly L' * (poly L * qq))).coeff m) = value2 N m a b L L' := by
  intro L'
  induction L' with
  | nil =>
    intro _ _
    rw [show C (mono a b) * (poly [] * (poly L * qq)) = ((0 : Int) : P3) * 1 by
      simp only [poly]; rw [show ((0 : Int) : P3) = 0 from Ring.intCast_ofNat 0]; grind]
    rw [show (((0 : Int) : P3) * 1).coeff m = ((0 : Int) : P2) * (1 : P3).coeff m from coeff_C_mul _ _ _, Av_int]
    simp [value2]
  | cons t L' ih =>
    obtain ⟨i, j, e, c⟩ := t
    intro h h'
    have he : e ≤ m := h' _ List.mem_cons_self
    simp only [poly, value2]
    rw [show C (mono a b) * (((c : P3) * (C (mono i j) * x ^ e) + poly L') * (poly L * qq)) =
      (c : P3) * (x ^ e * (C (mono a b) * C (mono i j) * (poly L * qq))) + C (mono a b) * (poly L' * (poly L * qq)) by grind,
      coeff_add, Av_add, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (fun t ht => h' t (List.mem_cons_of_mem _ ht))]
    congr 1
    rw [show ((c : P3) * (x ^ e * (C (mono a b) * C (mono i j) * (poly L * qq)))).coeff m =
      (c : P2) * (x ^ e * (C (mono a b) * C (mono i j) * (poly L * qq))).coeff m from coeff_C_mul _ _ _, Av_int,
      coeff_x_pow e _ m he, ← C_mul, mono_mul, value_eq]
    intro s hs; have := h _ List.mem_cons_self s hs; simp only at this; omega

theorem tD_le : ∀ t ∈ tD, t.2.2.1 ≤ 3 := by decide
theorem tX_le : ∀ t ∈ tX, t.2.2.1 ≤ 3 := by decide
theorem tA_le : ∀ t ∈ tA, t.2.2.1 ≤ 3 := by decide

theorem rel3 (N m a b : Nat) (hm : 6 ≤ m) : value2 N m a b tD tD = 0 := by
  rw [← value2_eq N m a b tD tD (fun t ht s hs => by have := tD_le t ht; have := tD_le s hs; omega)
    (fun t ht => by have := tD_le t ht; omega), poly_D, det_qq, det_hh, coeff_Cmul, coeff_one,
    ite_eq_right (by omega), show mono a b * 0 = ((0 : Int) : P2) * 0 by grind, Av_int]
  simp

/-- `T(n)` in terms of the numbers `at'`. -/
theorem T_at (N n : Nat) (hn : 3 ≤ n) (hN : 2 * n < N) : T n = - value2 N (2 * n) 0 0 tD tX := by
  rw [← value2_eq N (2 * n) 0 0 tD tX (fun t ht s hs => by have := tX_le t ht; have := tD_le s hs; omega)
    (fun t ht => by have := tX_le t ht; omega), poly_D, poly_X, det_qq, T_eq_Av n N hN]
  have e : trs = 3 - theta det * hh := by
    have h := det_trs
    have td : theta det = - ((al' + be') * x) + 2 * (al' * be' + al' * al' + be' * be' - 8) * (x * x)
        - 3 * (al' * al' * al' + be' * be' * be' - 4 * al' - 4 * be') * (x * x * x) := by
      rw [← poly_X]; simp only [poly, tX, mono3, p1, p2, p3, Semiring.pow_zero]; grind
    have h2 : det * trs = 3 * det - theta det := by rw [h, td]; unfold det; grind
    calc trs = (det * hh) * trs := by rw [det_hh]; grind
      _ = hh * (det * trs) := by grind
      _ = 3 * (det * hh) - theta det * hh := by rw [h2]; grind
      _ = _ := by rw [det_hh]; grind
  have c : tr (2 * n) = - (theta det * hh).coeff (2 * n) := by
    have := congrArg (fun f : P3 => f.coeff (2 * n)) e
    simp only [coeff_sub] at this
    rw [show (3 : P3).coeff (2 * n) = 0 by
      show (C (3 : P2) : P3).coeff (2 * n) = 0; rw [coeff_C, ite_eq_right (by omega)]] at this
    rw [show tr (2 * n) = trs.coeff (2 * n) from rfl, this]; grind
  rw [c, coeff_Cmul, show mono 0 0 = 1 by unfold mono; rw [Semiring.pow_zero, Semiring.pow_zero]; grind, Semiring.one_mul,
    show - (theta det * hh).coeff (2 * n) = ((-1 : Int) : P2) * (theta det * hh).coeff (2 * n) by
      rw [show ((-1 : Int) : P2) = -1 from by rw [Ring.intCast_neg]; rfl]; grind, Av_int]
  omega

/-- Integrating the derivative of `2 sinθ α^a β^b / D` in `θ`. -/
theorem rel1 (N m a b : Nat) (hm : 3 ≤ m) (hN : a + m < N) :
    value (N + 1) m (a + 1) b tD - (a : Int) * (4 * value (N + 1) m (a - 1) b tD - value (N + 1) m (a - 1 + 2) b tD)
      + (4 * value (N + 1) m a b tA - value (N + 1) m (a + 2) b tA) = 0 := by
  have hD : ∀ t ∈ tD, t.2.2.1 ≤ m := fun t ht => by have := tD_le t ht; omega
  have hA : ∀ t ∈ tA, t.2.2.1 ≤ m := fun t ht => by have := tA_le t ht; omega
  have base := parts N (a + m) (mono a b * hs m) (mono_low a b (hs_low m)) hN
  have e : d3 hh = - (d3 det * qq) := deriv_hh d3 d3_der
  have e' : d2 (hs m) = - (d3 det * qq).coeff m := congrArg (fun f : P3 => f.coeff m) e
  rw [d2_der.mul, d2_mono, e'] at base
  simp only [← value_eq (N + 1) m _ _ tD hD, ← value_eq (N + 1) m _ _ tA hA, poly_D, poly_A, det_qq, coeff_Cmul]
  rw [show hh.coeff m = hs m from rfl]
  rw [← Av_int, ← Av_int, ← Av_sub, ← Av_int, ← Av_sub, ← Av_sub, ← Av_add]
  rw [← base]
  congr 1
  rw [mono_A a b, show mono (a - 1 + 2) b = mono (a - 1) b * al * al by rw [mono_A, mono_A],
    show mono (a + 2) b = mono a b * al * al by rw [mono_A, mono_A],
    show ((a : Int) : P2) = (a : P2) from Ring.intCast_natCast a, show ((4 : Int) : P2) = 4 from Ring.intCast_ofNat 4]
  grind
end InRing
end DieWalks
