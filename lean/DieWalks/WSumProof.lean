/- The proof that `W(n)` is the single sum in the paper.  Nothing here needs to be trusted.

The sum satisfies the same recurrence as `W(n)` and has the same first values. -/
import DieWalks.OneInTwelveProof
import DieWalks.WRecurrenceProof
namespace DieWalks

/-! ### The powers of `x - 3x²` -/

/-- `pw m n` is the coefficient of `x^n` in `(x - 3x²)^m`. -/
def pw : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, 1 => pw m 0
  | m + 1, n + 2 => pw m (n + 1) - 3 * pw m n

theorem pw_big (m : Nat) : ∀ n, n < m → pw m n = 0 := by
  induction m with
  | zero => intro n h; omega
  | succ m ih =>
    intro n h
    match n with
    | 0 => rfl
    | 1 => exact ih 0 (by omega)
    | n + 2 => simp only [pw]; rw [ih (n + 1) (by omega), ih n (by omega)]; rfl

theorem pw_binom (m : Nat) : ∀ j, pw m (m + j) = binom m j * (-3) ^ j := by
  induction m with
  | zero => intro j; cases j <;> simp [pw, binom]
  | succ m ih =>
    intro j
    cases j with
    | zero =>
      have h := ih 0
      cases m with
      | zero => simp [pw, binom]
      | succ m =>
        have h0 := pw_big (m + 1) m (by omega)
        simp only [Nat.add_zero] at h ⊢
        simp only [pw] at h ⊢
        rw [show pw (m + 1) (m + 1) - 3 * pw (m + 1) m = pw (m + 1) (m + 1) by rw [h0]; omega]
        simpa [binom, pw] using h
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      rw [show m + 1 + (j + 1) = (m + j) + 2 by omega]
      simp only [pw, binom]
      rw [show m + j + 1 = m + (j + 1) by omega, h1, h2]
      push_cast
      grind

/-- `(1 - 3x) x d/dx (x - 3x²)^m = m (1 - 6x) (x - 3x²)^m`. -/
theorem pw_deriv (m : Nat) : ∀ n : Nat,
    ((n:Int) + 1) * pw m (n + 1) - 3 * n * pw m n = m * (pw m (n + 1) - 6 * pw m n) := by
  have z : ∀ m : Nat, (m : Int) * pw m 0 = 0 := by intro m; cases m <;> simp [pw]
  induction m with
  | zero => intro n; cases n <;> simp [pw]
  | succ m ih =>
    intro n
    match n with
    | 0 =>
      have := z m
      simp only [pw]; push_cast; grind
    | 1 =>
      have h := ih 0
      have := z m
      simp only [pw] at h ⊢; push_cast at h ⊢; grind
    | n + 2 =>
      have h1 := ih (n + 1)
      have h2 := ih n
      simp only [pw]; push_cast at h1 h2 ⊢; grind

/-! ### Sums over `m` -/

/-- `g 0 + ... + g (N-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | N + 1, g => sumTo N g + g N

theorem sumTo_congr (N) (f g : Nat → Int) (h : ∀ m, m < N → f m = g m) : sumTo N f = sumTo N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumTo]; rw [ih fun m hm => h m (by omega), h N (by omega)]

theorem sumTo_lin (N) (c d : Int) (f g : Nat → Int) :
    sumTo N (fun m => c * f m + d * g m) = c * sumTo N f + d * sumTo N g := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih => simp only [sumTo, ih]; grind

theorem sumTo_front (N) (g : Nat → Int) : sumTo (N + 1) g = g 0 + sumTo N fun m => g (m + 1) := by
  induction N with
  | zero => simp [sumTo]
  | succ N ih => rw [sumTo, ih]; simp only [sumTo]; omega

theorem sumTo_more (N k) (g : Nat → Int) (h : ∀ m, N ≤ m → g m = 0) : sumTo (N + k) g = sumTo N g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show N + (k + 1) = N + k + 1 by omega, sumTo, ih, h _ (by omega)]; omega

theorem sumTo_list (N) (g : Nat → Int) : ((List.range N).map g).sum = sumTo N g := by
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [sumTo]

/-- The squares of the central binomial coefficients. -/
def cb (m : Nat) : Int := (binom (2 * m) m : Int) ^ 2

theorem cb_succ (m : Nat) : ((m:Int) + 1) ^ 2 * cb (m + 1) = 4 * (2 * m + 1) ^ 2 * cb m := by
  have h := central_succ m
  have h' : ((m:Int) + 1) * (binom (2 * (m + 1)) (m + 1) : Int) =
      2 * ((2 * m + 1) * (binom (2 * m) m : Int)) := by exact_mod_cast h
  unfold cb
  have : ((m:Int) + 1) ^ 2 * (binom (2 * (m + 1)) (m + 1) : Int) ^ 2 =
      (((m:Int) + 1) * (binom (2 * (m + 1)) (m + 1) : Int)) ^ 2 := by grind
  rw [this, h']; grind

/-- `Σ m^i C(2m,m)² [x^n](x - 3x²)^m`, over all `m ≤ n`. -/
def V (i n : Nat) : Int := sumTo (n + 1) fun m => (m:Int) ^ i * cb m * pw m n

theorem V_ext (i n k : Nat) : V i n = sumTo (n + 1 + k) fun m => (m:Int) ^ i * cb m * pw m n := by
  refine (sumTo_more (n + 1) k _ fun m hm => ?_).symm
  rw [pw_big m n (by omega), Int.mul_zero]

theorem V_deriv (i n : Nat) :
    ((n:Int) + 1) * V i (n + 1) - 3 * n * V i n = V (i + 1) (n + 1) - 6 * V (i + 1) n := by
  rw [V_ext i n 1, V_ext (i + 1) n 1]
  unfold V
  have l := sumTo_lin (n + 1 + 1) ((n:Int) + 1) (-(3 * n)) (fun m => (m:Int) ^ i * cb m * pw m (n + 1))
    (fun m => (m:Int) ^ i * cb m * pw m n)
  have r := sumTo_lin (n + 1 + 1) 1 (-6) (fun m => (m:Int) ^ (i + 1) * cb m * pw m (n + 1))
    (fun m => (m:Int) ^ (i + 1) * cb m * pw m n)
  have e := sumTo_congr (n + 1 + 1) _ _ fun m _ =>
    show ((n:Int) + 1) * ((m:Int) ^ i * cb m * pw m (n + 1)) + -(3 * n) * ((m:Int) ^ i * cb m * pw m n) =
      1 * ((m:Int) ^ (i + 1) * cb m * pw m (n + 1)) + -6 * ((m:Int) ^ (i + 1) * cb m * pw m n) by
    have h := pw_deriv m n
    rw [Int.pow_succ]
    have h2 : (m:Int) ^ i * cb m * (((n:Int) + 1) * pw m (n + 1) - 3 * n * pw m n) =
      (m:Int) ^ i * cb m * (m * (pw m (n + 1) - 6 * pw m n)) := by rw [h]
    generalize (m:Int) ^ i = q at h2 ⊢
    grind
  rw [l, r] at e
  grind

theorem V_shift (n : Nat) : V 2 (n + 2) - 16 * (V 2 (n + 1) - 3 * V 2 n) =
    16 * (V 1 (n + 1) - 3 * V 1 n) + 4 * (V 0 (n + 1) - 3 * V 0 n) := by
  have hl : V 2 (n + 2) = sumTo (n + 2) fun m => ((m:Int) + 1) ^ 2 * cb (m + 1) * (pw m (n + 1) - 3 * pw m n) := by
    unfold V; rw [sumTo_front]
    simp only [pw]; push_cast; simp
  have term : ∀ m : Nat, ((m:Int) + 1) ^ 2 * cb (m + 1) * (pw m (n + 1) - 3 * pw m n) =
      1 * (16 * ((m:Int) ^ 2 * cb m * pw m (n + 1)) + -48 * ((m:Int) ^ 2 * cb m * pw m n)) +
      1 * (1 * (16 * ((m:Int) ^ 1 * cb m * pw m (n + 1)) + -48 * ((m:Int) ^ 1 * cb m * pw m n)) +
        1 * (4 * ((m:Int) ^ 0 * cb m * pw m (n + 1)) + -12 * ((m:Int) ^ 0 * cb m * pw m n))) := by
    intro m; rw [cb_succ]; grind
  rw [hl, sumTo_congr (n + 2) _ _ fun m _ => term m]
  simp only [sumTo_lin]
  rw [V_ext 2 n 1, V_ext 1 n 1, V_ext 0 n 1]
  unfold V
  grind

/-- Three relations between sequences `S`, `G`, `H` imply a recurrence of order 4 for `S`. -/
theorem order4 (S G H : Nat → Int) (n : Nat)
    (h1 : ∀ n : Nat, ((n:Int) + 1) * S (n + 1) - 3 * n * S n = G (n + 1) - 6 * G n)
    (h2 : ∀ n : Nat, ((n:Int) + 1) * G (n + 1) - 3 * n * G n = H (n + 1) - 6 * H n)
    (h3 : ∀ n : Nat, H (n + 2) - 16 * (H (n + 1) - 3 * H n) =
      16 * (G (n + 1) - 3 * G n) + 4 * (S (n + 1) - 3 * S n)) :
    ((n:Int) + 4) ^ 3 * S (n + 4) + (432*n^3 + 3024*n^2 + 4752*n + 2160) * S n + (-432*n^3 - 3600*n^2 - 8640*n - 6552) * S (n + 1) + (153*n^3 + 1473*n^2 + 4500*n + 4476) * S (n + 2) + (-22*n^3 - 239*n^2 - 857*n - 1018) * S (n + 3) = 0 := by
  have e0 : (((n:Int) + 1) * S (n + 1) - 3 * n * S n - (G (n + 1) - 6 * G n)) = 0 := by
    have := h1 (n + 0); push_cast at this; grind
  have e1 : (((n:Int) + 1) * G (n + 1) - 3 * n * G n - (H (n + 1) - 6 * H n)) = 0 := by
    have := h2 (n + 0); push_cast at this; grind
  have e2 : (((n:Int) + 2) * S (n + 2) - 3 * (n + 1) * S (n + 1) - (G (n + 2) - 6 * G (n + 1))) = 0 := by
    have := h1 (n + 1); push_cast at this; grind
  have e3 : (((n:Int) + 2) * G (n + 2) - 3 * (n + 1) * G (n + 1) - (H (n + 2) - 6 * H (n + 1))) = 0 := by
    have := h2 (n + 1); push_cast at this; grind
  have e4 : (H (n + 2) - 16 * (H (n + 1) - 3 * H n) - 16 * (G (n + 1) - 3 * G n) - 4 * (S (n + 1) - 3 * S n)) = 0 := by
    have := h3 (n + 0); push_cast at this; grind
  have e5 : (((n:Int) + 3) * S (n + 3) - 3 * (n + 2) * S (n + 2) - (G (n + 3) - 6 * G (n + 2))) = 0 := by
    have := h1 (n + 2); push_cast at this; grind
  have e6 : (((n:Int) + 3) * G (n + 3) - 3 * (n + 2) * G (n + 2) - (H (n + 3) - 6 * H (n + 2))) = 0 := by
    have := h2 (n + 2); push_cast at this; grind
  have e7 : (H (n + 3) - 16 * (H (n + 2) - 3 * H (n + 1)) - 16 * (G (n + 2) - 3 * G (n + 1)) - 4 * (S (n + 2) - 3 * S (n + 1))) = 0 := by
    have := h3 (n + 1); push_cast at this; grind
  have e8 : (((n:Int) + 4) * S (n + 4) - 3 * (n + 3) * S (n + 3) - (G (n + 4) - 6 * G (n + 3))) = 0 := by
    have := h1 (n + 3); push_cast at this; grind
  have e9 : (((n:Int) + 4) * G (n + 4) - 3 * (n + 3) * G (n + 3) - (H (n + 4) - 6 * H (n + 3))) = 0 := by
    have := h2 (n + 3); push_cast at this; grind
  have e10 : (H (n + 4) - 16 * (H (n + 3) - 3 * H (n + 2)) - 16 * (G (n + 3) - 3 * G (n + 2)) - 4 * (S (n + 3) - 3 * S (n + 2))) = 0 := by
    have := h3 (n + 2); push_cast at this; grind
  have key : ((n:Int) + 4) ^ 3 * S (n + 4) + (432*n^3 + 3024*n^2 + 4752*n + 2160) * S n + (-432*n^3 - 3600*n^2 - 8640*n - 6552) * S (n + 1) + (153*n^3 + 1473*n^2 + 4500*n + 4476) * S (n + 2) + (-22*n^3 - 239*n^2 - 857*n - 1018) * S (n + 3) + ((144*n^2 + 1008*n + 1440) * (((n:Int) + 1) * S (n + 1) - 3 * n * S n - (G (n + 1) - 6 * G n)) + (288*n + 1440) * (((n:Int) + 1) * G (n + 1) - 3 * n * G n - (H (n + 1) - 6 * H n)) + (-96*n^2 - 720*n - 1248) * (((n:Int) + 2) * S (n + 2) - 3 * (n + 1) * S (n + 1) - (G (n + 2) - 6 * G (n + 1))) + (-144*n - 672) * (((n:Int) + 2) * G (n + 2) - 3 * (n + 1) * G (n + 1) - (H (n + 2) - 6 * H (n + 1))) + (-36*n - 180) * (H (n + 2) - 16 * (H (n + 1) - 3 * H n) - 16 * (G (n + 1) - 3 * G n) - 4 * (S (n + 1) - 3 * S n)) + (19*n^2 + 149*n + 286) * (((n:Int) + 3) * S (n + 3) - 3 * (n + 2) * S (n + 2) - (G (n + 3) - 6 * G (n + 2))) + (22*n + 94) * (((n:Int) + 3) * G (n + 3) - 3 * (n + 2) * G (n + 2) - (H (n + 3) - 6 * H (n + 2))) + (12*n + 54) * (H (n + 3) - 16 * (H (n + 2) - 3 * H (n + 1)) - 16 * (G (n + 2) - 3 * G (n + 1)) - 4 * (S (n + 2) - 3 * S (n + 1))) + (-n^2 - 8*n - 16) * (((n:Int) + 4) * S (n + 4) - 3 * (n + 3) * S (n + 3) - (G (n + 4) - 6 * G (n + 3))) + (-n - 4) * (((n:Int) + 4) * G (n + 4) - 3 * (n + 3) * G (n + 3) - (H (n + 4) - 6 * H (n + 3))) + (-n - 4) * (H (n + 4) - 16 * (H (n + 3) - 3 * H (n + 2)) - 16 * (G (n + 3) - 3 * G (n + 2)) - 4 * (S (n + 3) - 3 * S (n + 2)))) = 0 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 h1 h2 h3
    grind
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, Int.mul_zero, Int.add_zero] at key
  exact key

/-- The sum satisfies the recurrence of `W(n)`. -/
theorem V_recurrence (n : Nat) : ((n:Int) + 2) * (n + 3) ^ 2 * V 0 (n + 3) =
    (n + 2) * (19 * n ^ 2 + 95 * n + 118) * V 0 (n + 2)
      - 24 * (4 * n ^ 3 + 24 * n ^ 2 + 46 * n + 29) * V 0 (n + 1)
      + 144 * (n + 1) ^ 2 * (n + 3) * V 0 n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := order4 (V 0) (V 1) (V 2) n (V_deriv 0) (V_deriv 1) V_shift
    -- the order-4 recurrence is a combination of this recurrence at `n` and at `n + 1`
    have key : ((n:Int) + 4) * ((((n:Int) + 1) + 2) * (((n:Int) + 1) + 3) ^ 2 * V 0 (n + 4) - ((((n:Int) + 1) + 2) * (19 * ((n:Int) + 1) ^ 2 + 95 * ((n:Int) + 1) + 118) * V 0 (n + 3) - 24 * (4 * ((n:Int) + 1) ^ 3 + 24 * ((n:Int) + 1) ^ 2 + 46 * ((n:Int) + 1) + 29) * V 0 (n + 2) + 144 * (((n:Int) + 1) + 1) ^ 2 * (((n:Int) + 1) + 3) * V 0 (n + 1))) =
        (n + 3) * (((n:Int) + 4) ^ 3 * V 0 (n + 4) + (432*n^3 + 3024*n^2 + 4752*n + 2160) * V 0 n + (-432*n^3 - 3600*n^2 - 8640*n - 6552) * V 0 (n + 1) + (153*n^3 + 1473*n^2 + 4500*n + 4476) * V 0 (n + 2) + (-22*n^3 - 239*n^2 - 857*n - 1018) * V 0 (n + 3)) +
        3 * (n + 5) * (((n:Int) + 2) * (n + 3) ^ 2 * V 0 (n + 3) - (((n:Int) + 2) * (19 * (n:Int) ^ 2 + 95 * (n:Int) + 118) * V 0 (n + 2) - 24 * (4 * (n:Int) ^ 3 + 24 * (n:Int) ^ 2 + 46 * (n:Int) + 29) * V 0 (n + 1) + 144 * ((n:Int) + 1) ^ 2 * ((n:Int) + 3) * V 0 n)) := by
      clear h ih
      grind
    rw [h, Int.sub_eq_zero.mpr ih, Int.mul_zero, Int.mul_zero, Int.add_zero] at key
    have pos : ((n:Int) + 4) ≠ 0 := by omega
    have := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp key).resolve_left pos)
    rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 1 = n + 2 by omega]
    push_cast
    exact this

theorem W_eq_V (n : Nat) : W n = V 0 n ∧ W (n + 1) = V 0 (n + 1) ∧ W (n + 2) = V 0 (n + 2) := by
  obtain ⟨w0, w1, w2, hw⟩ := w_recurrence
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  | succ n ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨i1, i2, ?_⟩
    have h1 := hw n
    have h2 := V_recurrence n
    rw [i0, i1, i2, ← h2] at h1
    have pos : ((n:Int) + 2) * (n + 3) ^ 2 ≠ 0 :=
      Int.mul_ne_zero (by omega) (by rw [show ((n:Int) + 3) ^ 2 = (n + 3) * (n + 3) by grind]; exact Int.mul_ne_zero (by omega) (by omega))
    exact Int.eq_of_mul_eq_mul_left pos h1

/-- `W(n)` is the single sum in the paper. -/
theorem w_sum : WSum := by
  intro n
  rw [(W_eq_V n).1, sumTo_list]
  unfold V
  apply sumTo_congr; intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
  rw [pw_binom, show m + j - m = j by omega]
  unfold cb; grind

#print axioms w_sum
end DieWalks
