/- The proof that about one return in twelve restores the die.  Nothing here needs to be trusted.

By the restoration equation, `12 a(n)` differs from the number of returns by
`2 W(n) + 3 T(n)`.  We show that this difference grows like at most `48^(2n/3)`,
which is about `13.2^n`, while the number of returns is at least `16^n / (2n+1)^2`.
The bound on `T(n)` is simpler and weaker than the one in the paper. -/
import DieWalks.RestorationEquationProof
namespace DieWalks

/-! ### The size of `W(n)` -/

/-- Every coefficient of `p` is between `-B` and `B`. -/
def Small (p : Laurent) (B : Nat) : Prop := ∀ i j : Int, -(B : Int) ≤ p i j ∧ p i j ≤ B

theorem small_one : Small Laurent.one 1 := by
  intro i j; unfold Laurent.one; split <;> omega

theorem small_zero : Small Laurent.zero 1 := by
  intro i j; simp [Laurent.zero]

theorem small_phi {p : Laurent} {B : Nat} (h : Small p B) : Small (timesPhi p) (12 * B) := by
  intro i j
  have h0 := h i j
  have h1 := h (i - 2) j
  have h2 := h (i + 2) j
  have h3 := h i (j - 2)
  have h4 := h i (j + 2)
  have h5 := h (i - 1) (j - 1)
  have h6 := h (i - 1) (j + 1)
  have h7 := h (i + 1) (j - 1)
  have h8 := h (i + 1) (j + 1)
  unfold timesPhi
  omega

theorem small_W (n : Nat) : Small (power timesPhi n Laurent.one) (12 ^ n) := by
  induction n with
  | zero => exact small_one
  | succ n ih => rw [Nat.pow_succ, Nat.mul_comm]; exact small_phi ih

/-! ### The size of `T(n)` -/

def SmallC (c : Column) (B : Nat) : Prop := Small c.u B ∧ Small c.v B ∧ Small c.w B

/-- One roll multiplies the size by at most 4. -/
theorem small_M {c : Column} {B : Nat} (h : SmallC c B) : SmallC (timesM c) (4 * B) := by
  obtain ⟨hu, hv, hw⟩ := h
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · have h1 := hu x (y - 1); have h2 := hu x (y + 1)
    have h3 := hw (x - 1) y; have h4 := hw (x + 1) y
    simp only [timesM]; omega
  · have h1 := hv (x - 1) y; have h2 := hv (x + 1) y
    have h3 := hw x (y - 1); have h4 := hw x (y + 1)
    simp only [timesM]; omega
  · have h1 := hu (x - 1) y; have h2 := hu (x + 1) y
    have h3 := hv x (y - 1); have h4 := hv x (y + 1)
    simp only [timesM]; omega

/-- Three rolls multiply the size by at most 48, not 64, because terms of `M^3` cancel. -/
theorem small_M3 {c : Column} {B : Nat} (h : SmallC c B) :
    SmallC (timesM (timesM (timesM c))) (48 * B) := by
  obtain ⟨hu, hv, hw⟩ := h
  have a1 : ∀ z : Int, z - 1 - 1 = z - 2 := by omega
  have a2 : ∀ z : Int, z - 1 + 1 = z := by omega
  have a3 : ∀ z : Int, z + 1 - 1 = z := by omega
  have a4 : ∀ z : Int, z + 1 + 1 = z + 2 := by omega
  have a5 : ∀ z : Int, z - 1 - 2 = z - 3 := by omega
  have a6 : ∀ z : Int, z - 1 + 2 = z + 1 := by omega
  have a7 : ∀ z : Int, z + 1 - 2 = z - 1 := by omega
  have a8 : ∀ z : Int, z + 1 + 2 = z + 3 := by omega
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp only [timesM, a1, a2, a3, a4, a5, a6, a7, a8]
    have h0 := hu (x + 2) (y + 1)
    have h1 := hu (x + 2) (y - 1)
    have h2 := hu x (y + 3)
    have h3 := hu x (y + 1)
    have h4 := hu x (y - 1)
    have h5 := hu x (y - 3)
    have h6 := hu (x - 2) (y + 1)
    have h7 := hu (x - 2) (y - 1)
    have h8 := hv (x + 2) (y + 1)
    have h9 := hv (x + 2) (y - 1)
    have h10 := hv (x + 1) (y + 2)
    have h11 := hv (x + 1) (y - 2)
    have h12 := hv (x - 1) (y + 2)
    have h13 := hv (x - 1) (y - 2)
    have h14 := hv (x - 2) (y + 1)
    have h15 := hv (x - 2) (y - 1)
    have h16 := hw (x + 3) y
    have h17 := hw (x + 1) y
    have h18 := hw (x - 1) y
    have h19 := hw (x - 3) y
    omega
  · simp only [timesM, a1, a2, a3, a4, a5, a6, a7, a8]
    have h0 := hu (x + 2) (y + 1)
    have h1 := hu (x + 2) (y - 1)
    have h2 := hu (x + 1) (y + 2)
    have h3 := hu (x + 1) (y - 2)
    have h4 := hu (x - 1) (y + 2)
    have h5 := hu (x - 1) (y - 2)
    have h6 := hu (x - 2) (y + 1)
    have h7 := hu (x - 2) (y - 1)
    have h8 := hv (x + 3) y
    have h9 := hv (x + 1) (y + 2)
    have h10 := hv (x + 1) y
    have h11 := hv (x + 1) (y - 2)
    have h12 := hv (x - 1) (y + 2)
    have h13 := hv (x - 1) y
    have h14 := hv (x - 1) (y - 2)
    have h15 := hv (x - 3) y
    have h16 := hw x (y + 3)
    have h17 := hw x (y + 1)
    have h18 := hw x (y - 1)
    have h19 := hw x (y - 3)
    omega
  · simp only [timesM, a1, a2, a3, a4, a5, a6, a7, a8]
    have h0 := hu (x + 3) y
    have h1 := hu (x + 1) y
    have h2 := hu (x - 1) y
    have h3 := hu (x - 3) y
    have h4 := hv x (y + 3)
    have h5 := hv x (y + 1)
    have h6 := hv x (y - 1)
    have h7 := hv x (y - 3)
    have h8 := hw (x + 2) (y + 1)
    have h9 := hw (x + 2) (y - 1)
    have h10 := hw (x + 1) (y + 2)
    have h11 := hw (x + 1) y
    have h12 := hw (x + 1) (y - 2)
    have h13 := hw x (y + 1)
    have h14 := hw x (y - 1)
    have h15 := hw (x - 1) (y + 2)
    have h16 := hw (x - 1) y
    have h17 := hw (x - 1) (y - 2)
    have h18 := hw (x - 2) (y + 1)
    have h19 := hw (x - 2) (y - 1)
    omega

theorem small_power3 {c : Column} (h : SmallC c 1) (q : Nat) :
    SmallC (power timesM (3 * q) c) (48 ^ q) := by
  induction q with
  | zero => exact h
  | succ q ih => rw [Nat.pow_succ, Nat.mul_comm (48 ^ q)]; exact small_M3 ih

theorem small_power {c : Column} (h : SmallC c 1) (q r : Nat) :
    SmallC (power timesM (3 * q + r) c) (4 ^ r * 48 ^ q) := by
  induction r with
  | zero => simpa using small_power3 h q
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (4 ^ r) 4, Nat.mul_assoc]; exact small_M ih

/-- The difference between `12 a(n)` and the number of returns, for `n = 3m + e`. -/
theorem error_bound (m e : Nat) :
    (12 * (a (3 * m + e) : Int) - returns (3 * m + e)).natAbs ≤ 11 * (16 ^ e * 2304 ^ m) := by
  have hW := small_W (3 * m + e) 0 0
  have h1 : (12 : Nat) ^ (3 * m + e) ≤ 16 ^ e * 2304 ^ m := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have h2 : 4 ^ (2 * e) * 48 ^ (2 * m) = 16 ^ e * 2304 ^ m := by
    rw [Nat.pow_mul, Nat.pow_mul]
  have e1 : 2 * (3 * m + e) = 3 * (2 * m) + 2 * e := by omega
  have t1 := (small_power (c := ⟨.one, .zero, .zero⟩)
    ⟨small_one, small_zero, small_zero⟩ (2 * m) (2 * e)).1 0 0
  have t2 := (small_power (c := ⟨.zero, .one, .zero⟩)
    ⟨small_zero, small_one, small_zero⟩ (2 * m) (2 * e)).2.1 0 0
  have t3 := (small_power (c := ⟨.zero, .zero, .one⟩)
    ⟨small_zero, small_zero, small_one⟩ (2 * m) (2 * e)).2.2 0 0
  rw [h2, ← e1] at t1 t2 t3
  have hr := restoration_equation (3 * m + e)
  rw [← returns_eq_binom] at hr
  have hT : T (3 * m + e) = (power timesM (2 * (3 * m + e)) ⟨.one, .zero, .zero⟩).u 0 0 +
    (power timesM (2 * (3 * m + e)) ⟨.zero, .one, .zero⟩).v 0 0 +
    (power timesM (2 * (3 * m + e)) ⟨.zero, .zero, .one⟩).w 0 0 := rfl
  have hW' : W (3 * m + e) = power timesPhi (3 * m + e) Laurent.one 0 0 := rfl
  rw [← hW'] at hW
  omega

/-! ### There are many returns -/

theorem absorb : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    have := absorb n 0
    simp only [binom] at this ⊢; omega
  | n + 1, k + 1 => by
    have h1 := absorb n k
    have h2 := absorb n (k + 1)
    have h3 : binom (n + 1 + 1) (k + 1 + 1) = binom (n + 1) (k + 1) + binom (n + 1) (k + 1 + 1) := rfl
    have h4 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    rw [h3]
    grind

theorem central_succ (n : Nat) :
    (n + 1) * binom (2 * (n + 1)) (n + 1) = 2 * ((2 * n + 1) * binom (2 * n) n) := by
  have h1 := absorb (2 * n + 1) n
  have h2 := absorb (2 * n) n
  have h3 : binom (2 * n + 1 + 1) (n + 1) = binom (2 * n + 1) n + binom (2 * n + 1) (n + 1) := rfl
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
  have h4 : binom (2 * n + 1 + 1) (n + 1) = 2 * binom (2 * n + 1) n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    rw [Nat.succ_eq_add_one, h1]; grind
  have h5 : binom (2 * n + 1 + 1) (n + 1) = 2 * binom (2 * n + 1) (n + 1) := by omega
  rw [h5, ← h2]; grind

theorem central_large (n : Nat) : 4 ^ n ≤ (2 * n + 1) * binom (2 * n) n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := n + 1) _ (Nat.succ_pos n)
    have h := central_succ n
    calc (n + 1) * 4 ^ (n + 1) = 4 * (n + 1) * 4 ^ n := by rw [Nat.pow_succ]; grind
      _ ≤ 4 * (n + 1) * ((2 * n + 1) * binom (2 * n) n) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 * (2 * (n + 1) + 1) * ((2 * n + 1) * binom (2 * n) n) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 * (n + 1) + 1) * ((n + 1) * binom (2 * (n + 1)) (n + 1)) := by rw [h]; grind
      _ = (n + 1) * ((2 * (n + 1) + 1) * binom (2 * (n + 1)) (n + 1)) := by grind

theorem returns_large (n : Nat) : 16 ^ n ≤ returns n * (2 * n + 1) ^ 2 := by
  have h : returns n = binom (2 * n) n ^ 2 := by
    have := returns_eq_binom n
    exact_mod_cast this
  have h2 := Nat.pow_le_pow_left (central_large n) 2
  have e : (16 : Nat) ^ n = (4 ^ n) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [h, e]
  rw [Nat.mul_pow] at h2
  rw [Nat.mul_comm]; exact h2

/-! ### `16^m` outgrows `9^m` times any polynomial of degree 2 -/

theorem four_three (j : Nat) : 3 ^ j * (j + 3) ≤ 3 * 4 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := Nat.pow_pos (n := j) (show 0 < 3 by decide)
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : 3 ^ j * 3 * (j + 1 + 3) = 3 * (3 ^ j * (j + 3)) + 3 * 3 ^ j := by grind
    have h2 : 3 ^ j * 3 ≤ 3 ^ j * (j + 3) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem sixteen_nine (j : Nat) : 9 ^ (2 * j) * j ^ 4 ≤ 81 * 16 ^ (2 * j) := by
  have h : 3 ^ j * j ≤ 3 * 4 ^ j :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (four_three j)
  have h4 := Nat.pow_le_pow_left h 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h4
  rw [show (9 : Nat) = 3 ^ 2 by rfl, show (16 : Nat) = 4 ^ 2 by rfl, ← Nat.pow_mul, ← Nat.pow_mul,
    show 2 * (2 * j) = j * 4 by omega]
  exact h4

theorem growth (K m : Nat) (hm : 2 * (42849 * K + 1) ≤ m) : K * (6 * m + 5) ^ 2 * 9 ^ m ≤ 16 ^ m := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ m = 2 * j + r :=
    ⟨m / 2, m % 2, Nat.mod_lt _ (by decide), (Nat.div_add_mod m 2).symm⟩
  have hj : 42849 * K + 1 ≤ j := by omega
  have h1 : (6 * (2 * j + r) + 5) ^ 2 ≤ (23 * j) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 42849 * K ≤ j ^ 2 := by
    have : j * 1 ≤ j * j := Nat.mul_le_mul_left _ (by omega)
    have e : j ^ 2 = j * j := by grind
    omega
  have h3 : 81 * (K * (23 * j) ^ 2) ≤ j ^ 4 :=
    calc 81 * (K * (23 * j) ^ 2) = 42849 * K * j ^ 2 := by grind
      _ ≤ j ^ 2 * j ^ 2 := Nat.mul_le_mul_right _ h2
      _ = j ^ 4 := by grind
  have h4 : K * (23 * j) ^ 2 * 9 ^ (2 * j) ≤ 16 ^ (2 * j) := by
    apply Nat.le_of_mul_le_mul_left (c := 81) _ (by decide)
    calc 81 * (K * (23 * j) ^ 2 * 9 ^ (2 * j)) = 9 ^ (2 * j) * (81 * (K * (23 * j) ^ 2)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm]
      _ ≤ 9 ^ (2 * j) * j ^ 4 := Nat.mul_le_mul_left _ h3
      _ ≤ 81 * 16 ^ (2 * j) := sixteen_nine j
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h4)
    (Nat.pow_le_pow_left (by decide) _)

/-- About one return in twelve restores the die. -/
theorem one_in_twelve : OneInTwelve := by
  intro k
  refine ⟨3 * (2 * (42849 * (11 * k) + 1)) + 3, fun n hn => ?_⟩
  obtain ⟨m, e, he, rfl⟩ : ∃ m e, e < 3 ∧ n = 3 * m + e :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by decide), (Nat.div_add_mod n 3).symm⟩
  have hg := growth (11 * k) m (by omega)
  have hsq : (2 * (3 * m + e) + 1) ^ 2 ≤ (6 * m + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hpos : 0 < (2 * (3 * m + e) + 1) ^ 2 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  refine Nat.le_trans ?_ (returns_large (3 * m + e))
  have p1 : (2304 : Nat) ^ m = 256 ^ m * 9 ^ m := by rw [← Nat.mul_pow]
  have p2 : (16 : Nat) ^ (3 * m + e) = 16 ^ e * (256 ^ m * 16 ^ m) := by
    rw [← Nat.mul_pow, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  calc k * (12 * (a (3 * m + e) : Int) - returns (3 * m + e)).natAbs * (2 * (3 * m + e) + 1) ^ 2
      ≤ k * (11 * (16 ^ e * 2304 ^ m)) * (6 * m + 5) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (error_bound m e)) hsq
    _ = 16 ^ e * (256 ^ m * (11 * k * (6 * m + 5) ^ 2 * 9 ^ m)) := by
        rw [p1]
        generalize (6 * m + 5) ^ 2 = s
        generalize (16 : Nat) ^ e = u
        generalize (256 : Nat) ^ m = v
        generalize (9 : Nat) ^ m = w
        grind
    _ ≤ 16 ^ e * (256 ^ m * 16 ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
    _ = 16 ^ (3 * m + e) := p2.symm

#print axioms one_in_twelve
end DieWalks
