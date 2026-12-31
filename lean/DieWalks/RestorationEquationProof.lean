/- The proof of the restoration equation, following the paper.  Nothing here needs to be trusted. -/
import DieWalks.Checks
namespace DieWalks

/-! ### Sums over walks -/

def dispX (w : List Roll) : Int := (w.map Roll.dx).sum
def dispY (w : List Roll) : Int := (w.map Roll.dy).sum

/-- The sum of `f w` over the walks `w` of `m` rolls that move the die by `(x, y)`. -/
def S (m : Nat) (x y : Int) (f : List Roll → Int) : Int :=
  ((walks m).map fun w => if dispX w = x ∧ dispY w = y then f w else 0).sum

theorem sum_map_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem S_neg (m x y) (f : List Roll → Int) : S m x y (fun w => - f w) = - S m x y f := by
  have := sum_map_mul (walks m) (-1) fun w => if dispX w = x ∧ dispY w = y then f w else 0
  unfold S
  rw [show (- (List.map (fun w => if dispX w = x ∧ dispY w = y then f w else 0) (walks m)).sum) =
    -1 * _ from (Int.neg_one_mul _).symm, ← this]
  apply sum_map_congr; intro w _; dsimp only; split <;> omega

theorem S_add (m x y) (f g : List Roll → Int) :
    S m x y (fun w => f w + g w) = S m x y f + S m x y g := by
  unfold S; rw [← sum_map_add]
  apply sum_map_congr; intro w _; dsimp only; split <;> omega

/-- Split off the first roll. -/
theorem S_succ (m x y) (f : List Roll → Int) :
    S (m + 1) x y f = S m x (y - 1) (fun w => f (.north :: w)) + S m x (y + 1) (fun w => f (.south :: w))
      + S m (x - 1) y (fun w => f (.east :: w)) + S m (x + 1) y (fun w => f (.west :: w)) := by
  unfold S
  simp only [walks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.sum_append, List.map_map, Function.comp_def]
  have e (r : Roll) (x' y' : Int) (hx : x' = x - r.dx) (hy : y' = y - r.dy) :
      ((walks m).map fun w => if dispX (r :: w) = x ∧ dispY (r :: w) = y then f (r :: w) else 0).sum =
      ((walks m).map fun w => if dispX w = x' ∧ dispY w = y' then f (r :: w) else 0).sum := by
    apply sum_map_congr; intro w _
    have : (dispX (r :: w) = x ∧ dispY (r :: w) = y) ↔ (dispX w = x' ∧ dispY w = y') := by
      simp only [dispX, dispY, List.map_cons, List.sum_cons]; omega
    simp only [this]
  rw [e .north x (y - 1) (by simp [Roll.dx]) (by simp [Roll.dy]),
    e .south x (y + 1) (by simp [Roll.dx]) (by simp [Roll.dy]; try omega),
    e .east (x - 1) y (by simp [Roll.dx]) (by simp [Roll.dy]),
    e .west (x + 1) y (by simp [Roll.dx]; try omega) (by simp [Roll.dy])]
  omega

theorem S_zero (x y) (f : List Roll → Int) : S 0 x y f = if x = 0 ∧ y = 0 then f [] else 0 := by
  simp only [S, walks, dispX, dispY, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [eq_comm (a := (0 : Int)), Int.add_zero]

/-! ### All returns: `B(n)^2` -/

/-- Binomial coefficients with an integer lower index. -/
def ch (m : Nat) (k : Int) : Int := if 0 ≤ k then (binom m k.toNat : Int) else 0

theorem ch_zero (k : Int) : ch 0 k = if k = 0 then 1 else 0 := by
  unfold ch
  split
  · rename_i h
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases j <;> simp [binom] <;> omega
  · rename_i h; simp only [show ¬ k = 0 by omega, ite_false]

theorem ch_succ (m : Nat) (k : Int) : ch (m + 1) k = ch m (k - 1) + ch m k := by
  unfold ch
  by_cases h : 0 ≤ k
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    cases j with
    | zero => simp [binom]
    | succ j =>
      have h1 : (0 : Int) ≤ ((j + 1 : Nat) : Int) - 1 := by omega
      have h2 : (((j + 1 : Nat) : Int) - 1).toNat = j := by omega
      simp only [h1, h2, h, ite_true, Int.toNat_natCast, binom]; omega
  · simp only [h, show ¬ 0 ≤ k - 1 by omega, ite_false]; rfl

/-- In coordinates turned by 45 degrees each roll changes both coordinates, independently. -/
theorem S_one (m : Nat) : ∀ i j : Int, S m (i - j) (i + j - m) (fun _ => 1) = ch m i * ch m j := by
  induction m with
  | zero =>
    intro i j
    rw [S_zero, ch_zero, ch_zero]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> omega
  | succ m ih =>
    intro i j
    rw [S_succ, ch_succ, ch_succ]
    have h1 := ih (i - 1) (j - 1)
    have h2 := ih i j
    have h3 := ih (i - 1) j
    have h4 := ih i (j - 1)
    rw [show i - 1 - (j - 1) = i - j by omega] at h1
    rw [show i - 1 - j = i - j - 1 by omega] at h3
    rw [show i - (j - 1) = i - j + 1 by omega] at h4
    rw [show i + j - ((m + 1 : Nat) : Int) - 1 = i - 1 + (j - 1) - m by omega, h1,
      show i + j - ((m + 1 : Nat) : Int) + 1 = i + j - m by omega, h2,
      show i + j - ((m + 1 : Nat) : Int) = i - 1 + j - m by omega, h3,
      show i - 1 + j - (m : Int) = i + (j - 1) - m by omega, h4]
    grind

/-! ### The right way round: `T(n)` -/

/-- Multiplying on the right by the matrix of a roll. -/
theorem mul_assoc (p q r : Mat) : (p.mul q).mul r = p.mul (q.mul r) := by
  simp only [Mat.mul, Mat.mk.injEq]; grind

theorem net_from (w : List Roll) : ∀ g : Mat, w.foldl (fun g r => r.mat.mul g) g = (net w).mul g := by
  unfold net
  induction w with
  | nil => intro g; simp [Mat.mul, Mat.one]
  | cons r w ih =>
    intro g
    simp only [List.foldl_cons]
    rw [ih, ih (r.mat.mul Mat.one), mul_assoc, mul_assoc]
    congr 2
    simp [Mat.mul, Mat.one]

theorem net_cons (r : Roll) (w : List Roll) : net (r :: w) = (net w).mul r.mat := by
  have : net (r :: w) = w.foldl (fun g r => r.mat.mul g) (r.mat.mul Mat.one) := rfl
  rw [this, net_from]; congr 1; simp [Mat.mul, Mat.one]

/-- The columns of `M^m`. -/
def C1 (m : Nat) : Column := power timesM m ⟨.one, .zero, .zero⟩
def C2 (m : Nat) : Column := power timesM m ⟨.zero, .one, .zero⟩
def C3 (m : Nat) : Column := power timesM m ⟨.zero, .zero, .one⟩

theorem C1_succ (m) : C1 (m + 1) = timesM (C1 m) := rfl
theorem C2_succ (m) : C2 (m + 1) = timesM (C2 m) := rfl
theorem C3_succ (m) : C3 (m + 1) = timesM (C3 m) := rfl

/-- `M^(m+1) = M^m M`, written out by columns. -/
def RightRec (p q : Column × Column × Column) : Prop :=
  ∀ x y : Int,
    (q.1.u x y = p.1.u x (y-1) + p.1.u x (y+1) - p.2.2.u (x-1) y + p.2.2.u (x+1) y) ∧
    (q.1.v x y = p.1.v x (y-1) + p.1.v x (y+1) - p.2.2.v (x-1) y + p.2.2.v (x+1) y) ∧
    (q.1.w x y = p.1.w x (y-1) + p.1.w x (y+1) - p.2.2.w (x-1) y + p.2.2.w (x+1) y) ∧
    (q.2.1.u x y = p.2.1.u (x-1) y + p.2.1.u (x+1) y - p.2.2.u x (y-1) + p.2.2.u x (y+1)) ∧
    (q.2.1.v x y = p.2.1.v (x-1) y + p.2.1.v (x+1) y - p.2.2.v x (y-1) + p.2.2.v x (y+1)) ∧
    (q.2.1.w x y = p.2.1.w (x-1) y + p.2.1.w (x+1) y - p.2.2.w x (y-1) + p.2.2.w x (y+1)) ∧
    (q.2.2.u x y = p.1.u (x-1) y - p.1.u (x+1) y + p.2.1.u x (y-1) - p.2.1.u x (y+1)) ∧
    (q.2.2.v x y = p.1.v (x-1) y - p.1.v (x+1) y + p.2.1.v x (y-1) - p.2.1.v x (y+1)) ∧
    (q.2.2.w x y = p.1.w (x-1) y - p.1.w (x+1) y + p.2.1.w x (y-1) - p.2.1.w x (y+1))

theorem right_rec (m : Nat) : RightRec (C1 m, C2 m, C3 m) (C1 (m+1), C2 (m+1), C3 (m+1)) := by
  induction m with
  | zero =>
    intro x y
    simp only [C1, C2, C3, power, timesM, Laurent.zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  | succ m ih =>
    intro x y
    -- expand `M^(m+1)` as `M^m M` in one place and as `M M^m` in the other
    have right := ih
    have left (i j : Int) := And.intro (congrFun (congrFun (congrArg Column.u (C1_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.v (C1_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.w (C1_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.u (C2_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.v (C2_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.w (C2_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.u (C3_succ m)) i) j)
      (And.intro (congrFun (congrFun (congrArg Column.v (C3_succ m)) i) j)
      (congrFun (congrFun (congrArg Column.w (C3_succ m)) i) j))))))))
    have a3 : ∀ z : Int, z - 1 + 1 = z := by omega
    have a4 : ∀ z : Int, z + 1 - 1 = z := by omega
    have rN := right x (y-1); have rS := right x (y+1)
    have rE := right (x-1) y; have rW := right (x+1) y
    have lN := left x (y-1); have lS := left x (y+1)
    have lE := left (x-1) y; have lW := left (x+1) y
    rw [C1_succ (m+1), C2_succ (m+1), C3_succ (m+1)]
    simp only [timesM, a3, a4] at rN rS rE rW lN lS lE lW ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (conv => lhs; simp only [rN, rS, rE, rW]
       conv => rhs; simp only [lN, lS, lE, lW]
       clear rN rS rE rW lN lS lE lW right left
       omega)

/-- The coefficients of `M^m` are sums of net rotations (the paper's Lemma 1). -/
theorem S_net (m : Nat) : ∀ x y : Int,
    S m x y (fun w => (net w).a) = (C1 m).u x y ∧ S m x y (fun w => (net w).d) = (C1 m).v x y ∧
    S m x y (fun w => (net w).g) = (C1 m).w x y ∧ S m x y (fun w => (net w).b) = (C2 m).u x y ∧
    S m x y (fun w => (net w).e) = (C2 m).v x y ∧ S m x y (fun w => (net w).h) = (C2 m).w x y ∧
    S m x y (fun w => (net w).c) = (C3 m).u x y ∧ S m x y (fun w => (net w).f) = (C3 m).v x y ∧
    S m x y (fun w => (net w).i) = (C3 m).w x y := by
  induction m with
  | zero =>
    intro x y
    simp [S_zero, C1, C2, C3, power, Laurent.one, Laurent.zero, net, Mat.one]
  | succ m ih =>
    intro x y
    have hN := ih x (y-1); have hS := ih x (y+1)
    have hE := ih (x-1) y; have hW := ih (x+1) y
    have hr := right_rec m x y
    simp only at hr
    simp only [hr, S_succ, net_cons, Mat.mul, Roll.mat, Int.mul_one, Int.mul_zero, Int.add_zero,
      Int.zero_add, Int.mul_neg, S_neg, hN, hS, hE, hW]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The axes: `W(n)` -/

/-- A 2 by 2 integer matrix, by rows. -/
structure Mat2 where
  (a b c d : Int)
  deriving DecidableEq, Repr

def Mat2.mul (p q : Mat2) : Mat2 :=
  ⟨p.a*q.a+p.b*q.c, p.a*q.b+p.b*q.d, p.c*q.a+p.d*q.c, p.c*q.b+p.d*q.d⟩
def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

/-- The two reflections `J` (east, west) and `K` (north, south) of the paper. -/
def Roll.refl : Roll → Mat2
  | .east | .west => ⟨0, 1, 1, 0⟩
  | .north | .south => ⟨1, 0, -1, -1⟩

/-- How a walk permutes the axes, acting on the plane perpendicular to (1,1,1). -/
def axes (w : List Roll) : Mat2 := w.foldl (fun g r => r.refl.mul g) Mat2.one

theorem mul_assoc2 (p q r : Mat2) : (p.mul q).mul r = p.mul (q.mul r) := by
  simp only [Mat2.mul, Mat2.mk.injEq]; grind

theorem axes_from (w : List Roll) : ∀ g, w.foldl (fun g r => r.refl.mul g) g = (axes w).mul g := by
  unfold axes
  induction w with
  | nil => intro g; simp [Mat2.mul, Mat2.one]
  | cons r w ih =>
    intro g
    simp only [List.foldl_cons]
    rw [ih, ih (r.refl.mul Mat2.one), mul_assoc2, mul_assoc2]
    congr 2
    simp [Mat2.mul, Mat2.one]

theorem axes_cons (r : Roll) (w : List Roll) : axes (r :: w) = (axes w).mul r.refl := by
  have : axes (r :: w) = w.foldl (fun g r => r.refl.mul g) (r.refl.mul Mat2.one) := rfl
  rw [this, axes_from]; congr 1; simp [Mat2.mul, Mat2.one]

/-- Two rolls multiply by `Φ` times the identity matrix. -/
theorem S_axes (n : Nat) : ∀ x y : Int,
    S (2 * n) x y (fun w => (axes w).a) = power timesPhi n Laurent.one x y ∧
    S (2 * n) x y (fun w => (axes w).b) = 0 ∧
    S (2 * n) x y (fun w => (axes w).c) = 0 ∧
    S (2 * n) x y (fun w => (axes w).d) = power timesPhi n Laurent.one x y := by
  induction n with
  | zero => intro x y; simp [S_zero, power, Laurent.one, axes, Mat2.one]
  | succ n ih =>
    intro x y
    have e (i j : Int) (f : List Roll → Int) : S (2 * n) i j (fun w => f w + - f w) = 0 := by
      rw [S_add, S_neg]; omega
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [S_succ, axes_cons, Mat2.mul, Roll.refl, Int.mul_one, Int.mul_zero, Int.add_zero,
      Int.zero_add, Int.mul_neg, Int.neg_neg, S_neg, S_add, ih, power, timesPhi]
    have a1 : ∀ z : Int, z - 1 - 1 = z - 2 := by omega
    have a2 : ∀ z : Int, z + 1 + 1 = z + 2 := by omega
    have a3 : ∀ z : Int, z - 1 + 1 = z := by omega
    have a4 : ∀ z : Int, z + 1 - 1 = z := by omega
    simp only [a1, a2, a3, a4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The three kinds of return -/

abbrev State := Sides × Mat × Mat2 × Bool

def State.step (p : State) (r : Roll) : State :=
  (turn p.1 r, r.mat.mul p.2.1, r.refl.mul p.2.2.1, !p.2.2.2)

def states : Nat → List State
  | 0 => [(start.sides, Mat.one, Mat2.one, true)]
  | k + 1 => ((states k).flatMap fun p =>
      p :: [Roll.north, .south, .east, .west].map p.step).eraseDups

def allStates : List State := states 4

theorem allStates_closed (p : State) (hp : p ∈ allStates) (r : Roll) : p.step r ∈ allStates := by
  have h : (allStates.all fun p => [Roll.north, .south, .east, .west].all fun r =>
      decide (p.step r ∈ allStates)) = true := by decide +kernel
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h p hp) r (by cases r <;> simp))

/-- An axis is where it began: the pair of opposite sides along it is the same pair. -/
def axisKept (s s' : Nat) (t t' : Nat) : Bool := (s == t && s' == t') || (s == t' && s' == t)

def axesKept : Sides → Nat
  | (t, b, n, s, e, w) => (axisKept t b 1 6).toNat + (axisKept n s 2 5).toNat + (axisKept e w 3 4).toNat

/-- The die is back on its square with its axes in place, but is not restored. -/
def HalfTurned (w : List Roll) : Prop :=
  (after w).x = 0 ∧ (after w).y = 0 ∧ axesKept (after w).sides = 3 ∧ (after w).sides ≠ start.sides
/-- The die is back on its square, and no axis is where it began. -/
def ThirdTurned (w : List Roll) : Prop :=
  (after w).x = 0 ∧ (after w).y = 0 ∧ axesKept (after w).sides = 0

instance (w) : Decidable (HalfTurned w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
instance (w) : Decidable (ThirdTurned w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The paper's h(n) and t(n). -/
def h (n : Nat) : Nat := (walks (2 * n)).countP fun w => HalfTurned w
def t (n : Nat) : Nat := (walks (2 * n)).countP fun w => ThirdTurned w

/-- What the paper's table of traces says about one position. -/
def Kind (p : State) : Prop :=
  (p.1 = start.sides ∧ axesKept p.1 = 3 ∧ p.2.1.a + p.2.1.e + p.2.1.i = 3 ∧ p.2.2.1.a + p.2.2.1.d = 2) ∨
  (p.1 ≠ start.sides ∧ axesKept p.1 = 3 ∧ p.2.1.a + p.2.1.e + p.2.1.i = -1 ∧ p.2.2.1.a + p.2.2.1.d = 2) ∨
  (p.1 ≠ start.sides ∧ axesKept p.1 = 0 ∧ p.2.1.a + p.2.1.e + p.2.1.i = 0 ∧ p.2.2.1.a + p.2.2.1.d = -1)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance (p) : Decidable (Kind p) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- After an even number of rolls there are three kinds of position, with these traces. -/
theorem kinds (p : State) (hp : p ∈ allStates) (he : p.2.2.2 = true) : Kind p := by
  have h : (allStates.all fun p => !p.2.2.2 || decide (Kind p)) = true := by decide +kernel
  have := List.all_eq_true.mp h p hp
  simpa [he] using this

theorem track_state (w : List Roll) : ∀ (d : Die) (g : Mat) (k : Mat2) (b : Bool),
    (d.sides, g, k, b) ∈ allStates →
    ((w.foldl Die.roll d).sides, w.foldl (fun g r => r.mat.mul g) g,
      w.foldl (fun g r => r.refl.mul g) k, (b ^^ decide (w.length % 2 = 1))) ∈ allStates := by
  induction w with
  | nil => intro d g k b h; simpa using h
  | cons r w ih =>
    intro d g k b h
    have h1 := allStates_closed _ h r
    have h2 : (d.roll r).sides = turn d.sides r := by cases r <;> rfl
    have := ih (d.roll r) (r.mat.mul g) (r.refl.mul k) (!b) (by rw [h2]; exact h1)
    simp only [List.foldl_cons, List.length_cons]
    have hb : (b ^^ decide ((w.length + 1) % 2 = 1)) = (!b ^^ decide (w.length % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one w.length with e | e
      · cases b <;> simp [e] <;> omega
      · cases b <;> simp [e] <;> omega
    rw [hb]; exact this

theorem state_mem (w : List Roll) (hw : w.length % 2 = 0) :
    ((after w).sides, net w, axes w, true) ∈ allStates := by
  have := track_state w start Mat.one Mat2.one true (by decide +kernel)
  simpa [hw, after, net, axes] using this

theorem after_pos (w : List Roll) : (after w).x = dispX w ∧ (after w).y = dispY w := by
  obtain ⟨_, hx, hy⟩ := track w start Mat.one (by decide +kernel)
  exact ⟨hx.trans (Int.zero_add _), hy.trans (Int.zero_add _)⟩

theorem restored_iff (w : List Roll) :
    Restored w ↔ dispX w = 0 ∧ dispY w = 0 ∧ (after w).sides = start.sides := by
  rw [← (after_pos w).1, ← (after_pos w).2]
  unfold Restored
  generalize after w = d
  cases d; simp [start, Die.sides]

theorem countP_eq_sum (p : List Roll → Prop) [DecidablePred p] (l : List (List Roll)) :
    (l.countP (fun w => decide (p w)) : Int) = (l.map fun w => if p w then (1 : Int) else 0).sum := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hp : p w <;> simp [hp] <;> omega

/-- `B(n)^2 = a(n) + h(n) + t(n)`: every return is of exactly one kind. -/
theorem returns_eq (n : Nat) : (returns n : Int) = a n + h n + t n := by
  unfold returns a h t
  simp only [countP_eq_sum, ← sum_map_add]
  apply sum_map_congr; intro w hw
  have hk : Kind _ := kinds _ (state_mem w (by rw [(mem_walks w _).mp hw]; omega)) rfl
  unfold Kind at hk
  dsimp only at hk
  simp only [restored_iff, HalfTurned, ThirdTurned, (after_pos w).1, (after_pos w).2]
  by_cases h0 : dispX w = 0 ∧ dispY w = 0
  · obtain ⟨hx, hy⟩ := h0
    rcases hk with ⟨k1, k2, _, _⟩ | ⟨k1, k2, _, _⟩ | ⟨k1, k2, _, _⟩ <;> simp [hx, hy, k1, k2]
    all_goals (rw [k1] at k2; simp [k2])
  · simp only [not_and] at h0
    by_cases hx : dispX w = 0 <;> simp_all

/-- `2 W(n) = 2 a(n) + 2 h(n) - t(n)`. -/
theorem W_eq (n : Nat) : 2 * W n = 2 * a n + 2 * h n - t n := by
  have e : 2 * W n = S (2 * n) 0 0 fun w => (axes w).a + (axes w).d := by
    rw [S_add, (S_axes n 0 0).1, (S_axes n 0 0).2.2.2]; unfold W; omega
  rw [e, Int.sub_eq_add_neg, ← Int.neg_one_mul]
  unfold S a h t
  simp only [countP_eq_sum, ← sum_map_mul, ← sum_map_add]
  apply sum_map_congr; intro w hw
  have hk : Kind _ := kinds _ (state_mem w (by rw [(mem_walks w _).mp hw]; omega)) rfl
  unfold Kind at hk
  dsimp only at hk
  simp only [restored_iff, HalfTurned, ThirdTurned, (after_pos w).1, (after_pos w).2]
  by_cases h0 : dispX w = 0 ∧ dispY w = 0
  · obtain ⟨hx, hy⟩ := h0
    rcases hk with ⟨k1, k2, _, k4⟩ | ⟨k1, k2, _, k4⟩ | ⟨k1, k2, _, k4⟩ <;> simp [hx, hy, k1, k2, k4]
    all_goals (rw [k1] at k2; simp [k2])
  · simp only [not_and] at h0
    by_cases hx : dispX w = 0 <;> simp_all

/-- `T(n) = 3 a(n) - h(n)`. -/
theorem T_eq (n : Nat) : T n = 3 * a n - h n := by
  have e : T n = S (2 * n) 0 0 fun w => (net w).a + (net w).e + (net w).i := by
    have := S_net (2 * n) 0 0
    rw [S_add, S_add, this.1, this.2.2.2.2.1, this.2.2.2.2.2.2.2.2]; rfl
  rw [e, Int.sub_eq_add_neg, ← Int.neg_one_mul]
  unfold S a h
  simp only [countP_eq_sum, ← sum_map_mul, ← sum_map_add]
  apply sum_map_congr; intro w hw
  have hk : Kind _ := kinds _ (state_mem w (by rw [(mem_walks w _).mp hw]; omega)) rfl
  unfold Kind at hk
  dsimp only at hk
  simp only [restored_iff, HalfTurned, (after_pos w).1, (after_pos w).2]
  by_cases h0 : dispX w = 0 ∧ dispY w = 0
  · obtain ⟨hx, hy⟩ := h0
    rcases hk with ⟨k1, k2, k3, _⟩ | ⟨k1, k2, k3, _⟩ | ⟨k1, k2, k3, _⟩ <;> simp [hx, hy, k1, k2, k3]
  · simp only [not_and] at h0
    by_cases hx : dispX w = 0 <;> simp_all

/-- The number of returns is the square of the central binomial coefficient. -/
theorem returns_eq_binom (n : Nat) : (returns n : Int) = (binom (2 * n) n : Int) ^ 2 := by
  have h1 := S_one (2 * n) n n
  rw [show (n : Int) - n = 0 by omega, show (n : Int) + n - ((2 * n : Nat) : Int) = 0 by omega] at h1
  have h2 : ch (2 * n) n = binom (2 * n) n := by simp [ch]
  rw [h2] at h1
  rw [show (binom (2 * n) n : Int) ^ 2 = binom (2 * n) n * binom (2 * n) n by grind, ← h1]
  unfold returns S
  rw [countP_eq_sum]
  apply sum_map_congr; intro w _
  rw [(after_pos w).1, (after_pos w).2]

/-- The restoration equation: `12 a(n) = B(n)^2 + 2 W(n) + 3 T(n)`. -/
theorem restoration_equation : RestorationEquation := by
  intro n
  have h1 := returns_eq n
  have h2 := W_eq n
  have h3 := T_eq n
  rw [returns_eq_binom] at h1
  omega

#guard (List.range 5).map W == [1, 4, 24, 184, 1624]
#guard (List.range 5).map T == [3, 12, 84, 672, 5716]
#guard (List.range 6).map h == [0, 0, 0, 24, 608, 11040]
#guard (List.range 6).map t == [0, 0, 8, 144, 2184, 32000]

#print axioms restoration_equation
end DieWalks
