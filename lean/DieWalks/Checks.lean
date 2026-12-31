/- Evidence that Definitions.lean says what we mean.  Nothing here needs to be trusted. -/
import DieWalks.Definitions
namespace DieWalks

/-! ### `walks m` really is every sequence of `m` rolls, once each -/

theorem mem_walks (w : List Roll) : ∀ m, w ∈ walks m ↔ w.length = m := by
  induction w with
  | nil => intro m; cases m <;> simp [walks]
  | cons r w ih =>
    intro m
    cases m with
    | zero => simp [walks]
    | succ m => cases r <;> simp [walks, ih]

theorem nodup_walks : ∀ m, (walks m).Nodup
  | 0 => by simp [walks]
  | m + 1 => by
    have h (r : Roll) : ((walks m).map (r :: ·)).Nodup :=
      List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) (nodup_walks m)
    simp only [walks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨h _, ⟨h _, ⟨h _, h _, ?_⟩, ?_⟩, ?_⟩ <;>
      (intro u hu v hv; simp at hu hv; grind)

/-! ### The rolls behave like rolls -/

def Roll.back : Roll → Roll
  | .north => .south | .south => .north | .east => .west | .west => .east

theorem roll_back (d : Die) (r : Roll) : (d.roll r).roll r.back = d := by
  cases d; cases r <;> simp [Die.roll, Roll.back] <;> omega

/-- Four rolls the same way restore the sides but not the square. -/
theorem four_north : after [.north, .north, .north, .north] = { start with y := 4 } := by decide

/-- The loop in Figure 1 of the paper returns to its square but is not restored. -/
theorem loop : (after [.north, .east, .south, .west]).x = 0 ∧
    (after [.north, .east, .south, .west]).y = 0 ∧
    ¬ Restored [.north, .east, .south, .west] := by decide

/-! ### The paper's definition, with rotation matrices, agrees for every walk -/

/-- A 3 by 3 integer matrix, by rows.  Axes: x east, y north, z up. -/
structure Mat where
  (a b c d e f g h i : Int)
  deriving DecidableEq, Repr

def Mat.mul (p q : Mat) : Mat :=
  ⟨p.a*q.a+p.b*q.d+p.c*q.g, p.a*q.b+p.b*q.e+p.c*q.h, p.a*q.c+p.b*q.f+p.c*q.i,
   p.d*q.a+p.e*q.d+p.f*q.g, p.d*q.b+p.e*q.e+p.f*q.h, p.d*q.c+p.e*q.f+p.f*q.i,
   p.g*q.a+p.h*q.d+p.i*q.g, p.g*q.b+p.h*q.e+p.i*q.h, p.g*q.c+p.h*q.f+p.i*q.i⟩

def Mat.one : Mat := ⟨1,0,0, 0,1,0, 0,0,1⟩

/-- R_N, R_S, R_E, R_W, copied from the paper. -/
def Roll.mat : Roll → Mat
  | .north => ⟨1,0,0, 0,0,1, 0,-1,0⟩
  | .south => ⟨1,0,0, 0,0,-1, 0,1,0⟩
  | .east  => ⟨0,0,1, 0,1,0, -1,0,0⟩
  | .west  => ⟨0,0,-1, 0,1,0, 1,0,0⟩

/-- The net rotation, with later rolls multiplying on the left. -/
def net (w : List Roll) : Mat := w.foldl (fun g r => r.mat.mul g) Mat.one

def Roll.dx : Roll → Int | .east => 1 | .west => -1 | _ => 0
def Roll.dy : Roll → Int | .north => 1 | .south => -1 | _ => 0

def PaperRestored (w : List Roll) : Prop :=
  (w.map Roll.dx).sum = 0 ∧ (w.map Roll.dy).sum = 0 ∧ net w = Mat.one

abbrev Sides := Nat × Nat × Nat × Nat × Nat × Nat
def Die.sides (d : Die) : Sides := (d.top, d.bottom, d.north, d.south, d.east, d.west)
def turn : Sides → Roll → Sides
  | (t, b, n, s, e, w), .north => (s, n, t, b, e, w)
  | (t, b, n, s, e, w), .south => (n, s, b, t, e, w)
  | (t, b, n, s, e, w), .east => (w, e, n, s, t, b)
  | (t, b, n, s, e, w), .west => (e, w, n, s, b, t)

/-- All (sides, matrix) pairs reachable in at most `k` rolls. -/
def pairs : Nat → List (Sides × Mat)
  | 0 => [(start.sides, Mat.one)]
  | k + 1 => ((pairs k).flatMap fun p =>
      p :: [Roll.north, .south, .east, .west].map fun r => (turn p.1 r, r.mat.mul p.2)).eraseDups

def table : List (Sides × Mat) := pairs 4

theorem table_length : table.length = 24 := by decide +kernel
theorem table_closed : ∀ p ∈ table, ∀ r : Roll, (turn p.1 r, r.mat.mul p.2) ∈ table := by
  have h : (table.all fun p => [Roll.north, .south, .east, .west].all fun r =>
      decide ((turn p.1 r, r.mat.mul p.2) ∈ table)) = true := by decide +kernel
  intro p hp r
  have := List.all_eq_true.mp (List.all_eq_true.mp h p hp) r (by cases r <;> simp)
  exact of_decide_eq_true this
theorem table_start : ∀ p ∈ table, (p.1 = start.sides ↔ p.2 = Mat.one) := by decide +kernel

theorem track (w : List Roll) : ∀ (d : Die) (g : Mat), (d.sides, g) ∈ table →
    ((w.foldl Die.roll d).sides, w.foldl (fun g r => r.mat.mul g) g) ∈ table ∧
    (w.foldl Die.roll d).x = d.x + (w.map Roll.dx).sum ∧
    (w.foldl Die.roll d).y = d.y + (w.map Roll.dy).sum := by
  induction w with
  | nil => intro d g h; simpa using h
  | cons r w ih =>
    intro d g h
    have h1 : ((d.roll r).sides, r.mat.mul g) ∈ table := by
      have := table_closed _ h r
      cases r <;> exact this
    obtain ⟨p, q, s⟩ := ih _ _ h1
    refine ⟨p, ?_, ?_⟩
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons, q]
      cases r <;> simp [Die.roll, Roll.dx] <;> omega
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons, s]
      cases r <;> simp [Die.roll, Roll.dy] <;> omega

/-- The numbered-sides definition and the paper's matrix definition are the same. -/
theorem restored_iff_paper (w : List Roll) : Restored w ↔ PaperRestored w := by
  obtain ⟨h, hx, hy⟩ := track w start Mat.one (by decide +kernel)
  have hs := table_start _ h
  have e : Restored w ↔ (after w).x = 0 ∧ (after w).y = 0 ∧ (after w).sides = start.sides := by
    unfold Restored
    generalize after w = d
    cases d; simp [start, Die.sides]
  rw [e]; unfold PaperRestored net after
  simp only [start] at hx hy hs ⊢
  simp only [Int.zero_add] at hx hy
  rw [hx, hy]
  exact and_congr_right fun _ => and_congr_right fun _ => hs

/-! ### Values.  The theorems are proved; the `#guard` lines are only computed. -/

theorem a0 : a 0 = 1 := by decide +kernel
theorem a1 : a 1 = 4 := by decide +kernel
theorem a2 : a 2 = 28 := by decide +kernel
theorem a3 : a 3 = 232 := by decide +kernel

/-- The wrong definition we worried about: only the top side is checked. -/
def sameSideUp (n : Nat) : Nat :=
  (walks (2 * n)).countP fun w => (after w).x = 0 ∧ (after w).y = 0 ∧ (after w).top = start.top

-- The build stops with an error if any of these is false.
#guard (List.range 6).map a == [1, 4, 28, 232, 2108, 20464]
#guard (List.range 6).map returns == [1, 4, 36, 400, 4900, 63504]
#guard (List.range 6).map sameSideUp == [1, 4, 28, 240, 2308, 24080]

#print axioms mem_walks
#print axioms nodup_walks
#print axioms restored_iff_paper
#print axioms a3
end DieWalks
