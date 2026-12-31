/- The proof of the recurrence of order 7 for `T(n)`.  Nothing here needs to be trusted.

The certificate gives a relation between `T(n), ..., T(n+8)` (`relation8`).  That relation is a
combination of the recurrence of order 7 at `n` and at `n + 1`, so the recurrence at `n` implies the
recurrence at `n + 1`.  The first few cases are computed. -/
import DieWalks.TRecurrenceCheck
namespace DieWalks

/-- Conditions under which the relations hold. -/
def relOk (r : Entry) : Bool := decide (8 ≤ r.2.2.2.1) && decide (r.2.1 ≤ 40) && decide (r.2.2.2.1 ≤ 40)

theorem rels_ok : certRelations.all (fun g => g.all relOk) = true := by decide +kernel

/-! ### The relation between `T(n), ..., T(n+8)` -/

/-- The numbers, for `n = n' + 5`. -/
def vals (n' : Nat) : Nat → Nat → Nat → Int := below 41 fun s a b => at' (2 * n' + 101) (2 * n' + s) a b

theorem vals_eq (n' s a b : Nat) (h : s < 41) : vals n' s (max a b) (min a b) = at' (2 * n' + 101) (2 * n' + s) a b := by
  unfold vals below
  simp only [h, ite_true]
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h, at_swap]
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]

theorem tv_vals (n' s a b : Nat) (hs : s < 41) : ∀ L : Terms, (∀ t ∈ L, t.2.2.1 ≤ s) →
    tv (vals n') s a b L = value (2 * n' + 101) (2 * n' + s) a b L
  | [], _ => rfl
  | (i, j, e, c) :: L, h => by
    have he : e ≤ s := h _ List.mem_cons_self
    simp only [tv, value]
    rw [vals_eq _ _ _ _ (by omega), tv_vals n' s a b hs L fun t ht => h t (List.mem_cons_of_mem _ ht),
      show 2 * n' + (s - e) = 2 * n' + s - e by omega]

theorem tv2_vals (n' s a b : Nat) (hs : s < 41) (L : Terms) (hL : ∀ t ∈ L, t.2.2.1 ≤ 3) :
    ∀ L' : Terms, (∀ t ∈ L', t.2.2.1 + 3 ≤ s) →
    tv2 (vals n') s a b L L' = value2 (2 * n' + 101) (2 * n' + s) a b L L'
  | [], _ => rfl
  | (i, j, e, c) :: L', h => by
    have he : e + 3 ≤ s := h _ List.mem_cons_self
    simp only [tv2, value2]
    rw [tv_vals _ _ _ _ (by omega) L (fun t ht => by have := hL t ht; omega),
      tv2_vals n' s a b hs L hL L' fun t ht => h t (List.mem_cons_of_mem _ ht),
      show 2 * n' + (s - e) = 2 * n' + s - e by omega]

theorem relVal_zero (n' : Nat) (r : Entry) (h : relOk r = true) : relVal (vals n') (n' + 5) r = 0 := by
  obtain ⟨k, a, b, s, P⟩ := r
  simp only [relOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have eD : ∀ t ∈ tD, t.2.2.1 ≤ s := fun t ht => by have := tD_le t ht; omega
  have eX : ∀ t ∈ tX, t.2.2.1 ≤ s := fun t ht => by have := tX_le t ht; omega
  have eA : ∀ t ∈ tA, t.2.2.1 ≤ s := fun t ht => by have := tA_le t ht; omega
  have eDD : ∀ t ∈ tD, t.2.2.1 + 3 ≤ s := fun t ht => by have := tD_le t ht; omega
  match k with
  | 1 =>
    simp only [relVal]
    rw [tv_vals _ _ _ _ (by omega) tD eD, tv_vals _ _ _ _ (by omega) tD eD, tv_vals _ _ _ _ (by omega) tD eD,
      tv_vals _ _ _ _ (by omega) tA eA, tv_vals _ _ _ _ (by omega) tA eA,
      rel1 (2 * n' + 100) (2 * n' + s) a b (by omega) (by omega), Int.mul_zero]
  | 2 =>
    simp only [relVal]
    rw [tv_vals _ _ _ _ (by omega) tD eD, tv_vals _ _ _ _ (by omega) tX eX]
    have h := rel2 (2 * n' + 101) (2 * n' + s) a b (by omega)
    rw [show 2 * ((n' : Int) + 5) + ((s : Int) - 10) = ((2 * n' + s : Nat) : Int) by omega, h, Int.mul_zero]
  | 0 =>
    simp only [relVal]
    rw [tv2_vals _ _ _ _ (by omega) tD tD_le tD eDD, rel3 _ _ _ _ (by omega), Int.mul_zero]
  | k + 3 =>
    simp only [relVal]
    rw [tv2_vals _ _ _ _ (by omega) tD tD_le tD eDD, rel3 _ _ _ _ (by omega), Int.mul_zero]

theorem sumList_zero {α : Type} (f : α → Int) : ∀ l : List α, (∀ x ∈ l, f x = 0) → sumList f l = 0
  | [], _ => rfl
  | x :: l, h => by
    simp only [sumList]
    rw [h x List.mem_cons_self, sumList_zero f l fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl

/-- `Σ P_j(z) T(n + j)`, from `j = k`. -/
def dot (z : Int) (n : Nat) : Nat → List (List Int) → Int := lsum fun j P => evalPoly P z * T (n + j)

theorem tsVal_dot (n' : Nat) (z : Int) : ∀ k l, k + l.length ≤ 9 → tsVal (vals n') z k l = dot z (n' + 5) k l
  | _, [], _ => rfl
  | k, P :: l, h => by
    simp only [List.length_cons] at h
    have ih := tsVal_dot n' z (k + 1) l (by omega)
    unfold tsVal dot at ih ⊢
    simp only [lsum]
    rw [ih, tv2_vals _ _ _ _ (by omega) tD tD_le tX (fun t ht => by have := tX_le t ht; omega),
      show 2 * n' + (10 + 2 * k) = 2 * (n' + 5 + k) by omega,
      ← T_at (2 * n' + 101) (n' + 5 + k) (by omega) (by omega)]

theorem relation8 (n : Nat) (hn : 5 ≤ n) : dot n n 0 certT = 0 := by
  obtain ⟨n', rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h := certVal_below (fun s a b => at' (2 * n' + 101) (2 * n' + s) a b) (n' + 5) 41 cert_ok
  have h' : certVal (vals n') (n' + 5) = 0 := h
  unfold certVal at h'
  rw [sumList_zero _ certRelations, tsVal_dot n' _ 0 certT (by decide)] at h'
  · rw [show ((n' + 5 : Nat) : Int) = (n' : Int) + 5 by omega]; omega
  · intro g hg
    have hg' := List.all_eq_true.mp rels_ok g hg
    exact sumList_zero _ g fun r hr => relVal_zero n' r (List.all_eq_true.mp hg' r hr)

/-! ### From order 8 to order 7 -/

theorem dot_plus (z n) (k l m) : dot z n k (zipWith' padd l m) = dot z n k l + dot z n k m :=
  lsum_zip _ _ (fun _ _ _ => by rw [eval_padd]; grind) k l m

theorem dot_mul (z n) (q : List Int) : ∀ k l, dot z n k (l.map (pmul q)) = evalPoly q z * dot z n k l
  | _, [] => by simp [dot, lsum]
  | k, P :: l => by
    have ih := dot_mul z n q (k + 1) l
    unfold dot at ih ⊢
    simp only [List.map_cons, lsum, ih, eval_pmul]; grind

theorem dot_shift (z n) : ∀ k l, dot z n (k + 1) (l.map pshift) = dot (z + 1) (n + 1) k l
  | _, [] => rfl
  | k, P :: l => by
    have ih := dot_shift z n (k + 1) l
    unfold dot at ih ⊢
    simp only [List.map_cons, lsum, ih, eval_pshift]
    rw [show n + (k + 1) = n + 1 + k by omega]

theorem dot_nil (z n k l) : dot z n k ([] :: l) = dot z n (k + 1) l := by
  unfold dot; simp only [lsum, eval_nil]; omega

theorem dot_zero (z n) (l : List (List Int)) (h : l.all pzero = true) (k) : dot z n k l = 0 :=
  lsum_zero _ l (fun P hP _ => by rw [eval_pzero z P (List.all_eq_true.mp h P hP), Int.zero_mul]) k

/-- `certT` is a combination of the recurrence at `n` and at `n + 1`. -/
theorem combination_ok : (zipWith' padd (certT.map (pmul (pscale (-1) cD1)))
    (zipWith' padd ([] :: (recurrenceT.map pshift).map (pmul cA1)) (recurrenceT.map (pmul cB1)))).all pzero = true := by
  decide +kernel

theorem eval_pos (z : Int) (hz : 0 ≤ z) : ∀ p : List Int, p.all (fun c => decide (0 < c)) = true → p ≠ [] → 0 < evalPoly p z
  | [], _, h => absurd rfl h
  | c :: p, h, _ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_cons]
    cases p with
    | nil => rw [eval_nil]; omega
    | cons d p =>
      have := eval_pos z hz (d :: p) h.2 (by simp)
      have := Int.mul_nonneg hz (Int.le_of_lt this)
      omega

theorem step (n : Nat) (hn : 5 ≤ n) (h : dot n n 0 recurrenceT = 0) :
    dot ((n + 1 : Nat) : Int) (n + 1) 0 recurrenceT = 0 := by
  have c := dot_zero n n _ combination_ok 0
  rw [dot_plus, dot_plus, dot_mul, dot_mul, dot_nil, dot_mul, dot_shift, relation8 n hn, h] at c
  have pos := eval_pos n (by omega) cA1 (by decide +kernel) (by decide)
  rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.add_zero] at c
  rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
  exact (Int.mul_eq_zero.mp c).resolve_left (by omega)

/-! ### The first values -/

theorem T_of (n : Nat) (hn : 1 ≤ n) (v : Int) (h : (2 * binom (2 * n) n + 2 * n *
    ((quadruples n).map fun (j, k, p, q) => term j k p q).sum : Rat) = (v : Rat)) : T n = v :=
  Rat.intCast_inj.mp ((t_sum n hn).trans h)

theorem T0 : T 0 = 3 := by decide
theorem T1 : T 1 = 12 := T_of 1 (by decide) _ (by decide +kernel)
theorem T2 : T 2 = 84 := T_of 2 (by decide) _ (by decide +kernel)
theorem T3 : T 3 = 672 := T_of 3 (by decide) _ (by decide +kernel)
theorem T4 : T 4 = 5716 := T_of 4 (by decide) _ (by decide +kernel)
theorem T5 : T 5 = 50352 := T_of 5 (by decide) _ (by decide +kernel)
theorem T6 : T 6 = 453792 := T_of 6 (by decide) _ (by decide +kernel)
theorem T7 : T 7 = 4157088 := T_of 7 (by decide) _ (by decide +kernel)
theorem T8 : T 8 = 38560212 := T_of 8 (by decide) _ (by decide +kernel)
theorem T9 : T 9 = 361269456 := T_of 9 (by decide) _ (by decide +kernel)
theorem T10 : T 10 = 3412932144 := T_of 10 (by decide) _ (by decide +kernel)
theorem T11 : T 11 = 32471116800 := T_of 11 (by decide) _ (by decide +kernel)
theorem T12 : T 12 = 310842446368 := T_of 12 (by decide) _ (by decide +kernel)

set_option linter.unusedSimpArgs false in
theorem dot_zero_five : ∀ n : Nat, n ≤ 5 → dot n n 0 recurrenceT = 0 := by
  intro n hn
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [dot, recurrenceT, lsum, Nat.zero_add, Nat.reduceAdd, Nat.add_zero, T0, T1, T2, T3, T4, T5, T6, T7, T8, T9,
      T10, T11, T12] <;> decide +kernel

theorem from_five (P : Nat → Prop) (h0 : ∀ n, n ≤ 5 → P n) (h1 : ∀ n, 5 ≤ n → P n → P (n + 1)) (n : Nat) : P n := by
  induction n with
  | zero => exact h0 0 (by omega)
  | succ n ih =>
    by_cases h : n + 1 ≤ 5
    · exact h0 _ h
    · exact h1 n (by omega) ih

theorem dot_all : ∀ n : Nat, dot n n 0 recurrenceT = 0 :=
  from_five (fun n => dot n n 0 recurrenceT = 0) dot_zero_five step

theorem lsum_range (f : Nat → List Int → Int) (l : List (List Int)) :
    ∀ k, lsum f k l = ((List.range l.length).map fun i => f (k + i) (l.getD i [])).sum := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih =>
    intro k
    simp only [lsum, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rw [ih (k + 1)]
    congr 2
    apply List.map_congr_left; intro i _
    show f (k + 1 + i) (l.getD i []) = f (k + (i + 1)) (l.getD i [])
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem length8 : recurrenceT.length = 8 := by decide +kernel

/-- `T(n)` satisfies the recurrence of order 7 in the paper. -/
theorem t_recurrence : TRecurrence := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := dot_all n
    unfold dot at h
    rw [lsum_range, length8] at h
    simp only [Nat.zero_add] at h
    exact h
  · have := eval_pos n (by omega) (recurrenceT.getD 7 []) (by decide +kernel) (by decide +kernel)
    omega

#print axioms t_recurrence
end DieWalks
