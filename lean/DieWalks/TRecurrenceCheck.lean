/- A checker for the certificate for the recurrence for `T(n)`.  Nothing here needs to be trusted.

`TRecurrenceCertificate.lean` lists about 200 relations from `TRelations.lean`, each multiplied by a
polynomial in `n`.  The checker adds the relations up, and Lean's kernel confirms that everything
cancels (`cert_ok`). -/
import DieWalks.TRelations
import DieWalks.TRecurrenceCertificate
namespace DieWalks

/-! ### Polynomials in `n` as lists of coefficients -/

theorem eval_nil (z : Int) : evalPoly [] z = 0 := rfl
theorem eval_cons (c : Int) (p) (z : Int) : evalPoly (c :: p) z = c + z * evalPoly p z := rfl

def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

theorem eval_padd (z : Int) : ∀ p q, evalPoly (padd p q) z = evalPoly p z + evalPoly q z
  | [], q => by simp [padd, eval_nil]
  | a :: p, [] => by simp [padd, eval_nil]
  | a :: p, b :: q => by simp only [padd, eval_cons, eval_padd z p q]; grind

def pscale (c : Int) (p : List Int) : List Int := p.map (c * ·)

theorem eval_pscale (z c : Int) (p) : evalPoly (pscale c p) z = c * evalPoly p z := by
  induction p with
  | nil => simp [pscale, eval_nil]
  | cons a p ih => simp only [pscale, List.map_cons, eval_cons] at ih ⊢; rw [ih]; grind

def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem eval_pmul (z : Int) (p q) : evalPoly (pmul p q) z = evalPoly p z * evalPoly q z := by
  induction p with
  | nil => simp [pmul, eval_nil]
  | cons a p ih => simp only [pmul, eval_padd, eval_pscale, eval_cons, ih]; grind

/-- `p(n + 1)`. -/
def pshift : List Int → List Int
  | [] => []
  | a :: p => padd [a] (padd (0 :: pshift p) (pshift p))

theorem eval_pshift (z : Int) (p) : evalPoly (pshift p) z = evalPoly p (z + 1) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [pshift, eval_padd, eval_cons, eval_nil, ih]; grind

def pzero (p : List Int) : Bool := p.all (· == 0)

theorem eval_pzero (z : Int) (p) (h : pzero p = true) : evalPoly p z = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pzero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h ih
    rw [eval_cons, h.1, ih h.2]; simp

/-! ### Combinations of the numbers `at'` with polynomial coefficients -/

/-- Sum `f k` over a list, where `f` also sees the position. -/
def lsum {α : Type} (f : Nat → α → Int) : Nat → List α → Int
  | _, [] => 0
  | k, x :: l => f k x + lsum f (k + 1) l

/-- Change entry `i`, extending the list if necessary. -/
def upd {α : Type} (d : α) (g : α → α) : Nat → List α → List α
  | 0, [] => [g d]
  | 0, x :: l => g x :: l
  | i + 1, [] => d :: upd d g i []
  | i + 1, x :: l => x :: upd d g i l

theorem lsum_upd {α : Type} (f : Nat → α → Int) (d : α) (g : α → α) (δ : Nat → Int) (hd : ∀ k, f k d = 0)
    (hg : ∀ k x, f k (g x) = f k x + δ k) : ∀ i k l, lsum f k (upd d g i l) = lsum f k l + δ (k + i)
  | 0, k, [] => by simp only [upd, lsum, hg, hd]; show _ = _ + δ k; omega
  | 0, k, x :: l => by simp only [upd, lsum, hg]; show _ = _ + δ k; omega
  | i + 1, k, [] => by
    simp only [upd, lsum, lsum_upd f d g δ hd hg i (k + 1) [], hd]
    rw [show k + 1 + i = k + (i + 1) by omega]; omega
  | i + 1, k, x :: l => by
    simp only [upd, lsum, lsum_upd f d g δ hd hg i (k + 1) l]
    rw [show k + 1 + i = k + (i + 1) by omega]; omega

/-- `F[a][b]` is the coefficient of the number for `(a, b)`. -/
abbrev Form := List (List (List Int))

def formVal (v : Nat → Nat → Int) (z : Int) (F : Form) : Int :=
  lsum (fun a H => lsum (fun b p => evalPoly p z * v a b) 0 H) 0 F

def formAdd (a b : Nat) (p : List Int) (F : Form) : Form := upd [] (upd [] (padd p) b) a F

theorem formVal_add (v z a b p F) : formVal v z (formAdd a b p F) = formVal v z F + evalPoly p z * v a b := by
  unfold formVal formAdd
  refine (lsum_upd _ [] _ (fun a => evalPoly p z * v a b) (fun _ => rfl) ?_ a 0 F).trans (by rw [Nat.zero_add])
  intro a H
  refine (lsum_upd _ [] _ (fun b => evalPoly p z * v a b) (fun _ => ?_) ?_ b 0 H).trans (by rw [Nat.zero_add])
  · rw [eval_nil, Int.zero_mul]
  · intro b q; rw [eval_padd]; grind

def zipWith' {α : Type} (g : α → α → α) : List α → List α → List α
  | [], l => l
  | l, [] => l
  | x :: l, y :: m => g x y :: zipWith' g l m

theorem lsum_zip {α : Type} (f : Nat → α → Int) (g : α → α → α) (hg : ∀ k x y, f k (g x y) = f k x + f k y) :
    ∀ k l m, lsum f k (zipWith' g l m) = lsum f k l + lsum f k m
  | k, [], l => by simp [zipWith', lsum]
  | k, x :: l, [] => by simp [zipWith', lsum]
  | k, x :: l, y :: m => by simp only [zipWith', lsum, hg, lsum_zip f g hg (k + 1) l m]; omega

def formPlus : Form → Form → Form := zipWith' (zipWith' padd)

theorem formVal_plus (v z F G) : formVal v z (formPlus F G) = formVal v z F + formVal v z G := by
  unfold formVal formPlus
  apply lsum_zip; intro _ _ _; apply lsum_zip; intro _ _ _
  rw [eval_padd]; grind

def formZero (F : Form) : Bool := F.all fun H => H.all pzero

theorem lsum_zero {α : Type} (f : Nat → α → Int) (l : List α) (h : ∀ x ∈ l, ∀ k, f k x = 0) : ∀ k, lsum f k l = 0 := by
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro k; simp only [lsum]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]; rfl

theorem formVal_zero (v z F) (h : formZero F = true) : formVal v z F = 0 := by
  unfold formZero at h
  apply lsum_zero; intro H hH a
  have h2 := List.all_eq_true.mp h H hH
  apply lsum_zero; intro p hp b
  rw [eval_pzero z p (List.all_eq_true.mp h2 p hp), Int.zero_mul]

/-! ### Adding the relations

The sum is computed one power of `x` at a time: `σ` says which terms to keep. -/

/-- Add `P` times the terms `L`, moved by `(s, a, b)`.  By symmetry the larger power goes first. -/
def addTerms (σ s a b : Nat) (P : List Int) : Terms → Form → Form
  | [], F => F
  | (i, j, e, c) :: L, F =>
    addTerms σ s a b P L (if s - e = σ then
      formAdd (max (a + i) (b + j)) (min (a + i) (b + j)) (pscale c P) F else F)

def addTerms2 (σ s a b : Nat) (P : List Int) (L : Terms) : Terms → Form → Form
  | [], F => F
  | (i, j, e, c) :: L', F => addTerms2 σ s a b P L L' (addTerms σ (s - e) (a + i) (b + j) (pscale c P) L F)

/-- The value of the terms, for given values `u` of the numbers. -/
def tv (u : Nat → Nat → Nat → Int) (s a b : Nat) : Terms → Int
  | [] => 0
  | (i, j, e, c) :: L => c * u (s - e) (max (a + i) (b + j)) (min (a + i) (b + j)) + tv u s a b L

def tv2 (u : Nat → Nat → Nat → Int) (s a b : Nat) (L : Terms) : Terms → Int
  | [] => 0
  | (i, j, e, c) :: L' => c * tv u (s - e) (a + i) (b + j) L + tv2 u s a b L L'

/-- Keep only the values for `s = σ`. -/
def only (σ : Nat) (u : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Int :=
  fun s a b => if s = σ then u s a b else 0

theorem addTerms_val (u z σ s a b) : ∀ L P F, formVal (u σ) z (addTerms σ s a b P L F) =
    formVal (u σ) z F + evalPoly P z * tv (only σ u) s a b L
  | [], P, F => by simp [addTerms, tv]
  | (i, j, e, c) :: L, P, F => by
    simp only [addTerms, tv]
    rw [addTerms_val u z σ s a b L]
    unfold only
    split
    · rename_i h; rw [formVal_add, eval_pscale, h]; grind
    · grind

theorem addTerms2_val (u z σ s a b) (L : Terms) : ∀ L' P F, formVal (u σ) z (addTerms2 σ s a b P L L' F) =
    formVal (u σ) z F + evalPoly P z * tv2 (only σ u) s a b L L'
  | [], P, F => by simp [addTerms2, tv2]
  | (i, j, e, c) :: L', P, F => by
    simp only [addTerms2, tv2]
    rw [addTerms2_val u z σ s a b L L', addTerms_val, eval_pscale]; grind

def addRel (σ : Nat) : Entry → Form
  | (1, a, b, s, P) =>
    addTerms σ s (a + 1) b P tD (addTerms σ s (a - 1) b (pscale (-4 * a) P) tD
      (addTerms σ s (a - 1 + 2) b (pscale a P) tD (addTerms σ s a b (pscale 4 P) tA
        (addTerms σ s (a + 2) b (pscale (-1) P) tA []))))
  | (2, a, b, s, P) =>
    addTerms σ s a b (padd (0 :: pscale 2 P) (pscale ((s : Int) - 10) P)) tD (addTerms σ s a b P tX [])
  | (_, a, b, s, P) => addTerms2 σ s a b P tD tD []

def relVal (u : Nat → Nat → Nat → Int) (z : Int) : Entry → Int
  | (1, a, b, s, P) => evalPoly P z * (tv u s (a + 1) b tD - (a : Int) * (4 * tv u s (a - 1) b tD
      - tv u s (a - 1 + 2) b tD) + (4 * tv u s a b tA - tv u s (a + 2) b tA))
  | (2, a, b, s, P) => evalPoly P z * ((2 * z + ((s : Int) - 10)) * tv u s a b tD + tv u s a b tX)
  | (_, a, b, s, P) => evalPoly P z * tv2 u s a b tD tD

theorem formVal_nil (v z) : formVal v z [] = 0 := rfl

theorem addRel_val (u z σ) (r : Entry) : formVal (u σ) z (addRel σ r) = relVal (only σ u) z r := by
  obtain ⟨k, a, b, s, P⟩ := r
  match k with
  | 1 => simp only [addRel, relVal, addTerms_val, eval_pscale, formVal_nil]; grind
  | 2 => simp only [addRel, relVal, addTerms_val, eval_padd, eval_cons, eval_pscale, formVal_nil]; grind
  | 0 => simp only [addRel, relVal, addTerms2_val, formVal_nil]; omega
  | k + 3 => simp only [addRel, relVal, addTerms2_val, formVal_nil]; omega

def addAll (σ : Nat) : List Entry → Form
  | [] => []
  | r :: l => formPlus (addRel σ r) (addAll σ l)
def addGroups (σ : Nat) : List (List Entry) → Form
  | [] => []
  | g :: l => formPlus (addAll σ g) (addGroups σ l)

def sumList {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + sumList f l

theorem addAll_val (u z σ l) : formVal (u σ) z (addAll σ l) = sumList (relVal (only σ u) z) l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [addAll, sumList, formVal_plus, addRel_val, ih]
theorem addGroups_val (u z σ l) :
    formVal (u σ) z (addGroups σ l) = sumList (sumList (relVal (only σ u) z)) l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [addGroups, sumList, formVal_plus, addAll_val, ih]

/-- The terms of `Σ P_j(n) T(n + j)`, from `j = k`. -/
def addTs (σ : Nat) : Nat → List (List Int) → Form
  | _, [] => []
  | k, P :: l => formPlus (addTerms2 σ (10 + 2 * k) 0 0 (pscale (-1) P) tD tX []) (addTs σ (k + 1) l)

def tsVal (u : Nat → Nat → Nat → Int) (z : Int) : Nat → List (List Int) → Int :=
  lsum fun k P => evalPoly P z * - tv2 u (10 + 2 * k) 0 0 tD tX

theorem addTs_val (u z σ) : ∀ k l, formVal (u σ) z (addTs σ k l) = tsVal (only σ u) z k l
  | _, [] => rfl
  | k, P :: l => by
    simp only [addTs, formVal_plus, addTs_val u z σ (k + 1) l, addTerms2_val, eval_pscale, formVal_nil]
    simp only [tsVal, lsum]; grind

def certForm (σ : Nat) : Form := formPlus (addTs σ 0 certT) (addGroups σ certRelations)
def certVal (u : Nat → Nat → Nat → Int) (z : Int) : Int :=
  tsVal u z 0 certT + sumList (sumList (relVal u z)) certRelations

theorem certForm_val (u z σ) : formVal (u σ) z (certForm σ) = certVal (only σ u) z := by
  unfold certForm certVal; rw [formVal_plus, addTs_val, addGroups_val]

/-! ### The slices add up -/

def plus (u u' : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Int := fun s a b => u s a b + u' s a b

theorem tv_plus (u u' s a b) : ∀ L, tv (plus u u') s a b L = tv u s a b L + tv u' s a b L
  | [] => rfl
  | (i, j, e, c) :: L => by simp only [tv, tv_plus u u' s a b L, plus]; grind
theorem tv2_plus (u u') (L : Terms) : ∀ s a b L', tv2 (plus u u') s a b L L' = tv2 u s a b L L' + tv2 u' s a b L L'
  | _, _, _, [] => rfl
  | s, a, b, (i, j, e, c) :: L' => by simp only [tv2, tv2_plus u u' L s a b L', tv_plus]; grind
theorem relVal_plus (u u' z) (r : Entry) : relVal (plus u u') z r = relVal u z r + relVal u' z r := by
  obtain ⟨k, a, b, s, P⟩ := r
  match k with
  | 1 => simp only [relVal, tv_plus]; grind
  | 2 => simp only [relVal, tv_plus]; grind
  | 0 => simp only [relVal, tv2_plus]; grind
  | k + 3 => simp only [relVal, tv2_plus]; grind
theorem sumList_plus {α : Type} (f g h : α → Int) (e : ∀ x, f x = g x + h x) : ∀ l, sumList f l = sumList g l + sumList h l
  | [] => rfl
  | x :: l => by simp only [sumList, e, sumList_plus f g h e l]; omega
theorem lsum_plus {α : Type} (f g h : Nat → α → Int) (e : ∀ k x, f k x = g k x + h k x) :
    ∀ k l, lsum f k l = lsum g k l + lsum h k l
  | _, [] => rfl
  | k, x :: l => by simp only [lsum, e, lsum_plus f g h e (k + 1) l]; omega
theorem certVal_plus (u u' z) : certVal (plus u u') z = certVal u z + certVal u' z := by
  unfold certVal tsVal
  rw [lsum_plus _ (fun k P => evalPoly P z * - tv2 u (10 + 2 * k) 0 0 tD tX)
      (fun k P => evalPoly P z * - tv2 u' (10 + 2 * k) 0 0 tD tX) (fun k P => by rw [tv2_plus]; grind),
    sumList_plus _ (sumList (relVal u z)) (sumList (relVal u' z))
      (sumList_plus _ _ _ (relVal_plus u u' z))]
  omega

/-- Keep only the values for `s < M`. -/
def below (M : Nat) (u : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Int :=
  fun s a b => if s < M then u s a b else 0

theorem below_succ (M u) : below (M + 1) u = plus (below M u) (only M u) := by
  funext s a b; simp only [below, plus, only]
  by_cases h : s = M
  · simp [h]
  · by_cases h' : s < M
    · simp [h, h', show s < M + 1 by omega]
    · simp [h, h', show ¬ s < M + 1 by omega]

theorem certVal_below (u z) : ∀ M, (∀ σ, σ < M → formZero (certForm σ) = true) → certVal (below M u) z = 0
  | 0, _ => by
    have e : below 0 u = plus (below 0 u) (below 0 u) := by funext s a b; simp [below, plus]
    have h := certVal_plus (below 0 u) (below 0 u) z
    rw [← e] at h; omega
  | M + 1, h => by
    rw [below_succ, certVal_plus, certVal_below u z M fun σ hσ => h σ (by omega), ← certForm_val,
      formVal_zero _ _ _ (h M (by omega))]; rfl

/-! ### The check, one slice at a time -/

theorem slice0 : formZero (certForm 0) = true := by decide +kernel
theorem slice1 : formZero (certForm 1) = true := by decide +kernel
theorem slice2 : formZero (certForm 2) = true := by decide +kernel
theorem slice3 : formZero (certForm 3) = true := by decide +kernel
theorem slice4 : formZero (certForm 4) = true := by decide +kernel
theorem slice5 : formZero (certForm 5) = true := by decide +kernel
theorem slice6 : formZero (certForm 6) = true := by decide +kernel
theorem slice7 : formZero (certForm 7) = true := by decide +kernel
theorem slice8 : formZero (certForm 8) = true := by decide +kernel
theorem slice9 : formZero (certForm 9) = true := by decide +kernel
theorem slice10 : formZero (certForm 10) = true := by decide +kernel
theorem slice11 : formZero (certForm 11) = true := by decide +kernel
theorem slice12 : formZero (certForm 12) = true := by decide +kernel
theorem slice13 : formZero (certForm 13) = true := by decide +kernel
theorem slice14 : formZero (certForm 14) = true := by decide +kernel
theorem slice15 : formZero (certForm 15) = true := by decide +kernel
theorem slice16 : formZero (certForm 16) = true := by decide +kernel
theorem slice17 : formZero (certForm 17) = true := by decide +kernel
theorem slice18 : formZero (certForm 18) = true := by decide +kernel
theorem slice19 : formZero (certForm 19) = true := by decide +kernel
theorem slice20 : formZero (certForm 20) = true := by decide +kernel
theorem slice21 : formZero (certForm 21) = true := by decide +kernel
theorem slice22 : formZero (certForm 22) = true := by decide +kernel
theorem slice23 : formZero (certForm 23) = true := by decide +kernel
theorem slice24 : formZero (certForm 24) = true := by decide +kernel
theorem slice25 : formZero (certForm 25) = true := by decide +kernel
theorem slice26 : formZero (certForm 26) = true := by decide +kernel
theorem slice27 : formZero (certForm 27) = true := by decide +kernel
theorem slice28 : formZero (certForm 28) = true := by decide +kernel
theorem slice29 : formZero (certForm 29) = true := by decide +kernel
theorem slice30 : formZero (certForm 30) = true := by decide +kernel
theorem slice31 : formZero (certForm 31) = true := by decide +kernel
theorem slice32 : formZero (certForm 32) = true := by decide +kernel
theorem slice33 : formZero (certForm 33) = true := by decide +kernel
theorem slice34 : formZero (certForm 34) = true := by decide +kernel
theorem slice35 : formZero (certForm 35) = true := by decide +kernel
theorem slice36 : formZero (certForm 36) = true := by decide +kernel
theorem slice37 : formZero (certForm 37) = true := by decide +kernel
theorem slice38 : formZero (certForm 38) = true := by decide +kernel
theorem slice39 : formZero (certForm 39) = true := by decide +kernel
theorem slice40 : formZero (certForm 40) = true := by decide +kernel

theorem cert_ok : ∀ σ, σ < 41 → formZero (certForm σ) = true
  | 0, _ => slice0
  | 1, _ => slice1
  | 2, _ => slice2
  | 3, _ => slice3
  | 4, _ => slice4
  | 5, _ => slice5
  | 6, _ => slice6
  | 7, _ => slice7
  | 8, _ => slice8
  | 9, _ => slice9
  | 10, _ => slice10
  | 11, _ => slice11
  | 12, _ => slice12
  | 13, _ => slice13
  | 14, _ => slice14
  | 15, _ => slice15
  | 16, _ => slice16
  | 17, _ => slice17
  | 18, _ => slice18
  | 19, _ => slice19
  | 20, _ => slice20
  | 21, _ => slice21
  | 22, _ => slice22
  | 23, _ => slice23
  | 24, _ => slice24
  | 25, _ => slice25
  | 26, _ => slice26
  | 27, _ => slice27
  | 28, _ => slice28
  | 29, _ => slice29
  | 30, _ => slice30
  | 31, _ => slice31
  | 32, _ => slice32
  | 33, _ => slice33
  | 34, _ => slice34
  | 35, _ => slice35
  | 36, _ => slice36
  | 37, _ => slice37
  | 38, _ => slice38
  | 39, _ => slice39
  | 40, _ => slice40
  | σ + 41, h => by omega

end DieWalks
