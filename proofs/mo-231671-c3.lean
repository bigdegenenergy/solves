import OMAStatements.S_mo_231671_c3

/-!
Proof of mo-231671-c3: Generating and verifying uniquely k-optimal point sets

Source: https://mathoverflow.net/questions/231671

This proof establishes all four parts of OMA.S_mo_231671_c3.main:
1. For every k >= 2, the deterministic O(1)-per-step machine `genStep` halts in 2k + 1 steps
   and produces 2k + 1 distinct integer grid points with |x| <= 10k and |y| <= 100k^2 + 10,
   not in convex position, having a unique k-optimal tour and no unique h-optimal tour for
   any h < k. The planar grid optimality analysis reuses and adapts the geometric-combinatorial
   argument of mo-231671-c2, bridged to `Fin n` and `convexHull`.
2. For every n >= 4, every linearly ordered additive commutative monoid `R`, every symmetric
   edge-weight function `w : Sym2 (Fin n) -> R`, and every k <= 1, no tour is uniquely k-optimal.
3. For every linearly ordered cancellative additive commutative monoid `R` with decidable `<`,
   every n, k, and every symmetric `w : Sym2 (Fin n) -> R`, `verifyKConvex w k` returns `true`
   if and only if there is a unique k-optimal tour, with proven elementary step bounds:
   at most 1 step for n <= 3 or k <= 1, at most 6 * (n + 1)! steps for n >= 4 and k >= n,
   and at most 80 * (k + 1) * (2n)^k * (n - 1)! steps for n >= 4 and 2 <= k < n.
4. For every finite complete graph on `Fin n` with symmetric edge weights in any linearly
   ordered additive commutative monoid `R`, a unique k-optimal tour is globally shortest.
-/

namespace OMA.P_mo_231671_c3

open OMA.S_mo_231671_c3

/-! ### Section 1: Basic tour lemmas, global optimality (Q4), and k <= 1 impossibility -/

section Basic
variable {V : Type*}

lemma split_walk (a x b : V) (l r : List V) :
    walk a (l ++ x :: r) b = walk a l x + walk x r b := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons y ys ih => simp only [List.cons_append, walk, ih, Multiset.cons_add]

lemma rev_walk (a b : V) (l : List V) : walk a l.reverse b = walk b l a := by
  induction l generalizing a b with
  | nil => simp [walk, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, split_walk, ih, walk, walk, Sym2.eq_swap (a := x)]
    simp [add_comm]

lemma cycleTour_append_comm (l₁ l₂ : List V) :
    cycleTour (l₁ ++ l₂) = cycleTour (l₂ ++ l₁) := by
  cases l₁ with
  | nil => simp
  | cons a xs =>
    cases l₂ with
    | nil => simp
    | cons b ys =>
      simp only [List.cons_append, cycleTour, split_walk]
      rw [add_comm]

lemma cycleTour_reverse (l : List V) : cycleTour l.reverse = cycleTour l := by
  cases l with
  | nil => simp
  | cons a xs =>
    rw [List.reverse_cons, cycleTour_append_comm]
    simp only [List.singleton_append, cycleTour, rev_walk]

lemma size_walk (a : V) (l : List V) (b : V) : (walk a l b).card = l.length + 1 := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons x xs ih => simp [walk, ih]

lemma size_cycleTour (l : List V) : (cycleTour l).card = l.length := by
  cases l with
  | nil => simp [cycleTour]
  | cons a xs => simp [cycleTour, size_walk]

lemma walk_map {W : Type*} (f : V → W) (a : V) (l : List V) (b : V) :
    (walk a l b).map (Sym2.map f) = walk (f a) (l.map f) (f b) := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons x xs ih => simp [walk, ih]

lemma cycleTour_map {W : Type*} (f : V → W) (l : List V) :
    (cycleTour l).map (Sym2.map f) = cycleTour (l.map f) := by
  cases l with
  | nil => simp [cycleTour]
  | cons a xs => simp [cycleTour, walk_map]

lemma cancel_ms [DecidableEq V] (a b c : Multiset (Sym2 V)) : a + b - (a + c) = b - c := by
  ext e
  simp only [Multiset.count_sub, Multiset.count_add]
  omega

lemma cancelEdge [DecidableEq V] (e : Sym2 V) (b c : Multiset (Sym2 V)) :
    (e ::ₘ b) - (e ::ₘ c) = b - c := by
  simp

lemma tourCost_add {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (s t : Tour n) : tourCost w (s + t) = tourCost w s + tourCost w t := by
  simp [tourCost]

lemma tourCost_singleton {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (x y : Fin n) : tourCost w {s(x, y)} = w s(x, y) := by
  simp [tourCost]

lemma tourCost_cons {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (x y : Fin n) (t : Tour n) : tourCost w (s(x, y) ::ₘ t) = w s(x, y) + tourCost w t := by
  simp [tourCost]

lemma mem_tours {n : ℕ} {t : Tour n} :
    t ∈ tours n ↔ ∃ l : List (Fin n), l.Perm (List.finRange n) ∧ cycleTour l = t := by
  simp [tours, List.mem_permutations]

lemma tours_nonempty (n : ℕ) : (tours n).Nonempty :=
  ⟨cycleTour (List.finRange n), mem_tours.mpr ⟨List.finRange n, .refl _, rfl⟩⟩

lemma exists_min_tour {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (w : Sym2 (Fin n) → R) :
    ∃ t ∈ tours n, ∀ u ∈ tours n, tourCost w t ≤ tourCost w u :=
  Finset.exists_min_image (tours n) (tourCost w) (tours_nonempty n)

lemma unique_is_global_opt {n k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (w : Sym2 (Fin n) → R) (h : ∃! t, IsKOptimal w k t) :
    ∀ t, IsKOptimal w k t → ∀ u ∈ tours n, tourCost w t ≤ tourCost w u := by
  obtain ⟨m, hm, hmin⟩ := exists_min_tour w
  intro t ht
  rw [h.unique ht ⟨hm, fun u hu _ => hmin u hu⟩]
  exact hmin

/-! Degree-counting lemma reused from mo-231671-c2: exchanging at most 1 edge fixes a tour. -/

def ends (t : Multiset (Sym2 V)) : Multiset V :=
  (t.map (Sym2.lift ⟨fun a b => ({a} + {b} : Multiset V), fun _ _ => add_comm _ _⟩)).sum

lemma ends_add (s t : Multiset (Sym2 V)) : ends (s + t) = ends s + ends t := by
  simp [ends]

lemma ends_walk (a : V) (l : List V) (b : V) :
    ends (walk a l b) = {a} + {b} + (l : Multiset V) + (l : Multiset V) := by
  induction l generalizing a with
  | nil => simp [walk, ends]
  | cons x xs ih =>
    rw [walk, ← Multiset.singleton_add, ends_add, ih]
    have he : ends {s(a, x)} = {a} + {x} := by simp [ends]
    have hl : ((x :: xs : List V) : Multiset V) = {x} + (xs : Multiset V) := rfl
    rw [he, hl]
    ac_rfl

lemma ends_cycleTour (l : List V) : ends (cycleTour l) = (l : Multiset V) + (l : Multiset V) := by
  cases l with
  | nil => simp [cycleTour, ends]
  | cons a xs =>
    rw [cycleTour, ends_walk]
    have hl : ((a :: xs : List V) : Multiset V) = {a} + (xs : Multiset V) := rfl
    rw [hl]
    ac_rfl

lemma recover (x y : Sym2 V) (h : ends {x} = ends {y}) : x = y := by
  induction x using Sym2.inductionOn with
  | _ a b =>
    induction y using Sym2.inductionOn with
    | _ c d =>
      have e : ({a} + {b} : Multiset V) = {c} + {d} := by
        simpa [ends] using h
      have hm : a ∈ ({c} + {d} : Multiset V) := by rw [← e]; simp
      simp at hm
      rcases hm with rfl | rfl
      · have hb : b = d := by simpa using add_left_cancel e
        rw [hb]
      · rw [add_comm ({c} : Multiset V) {a}] at e
        have hb : b = c := by simpa using add_left_cancel e
        rw [hb, Sym2.eq_swap (a := a)]

lemma single_change_list [DecidableEq V] {l r : List V} (hp : l.Perm r)
    (hd : (cycleTour l - cycleTour r).card ≤ 1) : cycleTour l = cycleTour r := by
  have he : ends (cycleTour l) = ends (cycleTour r) ∧
      (cycleTour l).card = (cycleTour r).card := by
    rw [ends_cycleTour, ends_cycleTour, Multiset.coe_eq_coe.mpr hp,
      size_cycleTour, size_cycleTour, hp.length_eq]
    exact ⟨rfl, rfl⟩
  set s := cycleTour l
  set t := cycleTour r
  have hb : s - t + t = t - s + s := by
    ext e
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have hc := congrArg Multiset.card hb
  rw [Multiset.card_add, Multiset.card_add, he.2] at hc
  have hi := congrArg ends hb
  rw [ends_add, ends_add, he.1] at hi
  have hi' := add_right_cancel hi
  have hdiff : s - t = t - s := by
    rcases Nat.eq_zero_or_pos (s - t).card with h0 | h1
    · rw [Multiset.card_eq_zero.mp h0, Multiset.card_eq_zero.mp (show (t - s).card = 0 by omega)]
    · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (show (s - t).card = 1 by omega)
      obtain ⟨y, hy⟩ := Multiset.card_eq_one.mp (show (t - s).card = 1 by omega)
      rw [hx, hy] at hi' ⊢
      rw [recover x y hi']
  rw [hdiff] at hb
  exact (add_left_cancel hb).symm

lemma single_change {n : ℕ} {s t : Tour n} (hs : s ∈ tours n) (ht : t ∈ tours n)
    (hd : (s - t).card ≤ 1) : s = t := by
  obtain ⟨l, hl, rfl⟩ := mem_tours.mp hs
  obtain ⟨r, hr, rfl⟩ := mem_tours.mp ht
  exact single_change_list (hl.trans hr.symm) hd

lemma mem_walk_iff {a b : V} {l : List V} {e : Sym2 V} :
    e ∈ walk a l b ↔
      ∃ i : ℕ, ∃ hi : i < l.length + 1,
        e = s((a :: l ++ [b])[i]'(by simp; omega), (a :: l ++ [b])[i + 1]'(by simp; omega)) := by
  induction l generalizing a with
  | nil =>
    simp [walk]
  | cons x xs ih =>
    rw [walk, Multiset.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, he⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp; omega, by simpa using he⟩
    · rintro ⟨i, hi, he⟩
      cases i with
      | zero => left; simpa using he
      | succ j =>
        right
        exact ⟨j, by simp at hi ⊢; omega, by simpa using he⟩

lemma not_unique_of_le_one {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (n k : ℕ) (w : Sym2 (Fin n) → R) (hn : 4 ≤ n) (hk : k ≤ 1) :
    ¬ ∃! t, IsKOptimal w k t := by
  intro h
  have hall : ∀ t ∈ tours n, IsKOptimal w k t := fun t ht =>
    ⟨ht, fun u hu hd => by rw [single_change ht hu (hd.trans hk)]⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let v0 : Fin (m + 4) := ⟨0, by omega⟩
  let v1 : Fin (m + 4) := ⟨1, by omega⟩
  let v2 : Fin (m + 4) := ⟨2, by omega⟩
  let v3 : Fin (m + 4) := ⟨3, by omega⟩
  let tail : List (Fin (m + 4)) := (List.finRange (m + 4)).drop 3
  have hfr : List.finRange (m + 4) = v0 :: v1 :: v2 :: tail := by
    apply List.ext_getElem
    · simp [tail]
    · intro i hi1 hi2
      match i with
      | 0 => simp [v0]
      | 1 => simp [v1]
      | 2 => simp [v2]
      | j + 3 =>
        simp [tail]
        omega
  let l1 : List (Fin (m + 4)) := v0 :: v1 :: v2 :: tail
  let l2 : List (Fin (m + 4)) := v0 :: v2 :: v1 :: tail
  have hp1 : l1.Perm (List.finRange (m + 4)) := by rw [hfr]
  have hp2 : l2.Perm (List.finRange (m + 4)) := by
    rw [hfr]
    exact (List.Perm.swap v1 v2 tail).cons v0
  have hmem1 : cycleTour l1 ∈ tours (m + 4) := mem_tours.mpr ⟨l1, hp1, rfl⟩
  have hmem2 : cycleTour l2 ∈ tours (m + 4) := mem_tours.mpr ⟨l2, hp2, rfl⟩
  have heq := h.unique (hall _ hmem1) (hall _ hmem2)
  have hin2 : s(v0, v2) ∈ cycleTour l2 := by
    simp [l2, cycleTour, walk]
  have hin1 : s(v0, v2) ∈ cycleTour l1 := heq ▸ hin2
  rw [show cycleTour l1 = walk v0 (v1 :: v2 :: tail) v0 from rfl, mem_walk_iff] at hin1
  obtain ⟨i, hi, he⟩ := hin1
  have hlist : v0 :: (v1 :: v2 :: tail) ++ [v0] = List.finRange (m + 4) ++ [v0] := by
    simp [hfr]
  simp only [List.length_cons, tail, List.length_drop, List.length_finRange] at hi
  have hv_at (j : ℕ) (hj : j < m + 5) :
      ((v0 :: (v1 :: v2 :: tail) ++ [v0])[j]'(by simp [tail]; omega)).val =
        if j < m + 4 then j else 0 := by
    have h1 : (v0 :: (v1 :: v2 :: tail) ++ [v0])[j]'(by simp [tail]; omega) =
        (List.finRange (m + 4) ++ [v0])[j]'(by simp; omega) := by
      congr 1
    rw [h1]
    split_ifs with hlt
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · have hj4 : j = m + 4 := by omega
      subst hj4
      rw [List.getElem_append_right (by simp)]
      simp [v0]
  have hi_lt : i < m + 4 := by omega
  have h1 := hv_at i (by omega)
  have h2 := hv_at (i + 1) (by omega)
  rw [Sym2.eq_iff] at he
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' := congrArg Fin.val ha
    have hb' := congrArg Fin.val hb
    rw [h1, if_pos hi_lt] at ha'
    rw [h2] at hb'
    dsimp only [v0, v2] at ha' hb'
    split_ifs at hb' <;> omega
  · have ha' := congrArg Fin.val ha
    have hb' := congrArg Fin.val hb
    rw [h2] at ha'
    rw [h1, if_pos hi_lt] at hb'
    dsimp only [v0, v2] at ha' hb'
    split_ifs at ha' <;> omega

end Basic

/-! ### Section 2: Generator machine analysis and planar grid construction -/

namespace Grid

abbrev City := ℕ × Bool
def apex : City := (0, false)
def leftEnd : City := (0, true)
def rightEnd (k : ℕ) : City := (k, false)

def rows (i : ℕ) : ℕ → Bool → List City
  | 0, _ => []
  | n + 1, b => (i + 1, b) :: (i + 1, !b) :: rows (i + 1) n (!b)

def cities (k : ℕ) : List City :=
  leftEnd :: (rows 0 (k - 1) true ++ [rightEnd k])

def height (k : ℕ) : ℕ := 100 * k ^ 2 + 10

def grid (k : ℕ) (v : City) : ℤ × ℤ :=
  (10 * (v.1 : ℤ), if v = apex then (height k : ℤ)
    else if v.1 = k then 0 else if v.2 then 1 else -1)

noncomputable def position (k : ℕ) (v : City) : Point :=
  ((grid k v).1, (grid k v).2)

def cityTours (a : City) (xs : List City) : Finset (Multiset (Sym2 City)) :=
  xs.permutations.toFinset.image (fun ys => walk a ys a)

noncomputable def cityCost (k : ℕ) (t : Multiset (Sym2 City)) : ℝ :=
  (t.map (Sym2.lift ⟨fun x y => distance (position k x) (position k y), by
    intro x y; unfold distance; dsimp only; congr 1; ring⟩)).sum

def cityLocalOpt (k : ℕ) (h : ℕ) (t : Multiset (Sym2 City)) : Prop :=
  t ∈ cityTours apex (cities k) ∧
    ∀ u ∈ cityTours apex (cities k), (t - u).card ≤ h → cityCost k t ≤ cityCost k u

abbrev X := List City
abbrev T := Multiset (Sym2 City)
noncomputable abbrev d (k : ℕ) (x y : City) := distance (position k x) (position k y)
noncomputable abbrev C (k : ℕ) := cityCost k
def InRow (k : ℕ) (v : City) : Prop :=
  v ≠ apex ∧ v.1 ≤ k ∧ (v.1 = k → v.2 = false)

lemma mem_cityTours {a : City} {xs : X} {t : T} :
    t ∈ cityTours a xs ↔ ∃ l, l.Perm xs ∧ walk a l a = t := by
  simp [cityTours, List.mem_permutations]

lemma cityMinimum (k : ℕ) :
    ∃ t ∈ cityTours apex (cities k), ∀ u ∈ cityTours apex (cities k), C k t ≤ C k u :=
  Finset.exists_min_image _ _ ⟨_, mem_cityTours.mpr ⟨cities k, .refl _, rfl⟩⟩

lemma C_add (k : ℕ) (s t : T) : C k (s + t) = C k s + C k t := by simp [C, cityCost]
lemma C_one (k : ℕ) (x y : City) : C k {s(x, y)} = d k x y := by simp [C, cityCost, d]
lemma C_cons (k : ℕ) (x y : City) (t : T) : C k (s(x, y) ::ₘ t) = d k x y + C k t := by
  simp [C, cityCost, d]

variable {k i n : ℕ} {x y z : City}

lemma rows_mem {b : Bool} (hv : x ∈ rows i n b) : i < x.1 ∧ x.1 ≤ i + n := by
  induction n generalizing i b with
  | zero => simp [rows] at hv
  | succ n ih =>
    simp only [rows, List.mem_cons] at hv
    rcases hv with rfl | rfl | h
    · simp
    · simp
    · have := ih h
      omega

lemma rows_length (i n : ℕ) (b : Bool) : (rows i n b).length = 2 * n := by
  induction n generalizing i b with
  | zero => simp [rows]
  | succ n ih => simp [rows, ih]; omega

lemma rows_nodup (i n : ℕ) (b : Bool) : (rows i n b).Nodup := by
  induction n generalizing i b with
  | zero => simp [rows]
  | succ n ih =>
    have hm (c : Bool) : (i + 1, c) ∉ rows (i + 1) n (!b) := fun h =>
      (lt_irrefl _ (rows_mem h).1)
    simp [rows, ih, hm]

lemma rows_perm (i n : ℕ) (b c : Bool) : (rows i n b).Perm (rows i n c) := by
  induction n generalizing i b c with
  | zero => simp [rows]
  | succ n ih =>
    by_cases e : b = c
    · subst c; exact .refl _
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    rw [rows, rows, Bool.not_not]
    exact (List.Perm.swap _ _ _).trans ((ih (i + 1) (!b) b).cons _ |>.cons _)

lemma in_cities (hk : 2 ≤ k) (hx : x ∈ cities k) : InRow k x := by
  simp [cities] at hx
  rcases hx with rfl | h | rfl
  · simp [InRow, leftEnd, apex, show 0 ≠ k by omega]
  · have hh := rows_mem h
    have hx0 : x ≠ apex := by rintro rfl; simp [apex] at hh
    exact ⟨hx0, by omega, by omega⟩
  · simp [InRow, rightEnd, apex, show k ≠ 0 by omega]

lemma nodup (hk : 2 ≤ k) : (apex :: cities k).Nodup := by
  have ha : apex ∉ cities k := fun h => (in_cities hk h).1 rfl
  rw [List.nodup_cons]
  refine ⟨ha, ?_⟩
  have hl : leftEnd ∉ rows 0 (k - 1) true := fun h => lt_irrefl 0 (rows_mem h).1
  rw [cities, List.nodup_cons, List.mem_append, List.nodup_append]
  refine ⟨not_or.mpr ⟨hl, by simp [leftEnd, rightEnd]⟩, rows_nodup _ _ _, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  rintro rfl
  have h := (rows_mem ha).2
  simp only [rightEnd] at h
  omega

lemma xpos (k : ℕ) (x : City) : (position k x).1 = 10 * (x.1 : ℝ) := by
  simp [position, grid]

lemma ypos (hx : x ≠ apex) (k : ℕ) : (position k x).2 =
    if x.1 = k then 0 else if x.2 then 1 else -1 := by
  simp only [position, grid, if_neg hx]
  split_ifs <;> norm_num

lemma apex_pos (k : ℕ) : position k apex = (0, (height k : ℝ)) := by
  simp [position, grid, apex]

lemma magnitude (k : ℕ) : 10 ≤ (height k : ℝ) := by
  simp [height]

lemma bounded (hx : InRow k x) : -1 ≤ (position k x).2 ∧ (position k x).2 ≤ 1 := by
  rw [ypos hx.1]
  split_ifs <;> norm_num

lemma width (hx : InRow k x) (hy : InRow k y) (h : x.1 ≤ y.1) :
    10 * ((y.1 : ℝ) - x.1) ≤ d k x y ∧ d k x y ≤ 10 * ((y.1 : ℝ) - x.1) + 2 := by
  have ht : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast h
  obtain ⟨xa, xb⟩ := bounded hx
  obtain ⟨ya, yb⟩ := bounded hy
  unfold d distance
  rw [xpos, xpos]
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ((position k x).2 - (position k y).2)]
  · rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 2 + (position k x).2 - (position k y).2 by linarith)
        (show 0 ≤ 2 - (position k x).2 + (position k y).2 by linarith)]

lemma high (hx : InRow k x) :
    (height k : ℝ) - 1 ≤ d k apex x ∧ d k apex x ≤ (height k : ℝ) + 2 := by
  have ht : (x.1 : ℝ) ≤ k := by exact_mod_cast hx.2.1
  have hq : 100 * (x.1 : ℝ) ^ 2 ≤ (height k : ℝ) := by
    simp only [height, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    nlinarith [sq_le_sq' (show -(k : ℝ) ≤ x.1 by linarith [Nat.cast_nonneg (α := ℝ) x.1]) ht]
  have hH := magnitude k
  obtain ⟨ha, hb⟩ := bounded hx
  unfold d distance
  rw [apex_pos, xpos]
  dsimp only
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_le_sq' (show -((height k : ℝ) - (position k x).2) ≤ (height k : ℝ) - 1 by linarith)
      (show (height k : ℝ) - 1 ≤ (height k : ℝ) - (position k x).2 by linarith)]
  · rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_le_sq' (show -((height k : ℝ) + 1) ≤ (height k : ℝ) - (position k x).2 by linarith)
        (show (height k : ℝ) - (position k x).2 ≤ (height k : ℝ) + 1 by linarith)]

def Mild (k : ℕ) (a : City) (l : X) : Prop :=
  ∀ r : X, r.Perm l → (walk a l apex - walk a r apex).card ≤ 2 →
    C k (walk a l apex) ≤ C k (walk a r apex) + 2

variable {a u v : City} {l : X}

lemma mild_tail (h : Mild k a (x :: l)) : Mild k x l := by
  intro r hr hd
  have h' := h (x :: r) (hr.cons x) (by simp only [walk, cancelEdge]; exact hd)
  simp only [walk, C_cons] at h'
  linarith

lemma mild_rev (h : Mild k apex l) : Mild k apex l.reverse := by
  intro r hr hd
  rw [rev_walk] at hd ⊢
  exact h r (hr.trans (List.reverse_perm l)) hd

lemma flip (p q : X) (h : Mild k a (x :: (p ++ u :: v :: q))) :
    d k a x + d k u v ≤ d k a u + d k x v + 2 := by
  let r := u :: (p.reverse ++ x :: v :: q)
  have hr : r.Perm (x :: (p ++ u :: v :: q)) := by
    have e := List.reverse_perm (x :: (p ++ [u]))
    have e' := e.append_right (v :: q)
    simpa [r] using e'
  let B := walk x p u + walk v q apex
  have h₁ : walk a (x :: (p ++ u :: v :: q)) apex =
      B + ({s(a, x)} + {s(u, v)} : T) := by
    rw [walk, split_walk, walk]
    simp only [B, ← Multiset.singleton_add]
    ac_rfl
  have h₂ : walk a r apex = B + ({s(a, u)} + {s(x, v)} : T) := by
    unfold r
    rw [walk, split_walk, rev_walk, walk]
    simp only [B, ← Multiset.singleton_add]
    ac_rfl
  have he := h r hr (by
    rw [h₁, h₂, cancel_ms]
    exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans (by simp))
  rw [h₁, h₂] at he
  simp only [C_add, C_one] at he
  linarith

lemma crossing (P : City → Prop) (z : City) (l : X) (hz : ¬ P z)
    (hl : ∃ y ∈ l, P y) :
    ∃ p u v q, l ++ [z] = p ++ u :: v :: q ∧ P u ∧ ¬ P v := by
  induction l with
  | nil => simp at hl
  | cons y l ih =>
    by_cases h : ∃ w ∈ l, P w
    · obtain ⟨p, u, v, q, e, h₁, h₂⟩ := ih h
      exact ⟨y :: p, u, v, q, by simp [e], h₁, h₂⟩
    have hy : P y := by
      obtain ⟨w, hw, hw'⟩ := hl
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hw'
      · exact (h ⟨w, hw, hw'⟩).elim
    cases l with
    | nil => exact ⟨[], y, z, [], rfl, hy, hz⟩
    | cons v q =>
      exact ⟨[], y, v, q ++ [z], rfl, hy, fun hv => h ⟨v, by simp, hv⟩⟩

def Lower (k : ℕ) (a : City) (xs : X) : Prop :=
  a = apex ∨ (InRow k a ∧ ∀ v ∈ xs, a.1 ≤ v.1)

lemma first_min (h : Mild k a (x :: (l ++ [z])))
    (hl : Lower k a (x :: (l ++ [z])))
    (hr : ∀ w ∈ x :: (l ++ [z]), InRow k w)
    (hz : x.1 ≤ z.1) : ∀ w ∈ l ++ [z], x.1 ≤ w.1 := by
  intro y hy
  by_contra! hlt
  have hy' : y ∈ l := by
    rcases List.mem_append.mp hy with h' | h'
    · exact h'
    · obtain rfl := List.mem_singleton.mp h'
      omega
  obtain ⟨p, u, v, q, e, hu, hv⟩ :=
    crossing (fun w => w.1 < x.1) z l (not_lt.mpr hz) ⟨y, hy', hlt⟩
  replace hv := le_of_not_gt hv
  rw [e] at h hr hl
  have he := flip p q h
  have hx := hr x (by simp)
  have um : u ∈ x :: (p ++ u :: v :: q) := by simp
  have hr₁ := hr u um
  have hr₂ := hr v (by simp)
  have dxv := (width hx hr₂ hv).2
  have duv := (width hr₁ hr₂ (by omega)).1
  have dxu : (u.1 : ℝ) + 1 ≤ x.1 := by exact_mod_cast hu
  rcases hl with rfl | ⟨ha, hlo⟩
  · linarith [(high hx).1, (high hr₁).2]
  · linarith [(width ha hx (hlo x (by simp))).1, (width ha hr₁ (hlo u um)).2]

lemma d_comm (k : ℕ) (x y : City) : d k x y = d k y x := by
  unfold d distance
  congr 1
  ring

lemma first_max (h : Mild k apex (x :: (l ++ [z])))
    (hr : ∀ w ∈ x :: (l ++ [z]), InRow k w)
    (hz : z.1 ≤ x.1) : ∀ w ∈ l, w.1 ≤ x.1 := by
  intro y hy
  by_contra! hlt
  obtain ⟨p, u, v, q, e, hu, hv⟩ :=
    crossing (fun w => x.1 < w.1) z l (not_lt.mpr hz) ⟨y, hy, hlt⟩
  replace hv := le_of_not_gt hv
  rw [e] at h hr
  have he := flip p q h
  rw [d_comm k u v, d_comm k x v] at he
  have hx := hr x (by simp)
  have hr₁ := hr u (by simp)
  have hr₂ := hr v (by simp)
  have dxv := (width hr₂ hx hv).2
  have duv := (width hr₂ hr₁ (by omega)).1
  have dxu : (x.1 : ℝ) + 1 ≤ u.1 := by exact_mod_cast hu
  linarith [(high hx).1, (high hr₁).2]

abbrev Ordered (l : X) := l.Pairwise (fun x y => x.1 ≤ y.1)

lemma ordered (h : Mild k a (l ++ [z]))
    (hl : Lower k a (l ++ [z]))
    (hr : ∀ w ∈ l ++ [z], InRow k w)
    (hz : ∀ w ∈ l, w.1 ≤ z.1) : Ordered l := by
  induction l generalizing a with
  | nil => simp [Ordered]
  | cons x l ih =>
    rw [List.cons_append] at h hl hr
    have hm := first_min h hl hr (hz x (by simp))
    rw [Ordered, List.pairwise_cons]
    refine ⟨fun y hy => hm y (List.mem_append_left _ hy), ?_⟩
    exact ih (mild_tail h) (.inr ⟨hr x (by simp), hm⟩)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))
      (fun y hy => hz y (List.mem_cons_of_mem _ hy))

lemma orient (hl : l.Perm (cities k)) :
    ∃ x z m, (x :: (m ++ [z])).Perm (cities k) ∧
      walk apex (x :: (m ++ [z])) apex = walk apex l apex ∧ x.1 ≤ z.1 := by
  have hn : 2 ≤ l.length := by
    rw [hl.length_eq, cities]
    simp
  cases l with
  | nil => simp at hn
  | cons x xs =>
    cases e : xs.reverse with
    | nil => simp at e; simp [e] at hn
    | cons z m =>
      have e' : xs = m.reverse ++ [z] := by simpa using congrArg List.reverse e
      subst xs
      rcases le_total x.1 z.1 with h | h
      · exact ⟨x, z, m.reverse, hl, rfl, h⟩
      · refine ⟨z, x, m, ?_, ?_, h⟩
        · simpa using (List.reverse_perm _).trans hl
        · simpa using rev_walk apex apex (x :: (m.reverse ++ [z]))

def frame (k : ℕ) (l : X) : T := walk apex (leftEnd :: (l ++ [rightEnd k])) apex

lemma straighten (hk : 2 ≤ k) (hl : l.Perm (cities k)) (h : Mild k apex l) :
    ∃ m, m.Perm (rows 0 (k - 1) true) ∧ Ordered m ∧ walk apex l apex = frame k m := by
  obtain ⟨x, z, m, hperm, he, hxz⟩ := orient hl
  have hm : Mild k apex (x :: (m ++ [z])) := by
    intro r hr hd
    rw [he] at hd ⊢
    exact h r (hr.trans (hperm.trans hl.symm)) hd
  have hall : ∀ w ∈ x :: (m ++ [z]), InRow k w :=
    fun _ hw => in_cities hk (hperm.mem_iff.mp hw)
  have hmin := first_min hm (.inl rfl) hall hxz
  have hrev : Mild k apex (z :: (m.reverse ++ [x])) := by simpa using mild_rev hm
  have hrev' : ∀ w ∈ z :: (m.reverse ++ [x]), InRow k w := by
    intro w hw
    apply hall w
    simp at hw ⊢
    tauto
  have hmax := first_max hrev hrev' hxz
  have hmax' (w : City) (hw : w ∈ m) : w.1 ≤ z.1 :=
    hmax w (List.mem_reverse.mpr hw)
  have hx : x = leftEnd := by
    have hmem : leftEnd ∈ x :: (m ++ [z]) := hperm.mem_iff.mpr (by simp [cities])
    have h0 : x.1 = 0 := by
      rcases List.mem_cons.mp hmem with rfl | e'
      · rfl
      · exact Nat.eq_zero_of_le_zero (hmin _ e')
    have hn := (hall x (by simp)).1
    apply Prod.ext h0
    change x.2 = true
    cases h2 : x.2
    · exact (hn (Prod.ext h0 h2)).elim
    · rfl
  have hz : z = rightEnd k := by
    have hmem : rightEnd k ∈ x :: (m ++ [z]) := hperm.mem_iff.mpr (by simp [cities])
    have hR := hall z (by simp)
    have hkz : k ≤ z.1 := by
      rcases List.mem_cons.mp hmem with rfl | h'
      · exact hxz
      rcases List.mem_append.mp h' with h' | h'
      · exact hmax' _ h'
      obtain rfl := List.mem_singleton.mp h'
      exact le_rfl
    have eq := le_antisymm hR.2.1 hkz
    exact Prod.ext eq (hR.2.2 eq)
  subst x z
  have ho := ordered (mild_tail hm)
    (Or.inr ⟨hall _ (by simp), hmin⟩)
    (fun w hw => hall w (List.mem_cons_of_mem _ hw)) hmax'
  refine ⟨m, ?_, ho, he.symm⟩
  unfold cities at hperm
  have hh := hperm.cons_inv
  exact (List.perm_append_comm.trans (hh.trans List.perm_append_comm)).cons_inv

lemma head_low (ho : Ordered (x :: l)) (h : y ∈ x :: l) : x.1 ≤ y.1 := by
  rcases List.mem_cons.mp h with rfl | h
  · exact le_rfl
  · exact (List.pairwise_cons.mp ho).1 _ h

lemma peel {b : Bool} (hp : l.Perm (rows i (n + 1) b)) (ho : Ordered l) :
    ∃ c r, l = (i + 1, c) :: (i + 1, !c) :: r ∧
      r.Perm (rows (i + 1) n (!c)) ∧ Ordered r := by
  cases l with
  | nil => simp [rows] at hp
  | cons x l =>
    have h₁ := rows_mem (hp.mem_iff.mp (List.mem_cons_self ..))
    have h₂ := head_low (y := (i + 1, b)) ho (hp.mem_iff.mpr (by simp [rows]))
    have he : x.1 = i + 1 := by dsimp only at h₂; omega
    obtain ⟨j, c⟩ := x
    change j = i + 1 at he
    subst j
    have h' := hp.trans (rows_perm i (n + 1) b c)
    rw [rows] at h'
    have h'' := h'.cons_inv
    have hO := (List.pairwise_cons.mp ho).2
    cases l with
    | nil => simp at h''
    | cons y l =>
      have hy := head_low (y := (i + 1, !c)) hO (h''.mem_iff.mpr (by simp))
      have eq : y = (i + 1, !c) := by
        rcases List.mem_cons.mp (h''.mem_iff.mp (List.mem_cons_self ..)) with h | h
        · exact h
        · exact (not_lt.mpr hy (rows_mem h).1).elim
      subst y
      exact ⟨c, l, rfl, h''.cons_inv, (List.pairwise_cons.mp hO).2⟩

def vertical (i : ℕ) : ℕ → T
  | 0 => 0
  | n + 1 => s((i + 1, true), (i + 1, false)) ::ₘ vertical (i + 1) n

def links (i : ℕ) : ℕ → Bool → Bool → T
  | 0, a, _ => {s((i, a), (i + 1, false))}
  | n + 1, a, b => s((i, a), (i + 1, b)) ::ₘ links (i + 1) n (!b) (!b)

def sectionWalk (k i : ℕ) (a : Bool) (l : X) := walk (i, a) l (rightEnd k)

lemma vertical_eq (i : ℕ) (b : Bool) :
    s((i, b), (i, !b)) = s((i, true), (i, false)) := by
  cases b
  · exact Sym2.eq_swap
  · rfl

lemma decompose (i n : ℕ) (a b : Bool) (hk : i + n + 1 = k) :
    sectionWalk k i a (rows i n b) = vertical i n + links i n a b := by
  induction n generalizing i a b with
  | zero =>
    subst k
    simp [sectionWalk, rightEnd, rows, walk, vertical, links]
  | succ n ih =>
    unfold sectionWalk at *
    rw [rows, walk, walk, ih _ _ _ (by omega), vertical, links, vertical_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl

lemma common {b : Bool} (hk : i + n + 1 = k) (a : Bool) (hp : l.Perm (rows i n b))
    (ho : Ordered l) :
    ∃ r : T, sectionWalk k i a l = vertical i n + r ∧ r.card = n + 1 := by
  induction n generalizing i a b l with
  | zero =>
    simp [rows] at hp
    subst l
    exact ⟨{s((i, a), rightEnd k)}, by simp [sectionWalk, walk, vertical], by simp⟩
  | succ n ih =>
    obtain ⟨c, r, rfl, hr, hor⟩ := peel hp ho
    obtain ⟨t, ht, hc⟩ := ih (i := i + 1) (by omega) (!c) hr hor
    refine ⟨s((i, a), (i + 1, c)) ::ₘ t, ?_, by simp [hc]⟩
    unfold sectionWalk at ht ⊢
    rw [walk, walk, ht, vertical, vertical_eq]
    simp only [← Multiset.singleton_add]
    ac_rfl

lemma links_card (i n : ℕ) (a b : Bool) : (links i n a b).card = n + 1 := by
  induction n generalizing i a b with
  | zero => simp [links]
  | succ n ih => simp [links, ih]

lemma no_earlier (i n : ℕ) (a b : Bool) (hx : x.1 < i) :
    s(x, y) ∉ links i n a b := by
  induction n generalizing i a b with
  | zero =>
    rw [links, Multiset.mem_singleton, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp at hx
  | succ n ih =>
    rw [links, Multiset.mem_cons, Sym2.eq_iff]
    rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | h)
    · simp at hx
    · simp at hx
    · exact ih _ _ _ (by omega) h

lemma separated (i n : ℕ) (a b c f : Bool)
    (h : b ≠ f) (h' : n = 0 → a ≠ c) :
    Disjoint (links i n a b) (links i n c f) := by
  induction n generalizing i a b c f with
  | zero =>
    rw [Multiset.disjoint_left]
    intro e he he'
    rw [links, Multiset.mem_singleton] at he he'
    have eq := he.symm.trans he'
    simp [h' rfl] at eq
  | succ n ih =>
    rw [links, links, Multiset.disjoint_left]
    intro e he he'
    rcases Multiset.mem_cons.mp he with rfl | he <;>
      rcases Multiset.mem_cons.mp he' with e' | he'
    · simp [h] at e'
    · exact no_earlier _ _ _ _ (Nat.lt_succ_self i) he'
    · subst e
      exact no_earlier _ _ _ _ (Nat.lt_succ_self i) he
    · have hn : (!b) ≠ (!f) := by simpa
      exact Multiset.disjoint_left.mp (ih (i + 1) (!b) (!b) (!f) (!f) hn (fun _ => hn)) he he'

def outside (k : ℕ) : T := {s(apex, leftEnd)} + {s(rightEnd k, apex)}

lemma frame_eq (k : ℕ) (l : X) : frame k l = outside k + sectionWalk k 0 true l := by
  unfold frame outside sectionWalk
  rw [walk, split_walk, walk]
  change s(apex, leftEnd) ::ₘ (walk leftEnd l (rightEnd k) + {s(rightEnd k, apex)}) =
    _ + walk leftEnd l (rightEnd k)
  simp only [← Multiset.singleton_add]
  ac_rfl

def zig (k : ℕ) (b : Bool) := frame k (rows 0 (k - 1) b)

lemma zig_mem (k : ℕ) (b : Bool) : zig k b ∈ cityTours apex (cities k) := by
  apply mem_cityTours.mpr
  exact ⟨_, ((rows_perm 0 (k - 1) b true).append_right [rightEnd k]).cons leftEnd, rfl⟩

lemma zig_eq (hk : 2 ≤ k) (b : Bool) :
    zig k b = outside k + (vertical 0 (k - 1) + links 0 (k - 1) true b) := by
  rw [zig, frame_eq, decompose _ _ _ _ (by omega)]

lemma exact_change (hk : 2 ≤ k) :
    (zig k false - zig k true).card = k := by
  rw [zig_eq hk, zig_eq hk, cancel_ms, cancel_ms]
  have h := separated 0 (k - 1) true false true true (by decide) (by omega)
  have e : links 0 (k - 1) true false - links 0 (k - 1) true true = links 0 (k - 1) true false := by
    ext x
    rw [Multiset.count_sub]
    by_cases hx : x ∈ links 0 (k - 1) true false
    · rw [Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp h hx), Nat.sub_zero]
    · rw [Multiset.count_eq_zero_of_notMem hx, Nat.zero_sub]
  rw [e, links_card]
  omega

lemma close (hk : 2 ≤ k) (hp : l.Perm (rows 0 (k - 1) true)) (ho : Ordered l) :
    (frame k l - zig k true).card ≤ k := by
  obtain ⟨t, ht, hc⟩ := common (k := k) (by omega) true hp ho
  rw [frame_eq, ht, zig_eq hk, cancel_ms, cancel_ms]
  exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans (by omega)

noncomputable def gap : ℝ := Real.sqrt 104 - 10
noncomputable def base (n : ℕ) : ℝ := 12 * (n : ℝ) + Real.sqrt 101

lemma gap_bounds : 0 < gap ∧ gap ≤ 2 := by
  unfold gap
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 104)
  have hn := Real.sqrt_nonneg 104
  constructor <;> nlinarith

lemma cost_step (k i : ℕ) (a b : Bool) (r : X) :
    C k (sectionWalk k i a ((i + 1, b) :: (i + 1, !b) :: r)) =
    d k (i, a) (i + 1, b) + (d k (i + 1, b) (i + 1, !b) + C k (sectionWalk k (i + 1) (!b) r)) := by
  simp only [sectionWalk, walk, C_cons]

lemma row_y {a : Bool} (hi : i < k) (ha : (i, a) ≠ apex) :
    (position k (i, a)).2 = if a then 1 else -1 := by
  rw [ypos ha]
  simp [hi.ne]

lemma enter {a : Bool} (hi : i + 1 < k) (ha : (i, a) ≠ apex) (b : Bool) :
    d k (i, a) (i + 1, b) = 10 + (if a = b then 0 else gap) := by
  unfold d distance
  rw [xpos, xpos, row_y (by omega) ha, row_y hi (by simp [apex])]
  have he : (10 * (i : ℝ) - 10 * ((↑(i + 1 : ℕ)) : ℝ)) ^ 2 = 100 := by
    push_cast
    ring
  dsimp only
  rw [he]
  have h : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  cases a <;> cases b <;> norm_num [gap, h]

lemma between (hi : i + 1 < k) (b : Bool) : d k (i + 1, b) (i + 1, !b) = 2 := by
  unfold d distance
  rw [xpos, xpos, row_y hi (by simp [apex]), row_y hi (by simp [apex])]
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  cases b <;> norm_num [h]

lemma last_step {a : Bool} (hi : i + 1 = k) (ha : (i, a) ≠ apex) :
    C k (sectionWalk k i a []) = base 0 := by
  subst k
  unfold sectionWalk
  rw [walk, C_one]
  unfold d distance base
  have he : (position (i + 1) (rightEnd (i + 1))).2 = 0 := by
    rw [ypos (by simp [rightEnd, apex])]
    simp [rightEnd]
  rw [xpos, xpos, row_y (by omega) ha, he]
  simp only [rightEnd, Nat.cast_zero, mul_zero, zero_add, sub_zero, Nat.cast_add, Nat.cast_one]
  cases a <;> norm_num <;> congr 1 <;> ring

lemma zig_cost_aux (n i : ℕ) (a b : Bool) (hk : i + n + 1 = k) (ha : (i, a) ≠ apex) :
    C k (sectionWalk k i a (rows i n b)) =
    base n + if n = 0 ∨ a = b then 0 else gap := by
  induction n generalizing i a b with
  | zero => simpa [rows] using last_step (by omega : i + 1 = k) ha
  | succ n ih =>
    have hi : i + 1 < k := by omega
    rw [rows, cost_step, enter hi ha, between hi, ih _ _ _ (by omega) (by simp [apex])]
    simp [base]
    ring

lemma bound_sorted {b : Bool} (hp : l.Perm (rows i n b)) (ho : Ordered l)
    (hk : i + n + 1 = k) (a : Bool) (ha : (i, a) ≠ apex) :
    l = rows i n a ∨ base n + gap ≤ C k (sectionWalk k i a l) := by
  induction n generalizing i a b l with
  | zero =>
    simp [rows] at hp
    exact Or.inl hp
  | succ n ih =>
    obtain ⟨c, r, rfl, hr, hor⟩ := peel hp ho
    have hi : i + 1 < k := by omega
    have ht := ih hr hor (by omega) (!c) (by simp [apex])
    rw [cost_step, enter hi ha, between hi]
    have hbase : base (n + 1) = base n + 12 := by simp [base]; ring
    rw [hbase]
    rcases ht with rfl | ht
    · by_cases he : a = c
      · subst c
        left
        rw [rows]
      · right
        rw [zig_cost_aux n (i + 1) (!c) (!c) (by omega) (by simp [apex])]
        simp [he]
        linarith
    · right
      split <;> linarith [gap_bounds.1]

lemma zig_cost (hk : 2 ≤ k) (b : Bool) :
    C k (zig k b) = C k (outside k) + (base (k - 1) + if b then 0 else gap) := by
  rw [zig, frame_eq, C_add, zig_cost_aux _ _ _ _ (by omega) (by simp [apex])]
  cases b <;> simp [show k - 1 ≠ 0 by omega]

lemma cost_diff (hk : 2 ≤ k) : C k (zig k false) = C k (zig k true) + gap := by
  rw [zig_cost hk, zig_cost hk]
  simp [add_assoc]

lemma ordered_bound (hk : 2 ≤ k) (hp : l.Perm (rows 0 (k - 1) true)) (ho : Ordered l) :
    frame k l = zig k true ∨ C k (zig k false) ≤ C k (frame k l) := by
  rcases bound_sorted hp ho (by omega : 0 + (k - 1) + 1 = k) true (by simp [apex]) with rfl | hb
  · exact Or.inl rfl
  · right
    rw [zig_cost hk, frame_eq, C_add]
    exact add_le_add le_rfl hb

lemma classify {t : T} (hk : 2 ≤ k) (ht : t ∈ cityTours apex (cities k))
    (hs : ∀ u ∈ cityTours apex (cities k), (t - u).card ≤ 2 → C k t ≤ C k u + 2) :
    (t - zig k true).card ≤ k ∧ (t = zig k true ∨ C k (zig k false) ≤ C k t) := by
  obtain ⟨l, hp, rfl⟩ := mem_cityTours.mp ht
  have hm : Mild k apex l := fun r hr => hs _ (mem_cityTours.mpr ⟨r, hr.trans hp, rfl⟩)
  obtain ⟨m, hp', ho, e⟩ := straighten hk hp hm
  rw [e]
  exact ⟨close hk hp' ho, ordered_bound hk hp' ho⟩

lemma unique_if_local (hk : 2 ≤ k) {t : T} (ht : cityLocalOpt k k t) : t = zig k true := by
  obtain ⟨hd, hc⟩ := classify hk ht.1 (fun u hu h =>
    (ht.2 u hu (h.trans hk)).trans (le_add_of_nonneg_right (by norm_num)))
  rcases hc with h | h
  · exact h
  · have he : C k t ≤ C k (zig k true) := ht.2 _ (zig_mem k true) hd
    linarith [gap_bounds.1, cost_diff hk]

lemma optimum (hk : 2 ≤ k) (t : T) (ht : t ∈ cityTours apex (cities k)) :
    C k (zig k true) ≤ C k t := by
  obtain ⟨m, hm, hmin⟩ := cityMinimum k
  have e : m = zig k true := unique_if_local hk ⟨hm, fun u hu _ => hmin u hu⟩
  rw [← e]
  exact hmin t ht

lemma local_best (hk : 2 ≤ k) (h : ℕ) : cityLocalOpt k h (zig k true) :=
  ⟨zig_mem _ _, fun t ht _ => optimum hk t ht⟩

lemma local_second (hk : 2 ≤ k) (h : ℕ) (hh : h < k) : cityLocalOpt k h (zig k false) := by
  refine ⟨zig_mem _ _, ?_⟩
  intro u hu hd
  change C k (zig k false) ≤ C k u
  by_contra! hlt
  have hs : ∀ v ∈ cityTours apex (cities k), (u - v).card ≤ 2 → C k u ≤ C k v + 2 := by
    intro v hv _
    linarith [optimum hk v hv, cost_diff hk, gap_bounds.2]
  rcases (classify hk hu hs).2 with rfl | h'
  · rw [exact_change hk] at hd
    omega
  · exact hlt.not_ge h'

lemma city_unique_k (hk : 2 ≤ k) : ∃! t, cityLocalOpt k k t :=
  ⟨zig k true, local_best hk k, fun _ => unique_if_local hk⟩

lemma city_not_unique_lt (hk : 2 ≤ k) (h : ℕ) (hh : h < k) : ¬ ∃! t, cityLocalOpt k h t := by
  intro he
  have e := he.unique (local_second hk h hh) (local_best hk h)
  have eq := congrArg (C k) e
  linarith [cost_diff hk, gap_bounds.1]

/-! Connecting genRun / genStep to Grid.cities -/

def genCols (i : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => []
  | r + 1 => genCols (i + 1) r ++ [(10 * (i : ℤ), -1), (10 * (i : ℤ), 1)]

lemma genStep_two_loop (k i r : ℕ) (acc : List (ℤ × ℤ)) (hr : i + r ≤ k) :
    genStep^[2 * r] ⟨k, i, 10 * (i : ℤ), 2, acc⟩ =
      ⟨k, i + r, 10 * ((i + r : ℕ) : ℤ), 2, genCols i r ++ acc⟩ := by
  induction r generalizing i acc with
  | zero => simp [genCols]
  | succ r ih =>
    have hstep : genStep^[2 * (r + 1)] ⟨k, i, 10 * (i : ℤ), 2, acc⟩ =
        genStep^[2 * r] (genStep (genStep ⟨k, i, 10 * (i : ℤ), 2, acc⟩)) := by
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, Function.iterate_add_apply]
      rfl
    rw [hstep]
    have hilt : i < k := by omega
    have h2 : genStep (genStep ⟨k, i, 10 * (i : ℤ), 2, acc⟩) =
        ⟨k, i + 1, 10 * ((i + 1 : ℕ) : ℤ), 2,
          (10 * (i : ℤ), -1) :: (10 * (i : ℤ), 1) :: acc⟩ := by
      simp only [genStep, hilt, ↓reduceIte]
      push_cast
      ring_nf
    rw [h2, ih (i + 1) _ (by omega)]
    simp only [genCols, List.append_assoc, List.cons_append, List.nil_append]
    congr 1 <;> omega

lemma genRun_eq (hk : 2 ≤ k) :
    genRun k = ⟨k, k, 10 * (k : ℤ), 4,
      (10 * (k : ℤ), 0) :: (genCols 1 (k - 1) ++ [(0, 1), (0, 100 * (k : ℤ) ^ 2 + 10)])⟩ := by
  unfold genRun
  have hsplit : 2 * k + 1 = 1 + (2 * (k - 1) + 2) := by omega
  rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply]
  have hinit2 : genStep^[2] (genInit k) =
      ⟨k, 1, 10 * ((1 : ℕ) : ℤ), 2, [(0, 1), (0, 100 * (k : ℤ) ^ 2 + 10)]⟩ := by
    simp [genInit, genStep]
  rw [hinit2, genStep_two_loop k 1 (k - 1) _ (by omega)]
  have h1k : 1 + (k - 1) = k := by omega
  rw [h1k]
  simp [genStep]

lemma genCols_perm_rows (i r : ℕ) (b : Bool) (h : i + r < k) :
    (genCols (i + 1) r).Perm ((rows i r b).map (grid k)) := by
  induction r generalizing i b with
  | zero => simp [genCols, rows]
  | succ r ih =>
    rw [genCols, rows, List.map_cons, List.map_cons]
    have h1 : grid k (i + 1, b) = (10 * ((i + 1 : ℕ) : ℤ), if b then 1 else -1) := by
      simp [grid, apex, show i + 1 ≠ k by omega]
    have h2 : grid k (i + 1, !b) = (10 * ((i + 1 : ℕ) : ℤ), if !b then 1 else -1) := by
      simp [grid, apex, show i + 1 ≠ k by omega]
    rw [h1, h2]
    have hpair : [(10 * ((i + 1 : ℕ) : ℤ), (-1 : ℤ)), (10 * ((i + 1 : ℕ) : ℤ), 1)].Perm
        [(10 * ((i + 1 : ℕ) : ℤ), if b then 1 else -1),
         (10 * ((i + 1 : ℕ) : ℤ), if !b then 1 else -1)] := by
      cases b <;> simp [List.Perm.swap]
    exact (List.perm_append_comm.trans (hpair.append (ih (i + 1) (!b) (by omega))))

lemma genRun_pts_perm_grid (hk : 2 ≤ k) :
    (genRun k).pts.Perm ((apex :: cities k).map (grid k)) := by
  rw [genRun_eq hk]
  dsimp only
  simp only [cities, List.map_cons, List.map_append, List.map_singleton]
  have hap : grid k apex = (0, 100 * (k : ℤ) ^ 2 + 10) := by
    simp [grid, apex, height]
  have hle : grid k leftEnd = (0, 1) := by
    simp [grid, leftEnd, apex, show 0 ≠ k by omega]
  have hre : grid k (rightEnd k) = (10 * (k : ℤ), 0) := by
    simp [grid, rightEnd, apex, show k ≠ 0 by omega]
  rw [hap, hle, hre]
  have hcols := genCols_perm_rows (k := k) 0 (k - 1) true (by omega)
  have h1 : ((10 * (k : ℤ), (0 : ℤ)) ::
      (genCols 1 (k - 1) ++ [(0, 1), (0, 100 * (k : ℤ) ^ 2 + 10)])).Perm
      ((0, 100 * (k : ℤ) ^ 2 + 10) :: (0, 1) ::
        (genCols 1 (k - 1) ++ [(10 * (k : ℤ), 0)])) := by
    have p1 : (genCols 1 (k - 1) ++ [(0, 1), (0, 100 * (k : ℤ) ^ 2 + 10)]).Perm
        ((0, 100 * (k : ℤ) ^ 2 + 10) :: (0, 1) :: genCols 1 (k - 1)) := by
      refine List.perm_append_comm.trans ?_
      exact List.Perm.swap _ _ _
    have p2 := p1.cons (10 * (k : ℤ), (0 : ℤ))
    refine p2.trans ?_
    have p3 : ((10 * (k : ℤ), (0 : ℤ)) :: (0, 100 * (k : ℤ) ^ 2 + 10) :: (0, 1) ::
        genCols 1 (k - 1)).Perm
        ((0, 100 * (k : ℤ) ^ 2 + 10) :: (0, 1) :: (10 * (k : ℤ), (0 : ℤ)) :: genCols 1 (k - 1)) := by
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    exact p3.trans ((List.perm_append_comm (l₁ := [(10 * (k : ℤ), 0)])).cons _ |>.cons _)
  exact h1.trans ((hcols.append_right _).cons _ |>.cons _)

lemma grid_injOn (hk : 2 ≤ k) : Set.InjOn (grid k) {v | v ∈ apex :: cities k} := by
  have ha (v : City) (hv : v ∈ cities k) : grid k apex ≠ grid k v := by
    intro h
    have h2 := congrArg Prod.snd h
    have hv' := in_cities hk hv
    have hv2 : (grid k v).2 = if v.1 = k then 0 else if v.2 then 1 else -1 := by
      simp [grid, hv'.1]
    have hH : (10 : ℤ) ≤ (height k : ℤ) := by
      simp only [height, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      nlinarith [sq_nonneg (k : ℤ)]
    rw [hv2] at h2
    simp only [grid, apex, ↓reduceIte] at h2
    split_ifs at h2 <;> omega
  intro u hu v hv huv
  change u ∈ apex :: cities k at hu
  change v ∈ apex :: cities k at hv
  rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with rfl | hv
  · rfl
  · exact (ha v hv huv).elim
  · exact (ha u hu huv.symm).elim
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  simp only [grid] at h1
  have eq : u.1 = v.1 := by omega
  have U := in_cities hk hu
  have V := in_cities hk hv
  apply Prod.ext eq
  by_cases e : v.1 = k
  · rw [U.2.2 (eq.trans e), V.2.2 e]
  simp only [grid, if_neg U.1, if_neg V.1, eq, if_neg e] at h2
  cases hu2 : u.2 <;> cases hv2 : v.2 <;> simp_all

lemma genRun_props (hk : 2 ≤ k) :
    (genRun k).stage = 4 ∧
    (genRun k).pts.length = 2 * k + 1 ∧
    (genRun k).pts.Nodup ∧
    (∀ q ∈ (genRun k).pts, q.1.natAbs ≤ 10 * k ∧ q.2.natAbs ≤ 100 * k ^ 2 + 10) ∧
    Function.Injective (genPoint k) := by
  have hp := genRun_pts_perm_grid hk
  have hlen : (genRun k).pts.length = 2 * k + 1 := by
    rw [hp.length_eq, List.length_map]
    simp [cities, rows_length]
    omega
  have hnd_grid : ((apex :: cities k).map (grid k)).Nodup :=
    (nodup hk).map_on (fun a ha b hb hab => grid_injOn hk ha hb hab)
  have hnd : (genRun k).pts.Nodup := hp.nodup_iff.mpr hnd_grid
  refine ⟨by rw [genRun_eq hk], hlen, hnd, ?_, ?_⟩
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hq)
    have h1 : v.1 ≤ k := by
      rcases List.mem_cons.mp hv with rfl | hm
      · simp [apex]
      · exact (in_cities hk hm).2.1
    constructor
    · simp only [grid, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ h1
    · simp only [grid, height]
      split
      · exact le_of_eq (Int.natAbs_natCast _)
      · split_ifs <;> norm_num
  · intro i j hij
    have h1 : ((genRun k).pts.get i).1 = ((genRun k).pts.get j).1 := by
      have hf := congrArg Prod.fst hij
      dsimp only [genPoint] at hf
      exact_mod_cast hf
    have h2 : ((genRun k).pts.get i).2 = ((genRun k).pts.get j).2 := by
      have hs := congrArg Prod.snd hij
      dsimp only [genPoint] at hs
      exact_mod_cast hs
    have hq : (genRun k).pts.get i = (genRun k).pts.get j := Prod.ext h1 h2
    exact (List.nodup_iff_injective_get.mp hnd) hq

lemma genRun_not_convex (hk : 2 ≤ k) : ¬ InConvexPosition (Set.range (genPoint k)) := by
  intro hconv
  have hp := genRun_pts_perm_grid hk
  have mem_range (q : ℤ × ℤ) (hq : q ∈ (genRun k).pts) :
      ((q.1 : ℝ), (q.2 : ℝ)) ∈ Set.range (genPoint k) := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
    exact ⟨i, by unfold genPoint; rw [hi]⟩
  have hmem_city (v : City) (hv : v ∈ apex :: cities k) :
      position k v ∈ Set.range (genPoint k) :=
    mem_range (grid k v) (hp.mem_iff.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hm1 : (1, true) ∈ rows 0 (k - 1) true := by
    rw [show k - 1 = (k - 2) + 1 by omega, rows]
    simp
  have hw_mem : position k (1, true) ∈ Set.range (genPoint k) :=
    hmem_city (1, true) (by simp [cities, hm1])
  have hl_mem : position k leftEnd ∈ Set.range (genPoint k) :=
    hmem_city leftEnd (by simp [cities])
  have hr_mem : position k (rightEnd k) ∈ Set.range (genPoint k) :=
    hmem_city (rightEnd k) (by simp [cities])
  have ha_mem : position k apex ∈ Set.range (genPoint k) :=
    hmem_city apex (by simp)
  have pl : position k leftEnd = (0, 1) := by
    simp [leftEnd, position, grid, apex, show 0 ≠ k by omega]
  have pr : position k (rightEnd k) = (10 * (k : ℝ), 0) := by
    simp [rightEnd, position, grid, apex, show k ≠ 0 by omega]
  have pw : position k (1, true) = (10, 1) := by
    simp [position, grid, apex, show 1 ≠ k by omega]
  have pa : position k apex = (0, (height k : ℝ)) := apex_pos k
  set S := Set.range (genPoint k)
  set wPt : Point := (10, 1)
  have hwS : wPt ∈ S := pw ▸ hw_mem
  have hlS : ((0 : ℝ), (1 : ℝ)) ∈ S \ {wPt} := by
    refine ⟨pl ▸ hl_mem, ?_⟩
    simp [wPt]
  have hrS : (10 * (k : ℝ), (0 : ℝ)) ∈ S \ {wPt} := by
    refine ⟨pr ▸ hr_mem, ?_⟩
    simp [wPt]
  have haS : ((0 : ℝ), (height k : ℝ)) ∈ S \ {wPt} := by
    refine ⟨pa ▸ ha_mem, ?_⟩
    simp [wPt]
  have hsub := subset_convexHull ℝ (S \ {wPt})
  have hc := convex_convexHull ℝ (S \ {wPt})
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have H := magnitude k
  have hHp : (0 : ℝ) < (height k : ℝ) - 1 := by linarith
  let q : ℝ := 1 / (k : ℝ)
  let r : ℝ := q / ((height k : ℝ) - 1)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 / 2 := by unfold q; rw [div_le_iff₀ k0]; linarith
  have hr : 0 < r := div_pos hq hHp
  have hr' : r < q := by unfold r; rw [div_lt_iff₀ hHp]; nlinarith
  let a : ℝ := 1 - q - r
  have ha_pos : 0 < a := by unfold a; linarith
  have haq_pos : 0 < a + q := by linarith
  let mid : Point := (a / (a + q)) • ((0 : ℝ), (1 : ℝ)) + (q / (a + q)) • (10 * (k : ℝ), (0 : ℝ))
  have hmid : mid ∈ convexHull ℝ (S \ {wPt}) := by
    apply hc (hsub hlS) (hsub hrS)
    · positivity
    · positivity
    · field_simp
  have hw_comb : wPt = (a + q) • mid + r • ((0 : ℝ), (height k : ℝ)) := by
    have eq1 : q * (k : ℝ) = 1 := div_mul_cancel₀ _ k0.ne'
    have eq2 : r * ((height k : ℝ) - 1) = q := div_mul_cancel₀ _ hHp.ne'
    have haq_ne : a + q ≠ 0 := haq_pos.ne'
    apply Prod.ext
    · simp only [wPt, mid, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp [haq_ne]
      nlinarith
    · simp only [wPt, mid, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp [haq_ne]
      nlinarith [show a + q + r = 1 by unfold a; ring]
  have haqr : (a + q) + r = 1 := by dsimp only [a]; ring
  have hw_in : wPt ∈ convexHull ℝ (S \ {wPt}) := by
    have hcomb_mem : (a + q) • mid + r • ((0 : ℝ), (height k : ℝ)) ∈ convexHull ℝ (S \ {wPt}) :=
      hc hmid (hsub haS) (by linarith) (by linarith) haqr
    rwa [← hw_comb] at hcomb_mem
  exact hconv wPt hwS hw_in

/-! Bridging Fin (genRun k).pts.length to City tours -/

def fromGrid (k : ℕ) (q : ℤ × ℤ) : City :=
  if q.2 = (height k : ℤ) then apex
  else if q.2 = 0 then rightEnd k
  else ((q.1 / 10).toNat, decide (q.2 = 1))

lemma fromGrid_grid (hk : 2 ≤ k) {v : City} (hv : v ∈ apex :: cities k) :
    fromGrid k (grid k v) = v := by
  rcases List.mem_cons.mp hv with rfl | hv
  · simp [fromGrid, grid, apex]
  · have hrow := in_cities hk hv
    have hH : 10 ≤ (height k : ℤ) := by
      simp only [height, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      nlinarith [sq_nonneg (k : ℤ)]
    simp only [grid, if_neg hrow.1, fromGrid]
    by_cases hvk : v.1 = k
    · rw [if_pos hvk]
      have h0 : (0 : ℤ) ≠ (height k : ℤ) := by omega
      simp [h0, rightEnd, Prod.ext_iff, hvk, hrow.2.2 hvk]
    · rw [if_neg hvk]
      cases hv2 : v.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (-1 : ℤ) ≠ (height k : ℤ) := by omega
        have h2 : (-1 : ℤ) ≠ 0 := by omega
        have h3 : (-1 : ℤ) ≠ 1 := by omega
        simp only [if_neg h1, if_neg h2, decide_eq_false h3]
        apply Prod.ext
        · have : (10 * (v.1 : ℤ)) / 10 = (v.1 : ℤ) := by omega
          simp [this]
        · exact hv2.symm
      · simp only [↓reduceIte]
        have h1 : (1 : ℤ) ≠ (height k : ℤ) := by omega
        have h2 : (1 : ℤ) ≠ 0 := by omega
        simp only [if_neg h1, if_neg h2, decide_true]
        apply Prod.ext
        · have : (10 * (v.1 : ℤ)) / 10 = (v.1 : ℤ) := by omega
          simp [this]
        · exact hv2.symm

lemma cityTour_perm_iff (t : T) :
    t ∈ cityTours apex (cities k) ↔
      ∃ l : List City, l.Perm (apex :: cities k) ∧ cycleTour l = t := by
  rw [mem_cityTours]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨apex :: l, hl.cons apex, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have ha : apex ∈ l := hl.mem_iff.mpr (by simp)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    refine ⟨l₂ ++ l₁, ?_, ?_⟩
    · have hp : (apex :: (l₂ ++ l₁)).Perm (apex :: cities k) := by
        have h1 : (l₁ ++ apex :: l₂).Perm (apex :: (l₂ ++ l₁)) := by
          simpa using List.perm_append_comm (l₁ := l₁) (l₂ := apex :: l₂)
        exact h1.symm.trans hl
      exact hp.cons_inv
    · rw [cycleTour_append_comm]
      rfl

lemma multiset_map_sub_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s t : Multiset α) :
    (s - t).map f = s.map f - t.map f := by
  ext y
  rw [Multiset.count_sub]
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Multiset.count_map_eq_count' _ _ hf, Multiset.count_map_eq_count' _ _ hf,
      Multiset.count_map_eq_count' _ _ hf, Multiset.count_sub]
  · push Not at hy
    have h0 : ∀ m : Multiset α, Multiset.count y (m.map f) = 0 := fun m =>
      Multiset.count_eq_zero.mpr (by simp [hy])
    rw [h0, h0, h0]

lemma genPoint_kOpt_iff (hk : 2 ≤ k) (h : ℕ) :
    (∃! t, IsKOptimal (euclidWeight (genPoint k)) h t) ↔ ∃! t, cityLocalOpt k h t := by
  let n := (genRun k).pts.length
  let f : Fin n → City := fun i => fromGrid k ((genRun k).pts.get i)
  have hperm_grid := genRun_pts_perm_grid hk
  have hfg : ∀ i : Fin n, grid k (f i) = (genRun k).pts.get i := by
    intro i
    have hmem : (genRun k).pts.get i ∈ (apex :: cities k).map (grid k) :=
      hperm_grid.mem_iff.mp (List.get_mem _ _)
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
    dsimp only [f]
    rw [← heq, fromGrid_grid hk hv]
  have hpos : ∀ i : Fin n, position k (f i) = genPoint k i := by
    intro i
    simp [position, genPoint, hfg i]
  have hfinj : Function.Injective f := by
    intro i j hij
    apply (genRun_props hk).2.2.2.2
    rw [← hpos i, ← hpos j, hij]
  have hmap_perm : ((List.finRange n).map f).Perm (apex :: cities k) := by
    have h1 : (List.finRange n).map f = (genRun k).pts.map (fromGrid k) := by
      apply List.ext_getElem
      · simp [n]
      · intro i hi1 hi2
        simp [f]
    rw [h1]
    have h2 : ((apex :: cities k).map (grid k)).map (fromGrid k) = apex :: cities k := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (apex :: cities k)]
      apply List.map_congr_left
      intro v hv
      exact fromGrid_grid hk hv
    rw [← h2]
    exact hperm_grid.map (fromGrid k)
  let Φ : Tour n → T := fun t => t.map (Sym2.map f)
  have hΦ_inj : Function.Injective Φ :=
    Multiset.map_injective (Sym2.map.injective hfinj)
  have hΦ_mem : ∀ t : Tour n, t ∈ tours n → Φ t ∈ cityTours apex (cities k) := by
    intro t ht
    obtain ⟨l, hl, rfl⟩ := mem_tours.mp ht
    rw [cityTour_perm_iff]
    exact ⟨l.map f, (hl.map f).trans hmap_perm, (cycleTour_map f l).symm⟩
  have hΦ_surj : ∀ t' ∈ cityTours apex (cities k), ∃ t ∈ tours n, Φ t = t' := by
    intro t' ht'
    obtain ⟨l', hl', rfl⟩ := (cityTour_perm_iff t').mp ht'
    have hmem_l' : ∀ c ∈ l', c ∈ (List.finRange n).map f := fun c hc =>
      hmap_perm.symm.mem_iff.mp (hl'.mem_iff.mp hc)
    have hpre : ∀ l' : List City, (∀ c ∈ l', c ∈ (List.finRange n).map f) →
        ∃ l : List (Fin n), l.map f = l' := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons c cs ih =>
        intro hcs
        obtain ⟨i, _, hi⟩ := List.mem_map.mp (hcs c (by simp))
        obtain ⟨ls, hls⟩ := ih (fun x hx => hcs x (by simp [hx]))
        exact ⟨i :: ls, by simp [hi, hls]⟩
    obtain ⟨l, hl⟩ := hpre l' hmem_l'
    have hl_perm : l.Perm (List.finRange n) := by
      have hm : (l.map f).Perm ((List.finRange n).map f) := by
        rw [hl]
        exact hl'.trans hmap_perm.symm
      exact Multiset.coe_eq_coe.mp (Multiset.map_injective hfinj (by simpa using Multiset.coe_eq_coe.mpr hm))
    refine ⟨cycleTour l, mem_tours.mpr ⟨l, hl_perm, rfl⟩, ?_⟩
    simp [Φ, cycleTour_map, hl]
  have hΦ_cost : ∀ t : Tour n, cityCost k (Φ t) = tourCost (euclidWeight (genPoint k)) t := by
    intro t
    unfold cityCost tourCost Φ
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro e _
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp [euclidWeight, hpos]
  have hΦ_sub : ∀ s t : Tour n, (Φ s - Φ t).card = (s - t).card := by
    intro s t
    change (s.map (Sym2.map f) - t.map (Sym2.map f)).card = (s - t).card
    rw [← multiset_map_sub_of_inj (Sym2.map.injective hfinj), Multiset.card_map]
  have hΦ_opt : ∀ t : Tour n,
      IsKOptimal (euclidWeight (genPoint k)) h t ↔ cityLocalOpt k h (Φ t) := by
    intro t
    constructor
    · rintro ⟨ht, hopt⟩
      refine ⟨hΦ_mem t ht, fun u' hu' hd => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hΦ_surj u' hu'
      rw [hΦ_sub] at hd
      rw [hΦ_cost, hΦ_cost]
      exact hopt u hu hd
    · rintro ⟨ht', hopt⟩
      obtain ⟨t0, ht0, hEq⟩ := hΦ_surj (Φ t) ht'
      have ht : t ∈ tours n := hΦ_inj hEq ▸ ht0
      refine ⟨ht, fun u hu hd => ?_⟩
      rw [← hΦ_cost t, ← hΦ_cost u]
      exact hopt (Φ u) (hΦ_mem u hu) (by rw [hΦ_sub]; exact hd)
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨Φ t, (hΦ_opt t).mp ht, fun t' ht' => ?_⟩
    obtain ⟨u, _, rfl⟩ := hΦ_surj t' ht'.1
    rw [hu u ((hΦ_opt u).mpr ht')]
  · rintro ⟨t', ht', hu⟩
    obtain ⟨t, _, rfl⟩ := hΦ_surj t' ht'.1
    refine ⟨t, (hΦ_opt t).mpr ht', fun u hu' => ?_⟩
    exact hΦ_inj (hu (Φ u) ((hΦ_opt u).mp hu'))

lemma part1_main (k : ℕ) (hk : 2 ≤ k) :
    (genRun k).stage = 4 ∧
    (genRun k).pts.length = 2 * k + 1 ∧
    (genRun k).pts.Nodup ∧
    (∀ q ∈ (genRun k).pts, q.1.natAbs ≤ 10 * k ∧ q.2.natAbs ≤ 100 * k ^ 2 + 10) ∧
    Function.Injective (genPoint k) ∧
    ¬ InConvexPosition (Set.range (genPoint k)) ∧
    (∃! t, IsKOptimal (euclidWeight (genPoint k)) k t) ∧
    (∀ h < k, ¬ ∃! t, IsKOptimal (euclidWeight (genPoint k)) h t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := genRun_props hk
  refine ⟨h1, h2, h3, h4, h5, genRun_not_convex hk, ?_, ?_⟩
  · exact (genPoint_kOpt_iff hk k).mpr (city_unique_k hk)
  · intro h hh
    exact mt (genPoint_kOpt_iff hk h).mp (city_not_unique_lt hk h hh)

end Grid

end OMA.P_mo_231671_c3

namespace OMA.P_mo_231671_c3

open OMA.S_mo_231671_c3

/-! ### Section 3A: Combinatorial helper correctness and step bounds -/

section Helpers

lemma concatMapTimed_val {α β : Type*} (f : α → Timed (List β)) (xs : List α) :
    (concatMapTimed f xs).val = xs.flatMap (fun x => (f x).val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [concatMapTimed, ih]

lemma concatMapTimed_steps_eq {α β : Type*} (f : α → Timed (List β)) (xs : List α) :
    (concatMapTimed f xs).steps =
      1 + (xs.map (fun x => (f x).steps + (f x).val.length + 1)).sum := by
  induction xs with
  | nil => simp [concatMapTimed]
  | cons x xs ih =>
    simp only [concatMapTimed, ih, List.map_cons, List.sum_cons]
    omega

lemma concatMapTimed_steps_le {α β : Type*} (f : α → Timed (List β)) (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (f x).steps + (f x).val.length + 1 ≤ B) :
    (concatMapTimed f xs).steps ≤ xs.length * B + 1 := by
  induction xs with
  | nil => simp [concatMapTimed]
  | cons x xs ih =>
    have h1 := hB x (by simp)
    have h2 := ih (fun y hy => hB y (by simp [hy]))
    simp only [concatMapTimed, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

lemma insertEverywhere_length {α : Type*} (x : α) (ys : List α) :
    (insertEverywhere x ys).val.length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [insertEverywhere, ih]

lemma insertEverywhere_mem_iff {α : Type*} (x : α) (ys p : List α) :
    p ∈ (insertEverywhere x ys).val ↔ ∃ l₁ l₂, ys = l₁ ++ l₂ ∧ p = l₁ ++ x :: l₂ := by
  induction ys generalizing p with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, rfl⟩
      have h1' : l₁ = [] ∧ l₂ = [] := by
        simpa using h1.symm
      rw [h1'.1, h1'.2]
      rfl
  | cons y ys ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · obtain ⟨l₁, l₂, rfl, rfl⟩ := (ih q).mp hq
        exact ⟨y :: l₁, l₂, rfl, rfl⟩
    · rintro ⟨l₁, l₂, h1, rfl⟩
      cases l₁ with
      | nil =>
        left
        simp only [List.nil_append] at h1 ⊢
        rw [← h1]
      | cons z zs =>
        right
        simp only [List.cons_append, List.cons.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨zs ++ x :: l₂, (ih _).mpr ⟨zs, l₂, rfl, rfl⟩, rfl⟩

lemma insertEverywhere_steps {α : Type*} (x : α) (ys : List α) :
    (insertEverywhere x ys).steps ≤ (ys.length + 1) ^ 2 := by
  induction ys with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    simp only [insertEverywhere, insertEverywhere_length, List.length_cons]
    nlinarith

lemma insertEverywhere_nodup {α : Type*} {x : α} {ys : List α} (hx : x ∉ ys) :
    (insertEverywhere x ys).val.Nodup := by
  induction ys with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hx' : x ∉ ys := fun h => hx (by simp [h])
    rw [insertEverywhere, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
      exact hxy (List.cons.inj hq).1.symm
    · exact (ih hx').map (fun a b h => (List.cons.inj h).2)

lemma genPerms_mem_iff {α : Type*} (xs p : List α) :
    p ∈ (genPerms xs).val ↔ p.Perm xs := by
  induction xs generalizing p with
  | nil =>
    simp [genPerms]
  | cons x xs ih =>
    simp only [genPerms, concatMapTimed_val, List.mem_flatMap, ih, insertEverywhere_mem_iff]
    constructor
    · rintro ⟨q, hq, l₁, l₂, rfl, rfl⟩
      exact (List.perm_middle).trans (hq.cons x)
    · intro hp
      have hx : x ∈ p := hp.mem_iff.mpr (by simp)
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
      refine ⟨l₁ ++ l₂, ?_, l₁, l₂, rfl, rfl⟩
      exact (List.perm_middle.symm.trans hp).cons_inv

lemma genPerms_length {α : Type*} (xs : List α) :
    (genPerms xs).val.length = xs.length.factorial := by
  induction xs with
  | nil => simp [genPerms]
  | cons x xs ih =>
    simp only [genPerms, concatMapTimed_val, List.length_flatMap, List.length_cons,
      Nat.factorial_succ]
    have hlen : (genPerms xs).val.map (fun q => (insertEverywhere x q).val.length) =
        List.replicate (genPerms xs).val.length (xs.length + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate, insertEverywhere_length]
        have hq : (genPerms xs).val[i]'(by simp at hi1; exact hi1) ∈ (genPerms xs).val :=
          List.getElem_mem _
        rw [((genPerms_mem_iff xs _).mp hq).length_eq]
    rw [hlen, List.sum_replicate, smul_eq_mul, ih, mul_comm]

lemma genPerms_nodup {α : Type*} {xs : List α} (hnd : xs.Nodup) :
    (genPerms xs).val.Nodup := by
  induction xs with
  | nil => simp [genPerms]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [genPerms, concatMapTimed_val]
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · have hperm := (genPerms_mem_iff xs q).mp hq
      exact insertEverywhere_nodup (fun hx => hnd.1 (hperm.mem_iff.mp hx))
    · refine List.Pairwise.imp_of_mem ?_ (ih hnd.2)
      intro q₁ q₂ hq₁ hq₂ hne
      intro p hp₁ hp₂
      obtain ⟨a₁, b₁, rfl, hp1⟩ := (insertEverywhere_mem_iff x q₁ p).mp hp₁
      obtain ⟨a₂, b₂, rfl, hp2⟩ := (insertEverywhere_mem_iff x q₂ p).mp hp₂
      have hx1 : x ∉ a₁ ++ b₁ := fun h =>
        hnd.1 (((genPerms_mem_iff xs _).mp hq₁).mem_iff.mp h)
      have hx2 : x ∉ a₂ ++ b₂ := fun h =>
        hnd.1 (((genPerms_mem_iff xs _).mp hq₂).mem_iff.mp h)
      have heq : a₁ ++ x :: b₁ = a₂ ++ x :: b₂ := hp1.symm.trans hp2
      have hlen : a₁.length = a₂.length := by
        by_contra hne_len
        rcases lt_or_gt_of_ne hne_len with hlt | hgt
        · have hx_in : x ∈ a₂ := by
            have hget := congrArg (fun l => l[a₁.length]?) heq
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
            rw [List.getElem?_append_left hlt] at hget
            exact List.mem_of_getElem? hget.symm
          exact hx2 (List.mem_append_left _ hx_in)
        · have hx_in : x ∈ a₁ := by
            have hget := congrArg (fun l => l[a₂.length]?) heq
            rw [List.getElem?_append_left hgt] at hget
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
            exact List.mem_of_getElem? hget
          exact hx1 (List.mem_append_left _ hx_in)
      have hab := List.append_inj heq hlen
      exact hne (by rw [hab.1, (List.cons.inj hab.2).2])

lemma genPerms_steps {α : Type*} (xs : List α) :
    (genPerms xs).steps ≤ 4 * (xs.length + 2).factorial := by
  induction xs with
  | nil => simp [genPerms]
  | cons x xs ih =>
    set m := xs.length
    have hcm := concatMapTimed_steps_le (insertEverywhere x) (genPerms xs).val ((m + 2) ^ 2) (by
      intro q hq
      have hql : q.length = m := ((genPerms_mem_iff xs q).mp hq).length_eq
      have hs := insertEverywhere_steps x q
      rw [hql] at hs
      rw [insertEverywhere_length, hql]
      nlinarith)
    rw [genPerms_length] at hcm
    simp only [genPerms, List.length_cons]
    have hfact1 : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have hfact2 : (m + 3).factorial = (m + 3) * (m + 2).factorial := Nat.factorial_succ (m + 2)
    have hsq : m.factorial * (m + 2) ^ 2 ≤ 2 * (m + 2).factorial := by
      rw [hfact1]
      have : (m + 2) ^ 2 ≤ 2 * ((m + 2) * (m + 1)) := by nlinarith
      nlinarith [Nat.factorial_pos m]
    have hpos : 1 ≤ (m + 2).factorial := Nat.factorial_pos (m + 2)
    rw [hfact2]
    nlinarith

lemma genBools_mem_iff (m : ℕ) (bs : List Bool) :
    bs ∈ (genBools m).val ↔ bs.length = m := by
  induction m generalizing bs with
  | zero => simp [genBools]
  | succ m ih =>
    simp only [genBools, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> simp [hr]
    · intro h
      cases bs with
      | nil => simp at h
      | cons b r =>
        cases b
        · left; exact ⟨r, by simpa using h, rfl⟩
        · right; exact ⟨r, by simpa using h, rfl⟩

lemma genBools_length (m : ℕ) : (genBools m).val.length = 2 ^ m := by
  induction m with
  | zero => simp [genBools]
  | succ m ih =>
    simp only [genBools, List.length_append, List.length_map, ih, pow_succ]
    omega

lemma genBools_steps (m : ℕ) : (genBools m).steps ≤ 4 * 2 ^ (m + 1) := by
  induction m with
  | zero => simp [genBools]
  | succ m ih =>
    simp only [genBools, genBools_length, pow_succ] at ih ⊢
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

lemma sum_range_choose_sub (m j : ℕ) (h : j + 1 ≤ m) :
    ((List.range (m - j)).map (fun d => (m - 1 - d).choose j)).sum = m.choose (j + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hmj : m = j
    · subst hmj
      simp [Nat.choose_self]
    · have hlt : j + 1 ≤ m := by omega
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have h0 : m + 1 - 1 - 0 = m := by omega
      rw [h0]
      have hfun : (fun d => (m + 1 - 1 - (d + 1)).choose j) = (fun d => (m - 1 - d).choose j) := by
        funext d
        congr 1
        omega
      rw [show (fun d => (m + 1 - 1 - d).choose j) ∘ (· + 1) =
          (fun d => (m - 1 - d).choose j) from hfun, ih hlt, Nat.choose_succ_succ, add_comm]

lemma chooseSublists_mem_iff (s l j : ℕ) (c : List ℕ) :
    c ∈ (chooseSublists s l j).val ↔
      c.length = j ∧ c.Pairwise (· < ·) ∧ ∀ x ∈ c, s ≤ x ∧ x < l := by
  induction j generalizing s c with
  | zero =>
    simp only [chooseSublists, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ j ih =>
    unfold chooseSublists
    split_ifs with hlt
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hl, hpw, hbd⟩
      have hnd : c.Nodup := hpw.imp (fun {a b} h => ne_of_lt h)
      have hsub : c.toFinset ⊆ Finset.Ico s l := by
        intro x hx
        rw [List.mem_toFinset] at hx
        exact Finset.mem_Ico.mpr (hbd x hx)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, hl, Nat.card_Ico] at hcard
      omega
    · simp only [concatMapTimed_val, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨d, hd, r, hr, rfl⟩
        obtain ⟨hl, hpw, hbd⟩ := (ih (s + d + 1) r).mp hr
        refine ⟨by simp [hl], List.pairwise_cons.mpr ⟨fun y hy => by
          have := (hbd y hy).1; omega, hpw⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hbd x hx; omega
      · rintro ⟨hl, hpw, hbd⟩
        cases c with
        | nil => simp at hl
        | cons a r =>
          rw [List.pairwise_cons] at hpw
          have ha := hbd a (by simp)
          have hrlen : r.length = j := by simpa using hl
          have ha_hi : a - s < l - s - j := by
            have hnd : r.Nodup := hpw.2.imp (fun {u v} h => ne_of_lt h)
            have hsub : r.toFinset ⊆ Finset.Ico (a + 1) l := by
              intro x hx
              rw [List.mem_toFinset] at hx
              exact Finset.mem_Ico.mpr ⟨hpw.1 x hx, (hbd x (by simp [hx])).2⟩
            have hcard := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnd, hrlen, Nat.card_Ico] at hcard
            omega
          refine ⟨a - s, ha_hi, r, ?_, ?_⟩
          · rw [ih]
            refine ⟨hrlen, hpw.2, fun x hx => ?_⟩
            have := hbd x (by simp [hx])
            have := hpw.1 x hx
            omega
          · simp [show s + (a - s) = a by omega]

lemma chooseSublists_length (s l j : ℕ) :
    (chooseSublists s l j).val.length = (l - s).choose j := by
  induction j generalizing s with
  | zero => simp [chooseSublists]
  | succ j ih =>
    unfold chooseSublists
    split_ifs with hlt
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · simp only [concatMapTimed_val, List.length_flatMap, List.length_map, ih]
      have hfn : (fun d => (l - (s + d + 1)).choose j) =
          (fun d => ((l - s) - 1 - d).choose j) := by
        funext d; congr 1; omega
      have hmap : ((List.range (l - s - j)).map (fun d => (l - (s + d + 1)).choose j)) =
          ((List.range (l - s - j)).map (fun d => ((l - s) - 1 - d).choose j)) := by
        rw [hfn]
      change ((List.range (l - s - j)).map (fun d => (l - (s + d + 1)).choose j)).sum = _
      rw [hmap]
      exact sum_range_choose_sub (l - s) j (by omega)

lemma le_choose_of_lt (n k : ℕ) (h1 : 1 ≤ k) (h2 : k < n) : n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.choose_succ_succ]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hkn : k + 1 = n
        · have hsym : n.choose k = n.choose 1 := by
            rw [← Nat.choose_symm (by omega : 1 ≤ n)]
            congr 1; omega
          have hself : n.choose k.succ = 1 := by
            have : k.succ = n := hkn
            rw [this, Nat.choose_self]
          rw [hsym, Nat.choose_one_right, hself]
        · have hA := ih k (by omega) (by omega)
          have hB : 1 ≤ n.choose k.succ := Nat.choose_pos (by omega)
          omega

lemma chooseSublists_steps (s l j : ℕ) :
    (chooseSublists s l j).steps ≤
      if j ≤ l - s then 8 * (j + 1) * (l - s + 1).choose j else 1 := by
  induction j generalizing s with
  | zero =>
    simp [chooseSublists]
  | succ j ih =>
    unfold chooseSublists
    by_cases hlt : l - s < j + 1
    · rw [if_pos hlt, if_neg (by omega)]
    · rw [if_neg hlt, if_pos (by omega)]
      have hle : j + 1 ≤ l - s := by omega
      set m := l - s
      simp only [concatMapTimed_steps_eq, List.length_range]
      have hterm : ∀ d ∈ List.range (m - j),
          ((chooseSublists (s + d + 1) l j).steps + (chooseSublists (s + d + 1) l j).val.length + 1) +
            ((chooseSublists (s + d + 1) l j).val.map ((s + d) :: ·)).length + 1 ≤
          8 * (j + 1) * (m - d).choose j + 2 * (m - 1 - d).choose j + 2 := by
        intro d hd
        rw [List.mem_range] at hd
        have hih := ih (s + d + 1)
        have hlen := chooseSublists_length (s + d + 1) l j
        have hsub : l - (s + d + 1) = m - 1 - d := by omega
        have hsub1 : l - (s + d + 1) + 1 = m - d := by omega
        have hjle : j ≤ l - (s + d + 1) := by omega
        rw [if_pos hjle, hsub1] at hih
        rw [List.length_map, hlen, hsub]
        omega
      have hsum_le : ((List.range (m - j)).map (fun d =>
          ((chooseSublists (s + d + 1) l j).steps + (chooseSublists (s + d + 1) l j).val.length + 1) +
            ((chooseSublists (s + d + 1) l j).val.map ((s + d) :: ·)).length + 1)).sum ≤
          ((List.range (m - j)).map (fun d =>
            8 * (j + 1) * (m - d).choose j + 2 * (m - 1 - d).choose j + 2)).sum := by
        apply List.sum_le_sum
        intro d hd
        exact hterm d hd
      have hsplit_aux : ∀ ls : List ℕ, ((ls.map (fun d =>
            8 * (j + 1) * (m - d).choose j + 2 * (m - 1 - d).choose j + 2)).sum) =
          8 * (j + 1) * (ls.map (fun d => (m - d).choose j)).sum +
          2 * (ls.map (fun d => (m - 1 - d).choose j)).sum +
          2 * ls.length := by
        intro ls
        induction ls with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [iha]
          ring
      have hsplit := hsplit_aux (List.range (m - j))
      rw [List.length_range] at hsplit
      have hsum1 : ((List.range (m - j)).map (fun d => (m - d).choose j)).sum ≤
          (m + 1).choose (j + 1) := by
        have hfull := sum_range_choose_sub (m + 1) j (by omega)
        have hfn : (fun d => (m + 1 - 1 - d).choose j) = (fun d => (m - d).choose j) := by
          funext d; rfl
        rw [hfn] at hfull
        rw [← hfull]
        have hrange : List.range (m + 1 - j) = List.range (m - j) ++ [m - j] := by
          rw [show m + 1 - j = (m - j) + 1 by omega, List.range_succ]
        rw [hrange, List.map_append, List.sum_append]
        exact Nat.le_add_right _ _
      have hsum2 : ((List.range (m - j)).map (fun d => (m - 1 - d).choose j)).sum ≤
          (m + 1).choose (j + 1) := by
        rw [sum_range_choose_sub m j hle]
        exact Nat.choose_le_choose (j + 1) (Nat.le_succ m)
      have hcho_ge : m + 1 ≤ (m + 1).choose (j + 1) := le_choose_of_lt (m + 1) (j + 1) (by omega) (by omega)
      have h8mul : 8 * (j + 1) * ((List.range (m - j)).map (fun d => (m - d).choose j)).sum ≤
          8 * (j + 1) * (m + 1).choose (j + 1) := Nat.mul_le_mul_left _ hsum1
      have h8eq : 8 * (j + 1 + 1) * (m + 1).choose (j + 1) =
          8 * (j + 1) * (m + 1).choose (j + 1) + 8 * (m + 1).choose (j + 1) := by ring
      omega

lemma anyTimed_val {α : Type*} (p : α → Timed Bool) (xs : List α) :
    (anyTimed p xs).val = true ↔ ∃ x ∈ xs, (p x).val = true := by
  induction xs with
  | nil => simp [anyTimed]
  | cons x xs ih =>
    unfold anyTimed
    cases h : (p x).val
    · simp [ih, h]
    · simp [h]

lemma anyTimed_steps_le {α : Type*} (p : α → Timed Bool) (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (p x).steps ≤ B) :
    (anyTimed p xs).steps ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [anyTimed]
  | cons x xs ih =>
    unfold anyTimed
    have h1 := hB x (by simp)
    have h2 := ih (fun y hy => hB y (by simp [hy]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    split_ifs <;> dsimp only <;> omega

lemma anyTimed_steps_sum {α : Type*} (p : α → Timed Bool) (xs : List α) :
    (anyTimed p xs).steps ≤ 1 + (xs.map (fun x => (p x).steps + 1)).sum := by
  induction xs with
  | nil => simp [anyTimed]
  | cons x xs ih =>
    unfold anyTimed
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> dsimp only <;> omega

lemma hasUniqueTimed_val {α : Type*} (p : α → Timed Bool) (found : ℕ) (xs : List α) :
    (hasUniqueTimed p found xs).val = true ↔
      found + (xs.filter (fun x => (p x).val)).length = 1 := by
  induction xs generalizing found with
  | nil => simp [hasUniqueTimed]
  | cons x xs ih =>
    unfold hasUniqueTimed
    cases h : (p x).val
    · simp [List.filter_cons, h, ih]
    · simp only [↓reduceIte, List.filter_cons, h, List.length_cons]
      split_ifs with hf
      · subst hf
        rw [ih]
        omega
      · simp
        omega

lemma hasUniqueTimed_steps_le {α : Type*} (p : α → Timed Bool) (found : ℕ) (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (p x).steps ≤ B) :
    (hasUniqueTimed p found xs).steps ≤ xs.length * (B + 1) + 1 := by
  induction xs generalizing found with
  | nil => simp [hasUniqueTimed]
  | cons x xs ih =>
    unfold hasUniqueTimed
    have h1 := hB x (by simp)
    have h2 : ∀ f, (hasUniqueTimed p f xs).steps ≤ xs.length * (B + 1) + 1 := fun f =>
      ih f (fun y hy => hB y (by simp [hy]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    split_ifs <;> dsimp only <;> have := h2 1 <;> have := h2 found <;> omega

lemma listTourCostAux_val {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (first cur : Fin n) (xs : List (Fin n)) :
    (listTourCostAux w first cur xs).val = tourCost w (walk cur xs first) := by
  induction xs generalizing cur with
  | nil => simp [listTourCostAux, walk, tourCost]
  | cons y ys ih => simp [listTourCostAux, walk, tourCost, ih]

lemma listTourCost_val {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (t : List (Fin n)) :
    (listTourCost w t).val = tourCost w (cycleTour t) := by
  cases t with
  | nil => simp [listTourCost, cycleTour, tourCost]
  | cons a xs => exact listTourCostAux_val w a a xs

lemma listTourCostAux_steps {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (first cur : Fin n) (xs : List (Fin n)) :
    (listTourCostAux w first cur xs).steps = 2 * xs.length + 1 := by
  induction xs generalizing cur with
  | nil => simp [listTourCostAux]
  | cons y ys ih => simp [listTourCostAux, ih]; omega

lemma listTourCost_steps {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (t : List (Fin n)) :
    (listTourCost w t).steps ≤ 2 * t.length + 1 := by
  cases t with
  | nil => simp [listTourCost]
  | cons a xs =>
    rw [listTourCost, listTourCostAux_steps]
    simp

lemma hasUniqueMinCostAux_val {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (best : R) (uniq : Bool) (us : List (List (Fin n))) :
    (hasUniqueMinCostAux w best uniq us).val = true ↔
      (uniq = true ∧ ∀ u ∈ us, best < tourCost w (cycleTour u)) ∨
      (∃ u ∈ us, tourCost w (cycleTour u) < best ∧
        (us.filter (fun v => decide (tourCost w (cycleTour v) ≤ tourCost w (cycleTour u)))).length = 1) := by
  induction us generalizing best uniq with
  | nil => simp [hasUniqueMinCostAux]
  | cons u us ih =>
    unfold hasUniqueMinCostAux
    dsimp only
    rw [listTourCost_val]
    set cu := tourCost w (cycleTour u)
    split_ifs with hlt hgt
    · rw [ih]
      constructor
      · rintro (⟨_, hall⟩ | ⟨v, hv, hvlt, hlen⟩)
        · right
          refine ⟨u, by simp, hlt, ?_⟩
          have hnil : us.filter (fun x => decide (tourCost w (cycleTour x) ≤ cu)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            simp [not_le.mpr (hall x hx)]
          simp [List.filter_cons, cu, hnil]
        · right
          refine ⟨v, by simp [hv], hvlt.trans hlt, ?_⟩
          have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := not_le.mpr hvlt
          simp [List.filter_cons, cu, hnot, hlen]
      · rintro (⟨_, hall⟩ | ⟨v, hv, hvlt, hlen⟩)
        · exact absurd (hall u (by simp)) (not_lt.mpr hlt.le)
        · rcases List.mem_cons.mp hv with rfl | hv
          · left
            refine ⟨rfl, fun x hx => ?_⟩
            by_contra hle
            rw [not_lt] at hle
            have hmem : x ∈ us.filter (fun y => decide (tourCost w (cycleTour y) ≤ cu)) :=
              List.mem_filter.mpr ⟨hx, by simp [hle]⟩
            have hpos : 1 ≤ (us.filter (fun y => decide (tourCost w (cycleTour y) ≤ cu))).length :=
              List.length_pos_of_mem hmem
            dsimp only [cu] at hpos
            simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte, List.length_cons] at hlen
            omega
          · by_cases hvc : tourCost w (cycleTour v) < cu
            · right
              refine ⟨v, hv, hvc, ?_⟩
              have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := not_le.mpr hvc
              simpa [List.filter_cons, cu, hnot] using hlen
            · exfalso
              rw [not_lt] at hvc
              have hmem1 : v ∈ us.filter (fun y => decide (tourCost w (cycleTour y) ≤ tourCost w (cycleTour v))) :=
                List.mem_filter.mpr ⟨hv, by simp⟩
              have hpos : 1 ≤ (us.filter (fun y => decide (tourCost w (cycleTour y) ≤ tourCost w (cycleTour v)))).length :=
                List.length_pos_of_mem hmem1
              have hdec : decide (tourCost w (cycleTour u) ≤ tourCost w (cycleTour v)) = true :=
                decide_eq_true hvc
              simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons] at hlen
              omega
    · rw [ih]
      constructor
      · rintro (⟨hu, hall⟩ | ⟨v, hv, hvlt, hlen⟩)
        · left
          refine ⟨hu, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hgt
          · exact hall x hx
        · right
          refine ⟨v, by simp [hv], hvlt, ?_⟩
          have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := not_le.mpr (hvlt.trans hgt)
          simp [List.filter_cons, cu, hnot, hlen]
      · rintro (⟨hu, hall⟩ | ⟨v, hv, hvlt, hlen⟩)
        · left
          exact ⟨hu, fun x hx => hall x (by simp [hx])⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd hvlt (not_lt.mpr hgt.le)
          · right
            have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := not_le.mpr (hvlt.trans hgt)
            exact ⟨v, hv, hvlt, by simpa [List.filter_cons, cu, hnot] using hlen⟩
    · have heq : cu = best := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      rw [ih]
      constructor
      · rintro (⟨hf, _⟩ | ⟨v, hv, hvlt, hlen⟩)
        · simp at hf
        · right
          refine ⟨v, by simp [hv], hvlt, ?_⟩
          have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := by rw [heq]; exact not_le.mpr hvlt
          simp [List.filter_cons, cu, hnot, hlen]
      · rintro (⟨_, hall⟩ | ⟨v, hv, hvlt, hlen⟩)
        · exact absurd (hall u (by simp)) (by dsimp only [cu] at heq; rw [heq]; exact lt_irrefl _)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd hvlt (by dsimp only [cu] at heq; rw [heq]; exact lt_irrefl _)
          · right
            have hnot : ¬ (cu ≤ tourCost w (cycleTour v)) := by rw [heq]; exact not_le.mpr hvlt
            exact ⟨v, hv, hvlt, by simpa [List.filter_cons, cu, hnot] using hlen⟩

lemma hasUniqueMinCost_val {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (ts : List (List (Fin n))) (hne : ts ≠ []) :
    (hasUniqueMinCost w ts).val = true ↔
      ∃ t ∈ ts, (∀ u ∈ ts, tourCost w (cycleTour t) ≤ tourCost w (cycleTour u)) ∧
        (ts.filter (fun u => decide (tourCost w (cycleTour u) ≤ tourCost w (cycleTour t)))).length = 1 := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts =>
    unfold hasUniqueMinCost
    dsimp only
    rw [listTourCost_val, hasUniqueMinCostAux_val]
    set ct := tourCost w (cycleTour t)
    constructor
    · rintro (⟨_, hall⟩ | ⟨u, hu, hult, hlen⟩)
      · refine ⟨t, by simp, fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact le_rfl
          · exact (hall v hv).le
        · have hnil : ts.filter (fun v => decide (tourCost w (cycleTour v) ≤ ct)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro v hv
            simp [not_le.mpr (hall v hv)]
          simp [List.filter_cons, ct, hnil]
      · refine ⟨u, by simp [hu], fun v hv => ?_, ?_⟩
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact hult.le
          · by_contra hgt
            rw [not_le] at hgt
            have hm1 : u ∈ ts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour u))) :=
              List.mem_filter.mpr ⟨hu, by simp⟩
            have hm2 : v ∈ ts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour u))) :=
              List.mem_filter.mpr ⟨hv, by simp [hgt.le]⟩
            have hne_uv : v ≠ u := fun heq => lt_irrefl _ (heq ▸ hgt)
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
            rw [ha, List.mem_singleton] at hm1 hm2
            exact hne_uv (hm2.trans hm1.symm)
        · have hnot : ¬ (ct ≤ tourCost w (cycleTour u)) := not_le.mpr hult
          simp [List.filter_cons, ct, hnot, hlen]
    · rintro ⟨u, hu, hmin, hlen⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · left
        refine ⟨rfl, fun v hv => ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have hm : v ∈ ts.filter (fun x => decide (tourCost w (cycleTour x) ≤ ct)) :=
          List.mem_filter.mpr ⟨hv, by simp [hle]⟩
        have hpos := List.length_pos_of_mem hm
        dsimp only [ct] at hpos
        simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte, List.length_cons] at hlen
        omega
      · by_cases hlt : tourCost w (cycleTour u) < ct
        · right
          have hnot : ¬ (ct ≤ tourCost w (cycleTour u)) := not_le.mpr hlt
          exact ⟨u, hu, hlt, by simpa [List.filter_cons, ct, hnot] using hlen⟩
        · exfalso
          have hle : ct ≤ tourCost w (cycleTour u) := not_lt.mp hlt
          have hm : u ∈ ts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour u))) :=
            List.mem_filter.mpr ⟨hu, by simp⟩
          have hpos := List.length_pos_of_mem hm
          have hdec : decide (tourCost w (cycleTour t) ≤ tourCost w (cycleTour u)) = true :=
            decide_eq_true hle
          simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons] at hlen
          omega

lemma hasUniqueMinCostAux_steps {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (best : R) (uniq : Bool) (us : List (List (Fin n)))
    (hlen : ∀ u ∈ us, u.length = n) :
    (hasUniqueMinCostAux w best uniq us).steps ≤ us.length * (2 * n + 3) + 1 := by
  induction us generalizing best uniq with
  | nil => simp [hasUniqueMinCostAux]
  | cons u us ih =>
    unfold hasUniqueMinCostAux
    dsimp only
    have hu := listTourCost_steps w u
    rw [hlen u (by simp)] at hu
    have hr : ∀ b q, (hasUniqueMinCostAux w b q us).steps ≤ us.length * (2 * n + 3) + 1 :=
      fun b q => ih b q (fun v hv => hlen v (by simp [hv]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    split_ifs <;> dsimp only <;> have := hr (listTourCost w u).val true <;>
      have := hr best uniq <;> have := hr best false <;> omega

lemma hasUniqueMinCost_steps {n : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin n) → R) (ts : List (List (Fin n))) (hlen : ∀ t ∈ ts, t.length = n) :
    (hasUniqueMinCost w ts).steps ≤ ts.length * (2 * n + 3) + 1 := by
  cases ts with
  | nil => simp [hasUniqueMinCost]
  | cons t ts =>
    unfold hasUniqueMinCost
    dsimp only
    have ht := listTourCost_steps w t
    rw [hlen t (by simp)] at ht
    have hr := hasUniqueMinCostAux_steps w (listTourCost w t).val true ts
      (fun v hv => hlen v (by simp [hv]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Helpers

end OMA.P_mo_231671_c3

namespace OMA.P_mo_231671_c3

open OMA.S_mo_231671_c3

/-! ### Section 3B: Simple cycle structure, canonicalTours, n <= 3 and k >= n -/

section CycleAndCanonical

lemma walk_eq_finRange_map {V : Type*} (a b : V) (xs : List V) :
    walk a xs b =
      (((List.finRange (xs.length + 1)).map fun i =>
        s((a :: xs ++ [b])[i.val]'(by have := i.isLt; simp),
          (a :: xs ++ [b])[i.val + 1]'(by have := i.isLt; simp; omega))) : Multiset (Sym2 V)) := by
  induction xs generalizing a with
  | nil =>
    simp [walk]
  | cons x xs ih =>
    rw [walk, ih x]
    have hfr : List.finRange (xs.length + 1 + 1) =
        ⟨0, by omega⟩ :: (List.finRange (xs.length + 1)).map Fin.succ := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        cases i with
        | zero => simp
        | succ j => simp
    simp only [List.length_cons]
    rw [hfr, List.map_cons, List.map_map, ← Multiset.cons_coe]
    congr 1

lemma cycleTour_eq_finRange_map {V : Type*} (l : List V) (hl : 0 < l.length) :
    cycleTour l =
      (((List.finRange l.length).map fun i =>
        s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ hl))) : Multiset (Sym2 V)) := by
  cases l with
  | nil => simp at hl
  | cons a xs =>
    rw [cycleTour, walk_eq_finRange_map]
    congr 1
    apply List.map_congr_left
    intro i _
    have h1 : (a :: xs ++ [a])[i.val]'(by have := i.isLt; simp) = (a :: xs)[i.val] := by
      rw [List.getElem_append_left (by have := i.isLt; simp at this ⊢; omega)]
    have h2 : (a :: xs ++ [a])[i.val + 1]'(by have := i.isLt; simp; omega) =
        (a :: xs)[(i.val + 1) % (a :: xs).length]'(Nat.mod_lt _ hl) := by
      by_cases hlt : i.val + 1 < (a :: xs).length
      · rw [List.getElem_append_left hlt]
        congr 1
        exact (Nat.mod_eq_of_lt hlt).symm
      · have heq : i.val + 1 = (a :: xs).length := by have := i.isLt; simp at this hlt ⊢; omega
        rw [List.getElem_append_right (by omega)]
        simp only [heq, Nat.sub_self, List.getElem_cons_zero, Nat.mod_self]
    rw [h1, h2]

lemma mem_cycleTour_iff {V : Type*} {l : List V} (hl : 0 < l.length) {e : Sym2 V} :
    e ∈ cycleTour l ↔
      ∃ i : Fin l.length, e = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ hl)) := by
  rw [cycleTour_eq_finRange_map l hl]
  simp only [Multiset.mem_coe, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩

lemma cycleTour_edge_inj {V : Type*} {l : List V} (hnd : l.Nodup) (hl : 3 ≤ l.length) :
    Function.Injective (fun i : Fin l.length =>
      s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega)))) := by
  intro i j hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  · have e1 : i.val = (j.val + 1) % l.length := (List.Nodup.getElem_inj_iff hnd).mp h1
    have e2 : (i.val + 1) % l.length = j.val := (List.Nodup.getElem_inj_iff hnd).mp h2
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : j.val + 1 < l.length
    · rw [Nat.mod_eq_of_lt h1] at e1
      by_cases h2 : i.val + 1 < l.length
      · rw [Nat.mod_eq_of_lt h2] at e2; omega
      · have : i.val + 1 = l.length := by omega
        rw [this, Nat.mod_self] at e2; omega
    · have : j.val + 1 = l.length := by omega
      rw [this, Nat.mod_self] at e1
      rw [e1, Nat.mod_eq_of_lt (by omega)] at e2
      omega

lemma cycleTour_nodup {V : Type*} {l : List V} (hnd : l.Nodup) (hl : 3 ≤ l.length) :
    (cycleTour l).Nodup := by
  rw [cycleTour_eq_finRange_map l (by omega)]
  exact Multiset.coe_nodup.mpr ((List.nodup_finRange _).map (cycleTour_edge_inj hnd hl))

lemma cycleTour_adj_iff {V : Type*} {l : List V} (hnd : l.Nodup) (hl : 3 ≤ l.length)
    (i : Fin l.length) (y : V) :
    s(l[i.val], y) ∈ cycleTour l ↔
      y = l[(i.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) ∨
      y = l[(i.val + l.length - 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  rw [mem_cycleTour_iff (by omega)]
  constructor
  · rintro ⟨j, hj⟩
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · have e : i.val = j.val := (List.Nodup.getElem_inj_iff hnd).mp h1
      left; congr 1; simp [e]
    · have e : i.val = (j.val + 1) % l.length := (List.Nodup.getElem_inj_iff hnd).mp h1
      right
      have hi := i.isLt
      have hj' := j.isLt
      have ej : j.val = (i.val + l.length - 1) % l.length := by
        by_cases hlt : j.val + 1 < l.length
        · rw [Nat.mod_eq_of_lt hlt] at e
          have : i.val + l.length - 1 = j.val + l.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
        · have : j.val + 1 = l.length := by omega
          rw [this, Nat.mod_self] at e
          rw [e, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      congr 1
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · refine ⟨⟨(i.val + l.length - 1) % l.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hi := i.isLt
      have hback : ((i.val + l.length - 1) % l.length + 1) % l.length = i.val := by
        cases h0 : i.val with
        | zero =>
          simp only [zero_add]
          rw [Nat.mod_eq_of_lt (by omega : l.length - 1 < l.length),
            show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
        | succ r =>
          have hr : r + 1 < l.length := by omega
          have h1 : r + 1 + l.length - 1 = r + l.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < l.length),
            Nat.mod_eq_of_lt hr]
      rw [Sym2.eq_swap]
      congr 2
      exact hback.symm

lemma prefix_of_cycleTour {V : Type*} {u p : List V} (hu : u.Nodup) (hul : 3 ≤ u.length)
    (hp : p.Nodup) (hp_le : p.length ≤ u.length)
    (h0 : ∀ h : 0 < p.length, u[0]'(by omega) = p[0])
    (h1 : ∀ h : 1 < p.length, u[1]'(by omega) = p[1])
    (hedges : ∀ idx (hidx : idx + 1 < p.length),
      s(p[idx]'(by omega), p[idx + 1]) ∈ cycleTour u) :
    ∀ idx (hidx : idx < p.length), u[idx]'(by omega) = p[idx] := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx
    match idx with
    | 0 => exact h0 hidx
    | 1 => exact h1 hidx
    | r + 2 =>
      have hr : u[r]'(by omega) = p[r]'(by omega) := ih r (by omega) (by omega)
      have hr1 : u[r + 1]'(by omega) = p[r + 1]'(by omega) := ih (r + 1) (by omega) (by omega)
      have hedge := hedges (r + 1) hidx
      rw [← hr1] at hedge
      have hadj := (cycleTour_adj_iff hu hul ⟨r + 1, by omega⟩ (p[r + 2])).mp hedge
      have hm1 : (r + 1 + 1) % u.length = r + 2 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (r + 1 + u.length - 1) % u.length = r := by
        rw [show r + 1 + u.length - 1 = r + u.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rcases hadj with ha | hb
      · rw [ha]; congr 1; exact hm1.symm
      · exfalso
        have hpr : p[r + 2] = p[r]'(by omega) := by
          rw [hb, ← hr]; congr 1
        have := (List.Nodup.getElem_inj_iff hp).mp hpr
        omega

/-! Canonical tours lemmas -/

lemma isCanonicalAux_val {m : ℕ} (first last : Fin (m + 1)) (xs : List (Fin (m + 1))) :
    (isCanonicalAux first last xs).val =
      decide (first < (last :: xs).getLast (List.cons_ne_nil _ _)) := by
  induction xs generalizing last with
  | nil => rfl
  | cons y ys ih => simp [isCanonicalAux, ih]

lemma isCanonicalAux_steps {m : ℕ} (first last : Fin (m + 1)) (xs : List (Fin (m + 1))) :
    (isCanonicalAux first last xs).steps = xs.length + 1 := by
  induction xs generalizing last with
  | nil => simp [isCanonicalAux]
  | cons y ys ih => simp [isCanonicalAux, ih]

lemma isCanonical_val {m : ℕ} (p : List (Fin (m + 1))) :
    (isCanonical p).val = true ↔
      ∃ (hp : p ≠ []), p.head hp < p.getLast hp := by
  cases p with
  | nil => simp [isCanonical]
  | cons a xs =>
    simp [isCanonical, isCanonicalAux_val]

lemma isCanonical_steps {m : ℕ} (p : List (Fin (m + 1))) :
    (isCanonical p).steps ≤ p.length + 1 := by
  cases p with
  | nil => simp [isCanonical]
  | cons a xs => simp [isCanonical, isCanonicalAux_steps]

lemma filterCanonical_mem_iff {m : ℕ} (ps : List (List (Fin (m + 1)))) (t : List (Fin (m + 1))) :
    t ∈ (filterCanonical ps).val ↔
      ∃ p ∈ ps, (isCanonical p).val = true ∧ t = (0 : Fin (m + 1)) :: p := by
  induction ps with
  | nil => simp [filterCanonical]
  | cons p ps ih =>
    unfold filterCanonical
    dsimp only
    cases h : (isCanonical p).val
    · simp [h, ih]
    · simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨q, hq, hc, rfl⟩)
        · exact ⟨p, by simp, h, rfl⟩
        · exact ⟨q, by simp [hq], hc, rfl⟩
      · rintro ⟨q, hq, hc, rfl⟩
        rcases hq with rfl | hq
        · left; rfl
        · right; exact ⟨q, hq, hc, rfl⟩

lemma filterCanonical_length_le {m : ℕ} (ps : List (List (Fin (m + 1)))) :
    (filterCanonical ps).val.length ≤ ps.length := by
  induction ps with
  | nil => simp [filterCanonical]
  | cons p ps ih =>
    unfold filterCanonical
    dsimp only
    split_ifs <;> simp <;> omega

lemma filterCanonical_nodup {m : ℕ} {ps : List (List (Fin (m + 1)))} (hnd : ps.Nodup) :
    (filterCanonical ps).val.Nodup := by
  induction ps with
  | nil => simp [filterCanonical]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    unfold filterCanonical
    dsimp only
    split_ifs with hc
    · rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      obtain ⟨q, hq, _, heq⟩ := (filterCanonical_mem_iff ps _).mp hm
      exact hnd.1 ((List.cons.inj heq).2 ▸ hq)
    · exact ih hnd.2

lemma filterCanonical_steps {m : ℕ} (ps : List (List (Fin (m + 1)))) (L : ℕ)
    (hL : ∀ p ∈ ps, p.length = L) :
    (filterCanonical ps).steps ≤ ps.length * (L + 2) + 1 := by
  induction ps with
  | nil => simp [filterCanonical]
  | cons p ps ih =>
    unfold filterCanonical
    dsimp only
    have hp := isCanonical_steps p
    rw [hL p (by simp)] at hp
    have hr := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    split_ifs <;> dsimp only <;> omega

lemma finRange_succ_eq (m : ℕ) :
    List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    cases i with
    | zero => simp
    | succ j => simp

lemma canonicalTours_mem_iff {m : ℕ} (t : List (Fin (m + 1))) :
    t ∈ (canonicalTours (m + 1)).val ↔
      ∃ p : List (Fin (m + 1)), p.Perm ((List.finRange m).map Fin.succ) ∧
        (∃ hp : p ≠ [], p.head hp < p.getLast hp) ∧ t = (0 : Fin (m + 1)) :: p := by
  simp only [canonicalTours, filterCanonical_mem_iff, genPerms_mem_iff, isCanonical_val]

lemma canonicalTours_perm {m : ℕ} {t : List (Fin (m + 1))} (ht : t ∈ (canonicalTours (m + 1)).val) :
    t.Perm (List.finRange (m + 1)) := by
  obtain ⟨p, hp, _, rfl⟩ := (canonicalTours_mem_iff t).mp ht
  rw [finRange_succ_eq]
  exact hp.cons 0

lemma canonicalTours_length_mem {m : ℕ} {t : List (Fin (m + 1))}
    (ht : t ∈ (canonicalTours (m + 1)).val) : t.length = m + 1 := by
  rw [(canonicalTours_perm ht).length_eq, List.length_finRange]

lemma canonicalTours_nodup (m : ℕ) : (canonicalTours (m + 1)).val.Nodup := by
  apply filterCanonical_nodup
  apply genPerms_nodup
  exact (List.nodup_finRange m).map (Fin.succ_injective m)

lemma canonicalTours_length_le (m : ℕ) : (canonicalTours (m + 1)).val.length ≤ m.factorial := by
  unfold canonicalTours
  calc (filterCanonical (genPerms ((List.finRange m).map Fin.succ)).val).val.length
      ≤ (genPerms ((List.finRange m).map Fin.succ)).val.length := filterCanonical_length_le _
    _ = m.factorial := by rw [genPerms_length]; simp

lemma canonicalTours_steps (m : ℕ) (hm : 3 ≤ m) :
    (canonicalTours (m + 1)).steps ≤ 5 * (m + 2).factorial := by
  unfold canonicalTours
  dsimp only
  set rest := (List.finRange m).map Fin.succ
  have hrl : rest.length = m := by simp [rest]
  have hps := genPerms_steps rest
  rw [hrl] at hps
  have hfc := filterCanonical_steps (genPerms rest).val m (fun p hp => by
    rw [((genPerms_mem_iff rest p).mp hp).length_eq, hrl])
  rw [genPerms_length, hrl] at hfc
  have hfact : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hpos : 1 ≤ m.factorial := Nat.factorial_pos m
  have hge : m + 1 + (m.factorial * (m + 2) + 1) ≤ (m + 2).factorial := by
    rw [hfact]
    nlinarith
  omega

lemma canonicalTours_surj {m : ℕ} (hm : 2 ≤ m) {T : Tour (m + 1)} (hT : T ∈ tours (m + 1)) :
    ∃ t ∈ (canonicalTours (m + 1)).val, cycleTour t = T := by
  obtain ⟨l, hl, rfl⟩ := mem_tours.mp hT
  have h0 : (0 : Fin (m + 1)) ∈ l := hl.mem_iff.mpr (List.mem_finRange 0)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h0
  set p := l₂ ++ l₁
  have hp_perm : p.Perm ((List.finRange m).map Fin.succ) := by
    have h1 : ((0 : Fin (m + 1)) :: p).Perm (List.finRange (m + 1)) := by
      have hrot : (l₁ ++ (0 : Fin (m + 1)) :: l₂).Perm ((0 : Fin (m + 1)) :: p) := by
        simpa [p] using List.perm_append_comm (l₁ := l₁) (l₂ := (0 : Fin (m + 1)) :: l₂)
      exact hrot.symm.trans hl
    rw [finRange_succ_eq] at h1
    exact h1.cons_inv
  have hcyc : cycleTour ((0 : Fin (m + 1)) :: p) = cycleTour (l₁ ++ (0 : Fin (m + 1)) :: l₂) := by
    rw [cycleTour_append_comm]; rfl
  have hplen : p.length = m := by rw [hp_perm.length_eq]; simp
  have hpne : p ≠ [] := by intro h; simp [h] at hplen; omega
  have hpnd : p.Nodup := hp_perm.nodup_iff.mpr ((List.nodup_finRange m).map (Fin.succ_injective m))
  have hne_hl : p.head hpne ≠ p.getLast hpne := by
    rw [List.head_eq_getElem, List.getLast_eq_getElem]
    intro heq
    have := (List.Nodup.getElem_inj_iff hpnd).mp heq
    omega
  rcases lt_or_gt_of_ne hne_hl with hlt | hgt
  · refine ⟨(0 : Fin (m + 1)) :: p, (canonicalTours_mem_iff _).mpr ⟨p, hp_perm, ⟨hpne, hlt⟩, rfl⟩, hcyc⟩
  · have hrev_ne : p.reverse ≠ [] := by simp [hpne]
    have hrev_lt : p.reverse.head hrev_ne < p.reverse.getLast hrev_ne := by
      rw [List.head_reverse, List.getLast_reverse]
      exact hgt
    refine ⟨(0 : Fin (m + 1)) :: p.reverse,
      (canonicalTours_mem_iff _).mpr ⟨p.reverse, (List.reverse_perm p).trans hp_perm, ⟨hrev_ne, hrev_lt⟩, rfl⟩, ?_⟩
    rw [← hcyc]
    simp only [cycleTour, rev_walk]

lemma canonicalTours_inj {m : ℕ} (hm : 2 ≤ m)
    {t₁ t₂ : List (Fin (m + 1))}
    (h1 : t₁ ∈ (canonicalTours (m + 1)).val)
    (h2 : t₂ ∈ (canonicalTours (m + 1)).val)
    (heq : cycleTour t₁ = cycleTour t₂) : t₁ = t₂ := by
  obtain ⟨p₁, hp₁, ⟨hne₁, hlt₁⟩, rfl⟩ := (canonicalTours_mem_iff t₁).mp h1
  obtain ⟨p₂, hp₂, ⟨hne₂, hlt₂⟩, rfl⟩ := (canonicalTours_mem_iff t₂).mp h2
  have hperm1 : ((0 : Fin (m + 1)) :: p₁).Perm (List.finRange (m + 1)) := by
    rw [finRange_succ_eq]; exact hp₁.cons 0
  have hperm2 : ((0 : Fin (m + 1)) :: p₂).Perm (List.finRange (m + 1)) := by
    rw [finRange_succ_eq]; exact hp₂.cons 0
  have hnd1 : ((0 : Fin (m + 1)) :: p₁).Nodup := hperm1.nodup_iff.mpr (List.nodup_finRange _)
  have hnd2 : ((0 : Fin (m + 1)) :: p₂).Nodup := hperm2.nodup_iff.mpr (List.nodup_finRange _)
  have hlen1 : ((0 : Fin (m + 1)) :: p₁).length = m + 1 := by rw [hperm1.length_eq]; simp
  have hlen2 : ((0 : Fin (m + 1)) :: p₂).length = m + 1 := by rw [hperm2.length_eq]; simp
  have h0_1 : ((0 : Fin (m + 1)) :: p₁)[0] = 0 := rfl
  have h0_2 : ((0 : Fin (m + 1)) :: p₂)[0] = 0 := rfl
  have hadj_head : s((0 : Fin (m + 1)), p₁.head hne₁) ∈ cycleTour ((0 : Fin (m + 1)) :: p₂) := by
    rw [← heq]
    cases p₁ with
    | nil => exact absurd rfl hne₁
    | cons a as => simp [cycleTour, walk]
  have hadj_last : s((0 : Fin (m + 1)), p₁.getLast hne₁) ∈ cycleTour ((0 : Fin (m + 1)) :: p₂) := by
    rw [← heq]
    have hmem : s(((0 : Fin (m + 1)) :: p₁)[0],
        ((0 : Fin (m + 1)) :: p₁)[(0 + ((0 : Fin (m + 1)) :: p₁).length - 1) % ((0 : Fin (m + 1)) :: p₁).length]'(Nat.mod_lt _ (by omega))) ∈
        cycleTour ((0 : Fin (m + 1)) :: p₁) :=
      (cycleTour_adj_iff hnd1 (by omega) ⟨0, by omega⟩ _).mpr (Or.inr rfl)
    have hidx : (0 + ((0 : Fin (m + 1)) :: p₁).length - 1) % ((0 : Fin (m + 1)) :: p₁).length = p₁.length := by
      simp
    have hlast_eq : p₁.getLast hne₁ =
        ((0 : Fin (m + 1)) :: p₁)[(0 + ((0 : Fin (m + 1)) :: p₁).length - 1) % ((0 : Fin (m + 1)) :: p₁).length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.getLast_eq_getElem]
      simp only [hidx]
      cases p₁ with
      | nil => exact absurd rfl hne₁
      | cons a as => simp
    rw [hlast_eq]
    exact hmem
  have h2_adj (y : Fin (m + 1)) (hy : s((0 : Fin (m + 1)), y) ∈ cycleTour ((0 : Fin (m + 1)) :: p₂)) :
      y = p₂.head hne₂ ∨ y = p₂.getLast hne₂ := by
    have h := (cycleTour_adj_iff hnd2 (by omega) ⟨0, by omega⟩ y).mp hy
    rcases h with ha | hb
    · left
      rw [ha, List.head_eq_getElem]
      have hm1 : (0 + 1) % ((0 : Fin (m + 1)) :: p₂).length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hm1, List.getElem_cons_succ]
    · right
      rw [hb, List.getLast_eq_getElem]
      have hm2 : (0 + ((0 : Fin (m + 1)) :: p₂).length - 1) % ((0 : Fin (m + 1)) :: p₂).length = p₂.length := by
        simp
      simp only [hm2]
      cases p₂ with
      | nil => exact absurd rfl hne₂
      | cons a as => simp
  have hhead_eq : p₁.head hne₁ = p₂.head hne₂ := by
    rcases h2_adj _ hadj_head with hA | hB <;> rcases h2_adj _ hadj_last with hC | hD
    · exfalso; exact ne_of_lt hlt₁ (hA.trans hC.symm)
    · exact hA
    · exfalso; rw [hB, hC] at hlt₁; exact not_lt.mpr hlt₂.le hlt₁
    · exfalso; exact ne_of_lt hlt₁ (hB.trans hD.symm)
  have hall := prefix_of_cycleTour hnd2 (by omega) hnd1 (by omega)
    (fun _ => rfl)
    (fun _ => by
      simp only [List.getElem_cons_succ]
      rw [← List.head_eq_getElem hne₁, ← List.head_eq_getElem hne₂]
      exact hhead_eq.symm)
    (fun idx hidx => by
      rw [← heq]
      rw [mem_cycleTour_iff (by omega)]
      refine ⟨⟨idx, by omega⟩, ?_⟩
      simp only [Nat.mod_eq_of_lt hidx])
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  exact (hall i hi1).symm

/-! Small n <= 3: tours n has card 1 -/

lemma tours_eq_singleton_of_le_three {n : ℕ} (hn : n ≤ 3) :
    ∃ t₀, ∀ t, t ∈ tours n ↔ t = t₀ := by
  refine ⟨cycleTour (List.finRange n), fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨l, hl, rfl⟩ := mem_tours.mp ht
    match n with
    | 0 =>
      have : l = [] := List.eq_nil_of_length_eq_zero (by rw [hl.length_eq]; simp)
      subst this; rfl
    | 1 =>
      have hlen : l.length = 1 := by rw [hl.length_eq]; simp
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      have : a = 0 := Fin.eq_zero a
      subst this; rfl
    | 2 =>
      have hlen : l.length = 2 := by rw [hl.length_eq]; simp
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
      have hnd : [a, b].Nodup := hl.nodup_iff.mpr (List.nodup_finRange 2)
      fin_cases a <;> fin_cases b <;> simp_all [List.finRange, cycleTour, walk, Sym2.eq_swap]
    | 3 =>
      have hlen : l.length = 3 := by rw [hl.length_eq]; simp
      obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
      have hnd : [a, b, c].Nodup := hl.nodup_iff.mpr (List.nodup_finRange 3)
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp_all [List.finRange, cycleTour, walk, Sym2.eq_swap] <;>
        simp only [← Multiset.singleton_add] <;> abel
    | n + 4 => omega
  · rintro rfl
    exact mem_tours.mpr ⟨List.finRange n, .refl _, rfl⟩

lemma unique_kOpt_of_le_three {n k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    (w : Sym2 (Fin n) → R) (hn : n ≤ 3) : ∃! t, IsKOptimal w k t := by
  obtain ⟨t₀, ht₀⟩ := tours_eq_singleton_of_le_three hn
  refine ⟨t₀, ⟨(ht₀ t₀).mpr rfl, fun u hu _ => by rw [(ht₀ u).mp hu]⟩, fun t ht => (ht₀ t).mp ht.1⟩

/-! Large k >= n branch -/

lemma hasUniqueMinCost_canonical_iff {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [DecidableLT R] (w : Sym2 (Fin (m + 1)) → R) (hm : 3 ≤ m) (hkn : m + 1 ≤ k) :
    (hasUniqueMinCost w (canonicalTours (m + 1)).val).val = true ↔
      ∃! t, IsKOptimal w k t := by
  set cts := (canonicalTours (m + 1)).val
  have hne : cts ≠ [] := by
    obtain ⟨t, ht, _⟩ := canonicalTours_surj (by omega)
      (mem_tours.mpr ⟨List.finRange (m + 1), .refl _, rfl⟩)
    exact List.ne_nil_of_mem ht
  have hnd : cts.Nodup := canonicalTours_nodup m
  have hinj : ∀ t₁ ∈ cts, ∀ t₂ ∈ cts, cycleTour t₁ = cycleTour t₂ → t₁ = t₂ :=
    fun t₁ h1 t₂ h2 => canonicalTours_inj (by omega) h1 h2
  have hsurj : ∀ T ∈ tours (m + 1), ∃ t ∈ cts, cycleTour t = T :=
    fun T hT => canonicalTours_surj (by omega) hT
  have hmem : ∀ t ∈ cts, cycleTour t ∈ tours (m + 1) :=
    fun t ht => mem_tours.mpr ⟨t, canonicalTours_perm ht, rfl⟩
  have hkopt_iff (T : Tour (m + 1)) :
      IsKOptimal w k T ↔ T ∈ tours (m + 1) ∧ ∀ U ∈ tours (m + 1), tourCost w T ≤ tourCost w U := by
    constructor
    · rintro ⟨hT, hopt⟩
      refine ⟨hT, fun U hU => hopt U hU ?_⟩
      obtain ⟨l, hl, rfl⟩ := mem_tours.mp hT
      have hcard : (cycleTour l - U).card ≤ (cycleTour l).card :=
        Multiset.card_le_card (Multiset.sub_le_self _ _)
      rw [size_cycleTour, hl.length_eq, List.length_finRange] at hcard
      exact hcard.trans hkn
    · rintro ⟨hT, hmin⟩
      exact ⟨hT, fun U hU _ => hmin U hU⟩
  rw [hasUniqueMinCost_val w cts hne]
  constructor
  · rintro ⟨t, ht, hmin, hlen⟩
    refine ⟨cycleTour t, (hkopt_iff _).mpr ⟨hmem t ht, fun U hU => ?_⟩, fun U hU => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hsurj U hU
      exact hmin u hu
    · obtain ⟨hUm, hUmin⟩ := (hkopt_iff U).mp hU
      obtain ⟨u, hu, rfl⟩ := hsurj U hUm
      have hm1 : t ∈ cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))) :=
        List.mem_filter.mpr ⟨ht, by simp⟩
      have hm2 : u ∈ cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))) :=
        List.mem_filter.mpr ⟨hu, by simp [hUmin _ (hmem t ht)]⟩
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      rw [ha, List.mem_singleton] at hm1 hm2
      rw [hm2, ← hm1]
  · rintro ⟨T, hT, huniq⟩
    obtain ⟨hTm, hTmin⟩ := (hkopt_iff T).mp hT
    obtain ⟨t, ht, rfl⟩ := hsurj T hTm
    refine ⟨t, ht, fun u hu => hTmin _ (hmem u hu), ?_⟩
    have hfilt : cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))) = [t] := by
      have hsub : ∀ x ∈ cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))),
          x = t := by
        intro x hx
        rw [List.mem_filter, decide_eq_true_eq] at hx
        have hxopt : IsKOptimal w k (cycleTour x) := (hkopt_iff _).mpr
          ⟨hmem x hx.1, fun U hU => hx.2.trans (hTmin U hU)⟩
        exact hinj x hx.1 t ht (huniq _ hxopt)
      have hnd_f : (cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t)))).Nodup :=
        hnd.filter _
      have hmem_t : t ∈ cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))) :=
        List.mem_filter.mpr ⟨ht, by simp⟩
      cases hf : cts.filter (fun x => decide (tourCost w (cycleTour x) ≤ tourCost w (cycleTour t))) with
      | nil => rw [hf] at hmem_t; simp at hmem_t
      | cons a as =>
        rw [hf] at hsub hnd_f
        have ha : a = t := hsub a (by simp)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = a := hsub b (by simp)
          subst hb
          simp at hnd_f
    rw [hfilt]
    rfl

end CycleAndCanonical

end OMA.P_mo_231671_c3

namespace OMA.P_mo_231671_c3

open OMA.S_mo_231671_c3

/-! ### Section 3C: j-opt soundness, completeness, and runtime bounds -/

section JOpt

/-! Path edge decomposition and endpoint reconnection -/

def pathEdges {V : Type*} : List V → Multiset (Sym2 V)
  | [] => 0
  | [_] => 0
  | a :: b :: xs => s(a, b) ::ₘ pathEdges (b :: xs)

lemma my_getLast_append {V : Type*} (l₁ l₂ : List V) (h₂ : l₂ ≠ [])
    (h : l₁ ++ l₂ ≠ []) : (l₁ ++ l₂).getLast h = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.getLast_cons (List.append_ne_nil_of_right_ne_nil as h₂)]
    exact ih _

lemma pathEdges_append {V : Type*} (p q : List V) (hp : p ≠ []) (hq : q ≠ []) :
    pathEdges (p ++ q) = pathEdges p + {s(p.getLast hp, q.head hq)} + pathEdges q := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    cases as with
    | nil =>
      cases q with
      | nil => exact absurd rfl hq
      | cons b bs =>
        simp [pathEdges, ← Multiset.singleton_add]
    | cons c cs =>
      have hne : c :: cs ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, pathEdges, List.getLast_cons hne]
      rw [← List.cons_append, ih hne]
      simp only [← Multiset.singleton_add]
      ac_rfl

lemma pathEdges_reverse {V : Type*} (p : List V) : pathEdges p.reverse = pathEdges p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hne : (b :: bs).reverse ≠ [] := by simp
      rw [List.reverse_cons, pathEdges_append _ [a] hne (List.cons_ne_nil _ _)]
      rw [ih]
      simp only [List.getLast_reverse, List.head_cons, pathEdges, add_zero, Sym2.eq_swap]
      rw [← Multiset.singleton_add, add_comm]

lemma walk_eq_pathEdges {V : Type*} (a endV : V) (as : List V) :
    walk a as endV = pathEdges (a :: as) + {s((a :: as).getLast (List.cons_ne_nil _ _), endV)} := by
  induction as generalizing a with
  | nil => simp [walk, pathEdges]
  | cons b bs ih =>
    simp only [walk, pathEdges, List.getLast_cons (List.cons_ne_nil _ _)]
    rw [ih b]
    simp only [← Multiset.singleton_add]
    ac_rfl

lemma cycleTour_eq_pathEdges {V : Type*} (p : List V) (hp : p ≠ []) :
    cycleTour p = pathEdges p + {s(p.getLast hp, p.head hp)} := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a as => exact walk_eq_pathEdges a a as

def joinEdges {V : Type*} (firstStart curEnd : V) : List (V × V) → Multiset (Sym2 V)
  | [] => {s(curEnd, firstStart)}
  | (a, b) :: rest => s(curEnd, a) ::ₘ joinEdges firstStart b rest

lemma joinEdges_card {V : Type*} (firstStart curEnd : V) (es : List (V × V)) :
    (joinEdges firstStart curEnd es).card = es.length + 1 := by
  induction es generalizing curEnd with
  | nil => simp [joinEdges]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp [joinEdges, ih]

lemma chainWeight_val {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (firstStart curEnd : Fin n) (es : List (Fin n × Fin n)) :
    (chainWeight w firstStart curEnd es).val = tourCost w (joinEdges firstStart curEnd es) := by
  induction es generalizing curEnd with
  | nil => simp [chainWeight, joinEdges, tourCost]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp [chainWeight, joinEdges, tourCost, ih]

lemma chainWeight_steps {n : ℕ} {R : Type*} [AddCommMonoid R] (w : Sym2 (Fin n) → R)
    (firstStart curEnd : Fin n) (es : List (Fin n × Fin n)) :
    (chainWeight w firstStart curEnd es).steps = 2 * es.length + 1 := by
  induction es generalizing curEnd with
  | nil => simp [chainWeight]
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp [chainWeight, ih]
    omega

def segEndpoints {V : Type*} (d : V) (p : List V) : V × V :=
  match p with
  | [] => (d, d)
  | a :: xs => (a, (a :: xs).getLast (List.cons_ne_nil _ _))

lemma segEndpoints_eq {V : Type*} (d : V) {p : List V} (hp : p ≠ []) :
    segEndpoints d p = (p.head hp, p.getLast hp) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a xs => rfl

lemma segEndpoints_reverse {V : Type*} (d : V) {p : List V} (hp : p ≠ []) :
    segEndpoints d p.reverse = ((segEndpoints d p).2, (segEndpoints d p).1) := by
  have hne : p.reverse ≠ [] := by simp [hp]
  rw [segEndpoints_eq d hne, segEndpoints_eq d hp, List.head_reverse, List.getLast_reverse]

lemma cycleTour_concat_segs {V : Type*} (d : V) (p0 : List V) (hp0 : p0 ≠ [])
    (ps : List (List V)) (hps : ∀ p ∈ ps, p ≠ []) :
    cycleTour (p0 ++ ps.flatten) =
      pathEdges p0 + (ps.map pathEdges).sum +
        joinEdges (p0.head hp0) (p0.getLast hp0) (ps.map (segEndpoints d)) := by
  induction ps generalizing p0 with
  | nil =>
    simp [joinEdges, cycleTour_eq_pathEdges p0 hp0]
  | cons p ps ih =>
    have hp : p ≠ [] := hps p (by simp)
    have hps' : ∀ q ∈ ps, q ≠ [] := fun q hq => hps q (by simp [hq])
    have hp0p : p0 ++ p ≠ [] := List.append_ne_nil_of_left_ne_nil hp0 p
    have hhead : (p0 ++ p).head hp0p = p0.head hp0 := List.head_append_of_ne_nil hp0
    have hlast : (p0 ++ p).getLast hp0p = p.getLast hp := my_getLast_append p0 p hp hp0p
    simp only [List.flatten_cons, ← List.append_assoc, List.map_cons, List.sum_cons]
    rw [ih (p0 ++ p) hp0p hps', pathEdges_append p0 p hp0 hp, hhead, hlast, segEndpoints_eq d hp]
    simp only [joinEdges, ← Multiset.singleton_add]
    ac_rfl

/-! Building vertex path segments from a tour list `t` and a cut list `cut` -/

lemma getV_toArray {m : ℕ} {t : List (Fin (m + 1))} (ht : t.length = m + 1) (i : ℕ) :
    getV t.toArray i = t[i % (m + 1)]'(by rw [ht]; exact Nat.mod_lt _ (by omega)) := by
  unfold getV
  have hlt : i % (m + 1) < t.toArray.size := by
    rw [List.size_toArray, ht]
    exact Nat.mod_lt _ (by omega)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp

lemma slice_append {α : Type*} (t : List α) {a b : ℕ} (hab : a ≤ b) :
    t.take a ++ (t.take b).drop a = t.take b := by
  have h1 : t.take a = (t.take b).take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  rw [h1, List.take_append_drop]

def buildPathSegs {V : Type*} (t : List V) (prevCut : ℕ) : List ℕ → List (List V)
  | [] => []
  | c :: cs => (t.take (c + 1)).drop (prevCut + 1) :: buildPathSegs t c cs

lemma buildPathSegs_length {V : Type*} (t : List V) (prevCut : ℕ) (cs : List ℕ) :
    (buildPathSegs t prevCut cs).length = cs.length := by
  induction cs generalizing prevCut with
  | nil => rfl
  | cons c cs ih => simp [buildPathSegs, ih]

lemma buildPathSegs_flatten {V : Type*} (t : List V) (c0 : ℕ) (cs : List ℕ)
    (hpw : (c0 :: cs).Pairwise (· < ·)) :
    t.take (c0 + 1) ++ (buildPathSegs t c0 cs).flatten =
      t.take ((c0 :: cs).getLast (List.cons_ne_nil _ _) + 1) := by
  induction cs generalizing c0 with
  | nil => simp [buildPathSegs]
  | cons c1 cs ih =>
    rw [List.pairwise_cons] at hpw
    have hc : c0 < c1 := hpw.1 c1 (by simp)
    simp only [buildPathSegs, List.flatten_cons, ← List.append_assoc,
      List.getLast_cons (List.cons_ne_nil _ _)]
    rw [slice_append t (by omega : c0 + 1 ≤ c1 + 1)]
    exact ih c1 hpw.2

lemma buildPathSegs_nonempty {V : Type*} {t : List V} (prevCut : ℕ) (cs : List ℕ)
    (hpw : (prevCut :: cs).Pairwise (· < ·))
    (hbd : ∀ c ∈ cs, c < t.length) :
    ∀ p ∈ buildPathSegs t prevCut cs, p ≠ [] := by
  induction cs generalizing prevCut with
  | nil => simp [buildPathSegs]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpw
    have hc : prevCut < c := hpw.1 c (by simp)
    have hclt : c < t.length := hbd c (by simp)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro hnil
      have hlen : ((t.take (c + 1)).drop (prevCut + 1)).length = 0 := by rw [hnil]; rfl
      simp only [List.length_drop, List.length_take] at hlen
      omega
    · exact ih c hpw.2 (fun x hx => hbd x (by simp [hx])) p hp

lemma buildSegs_steps {m : ℕ} (arr : Array (Fin (m + 1))) (prevCut : ℕ) (cs : List ℕ) :
    (buildSegs arr prevCut cs).steps = 3 * cs.length + 1 := by
  induction cs generalizing prevCut with
  | nil => simp [buildSegs]
  | cons c cs ih => simp [buildSegs, ih]; omega

lemma buildSegs_length {m : ℕ} (arr : Array (Fin (m + 1))) (prevCut : ℕ) (cs : List ℕ) :
    (buildSegs arr prevCut cs).val.length = cs.length := by
  induction cs generalizing prevCut with
  | nil => simp [buildSegs]
  | cons c cs ih => simp [buildSegs, ih]

lemma buildSegs_eq_endpoints {m : ℕ} {t : List (Fin (m + 1))} (ht : t.length = m + 1)
    (prevCut : ℕ) (cs : List ℕ)
    (hpw : (prevCut :: cs).Pairwise (· < ·))
    (hbd : ∀ c ∈ cs, c < m + 1) :
    (buildSegs t.toArray prevCut cs).val =
      (buildPathSegs t prevCut cs).map (segEndpoints 0) := by
  induction cs generalizing prevCut with
  | nil => simp [buildSegs, buildPathSegs]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hpw
    have hc : prevCut < c := hpw.1 c (by simp)
    have hclt : c < m + 1 := hbd c (by simp)
    simp only [buildSegs, buildPathSegs, List.map_cons]
    congr 1
    · set p := (t.take (c + 1)).drop (prevCut + 1)
      have hplen : p.length = c - prevCut := by
        simp only [p, List.length_drop, List.length_take, ht]
        omega
      have hpne : p ≠ [] := by intro h; simp [h] at hplen; omega
      rw [segEndpoints_eq 0 hpne, List.head_eq_getElem, List.getLast_eq_getElem]
      rw [getV_toArray ht, getV_toArray ht]
      apply Prod.ext
      · simp only [p, List.getElem_drop, List.getElem_take, add_zero]
        congr 1
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [p, List.getElem_drop, List.getElem_take]
        congr 1
        rw [hplen, Nat.mod_eq_of_lt hclt]
        omega
    · exact ih c hpw.2 (fun x hx => hbd x (by simp [hx]))

lemma seg0_endpoints {m : ℕ} {t : List (Fin (m + 1))} (ht : t.length = m + 1)
    {c0 lastCut : ℕ} (hc0 : c0 < m + 1) (hlast : lastCut < m + 1) :
    let p0 := t.drop (lastCut + 1) ++ t.take (c0 + 1)
    ∃ hp0 : p0 ≠ [],
      (p0.head hp0, p0.getLast hp0) = (getV t.toArray (lastCut + 1), getV t.toArray c0) := by
  intro p0
  have htake_ne : t.take (c0 + 1) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ht] at this
  have hp0 : p0 ≠ [] := List.append_ne_nil_of_right_ne_nil _ htake_ne
  refine ⟨hp0, ?_⟩
  rw [getV_toArray ht, getV_toArray ht]
  apply Prod.ext
  · dsimp only
    by_cases hlt : lastCut + 1 < m + 1
    · have hdrop_ne : t.drop (lastCut + 1) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [ht] at this
        omega
      rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem, List.getElem_drop]
      congr 1
      rw [add_zero, Nat.mod_eq_of_lt hlt]
    · have heq : lastCut + 1 = m + 1 := by omega
      have hdrop : t.drop (lastCut + 1) = [] := by
        rw [List.drop_eq_nil_iff, ht, heq]
      simp only [p0, hdrop, List.nil_append, List.head_eq_getElem, List.getElem_take]
      congr 1
      rw [heq, Nat.mod_self]
  · dsimp only
    rw [my_getLast_append _ _ htake_ne hp0, List.getLast_eq_getElem, List.getElem_take]
    congr 1
    rw [List.length_take, ht, Nat.min_eq_left (by omega), Nat.mod_eq_of_lt hc0]
    omega

/-! Orientation and permutation of segments -/

def applyOrient {V : Type*} (segs : List (List V)) : List ℕ → List Bool → List (List V)
  | idx :: idxs, b :: bs =>
    let p := segs.getD idx []
    (if b then p.reverse else p) :: applyOrient segs idxs bs
  | _, _ => []

lemma orientSegs_val_length {m : ℕ} (segArr : Array (Fin (m + 1) × Fin (m + 1)))
    (pi : List ℕ) (eps : List Bool) :
    (orientSegs segArr pi eps).val.length ≤ pi.length := by
  induction pi generalizing eps with
  | nil => cases eps <;> simp [orientSegs]
  | cons a as ih =>
    cases eps with
    | nil => simp [orientSegs]
    | cons b bs =>
      simp only [orientSegs, List.length_cons]
      have := ih bs
      omega

lemma orientSegs_steps {m : ℕ} (segArr : Array (Fin (m + 1) × Fin (m + 1)))
    (pi : List ℕ) (eps : List Bool) :
    (orientSegs segArr pi eps).steps ≤ 3 * pi.length + 1 := by
  induction pi generalizing eps with
  | nil => simp [orientSegs]
  | cons idx idxs ih =>
    cases eps with
    | nil => simp [orientSegs]
    | cons b bs =>
      have := ih bs
      simp only [orientSegs, List.length_cons]
      omega

lemma orientSegs_eq_applyOrient {m : ℕ} (segs : List (List (Fin (m + 1))))
    (hne : ∀ p ∈ segs, p ≠ [])
    (pi : List ℕ) (eps : List Bool)
    (hpi : ∀ idx ∈ pi, idx < segs.length) :
    (orientSegs (segs.map (segEndpoints 0)).toArray pi eps).val =
      (applyOrient segs pi eps).map (segEndpoints 0) := by
  induction pi generalizing eps with
  | nil =>
    cases eps <;> simp [orientSegs, applyOrient]
  | cons idx idxs ih =>
    cases eps with
    | nil => simp [orientSegs, applyOrient]
    | cons b bs =>
      have hidx : idx < segs.length := hpi idx (by simp)
      simp only [orientSegs, applyOrient, List.map_cons]
      congr 1
      · have hp_ne : segs[idx] ≠ [] := hne _ (List.getElem_mem hidx)
        have hget1 : segs.getD idx [] = segs[idx] := by
          rw [List.getD_eq_getElem _ _ hidx]
        have hget2 : (segs.map (segEndpoints 0)).toArray.getD idx (0, 0) = segEndpoints 0 segs[idx] := by
          have hlt : idx < (segs.map (segEndpoints 0)).toArray.size := by simp [hidx]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
          simp
        rw [hget1, hget2]
        cases b
        · simp
        · simp [segEndpoints_reverse 0 hp_ne]
      · exact ih bs (fun x hx => hpi x (by simp [hx]))

lemma applyOrient_nonempty {V : Type*} (segs : List (List V)) (hne : ∀ p ∈ segs, p ≠ [])
    (pi : List ℕ) (eps : List Bool) (hpi : ∀ idx ∈ pi, idx < segs.length) :
    ∀ p ∈ applyOrient segs pi eps, p ≠ [] := by
  induction pi generalizing eps with
  | nil => cases eps <;> simp [applyOrient]
  | cons idx idxs ih =>
    cases eps with
    | nil => simp [applyOrient]
    | cons b bs =>
      have hidx : idx < segs.length := hpi idx (by simp)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have hpne : segs.getD idx [] ≠ [] := by
          rw [List.getD_eq_getElem _ _ hidx]
          exact hne _ (List.getElem_mem hidx)
        cases b <;> simpa using hpne
      · exact ih bs (fun x hx => hpi x (by simp [hx])) p hp

lemma list_map_getD_range {α : Type*} (d : α) (l : List α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem l d hi2

lemma applyOrient_flatten_perm {V : Type*} (segs : List (List V))
    (pi : List ℕ) (eps : List Bool)
    (hpi : pi.Perm (List.range segs.length)) (heps : eps.length = segs.length) :
    (applyOrient segs pi eps).flatten.Perm segs.flatten := by
  have h1 : ∀ (pi : List ℕ) (eps : List Bool), pi.length = eps.length →
      (applyOrient segs pi eps).flatten.Perm (pi.map (fun i => segs.getD i [])).flatten := by
    intro pi
    induction pi with
    | nil =>
      intro eps hlen
      cases eps <;> simp [applyOrient] at hlen ⊢
    | cons idx idxs ih =>
      intro eps hlen
      cases eps with
      | nil => simp at hlen
      | cons b bs =>
        simp only [applyOrient, List.flatten_cons, List.map_cons]
        have htail := ih bs (by simpa using hlen)
        cases b
        · exact htail.append_left _
        · exact (List.reverse_perm _).append htail
  have hlen : pi.length = eps.length := by rw [hpi.length_eq, List.length_range, heps]
  refine (h1 pi eps hlen).trans ?_
  have hp2 : (pi.map (fun i => segs.getD i [])).Perm segs := by
    have := hpi.map (fun i => segs.getD i [])
    rwa [list_map_getD_range] at this
  exact hp2.flatten

lemma applyOrient_pathEdges_sum {V : Type*} (segs : List (List V))
    (pi : List ℕ) (eps : List Bool)
    (hpi : pi.Perm (List.range segs.length)) (heps : eps.length = segs.length) :
    ((applyOrient segs pi eps).map pathEdges).sum = (segs.map pathEdges).sum := by
  have h1 : ∀ (pi : List ℕ) (eps : List Bool), pi.length = eps.length →
      (applyOrient segs pi eps).map pathEdges = pi.map (fun i => pathEdges (segs.getD i [])) := by
    intro pi
    induction pi with
    | nil =>
      intro eps hlen
      cases eps <;> simp [applyOrient] at hlen ⊢
    | cons idx idxs ih =>
      intro eps hlen
      cases eps with
      | nil => simp at hlen
      | cons b bs =>
        simp only [applyOrient, List.map_cons]
        rw [ih bs (by simpa using hlen)]
        cases b
        · rfl
        · simp [pathEdges_reverse]
  have hlen : pi.length = eps.length := by rw [hpi.length_eq, List.length_range, heps]
  rw [h1 pi eps hlen]
  have hp2 : (pi.map (fun i => pathEdges (segs.getD i []))).Perm (segs.map pathEdges) := by
    have := hpi.map (fun i => pathEdges (segs.getD i []))
    have hrg : (List.range segs.length).map (fun i => pathEdges (segs.getD i [])) =
        segs.map pathEdges := by
      change (List.range segs.length).map (pathEdges ∘ fun i => segs.getD i []) = segs.map pathEdges
      rw [← List.map_map, list_map_getD_range]
    rwa [hrg] at this
  exact hp2.sum_eq

/-! Soundness of hasImprovingKOpt -/

lemma checkCut_sound {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) {t : List (Fin (m + 1))}
    (ht_perm : t.Perm (List.finRange (m + 1)))
    {j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) {cut : List ℕ}
    (hcut_len : cut.length = j) (hcut_pw : cut.Pairwise (· < ·))
    (hcut_bd : ∀ c ∈ cut, c < m + 1)
    (hres : (checkCut w t.toArray (genPerms (List.range (j - 1))).val
      (genBools (j - 1)).val cut).val = true) :
    ∃ U ∈ tours (m + 1), (cycleTour t - U).card ≤ k ∧ tourCost w U < tourCost w (cycleTour t) := by
  have ht_len : t.length = m + 1 := by rw [ht_perm.length_eq, List.length_finRange]
  cases cut with
  | nil => simp at hcut_len; omega
  | cons c0 cs =>
    set lastCut := (c0 :: cs).getLast (List.cons_ne_nil _ _)
    have hc0_lt : c0 < m + 1 := hcut_bd c0 (by simp)
    have hlast_lt : lastCut < m + 1 := hcut_bd lastCut (List.getLast_mem _)
    have hcs_bd : ∀ c ∈ cs, c < m + 1 := fun c hc => hcut_bd c (by simp [hc])
    set p0 := t.drop (lastCut + 1) ++ t.take (c0 + 1)
    set origPs := buildPathSegs t c0 cs
    obtain ⟨hp0, hp0_ep⟩ := seg0_endpoints ht_len hc0_lt hlast_lt
    have horig_ne : ∀ p ∈ origPs, p ≠ [] :=
      buildPathSegs_nonempty c0 cs hcut_pw (fun c hc => by rw [ht_len]; exact hcs_bd c hc)
    have horig_len : origPs.length = j - 1 := by
      simp only [origPs, buildPathSegs_length]
      simp only [List.length_cons] at hcut_len
      omega
    have hsegs_eq : (buildSegs t.toArray lastCut (c0 :: cs)).val =
        (p0.head hp0, p0.getLast hp0) :: origPs.map (segEndpoints 0) := by
      simp only [buildSegs]
      rw [hp0_ep, buildSegs_eq_endpoints ht_len c0 cs hcut_pw hcs_bd]
    unfold checkCut at hres
    dsimp only at hres
    rw [hsegs_eq] at hres
    dsimp only at hres
    rw [anyTimed_val] at hres
    obtain ⟨pi, hpi_mem, hres⟩ := hres
    rw [anyTimed_val] at hres
    obtain ⟨eps, heps_mem, hlt⟩ := hres
    rw [genPerms_mem_iff] at hpi_mem
    rw [genBools_mem_iff] at heps_mem
    rw [decide_eq_true_eq] at hlt
    have hpi_bd : ∀ idx ∈ pi, idx < origPs.length := by
      intro idx hidx
      have := hpi_mem.mem_iff.mp hidx
      rw [List.mem_range] at this
      omega
    rw [orientSegs_eq_applyOrient origPs horig_ne pi eps hpi_bd] at hlt
    rw [chainWeight_val, chainWeight_val] at hlt
    set newPs := applyOrient origPs pi eps
    have hnew_ne : ∀ p ∈ newPs, p ≠ [] := applyOrient_nonempty origPs horig_ne pi eps hpi_bd
    have hflat_orig : p0 ++ origPs.flatten = t.drop (lastCut + 1) ++ t.take (lastCut + 1) := by
      simp only [p0, List.append_assoc]
      congr 1
      exact buildPathSegs_flatten t c0 cs hcut_pw
    have hrot_perm : (p0 ++ origPs.flatten).Perm t := by
      rw [hflat_orig]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hrot_cyc : cycleTour (p0 ++ origPs.flatten) = cycleTour t := by
      rw [hflat_orig, cycleTour_append_comm, List.take_append_drop]
    set uList := p0 ++ newPs.flatten
    have hu_perm : uList.Perm (List.finRange (m + 1)) := by
      have hp1 : newPs.flatten.Perm origPs.flatten :=
        applyOrient_flatten_perm origPs pi eps (by rwa [horig_len]) (by omega)
      exact ((hp1.append_left p0).trans hrot_perm).trans ht_perm
    have hT_eq : cycleTour t = pathEdges p0 + (origPs.map pathEdges).sum +
        joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) := by
      rw [← hrot_cyc]
      exact cycleTour_concat_segs 0 p0 hp0 origPs horig_ne
    have hU_eq : cycleTour uList = pathEdges p0 + (origPs.map pathEdges).sum +
        joinEdges (p0.head hp0) (p0.getLast hp0) (newPs.map (segEndpoints 0)) := by
      have h1 := cycleTour_concat_segs 0 p0 hp0 newPs hnew_ne
      have h2 : (newPs.map pathEdges).sum = (origPs.map pathEdges).sum :=
        applyOrient_pathEdges_sum origPs pi eps (by rwa [horig_len]) (by omega)
      rwa [h2] at h1
    refine ⟨cycleTour uList, mem_tours.mpr ⟨uList, hu_perm, rfl⟩, ?_, ?_⟩
    · rw [hT_eq, hU_eq, cancel_ms]
      calc (joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) -
              joinEdges (p0.head hp0) (p0.getLast hp0) (newPs.map (segEndpoints 0))).card
          ≤ (joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0))).card :=
            Multiset.card_le_card (Multiset.sub_le_self _ _)
        _ = origPs.length + 1 := by rw [joinEdges_card, List.length_map]
        _ ≤ k := by omega
    · rw [hT_eq, hU_eq]
      simp only [tourCost_add]
      exact (add_lt_add_iff_left _).mpr hlt

lemma hasImprovingKOpt_sound {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) {t : List (Fin (m + 1))}
    (ht_perm : t.Perm (List.finRange (m + 1)))
    (hres : (hasImprovingKOpt w k t).val = true) :
    ∃ U ∈ tours (m + 1), (cycleTour t - U).card ≤ k ∧ tourCost w U < tourCost w (cycleTour t) := by
  unfold hasImprovingKOpt at hres
  dsimp only at hres
  rw [anyTimed_val] at hres
  obtain ⟨j, hj_mem, hj_res⟩ := hres
  rw [List.mem_map] at hj_mem
  obtain ⟨d, hd, rfl⟩ := hj_mem
  rw [List.mem_range] at hd
  unfold hasImprovingJOpt at hj_res
  dsimp only at hj_res
  rw [anyTimed_val] at hj_res
  obtain ⟨cut, hcut_mem, hcut_res⟩ := hj_res
  rw [chooseSublists_mem_iff] at hcut_mem
  exact checkCut_sound w ht_perm (by omega) (by omega) hcut_mem.1 hcut_mem.2.1
    (fun c hc => (hcut_mem.2.2 c hc).2) hcut_res

/-! Completeness of hasImprovingKOpt -/

lemma pathEdges_mem_iff {V : Type*} (p : List V) (e : Sym2 V) :
    e ∈ pathEdges p ↔
      ∃ i : ℕ, ∃ hi : i + 1 < p.length, e = s(p[i]'(by omega), p[i + 1]) := by
  induction p with
  | nil => simp [pathEdges]
  | cons a as ih =>
    cases as with
    | nil => simp [pathEdges]
    | cons b bs =>
      rw [pathEdges, Multiset.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, he⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using he⟩
      · rintro ⟨i, hi, he⟩
        cases i with
        | zero => left; simpa using he
        | succ r =>
          right
          exact ⟨r, by simp at hi ⊢; omega, by simpa using he⟩

lemma nodup_sub_card_filter {V : Type*} [DecidableEq V] {l : List V} (hnd : l.Nodup)
    (U : Multiset V) :
    ((l : Multiset V) - U).card = (l.filter (fun e => decide (e ∉ U))).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha_not : Multiset.count a (as : Multiset V) = 0 :=
      Multiset.count_eq_zero.mpr (by simpa using hnd.1)
    by_cases hU : a ∈ U
    · have hcU : 1 ≤ Multiset.count a U := Multiset.count_pos.mpr hU
      have heq : ((a :: as : List V) : Multiset V) - U = (as : Multiset V) - U := by
        ext x
        simp only [Multiset.count_sub, Multiset.coe_count, List.count_cons]
        by_cases hx : x = a
        · subst hx
          have : List.count x as = 0 := List.count_eq_zero.mpr hnd.1
          simp [this]; omega
        · simp [beq_false_of_ne (Ne.symm hx)]
      rw [heq, ih hnd.2, List.filter_cons, if_neg (by simp [hU])]
    · have hcU : Multiset.count a U = 0 := Multiset.count_eq_zero.mpr hU
      have heq : ((a :: as : List V) : Multiset V) - U = a ::ₘ ((as : Multiset V) - U) := by
        ext x
        simp only [Multiset.count_sub, Multiset.count_cons, Multiset.coe_count, List.count_cons]
        by_cases hx : x = a
        · subst hx
          simp [hcU]
        · simp [hx, beq_false_of_ne (Ne.symm hx)]
      rw [heq, Multiset.card_cons, ih hnd.2, List.filter_cons, if_pos (by simp [hU]),
        List.length_cons]

lemma decompose_rem {V : Type*} [DecidableEq V] (segs : List (List V))
    (hseg_ne : ∀ p ∈ segs, p ≠ [])
    (uList acc rem : List V)
    (hu_eq : uList = acc ++ rem)
    (hu_nd : uList.Nodup) (hu_len : 3 ≤ uList.length)
    (hacc_ne : acc ≠ [])
    (unused : List ℕ) (hunused_nd : unused.Nodup)
    (hunused_bd : ∀ idx ∈ unused, idx < segs.length)
    (hrem_perm : rem.Perm (unused.map (fun idx => segs.getD idx [])).flatten)
    (hedges : ∀ idx ∈ unused, ∀ e ∈ pathEdges (segs.getD idx []), e ∈ cycleTour uList) :
    ∃ (pi : List ℕ) (eps : List Bool),
      pi.Perm unused ∧ eps.length = unused.length ∧
      rem = (applyOrient segs pi eps).flatten := by
  induction hn : unused.length generalizing acc rem unused with
  | zero =>
    have hun : unused = [] := List.eq_nil_of_length_eq_zero hn
    subst hun
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hrem_perm.length_eq)
    subst hrem
    exact ⟨[], [], .refl _, rfl, rfl⟩
  | succ r ih =>
    have hun_ne : unused ≠ [] := by intro h; simp [h] at hn
    obtain ⟨idx0, hidx0⟩ := List.exists_mem_of_ne_nil unused hun_ne
    have hrem_ne : rem ≠ [] := by
      intro hnil
      have hlen0 : (unused.map (fun idx => segs.getD idx [])).flatten.length = 0 := by
        rw [← hrem_perm.length_eq, hnil]; rfl
      have hmem0 : segs.getD idx0 [] ∈ unused.map (fun idx => segs.getD idx []) :=
        List.mem_map.mpr ⟨idx0, hidx0, rfl⟩
      have hne0 : segs.getD idx0 [] ≠ [] := by
        rw [List.getD_eq_getElem _ _ (hunused_bd idx0 hidx0)]
        exact hseg_ne _ (List.getElem_mem _)
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne0
      have hz' : z ∈ (unused.map (fun idx => segs.getD idx [])).flatten :=
        List.mem_flatten.mpr ⟨segs.getD idx0 [], hmem0, hz⟩
      have := List.eq_nil_of_length_eq_zero hlen0
      rw [this] at hz'
      simp at hz'
    cases rem with
    | nil => exact absurd rfl hrem_ne
    | cons x rem' =>
      have hx_flat : x ∈ (unused.map (fun idx => segs.getD idx [])).flatten :=
        hrem_perm.mem_iff.mp (by simp)
      obtain ⟨P, hP_mem, hxP⟩ := List.mem_flatten.mp hx_flat
      obtain ⟨idx, hidx_in, rfl⟩ := List.mem_map.mp hP_mem
      set P := segs.getD idx []
      have hP_ne : P ≠ [] := by
        rw [show P = segs[idx]'(hunused_bd idx hidx_in) from List.getD_eq_getElem _ _ _]
        exact hseg_ne _ (List.getElem_mem _)
      have hP_sub_rem : ∀ z ∈ P, z ∈ x :: rem' := fun z hz =>
        hrem_perm.symm.mem_iff.mp (List.mem_flatten.mpr ⟨P, List.mem_map.mpr ⟨idx, hidx_in, rfl⟩, hz⟩)
      have hrem_nd : (x :: rem').Nodup := by
        rw [hu_eq, List.nodup_append] at hu_nd
        exact hu_nd.2.1
      have hdisj_acc : ∀ a ∈ acc, ∀ b ∈ x :: rem', a ≠ b := by
        rw [hu_eq, List.nodup_append] at hu_nd
        exact hu_nd.2.2
      have hP_nd : P.Nodup := by
        have hperm_flat := hrem_perm
        have hflat_nd : (unused.map (fun i => segs.getD i [])).flatten.Nodup :=
          hperm_flat.nodup_iff.mp hrem_nd
        exact (List.nodup_flatten.mp hflat_nd).1 P (List.mem_map.mpr ⟨idx, hidx_in, rfl⟩)
      set uRot := (x :: rem') ++ acc
      have huRot_perm : uRot.Perm uList := by
        rw [hu_eq]; exact List.perm_append_comm
      have huRot_nd : uRot.Nodup := huRot_perm.nodup_iff.mpr hu_nd
      have huRot_len : uRot.length = uList.length := huRot_perm.length_eq
      have huRot_cyc : cycleTour uRot = cycleTour uList := by
        rw [hu_eq]; exact cycleTour_append_comm _ _
      have huRot0 : uRot[0]'(by omega) = x := rfl
      set prev := acc.getLast hacc_ne
      have hprev_in_acc : prev ∈ acc := List.getLast_mem hacc_ne
      have hprev_not_P : prev ∉ P := fun h => hdisj_acc prev hprev_in_acc prev (hP_sub_rem prev h) rfl
      have huRot_last : uRot[(0 + uRot.length - 1) % uRot.length]'(Nat.mod_lt _ (by omega)) = prev := by
        have hidx_last : (0 + uRot.length - 1) % uRot.length = uRot.length - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hidx_last]
        rw [← List.getLast_eq_getElem (by intro h; simp [h] at huRot_len; omega)]
        exact my_getLast_append (x :: rem') acc hacc_ne _
      obtain ⟨pos, hpos_lt, hx_eq⟩ := List.getElem_of_mem hxP
      have hpos_end : pos = 0 ∨ pos + 1 = P.length := by
        by_contra hmid
        push Not at hmid
        have h1 : 0 < pos := by omega
        have h2 : pos + 1 < P.length := by omega
        have he_prev : s(P[pos - 1]'(by omega), x) ∈ cycleTour uRot := by
          rw [huRot_cyc, ← hx_eq]
          have := hedges idx hidx_in s(P[pos - 1]'(by omega), P[pos]) ((pathEdges_mem_iff P _).mpr
            ⟨pos - 1, by omega, by congr 2; omega⟩)
          exact this
        have he_next : s(x, P[pos + 1]) ∈ cycleTour uRot := by
          rw [huRot_cyc, ← hx_eq]
          exact hedges idx hidx_in s(P[pos], P[pos + 1]) ((pathEdges_mem_iff P _).mpr ⟨pos, h2, rfl⟩)
        rw [Sym2.eq_swap] at he_prev
        have hadj1 := (cycleTour_adj_iff huRot_nd (by omega) ⟨0, by omega⟩ (P[pos - 1]'(by omega))).mp (by simpa [huRot0] using he_prev)
        have hadj2 := (cycleTour_adj_iff huRot_nd (by omega) ⟨0, by omega⟩ (P[pos + 1])).mp (by simpa [huRot0] using he_next)
        rw [huRot_last] at hadj1 hadj2
        have hne1 : P[pos - 1]'(by omega) ≠ prev := fun h => hprev_not_P (h ▸ List.getElem_mem _)
        have hne2 : P[pos + 1] ≠ prev := fun h => hprev_not_P (h ▸ List.getElem_mem _)
        have hA : P[pos - 1]'(by omega) = uRot[(0 + 1) % uRot.length]'(Nat.mod_lt _ (by omega)) :=
          hadj1.resolve_right hne1
        have hB : P[pos + 1] = uRot[(0 + 1) % uRot.length]'(Nat.mod_lt _ (by omega)) :=
          hadj2.resolve_right hne2
        have heq_p : P[pos - 1]'(by omega) = P[pos + 1] := hA.trans hB.symm
        have := (List.Nodup.getElem_inj_iff hP_nd).mp heq_p
        omega
      let b : Bool := decide (pos ≠ 0)
      let Q : List V := if b then P.reverse else P
      have hQ_len : Q.length = P.length := by dsimp only [Q]; split_ifs <;> simp
      have hQ_nd : Q.Nodup := by
        dsimp only [Q]; split_ifs
        · exact List.nodup_reverse.mpr hP_nd
        · exact hP_nd
      have hQ_ne : Q ≠ [] := by intro h; simp [h] at hQ_len; exact hP_ne (List.eq_nil_of_length_eq_zero hQ_len.symm)
      have hQ_mem_P : ∀ z ∈ Q, z ∈ P := by
        intro z hz
        dsimp only [Q] at hz; split_ifs at hz
        · exact List.mem_reverse.mp hz
        · exact hz
      have hQ0 : Q[0]'(by omega) = x := by
        dsimp only [Q, b]
        split_ifs with h0
        · rw [List.getElem_reverse]
          have hne0 : pos ≠ 0 := of_decide_eq_true h0
          have : P.length - 1 - 0 = pos := by rcases hpos_end with h | h <;> omega
          simpa [this] using hx_eq
        · have : pos = 0 := by
            by_contra hne0
            exact h0 (decide_eq_true hne0)
          simpa [this] using hx_eq
      have hQ_edges : ∀ k (hk : k + 1 < Q.length), s(Q[k]'(by omega), Q[k + 1]) ∈ cycleTour uRot := by
        intro k hk
        rw [huRot_cyc]
        have hpe : pathEdges Q = pathEdges P := by
          dsimp only [Q]; split_ifs
          · exact pathEdges_reverse P
          · rfl
        have hmem : s(Q[k]'(by omega), Q[k + 1]) ∈ pathEdges P := by
          rw [← hpe, pathEdges_mem_iff]
          exact ⟨k, hk, rfl⟩
        exact hedges idx hidx_in _ hmem
      have hQ_le_rem : Q.length ≤ (x :: rem').length := by
        have hlen_le : P.length ≤ (x :: rem').length := by
          have hsub : P.toFinset ⊆ (x :: rem').toFinset := by
            intro z hz; rw [List.mem_toFinset] at hz ⊢; exact hP_sub_rem z hz
          have hc := Finset.card_le_card hsub
          rwa [List.toFinset_card_of_nodup hP_nd, List.toFinset_card_of_nodup hrem_nd] at hc
        omega
      have hQ_le_u : Q.length ≤ uRot.length := by
        simp only [uRot, List.length_append]
        omega
      have hQ1 : ∀ h : 1 < Q.length, uRot[1]'(by omega) = Q[1] := by
        intro h1
        have he := hQ_edges 0 h1
        rw [hQ0] at he
        have hadj := (cycleTour_adj_iff huRot_nd (by omega) ⟨0, by omega⟩ (Q[1])).mp (by simpa [huRot0] using he)
        rw [huRot_last] at hadj
        have hne : Q[1] ≠ prev := fun h => hprev_not_P (h ▸ hQ_mem_P _ (List.getElem_mem h1))
        have hA := hadj.resolve_right hne
        have hm1 : (0 + 1) % uRot.length = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hm1] using hA.symm
      have hpref := prefix_of_cycleTour huRot_nd (by omega) hQ_nd hQ_le_u
        (fun _ => by rw [huRot0, hQ0]) hQ1 hQ_edges
      have hrem_split : x :: rem' = Q ++ (x :: rem').drop Q.length := by
        have htake : (x :: rem').take Q.length = Q := by
          apply List.ext_getElem
          · simp; exact hQ_le_rem
          · intro k hk1 hk2
            have hk_u : k < uRot.length := by omega
            have h1 : (x :: rem')[k]'(by omega) = uRot[k]'hk_u :=
              (List.getElem_append_left (by omega : k < (x :: rem').length)).symm
            rw [List.getElem_take, h1, hpref k hk2]
        conv_lhs => rw [← List.take_append_drop Q.length (x :: rem'), htake]
      set rem2 := (x :: rem').drop Q.length
      set unused' := unused.erase idx
      have hun_perm : unused.Perm (idx :: unused') := List.perm_cons_erase hidx_in
      have hun'_len : unused'.length = r := by
        have := hun_perm.length_eq
        simp only [List.length_cons] at this
        omega
      have hun'_nd : unused'.Nodup := hunused_nd.erase idx
      have hun'_bd : ∀ i ∈ unused', i < segs.length := fun i hi =>
        hunused_bd i (List.mem_of_mem_erase hi)
      have hrem2_perm : rem2.Perm (unused'.map (fun i => segs.getD i [])).flatten := by
        have h1 : (Q ++ rem2).Perm (P ++ (unused'.map (fun i => segs.getD i [])).flatten) := by
          rw [← hrem_split]
          refine hrem_perm.trans ?_
          have h2 : (unused.map (fun i => segs.getD i [])).Perm
              (P :: unused'.map (fun i => segs.getD i [])) := by
            simpa [P] using hun_perm.map (fun i => segs.getD i [])
          exact h2.flatten
        have hQP : Q.Perm P := by
          dsimp only [Q]; split_ifs
          · exact List.reverse_perm P
          · exact .refl P
        exact (List.perm_append_left_iff P).mp ((hQP.symm.append_right rem2).trans h1)
      have hu_eq2 : uList = (acc ++ Q) ++ rem2 := by
        rw [hu_eq, hrem_split, List.append_assoc]
      have haccQ_ne : acc ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hacc_ne Q
      obtain ⟨pi', eps', hpi'_perm, heps'_len, hrem2_eq⟩ :=
        ih (acc ++ Q) rem2 hu_eq2 haccQ_ne unused' hun'_nd hun'_bd hrem2_perm
          (fun i hi => hedges i (List.mem_of_mem_erase hi)) hun'_len
      refine ⟨idx :: pi', b :: eps', (hpi'_perm.cons idx).trans hun_perm.symm, by simp [heps'_len], ?_⟩
      rw [hrem_split, hrem2_eq]
      simp [applyOrient, Q, P]

lemma hasImprovingKOpt_complete {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (hm : 3 ≤ m) (hk : k < m + 1)
    {t : List (Fin (m + 1))} (ht_perm : t.Perm (List.finRange (m + 1)))
    {U : Tour (m + 1)} (hU_mem : U ∈ tours (m + 1))
    (hdiff : (cycleTour t - U).card ≤ k)
    (hcost : tourCost w U < tourCost w (cycleTour t)) :
    (hasImprovingKOpt w k t).val = true := by
  have ht_len : t.length = m + 1 := by rw [ht_perm.length_eq, List.length_finRange]
  have ht_nd : t.Nodup := ht_perm.nodup_iff.mpr (List.nodup_finRange _)
  have ht_mem : cycleTour t ∈ tours (m + 1) := mem_tours.mpr ⟨t, ht_perm, rfl⟩
  have hne_TU : cycleTour t ≠ U := fun h => lt_irrefl _ (h ▸ hcost)
  have hdiff_ge2 : 2 ≤ (cycleTour t - U).card := by
    by_contra hlt
    exact hne_TU (single_change ht_mem hU_mem (by omega))
  set edgeAt : Fin (m + 1) → Sym2 (Fin (m + 1)) := fun i =>
    s(t[i.val]'(by omega), t[(i.val + 1) % (m + 1)]'(by rw [ht_len]; exact Nat.mod_lt _ (by omega)))
  have hT_map : cycleTour t = (((List.finRange (m + 1)).map edgeAt) : Multiset (Sym2 (Fin (m + 1)))) := by
    rw [cycleTour_eq_finRange_map t (by omega)]
    congr 1
    apply List.ext_getElem
    · simp [ht_len]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, edgeAt]
      congr 2
      simp [ht_len]
  have hT_list_nd : ((List.finRange (m + 1)).map edgeAt).Nodup := by
    have hnd_ms := cycleTour_nodup ht_nd (by omega)
    rw [hT_map] at hnd_ms
    exact Multiset.coe_nodup.mp hnd_ms
  let cut : List ℕ := (List.range (m + 1)).filter (fun i =>
    decide (s(getV t.toArray i, getV t.toArray (i + 1)) ∉ U))
  have hcut_eq_fin : cut = ((List.finRange (m + 1)).filter (fun i => decide (edgeAt i ∉ U))).map Fin.val := by
    have hrg : List.range (m + 1) = (List.finRange (m + 1)).map Fin.val := by
      apply List.ext_getElem <;> simp
    dsimp only [cut]
    rw [hrg, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp_apply, edgeAt, getV_toArray ht_len, Nat.mod_eq_of_lt i.isLt]
  have hcut_len : cut.length = (cycleTour t - U).card := by
    rw [hT_map, nodup_sub_card_filter hT_list_nd U, hcut_eq_fin, List.length_map, List.filter_map]
    rw [List.length_map]
    rfl
  have hcut_pw : cut.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hcut_bd : ∀ c ∈ cut, 0 ≤ c ∧ c < m + 1 := fun c hc =>
    ⟨Nat.zero_le c, List.mem_range.mp (List.mem_filter.mp hc).1⟩
  set j := cut.length
  have hj2 : 2 ≤ j := by omega
  have hjk : j ≤ k := by omega
  have hj_mem : j ∈ (List.range (k - 1)).map (· + 2) := by
    rw [List.mem_map]
    exact ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩
  have hcut_in : cut ∈ (chooseSublists 0 (m + 1) j).val :=
    (chooseSublists_mem_iff 0 (m + 1) j cut).mpr ⟨rfl, hcut_pw, hcut_bd⟩
  cases hcut_eq : cut with
  | nil =>
    have : j = 0 := by simp [j, hcut_eq]
    omega
  | cons c0 cs =>
    set lastCut := (c0 :: cs).getLast (List.cons_ne_nil _ _)
    have hc0_lt : c0 < m + 1 := (hcut_bd c0 (by simp [hcut_eq])).2
    have hlast_lt : lastCut < m + 1 := (hcut_bd lastCut (by rw [hcut_eq]; exact List.getLast_mem _)).2
    have hcs_bd : ∀ c ∈ cs, c < m + 1 := fun c hc => (hcut_bd c (by simp [hcut_eq, hc])).2
    have hpw' : (c0 :: cs).Pairwise (· < ·) := hcut_eq ▸ hcut_pw
    set p0 := t.drop (lastCut + 1) ++ t.take (c0 + 1)
    set origPs := buildPathSegs t c0 cs
    obtain ⟨hp0, hp0_ep⟩ := seg0_endpoints ht_len hc0_lt hlast_lt
    have horig_ne : ∀ p ∈ origPs, p ≠ [] :=
      buildPathSegs_nonempty c0 cs hpw' (fun c hc => by rw [ht_len]; exact hcs_bd c hc)
    have horig_len : origPs.length = j - 1 := by
      simp only [origPs, buildPathSegs_length]
      have : (c0 :: cs).length = j := hcut_eq ▸ rfl
      simp only [List.length_cons] at this
      omega
    have hflat_orig : p0 ++ origPs.flatten = t.drop (lastCut + 1) ++ t.take (lastCut + 1) := by
      simp only [p0, List.append_assoc]
      congr 1
      exact buildPathSegs_flatten t c0 cs hpw'
    have hrot_perm : (p0 ++ origPs.flatten).Perm t := by
      rw [hflat_orig]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hrot_cyc : cycleTour (p0 ++ origPs.flatten) = cycleTour t := by
      rw [hflat_orig, cycleTour_append_comm, List.take_append_drop]
    have hT_eq : cycleTour t = pathEdges p0 + (origPs.map pathEdges).sum +
        joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) := by
      rw [← hrot_cyc]
      exact cycleTour_concat_segs 0 p0 hp0 origPs horig_ne
    have hsegs_eq : (buildSegs t.toArray lastCut (c0 :: cs)).val =
        (p0.head hp0, p0.getLast hp0) :: origPs.map (segEndpoints 0) := by
      simp only [buildSegs]
      rw [hp0_ep, buildSegs_eq_endpoints ht_len c0 cs hpw' hcs_bd]
    have hjoin_not_U : ∀ e ∈ joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)),
        e ∉ U := by
      have hjoin_eq : joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) =
          ((c0 :: cs).map (fun c => s(getV t.toArray c, getV t.toArray (c + 1))) : Multiset _) := by
        have hgen : ∀ (first : Fin (m + 1)) (prev : ℕ) (ls : List ℕ),
            (prev :: ls).Pairwise (· < ·) → (∀ c ∈ ls, c < m + 1) →
            joinEdges first (getV t.toArray prev)
              ((buildPathSegs t prev ls).map (segEndpoints 0)) =
              (((prev :: ls).dropLast.map (fun c => s(getV t.toArray c, getV t.toArray (c + 1)))) : Multiset _) +
                {s(getV t.toArray ((prev :: ls).getLast (List.cons_ne_nil _ _)), first)} := by
          intro first prev ls
          induction ls generalizing prev with
          | nil =>
            intro _ _
            simp [buildPathSegs, joinEdges]
          | cons c ls ih =>
            intro hpw_l hbd_l
            rw [List.pairwise_cons] at hpw_l
            have hc_lt : c < m + 1 := hbd_l c (by simp)
            have hprev_lt : prev < c := hpw_l.1 c (by simp)
            have hseg_ep := buildSegs_eq_endpoints ht_len prev (c :: ls)
              (List.pairwise_cons.mpr hpw_l) hbd_l
            simp only [buildSegs, buildPathSegs, List.map_cons] at hseg_ep ⊢
            have hhead_ep := (List.cons.inj hseg_ep).1.symm
            rw [hhead_ep, joinEdges, ih c hpw_l.2 (fun x hx => hbd_l x (by simp [hx]))]
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.getLast_cons (List.cons_ne_nil _ _), List.map_cons,
              ← Multiset.cons_coe, ← Multiset.singleton_add]
            ac_rfl
        have h1 := hgen (p0.head hp0) c0 cs hpw' hcs_bd
        have hp0_l : p0.getLast hp0 = getV t.toArray c0 := congrArg Prod.snd hp0_ep
        have hp0_h : p0.head hp0 = getV t.toArray (lastCut + 1) := congrArg Prod.fst hp0_ep
        rw [hp0_l, h1, hp0_h]
        have hdl : (c0 :: cs).dropLast ++ [lastCut] = c0 :: cs :=
          List.dropLast_append_getLast (List.cons_ne_nil _ _)
        conv_rhs => rw [← hdl]
        rw [List.map_append, List.map_singleton, ← Multiset.coe_add]
        rfl
      rw [hjoin_eq]
      intro e he
      rw [Multiset.mem_coe, List.mem_map] at he
      obtain ⟨c, hc, rfl⟩ := he
      have hc_cut : c ∈ cut := by rw [hcut_eq]; exact hc
      exact of_decide_eq_true (List.mem_filter.mp hc_cut).2
    have hInternal_in_U : ∀ e ∈ pathEdges p0 + (origPs.map pathEdges).sum, e ∈ U := by
      intro e he
      have heT : e ∈ cycleTour t := by rw [hT_eq]; exact Multiset.mem_add.mpr (Or.inl he)
      have hndT : (cycleTour t).Nodup := cycleTour_nodup ht_nd (by omega)
      rw [hT_eq, Multiset.nodup_add] at hndT
      have he_not_join : e ∉ joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) :=
        fun h => Multiset.disjoint_left.mp hndT.2.2 he h
      by_contra he_not_U
      have hcount_join : (joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0))).card =
          (cycleTour t - U).card := by
        rw [joinEdges_card, List.length_map, horig_len, ← hcut_len]; omega
      -- Since every element of joinEdges is in cycleTour t and not in U, and cycleTour t is nodup,
      -- joinEdges = cycleTour t - U, so e ∈ joinEdges, contradiction!
      have hsub : joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) ≤ cycleTour t - U := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0))
        · have hx1 : Multiset.count x (joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0))) = 1 :=
            Multiset.count_eq_one_of_mem hndT.2.1 hx
          have hxT : Multiset.count x (cycleTour t) = 1 :=
            Multiset.count_eq_one_of_mem (cycleTour_nodup ht_nd (by omega))
              (by rw [hT_eq]; exact Multiset.mem_add.mpr (Or.inr hx))
          have hxU : Multiset.count x U = 0 := Multiset.count_eq_zero.mpr (hjoin_not_U x hx)
          rw [Multiset.count_sub, hx1, hxT, hxU]
        · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
      have heq_sub : joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0)) = cycleTour t - U :=
        Multiset.eq_of_le_of_card_le hsub hcount_join.ge
      have he_sub : e ∈ cycleTour t - U := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        have h1 : Multiset.count e (cycleTour t) = 1 :=
          Multiset.count_eq_one_of_mem (cycleTour_nodup ht_nd (by omega)) heT
        have h0 : Multiset.count e U = 0 := Multiset.count_eq_zero.mpr he_not_U
        omega
      exact he_not_join (heq_sub ▸ he_sub)
    -- Obtain a cyclic list `uList` for `U`, rotated/oriented so `p0` is a prefix of `uList`.
    obtain ⟨u0, hu0_perm, hu0_cyc⟩ := mem_tours.mp hU_mem
    have hp0_nd : p0.Nodup := by
      have hrot_nd : (p0 ++ origPs.flatten).Nodup := hrot_perm.nodup_iff.mpr ht_nd
      exact (List.nodup_append.mp hrot_nd).1
    have hp0_head_mem : p0.head hp0 ∈ u0 := hu0_perm.mem_iff.mpr (List.mem_finRange _)
    obtain ⟨ua, ub, rfl⟩ := List.append_of_mem hp0_head_mem
    set u1 := p0.head hp0 :: (ub ++ ua)
    have hu1_perm : u1.Perm (List.finRange (m + 1)) := by
      have hrot : (ua ++ p0.head hp0 :: ub).Perm u1 := by
        simpa [u1] using List.perm_append_comm (l₁ := ua) (l₂ := p0.head hp0 :: ub)
      exact hrot.symm.trans hu0_perm
    have hu1_cyc : cycleTour u1 = U := by
      rw [← hu0_cyc, cycleTour_append_comm]; rfl
    have hu1_nd : u1.Nodup := hu1_perm.nodup_iff.mpr (List.nodup_finRange _)
    have hu1_len : u1.length = m + 1 := by rw [hu1_perm.length_eq, List.length_finRange]
    have hp0_len_le : p0.length ≤ m + 1 := by
      have := hrot_perm.length_eq
      rw [List.length_append, ht_len] at this
      omega
    have hp0_edges : ∀ idx (hidx : idx + 1 < p0.length),
        s(p0[idx]'(by omega), p0[idx + 1]) ∈ U := fun idx hidx =>
      hInternal_in_U _ (Multiset.mem_add.mpr (Or.inl ((pathEdges_mem_iff p0 _).mpr ⟨idx, hidx, rfl⟩)))
    -- Orient u1 so that if 1 < p0.length, uList[1] = p0[1]
    have ⟨uList, hu_perm, hu_cyc, hu_len, hu0, hu1⟩ :
        ∃ uList : List (Fin (m + 1)),
          uList.Perm (List.finRange (m + 1)) ∧ cycleTour uList = U ∧
          ∃ hu_len : uList.length = m + 1,
            uList[0]'(by omega) = p0.head hp0 ∧
            (∀ h1 : 1 < p0.length, uList[1]'(by omega) = p0[1]) := by
      by_cases h1 : 1 < p0.length
      · have he : s(p0.head hp0, p0[1]) ∈ cycleTour u1 := by
          rw [hu1_cyc, List.head_eq_getElem]
          exact hp0_edges 0 h1
        have hadj := (cycleTour_adj_iff hu1_nd (by omega) ⟨0, by omega⟩ (p0[1])).mp (by simpa [u1] using he)
        have hm1 : (0 + 1) % u1.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hm2 : (0 + u1.length - 1) % u1.length = u1.length - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rcases hadj with hA | hB
        · refine ⟨u1, hu1_perm, hu1_cyc, hu1_len, rfl, fun _ => ?_⟩
          simpa [hm1] using hA.symm
        · set u2 := p0.head hp0 :: (ub ++ ua).reverse
          have hu2_perm : u2.Perm (List.finRange (m + 1)) :=
            ((List.reverse_perm _).cons _).trans hu1_perm
          have hu2_cyc : cycleTour u2 = U := by
            rw [← hu1_cyc]
            simp only [u2, u1, cycleTour]
            exact rev_walk _ _ _
          have hu2_len : u2.length = m + 1 := by rw [hu2_perm.length_eq, List.length_finRange]
          refine ⟨u2, hu2_perm, hu2_cyc, hu2_len, rfl, fun _ => ?_⟩
          have hlen_tail : (ub ++ ua).length = m := by
            have := hu1_len; simp only [u1, List.length_cons] at this; omega
          have h2 : u2[1]'(by omega) = (ub ++ ua)[m - 1]'(by omega) := by
            simp only [u2, List.getElem_cons_succ, List.getElem_reverse]
            congr 1; omega
          have h3 : u1[(0 + u1.length - 1) % u1.length]'(Nat.mod_lt _ (by omega)) =
              (ub ++ ua)[m - 1]'(by omega) := by
            have hidx : (0 + u1.length - 1) % u1.length = (m - 1) + 1 := by
              rw [hu1_len, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hidx, u1, List.getElem_cons_succ]
          rw [h2, ← h3, ← hB]
      · exact ⟨u1, hu1_perm, hu1_cyc, hu1_len, rfl, fun h => absurd h h1⟩
    have hu_nd : uList.Nodup := hu_perm.nodup_iff.mpr (List.nodup_finRange _)
    have hpref0 := prefix_of_cycleTour hu_nd (by omega) hp0_nd (by omega)
      (fun _ => by rw [hu0, List.head_eq_getElem]) hu1 (fun idx hidx => hu_cyc.symm ▸ hp0_edges idx hidx)
    have hu_split : uList = p0 ++ uList.drop p0.length := by
      have htake : uList.take p0.length = p0 := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : p0.length ≤ uList.length)]
        · intro idx hi1 hi2
          rw [List.getElem_take]
          exact hpref0 idx hi2
      conv_lhs => rw [← List.take_append_drop p0.length uList, htake]
    set rem := uList.drop p0.length
    have hrem_perm : rem.Perm ((List.range origPs.length).map (fun idx => origPs.getD idx [])).flatten := by
      rw [list_map_getD_range]
      have h1 : (p0 ++ rem).Perm (p0 ++ origPs.flatten) := by
        rw [← hu_split]
        exact (hu_perm.trans ht_perm.symm).trans hrot_perm.symm
      exact (List.perm_append_left_iff p0).mp h1
    have hseg_edges : ∀ idx ∈ List.range origPs.length,
        ∀ e ∈ pathEdges (origPs.getD idx []), e ∈ cycleTour uList := by
      intro idx hidx e he
      rw [List.mem_range] at hidx
      rw [List.getD_eq_getElem _ _ hidx] at he
      rw [hu_cyc]
      apply hInternal_in_U
      refine Multiset.mem_add.mpr (Or.inr ?_)
      have hmem_pe : pathEdges origPs[idx] ∈ origPs.map pathEdges :=
        List.mem_map.mpr ⟨origPs[idx], List.getElem_mem hidx, rfl⟩
      obtain ⟨l1, l2, hl⟩ := List.append_of_mem hmem_pe
      rw [hl, List.sum_append, List.sum_cons]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl he)))
    obtain ⟨pi, eps, hpi_perm, heps_len, hrem_eq⟩ :=
      decompose_rem origPs horig_ne uList p0 rem hu_split hu_nd (by omega) hp0
        (List.range origPs.length) List.nodup_range (fun i hi => List.mem_range.mp hi)
        hrem_perm hseg_edges
    set newPs := applyOrient origPs pi eps
    have hpi_bd : ∀ idx ∈ pi, idx < origPs.length := fun idx hidx =>
      List.mem_range.mp (hpi_perm.mem_iff.mp hidx)
    have hnew_ne : ∀ p ∈ newPs, p ≠ [] := applyOrient_nonempty origPs horig_ne pi eps hpi_bd
    have hU_eq : U = pathEdges p0 + (origPs.map pathEdges).sum +
        joinEdges (p0.head hp0) (p0.getLast hp0) (newPs.map (segEndpoints 0)) := by
      rw [← hu_cyc, hu_split, hrem_eq]
      have h1 := cycleTour_concat_segs 0 p0 hp0 newPs hnew_ne
      have h2 : (newPs.map pathEdges).sum = (origPs.map pathEdges).sum :=
        applyOrient_pathEdges_sum origPs pi eps hpi_perm (by rw [heps_len, List.length_range])
      rwa [h2] at h1
    have hlt_join : tourCost w (joinEdges (p0.head hp0) (p0.getLast hp0) (newPs.map (segEndpoints 0))) <
        tourCost w (joinEdges (p0.head hp0) (p0.getLast hp0) (origPs.map (segEndpoints 0))) := by
      rw [hU_eq, hT_eq] at hcost
      simp only [tourCost_add] at hcost
      exact lt_of_add_lt_add_left hcost
    unfold hasImprovingKOpt
    dsimp only
    rw [anyTimed_val]
    refine ⟨j, hj_mem, ?_⟩
    unfold hasImprovingJOpt
    dsimp only
    rw [anyTimed_val]
    refine ⟨cut, hcut_in, ?_⟩
    rw [hcut_eq]
    unfold checkCut
    dsimp only
    rw [hsegs_eq]
    dsimp only
    rw [anyTimed_val]
    refine ⟨pi, (genPerms_mem_iff _ _).mpr (by rwa [← horig_len]), ?_⟩
    rw [anyTimed_val]
    refine ⟨eps, (genBools_mem_iff _ _).mpr (by rw [heps_len, List.length_range, horig_len]), ?_⟩
    rw [decide_eq_true_eq, orientSegs_eq_applyOrient origPs horig_ne pi eps hpi_bd,
      chainWeight_val, chainWeight_val]
    exact hlt_join

lemma hasImprovingKOpt_iff {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (hm : 3 ≤ m) (hk : k < m + 1)
    {t : List (Fin (m + 1))} (ht_perm : t.Perm (List.finRange (m + 1))) :
    (hasImprovingKOpt w k t).val = true ↔ ¬ IsKOptimal w k (cycleTour t) := by
  have ht_mem : cycleTour t ∈ tours (m + 1) := mem_tours.mpr ⟨t, ht_perm, rfl⟩
  constructor
  · intro hres hopt
    obtain ⟨U, hU, hd, hlt⟩ := hasImprovingKOpt_sound w ht_perm hres
    exact not_le.mpr hlt (hopt.2 U hU hd)
  · intro hnot
    have hex : ∃ U ∈ tours (m + 1), (cycleTour t - U).card ≤ k ∧
        tourCost w U < tourCost w (cycleTour t) := by
      by_contra hall
      push Not at hall
      exact hnot ⟨ht_mem, fun U hU hd => hall U hU hd⟩
    obtain ⟨U, hU, hd, hlt⟩ := hex
    exact hasImprovingKOpt_complete w hm hk ht_perm hU hd hlt

/-! Runtime bounds for hasImprovingJOpt, hasImprovingKOpt, and verifyKConvex -/

lemma choose_mul_fact_le_pow (n j : ℕ) : n.choose j * j.factorial ≤ n ^ j := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n j

lemma checkCut_steps {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (arr : Array (Fin (m + 1)))
    (j : ℕ) (hj : 2 ≤ j)
    (ps : List (List ℕ)) (hps_len : ps.length = (j - 1).factorial)
    (hps_mem : ∀ pi ∈ ps, pi.length = j - 1)
    (bs : List (List Bool)) (hbs_len : bs.length = 2 ^ (j - 1))
    (cut : List ℕ) (hcut : cut.length = j) :
    (checkCut w arr ps bs cut).steps ≤ 14 * j * (j - 1).factorial * 2 ^ (j - 1) := by
  cases cut with
  | nil => simp at hcut; omega
  | cons c0 cs =>
    have hcs_len : cs.length = j - 1 := by simp at hcut; omega
    unfold checkCut
    dsimp only
    have hsegs_len : (buildSegs arr ((c0 :: cs).getLast (List.cons_ne_nil _ _)) (c0 :: cs)).val.length = j := by
      rw [buildSegs_length]; exact hcut
    have hsegs_st : (buildSegs arr ((c0 :: cs).getLast (List.cons_ne_nil _ _)) (c0 :: cs)).steps = 3 * j + 1 := by
      rw [buildSegs_steps, hcut]
    cases hsv : (buildSegs arr ((c0 :: cs).getLast (List.cons_ne_nil _ _)) (c0 :: cs)).val with
    | nil =>
      rw [hsv] at hsegs_len
      simp at hsegs_len; omega
    | cons seg0 origRest =>
      have hrest_len : origRest.length = j - 1 := by
        rw [hsv, List.length_cons] at hsegs_len; omega
      have hold_st : (chainWeight w seg0.1 seg0.2 origRest).steps = 2 * (j - 1) + 1 := by
        rw [chainWeight_steps, hrest_len]
      have hinner : ∀ pi ∈ ps,
          (anyTimed (fun eps =>
            ⟨decide ((chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).val <
                (chainWeight w seg0.1 seg0.2 origRest).val),
              (orientSegs origRest.toArray pi eps).steps +
                (chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).steps + 1⟩) bs).steps ≤
            6 * j * 2 ^ (j - 1) := by
        intro pi hpi
        have hpi_len : pi.length = j - 1 := hps_mem pi hpi
        have h1 := anyTimed_steps_le (fun eps =>
          ⟨decide ((chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).val <
              (chainWeight w seg0.1 seg0.2 origRest).val),
            (orientSegs origRest.toArray pi eps).steps +
              (chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).steps + 1⟩)
          bs (5 * j - 2) (by
          intro eps _
          have hos := orientSegs_steps origRest.toArray pi eps
          have hos_len := orientSegs_val_length origRest.toArray pi eps
          have hnw := chainWeight_steps w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val
          dsimp only
          omega)
        rw [hbs_len] at h1
        have h2pow : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
        have h5 : 5 * j - 2 + 1 = 5 * j - 1 := by omega
        rw [h5] at h1
        have hmul : 2 ^ (j - 1) * (5 * j - 1) + 2 ^ (j - 1) = 5 * j * 2 ^ (j - 1) := by
          have : (5 * j - 1) + 1 = 5 * j := by omega
          calc 2 ^ (j - 1) * (5 * j - 1) + 2 ^ (j - 1)
              = 2 ^ (j - 1) * ((5 * j - 1) + 1) := by ring
            _ = 2 ^ (j - 1) * (5 * j) := by rw [this]
            _ = 5 * j * 2 ^ (j - 1) := by ring
        have h56 : 5 * j * 2 ^ (j - 1) ≤ 6 * j * 2 ^ (j - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have houter := anyTimed_steps_le (fun pi =>
        anyTimed (fun eps =>
          ⟨decide ((chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).val <
              (chainWeight w seg0.1 seg0.2 origRest).val),
            (orientSegs origRest.toArray pi eps).steps +
              (chainWeight w seg0.1 seg0.2 (orientSegs origRest.toArray pi eps).val).steps + 1⟩) bs)
        ps (6 * j * 2 ^ (j - 1)) hinner
      rw [hps_len] at houter
      dsimp only
      have hfact_pos : 1 ≤ (j - 1).factorial := Nat.factorial_pos _
      have h2pow : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
      have hprod : 1 ≤ (j - 1).factorial * 2 ^ (j - 1) := Nat.mul_pos hfact_pos h2pow
      have hexp : (j - 1).factorial * (6 * j * 2 ^ (j - 1) + 1) =
          6 * j * (j - 1).factorial * 2 ^ (j - 1) + (j - 1).factorial := by ring
      rw [hexp] at houter
      have h7 : 7 * j ≤ 7 * j * (j - 1).factorial * 2 ^ (j - 1) := by
        calc 7 * j = 7 * j * 1 := (mul_one _).symm
          _ ≤ 7 * j * ((j - 1).factorial * 2 ^ (j - 1)) := Nat.mul_le_mul_left _ hprod
          _ = 7 * j * (j - 1).factorial * 2 ^ (j - 1) := by ring
      have hf2 : (j - 1).factorial + 1 ≤ j * (j - 1).factorial * 2 ^ (j - 1) := by
        have h1 : (j - 1).factorial + 1 ≤ 2 * (j - 1).factorial := by omega
        have h2 : 2 * (j - 1).factorial ≤ j * (j - 1).factorial :=
          Nat.mul_le_mul_right _ hj
        calc (j - 1).factorial + 1 ≤ j * (j - 1).factorial := h1.trans h2
          _ = j * (j - 1).factorial * 1 := (mul_one _).symm
          _ ≤ j * (j - 1).factorial * 2 ^ (j - 1) := Nat.mul_le_mul_left _ h2pow
      have h14 : 7 * j * (j - 1).factorial * 2 ^ (j - 1) +
          6 * j * (j - 1).factorial * 2 ^ (j - 1) +
          j * (j - 1).factorial * 2 ^ (j - 1) =
          14 * j * (j - 1).factorial * 2 ^ (j - 1) := by ring
      omega

lemma hasImprovingJOpt_steps {m : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (arr : Array (Fin (m + 1))) (hm : 3 ≤ m)
    (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ m + 1) :
    (hasImprovingJOpt w arr j).steps ≤ 35 * (j + 1) * (2 * (m + 1)) ^ j := by
  unfold hasImprovingJOpt
  dsimp only
  have hcuts_st := chooseSublists_steps 0 (m + 1) j
  rw [Nat.sub_zero, if_pos hjn] at hcuts_st
  have hcuts_len := chooseSublists_length 0 (m + 1) j
  rw [Nat.sub_zero] at hcuts_len
  have hps_st := genPerms_steps (List.range (j - 1))
  rw [List.length_range, show j - 1 + 2 = j + 1 by omega] at hps_st
  have hps_len := genPerms_length (List.range (j - 1))
  rw [List.length_range] at hps_len
  have hbs_st := genBools_steps (j - 1)
  rw [show j - 1 + 1 = j by omega] at hbs_st
  have hbs_len := genBools_length (j - 1)
  have hres := anyTimed_steps_le
    (checkCut w arr (genPerms (List.range (j - 1))).val (genBools (j - 1)).val)
    (chooseSublists 0 (m + 1) j).val
    (14 * j * (j - 1).factorial * 2 ^ (j - 1)) (by
      intro cut hcut
      have hc := (chooseSublists_mem_iff 0 (m + 1) j cut).mp hcut
      exact checkCut_steps w arr j hj2 _ hps_len (fun pi hpi => by
        rw [((genPerms_mem_iff _ _).mp hpi).length_eq, List.length_range]) _ hbs_len cut hc.1)
  rw [hcuts_len] at hres
  have hcho_n1 : (m + 1 + 1).choose j ≤ (2 * (m + 1)) ^ j := by
    calc (m + 1 + 1).choose j ≤ (m + 1 + 1).choose j * j.factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
      _ ≤ (m + 1 + 1) ^ j := choose_mul_fact_le_pow (m + 1 + 1) j
      _ ≤ (2 * (m + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
  have hcuts_bound : (chooseSublists 0 (m + 1) j).steps ≤ 8 * (j + 1) * (2 * (m + 1)) ^ j :=
    hcuts_st.trans (Nat.mul_le_mul_left (8 * (j + 1)) hcho_n1)
  have hfact_le : j.factorial ≤ (m + 1) ^ j := by
    have h1 := choose_mul_fact_le_pow (m + 1) j
    have h2 : 1 ≤ (m + 1).choose j := Nat.choose_pos hjn
    nlinarith
  have hpow_le : (m + 1) ^ j ≤ (2 * (m + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
  have hfact1 : (j + 1).factorial ≤ (j + 1) * (2 * (m + 1)) ^ j := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_left (j + 1) (hfact_le.trans hpow_le)
  have hps_bound : (genPerms (List.range (j - 1))).steps ≤ 4 * (j + 1) * (2 * (m + 1)) ^ j := by
    calc (genPerms (List.range (j - 1))).steps ≤ 4 * (j + 1).factorial := hps_st
      _ ≤ 4 * ((j + 1) * (2 * (m + 1)) ^ j) := Nat.mul_le_mul_left 4 hfact1
      _ = 4 * (j + 1) * (2 * (m + 1)) ^ j := by ring
  have h2j : 2 ^ j ≤ (2 * (m + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
  have hbs_bound : (genBools (j - 1)).steps ≤ 4 * (j + 1) * (2 * (m + 1)) ^ j := by
    have h1 : 4 * 2 ^ j ≤ 4 * (2 * (m + 1)) ^ j := Nat.mul_le_mul_left 4 h2j
    have h2 : 4 * (2 * (m + 1)) ^ j ≤ 4 * (j + 1) * (2 * (m + 1)) ^ j := by
      have : 1 ≤ j + 1 := by omega
      nlinarith [Nat.one_le_pow j (2 * (m + 1)) (by omega)]
    exact (hbs_st.trans h1).trans h2
  have hmain_prod : (m + 1).choose j * (j - 1).factorial * 2 ^ (j - 1) ≤ (2 * (m + 1)) ^ j := by
    have h1 : (m + 1).choose j * (j - 1).factorial ≤ (m + 1).choose j * j.factorial :=
      Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    have h2 : (m + 1).choose j * (j - 1).factorial ≤ (m + 1) ^ j :=
      h1.trans (choose_mul_fact_le_pow (m + 1) j)
    have h3 : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    calc (m + 1).choose j * (j - 1).factorial * 2 ^ (j - 1)
        ≤ (m + 1) ^ j * 2 ^ j := Nat.mul_le_mul h2 h3
      _ = (2 * (m + 1)) ^ j := by rw [← mul_pow, mul_comm]
  have h2n_pos : 1 ≤ (2 * (m + 1)) ^ j := Nat.one_le_pow j (2 * (m + 1)) (by omega)
  have hcho_le : (m + 1).choose j ≤ (2 * (m + 1)) ^ j :=
    (Nat.choose_le_choose j (Nat.le_succ (m + 1))).trans hcho_n1
  have hres_bound : (anyTimed (checkCut w arr (genPerms (List.range (j - 1))).val
      (genBools (j - 1)).val) (chooseSublists 0 (m + 1) j).val).steps ≤
      16 * (j + 1) * (2 * (m + 1)) ^ j := by
    have hterm1 : (m + 1).choose j * (14 * j * (j - 1).factorial * 2 ^ (j - 1)) =
        14 * j * ((m + 1).choose j * (j - 1).factorial * 2 ^ (j - 1)) := by ring
    have hterm1_le : (m + 1).choose j * (14 * j * (j - 1).factorial * 2 ^ (j - 1)) ≤
        14 * j * (2 * (m + 1)) ^ j := by
      rw [hterm1]
      exact Nat.mul_le_mul_left (14 * j) hmain_prod
    have hexpand : (m + 1).choose j * (14 * j * (j - 1).factorial * 2 ^ (j - 1) + 1) + 1 =
        (m + 1).choose j * (14 * j * (j - 1).factorial * 2 ^ (j - 1)) + (m + 1).choose j + 1 := by ring
    rw [hexpand] at hres
    have hj_le : 14 * j * (2 * (m + 1)) ^ j + (2 * (m + 1)) ^ j + (2 * (m + 1)) ^ j ≤
        16 * (j + 1) * (2 * (m + 1)) ^ j := by
      have : 14 * j + 1 + 1 ≤ 16 * (j + 1) := by omega
      nlinarith
    omega
  have htot : 8 * (j + 1) * (2 * (m + 1)) ^ j + 4 * (j + 1) * (2 * (m + 1)) ^ j +
      4 * (j + 1) * (2 * (m + 1)) ^ j + 16 * (j + 1) * (2 * (m + 1)) ^ j ≤
      35 * (j + 1) * (2 * (m + 1)) ^ j := by
    have : (8 + 4 + 4 + 16) * ((j + 1) * (2 * (m + 1)) ^ j) ≤
        35 * ((j + 1) * (2 * (m + 1)) ^ j) := Nat.mul_le_mul_right _ (by omega)
    linarith
  omega

lemma geom_sum_le (a k : ℕ) (ha : 2 ≤ a) :
    ((List.range (k + 1)).map (fun j => a ^ j)).sum ≤ 2 * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have hmul : 2 * a ^ k ≤ a ^ k * a := by
      rw [mul_comm (a ^ k) a]
      exact Nat.mul_le_mul_right (a ^ k) ha
    omega

lemma hasImprovingKOpt_steps {m k : ℕ} {R : Type*} [AddCommMonoid R] [LinearOrder R] [DecidableLT R]
    (w : Sym2 (Fin (m + 1)) → R) (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkn : k < m + 1)
    (t : List (Fin (m + 1))) (ht : t.length = m + 1) :
    (hasImprovingKOpt w k t).steps ≤ 74 * (k + 1) * (2 * (m + 1)) ^ k := by
  unfold hasImprovingKOpt
  dsimp only
  have h1 := anyTimed_steps_sum (hasImprovingJOpt w t.toArray) ((List.range (k - 1)).map (· + 2))
  have hsum_le : (((List.range (k - 1)).map (· + 2)).map
      (fun j => (hasImprovingJOpt w t.toArray j).steps + 1)).sum ≤
      36 * (k + 1) * ((List.range (k + 1)).map (fun j => (2 * (m + 1)) ^ j)).sum := by
    have hle1 : (((List.range (k - 1)).map (· + 2)).map
        (fun j => (hasImprovingJOpt w t.toArray j).steps + 1)).sum ≤
        (((List.range (k - 1)).map (· + 2)).map
          (fun j => 36 * (k + 1) * (2 * (m + 1)) ^ j)).sum := by
      apply List.sum_le_sum
      intro j hj
      rw [List.mem_map] at hj
      obtain ⟨d, hd, rfl⟩ := hj
      rw [List.mem_range] at hd
      have hs := hasImprovingJOpt_steps w t.toArray hm (d + 2) (by omega) (by omega)
      have hpos : 1 ≤ (2 * (m + 1)) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
      have hd_le : 35 * (d + 2 + 1) ≤ 35 * (k + 1) := by omega
      have hmul : 35 * (d + 2 + 1) * (2 * (m + 1)) ^ (d + 2) ≤
          35 * (k + 1) * (2 * (m + 1)) ^ (d + 2) := Nat.mul_le_mul_right _ hd_le
      have h1le : 1 ≤ (k + 1) * (2 * (m + 1)) ^ (d + 2) := Nat.mul_pos (by omega) hpos
      have h36 : 35 * (k + 1) * (2 * (m + 1)) ^ (d + 2) + (k + 1) * (2 * (m + 1)) ^ (d + 2) =
          36 * (k + 1) * (2 * (m + 1)) ^ (d + 2) := by ring
      omega
    have hpull : ∀ (c : ℕ) (ls : List ℕ), (ls.map (fun j => c * (2 * (m + 1)) ^ j)).sum =
        c * (ls.map (fun j => (2 * (m + 1)) ^ j)).sum := by
      intro c ls
      induction ls with
      | nil => simp
      | cons a as iha =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, iha]
        ring
    rw [hpull] at hle1
    refine hle1.trans (Nat.mul_le_mul_left _ ?_)
    have hrg : List.range (k + 1) = 0 :: 1 :: (List.range (k - 1)).map (· + 2) := by
      rw [show k + 1 = (k - 1) + 2 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      rfl
    rw [hrg]
    simp only [List.map_cons, List.sum_cons]
    omega
  have hgeom := geom_sum_le (2 * (m + 1)) k (by omega)
  have hmul_geom : 36 * (k + 1) * ((List.range (k + 1)).map (fun j => (2 * (m + 1)) ^ j)).sum ≤
      72 * (k + 1) * (2 * (m + 1)) ^ k := by
    calc 36 * (k + 1) * ((List.range (k + 1)).map (fun j => (2 * (m + 1)) ^ j)).sum
        ≤ 36 * (k + 1) * (2 * (2 * (m + 1)) ^ k) := Nat.mul_le_mul_left _ hgeom
      _ = 72 * (k + 1) * (2 * (m + 1)) ^ k := by ring
  have h2n_ge : m + 1 ≤ (2 * (m + 1)) ^ k := by
    calc m + 1 ≤ 2 * (m + 1) := by omega
      _ = (2 * (m + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (2 * (m + 1)) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h2n_pos : 1 ≤ (2 * (m + 1)) ^ k := Nat.one_le_pow _ _ (by omega)
  have htail : m + 1 + (k - 1) + 1 ≤ 2 * (k + 1) * (2 * (m + 1)) ^ k := by
    have hk_le : k ≤ (k + 1) * (2 * (m + 1)) ^ k := by
      calc k ≤ k + 1 := by omega
        _ = (k + 1) * 1 := (mul_one _).symm
        _ ≤ (k + 1) * (2 * (m + 1)) ^ k := Nat.mul_le_mul_left _ h2n_pos
    have hn_le : m + 1 ≤ (k + 1) * (2 * (m + 1)) ^ k := by
      calc m + 1 ≤ (2 * (m + 1)) ^ k := h2n_ge
        _ = 1 * (2 * (m + 1)) ^ k := (one_mul _).symm
        _ ≤ (k + 1) * (2 * (m + 1)) ^ k := Nat.mul_le_mul_right _ (by omega)
    have h2eq : 2 * (k + 1) * (2 * (m + 1)) ^ k =
        (k + 1) * (2 * (m + 1)) ^ k + (k + 1) * (2 * (m + 1)) ^ k := by ring
    omega
  have h74 : 72 * (k + 1) * (2 * (m + 1)) ^ k + 2 * (k + 1) * (2 * (m + 1)) ^ k =
      74 * (k + 1) * (2 * (m + 1)) ^ k := by ring
  simp only [List.length_map, List.length_range, ht]
  omega

/-! Final assembly of Conjunct 3 (verifyKConvex correctness and runtime bounds) -/

lemma verifyKConvex_all {R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    [DecidableLT R] (n k : ℕ) (w : Sym2 (Fin n) → R) :
    ((verifyKConvex w k).val = true ↔ ∃! t, IsKOptimal w k t) ∧
    ((n ≤ 3 ∨ k ≤ 1) → (verifyKConvex w k).steps ≤ 1) ∧
    ((4 ≤ n ∧ 2 ≤ k ∧ k < n) →
      (verifyKConvex w k).steps ≤ 80 * (k + 1) * (2 * n) ^ k * (n - 1).factorial) ∧
    ((4 ≤ n ∧ n ≤ k) →
      (verifyKConvex w k).steps ≤ 6 * (n + 1).factorial) := by
  by_cases hn3 : n ≤ 3
  · unfold verifyKConvex
    rw [if_pos hn3]
    refine ⟨⟨fun _ => unique_kOpt_of_le_three w hn3, fun _ => rfl⟩,
      fun _ => le_rfl, fun h => by omega, fun h => by omega⟩
  · by_cases hk1 : k ≤ 1
    · unfold verifyKConvex
      rw [if_neg hn3, if_pos hk1]
      refine ⟨⟨fun h => by simp at h, fun h => absurd h (not_unique_of_le_one n k w (by omega) hk1)⟩,
        fun _ => le_rfl, fun h => by omega, fun h => by omega⟩
    · cases n with
      | zero => omega
      | succ m =>
        have hm3 : 3 ≤ m := by omega
        have hk2 : 2 ≤ k := by omega
        unfold verifyKConvex
        rw [if_neg hn3, if_neg hk1]
        dsimp only
        by_cases hkn : m + 1 ≤ k
        · rw [if_pos hkn]
          dsimp only
          refine ⟨hasUniqueMinCost_canonical_iff w hm3 hkn,
            fun h => by omega, fun h => by omega, fun _ => ?_⟩
          have hcts := canonicalTours_steps m hm3
          have hmin := hasUniqueMinCost_steps w (canonicalTours (m + 1)).val
            (fun t ht => canonicalTours_length_mem ht)
          have hlen := canonicalTours_length_le m
          have hfact : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; ring
          have hpos : 1 ≤ m.factorial := Nat.factorial_pos m
          have hle2 : (canonicalTours (m + 1)).val.length * (2 * (m + 1) + 3) + 1 ≤ (m + 2).factorial := by
            have h1 : (canonicalTours (m + 1)).val.length * (2 * (m + 1) + 3) ≤
                m.factorial * (2 * (m + 1) + 3) := Nat.mul_le_mul_right _ hlen
            have h2 : m.factorial * (2 * (m + 1) + 3) + m.factorial =
                (2 * m + 6) * m.factorial := by ring
            have h3 : (2 * m + 6) * m.factorial ≤ (m + 2) * (m + 1) * m.factorial :=
              Nat.mul_le_mul_right _ (by nlinarith)
            rw [hfact]
            omega
          have h6 : (m + 1 + 1).factorial = (m + 2).factorial := rfl
          rw [h6]
          omega
        · rw [if_neg hkn]
          dsimp only
          have hkn_lt : k < m + 1 := by omega
          refine ⟨?_, fun h => by omega, fun _ => ?_, fun h => by omega⟩
          · set cts := (canonicalTours (m + 1)).val
            rw [hasUniqueTimed_val, zero_add]
            have hpred : ∀ t ∈ cts,
                (!(hasImprovingKOpt w k t).val) = true ↔ IsKOptimal w k (cycleTour t) := by
              intro t ht
              rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                hasImprovingKOpt_iff w hm3 hkn_lt (canonicalTours_perm ht), not_not]
            have hnd : cts.Nodup := canonicalTours_nodup m
            have hinj : ∀ t₁ ∈ cts, ∀ t₂ ∈ cts, cycleTour t₁ = cycleTour t₂ → t₁ = t₂ :=
              fun t₁ h1 t₂ h2 => canonicalTours_inj (by omega) h1 h2
            have hsurj : ∀ T ∈ tours (m + 1), ∃ t ∈ cts, cycleTour t = T :=
              fun T hT => canonicalTours_surj (by omega) hT
            constructor
            · intro hlen1
              obtain ⟨t, ht_eq⟩ := List.length_eq_one_iff.mp hlen1
              have ht_f : t ∈ cts.filter (fun x => !(hasImprovingKOpt w k x).val) := by
                rw [ht_eq]; simp
              obtain ⟨ht_cts, ht_p⟩ := List.mem_filter.mp ht_f
              refine ⟨cycleTour t, (hpred t ht_cts).mp ht_p, fun U hU => ?_⟩
              obtain ⟨u, hu_cts, rfl⟩ := hsurj U hU.1
              have hu_f : u ∈ cts.filter (fun x => !(hasImprovingKOpt w k x).val) :=
                List.mem_filter.mpr ⟨hu_cts, (hpred u hu_cts).mpr hU⟩
              rw [ht_eq, List.mem_singleton] at hu_f
              rw [hu_f]
            · rintro ⟨T, hT, huniq⟩
              obtain ⟨t, ht_cts, rfl⟩ := hsurj T hT.1
              have hfilt : cts.filter (fun x => !(hasImprovingKOpt w k x).val) = [t] := by
                have hsub : ∀ x ∈ cts.filter (fun x => !(hasImprovingKOpt w k x).val), x = t := by
                  intro x hx
                  obtain ⟨hx_cts, hx_p⟩ := List.mem_filter.mp hx
                  exact hinj x hx_cts t ht_cts (huniq _ ((hpred x hx_cts).mp hx_p))
                have hnd_f := hnd.filter (fun x => !(hasImprovingKOpt w k x).val)
                have hmem_t : t ∈ cts.filter (fun x => !(hasImprovingKOpt w k x).val) :=
                  List.mem_filter.mpr ⟨ht_cts, (hpred t ht_cts).mpr hT⟩
                cases hf : cts.filter (fun x => !(hasImprovingKOpt w k x).val) with
                | nil => rw [hf] at hmem_t; simp at hmem_t
                | cons a as =>
                  rw [hf] at hsub hnd_f
                  have ha : a = t := hsub a (by simp)
                  subst ha
                  cases as with
                  | nil => rfl
                  | cons b bs =>
                    have hb : b = a := hsub b (by simp)
                    subst hb
                    simp at hnd_f
              rw [hfilt]; rfl
          · have hcts := canonicalTours_steps m hm3
            have hlen := canonicalTours_length_le m
            have hres := hasUniqueTimed_steps_le
              (fun t => ⟨!(hasImprovingKOpt w k t).val, (hasImprovingKOpt w k t).steps + 1⟩)
              0 (canonicalTours (m + 1)).val (74 * (k + 1) * (2 * (m + 1)) ^ k + 1) (by
                intro t ht
                dsimp only
                have := hasImprovingKOpt_steps w hm3 hk2 hkn_lt t (canonicalTours_length_mem ht)
                omega)
            have hfact : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
              rw [Nat.factorial_succ, Nat.factorial_succ]; ring
            have hpow2 : (m + 2) * (m + 1) ≤ (2 * (m + 1)) ^ k := by
              calc (m + 2) * (m + 1) ≤ (2 * (m + 1)) * (2 * (m + 1)) := by nlinarith
                _ = (2 * (m + 1)) ^ 2 := by ring
                _ ≤ (2 * (m + 1)) ^ k := Nat.pow_le_pow_right (by omega) hk2
            have hcts_le : 5 * (m + 2).factorial ≤ 5 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial := by
              rw [hfact]
              have h1 : (m + 2) * (m + 1) * m.factorial ≤ (2 * (m + 1)) ^ k * m.factorial :=
                Nat.mul_le_mul_right _ hpow2
              have h2 : (2 * (m + 1)) ^ k * m.factorial ≤ (k + 1) * (2 * (m + 1)) ^ k * m.factorial := by
                have : 1 ≤ k + 1 := by omega
                have := Nat.mul_le_mul_right ((2 * (m + 1)) ^ k * m.factorial) this
                linarith
              linarith
            have hpow_pos : 1 ≤ (2 * (m + 1)) ^ k := Nat.one_le_pow _ _ (by omega)
            have hfact_pos : 1 ≤ m.factorial := Nat.factorial_pos m
            have hres_le : (canonicalTours (m + 1)).val.length *
                (74 * (k + 1) * (2 * (m + 1)) ^ k + 1 + 1) + 1 ≤
                75 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial := by
              have h1 : (canonicalTours (m + 1)).val.length *
                  (74 * (k + 1) * (2 * (m + 1)) ^ k + 1 + 1) ≤
                  m.factorial * (74 * (k + 1) * (2 * (m + 1)) ^ k + 2) :=
                Nat.mul_le_mul_right _ hlen
              have h2 : 3 ≤ (k + 1) * (2 * (m + 1)) ^ k := by
                have : 3 ≤ k + 1 := by omega
                calc 3 ≤ k + 1 := this
                  _ = (k + 1) * 1 := (mul_one _).symm
                  _ ≤ (k + 1) * (2 * (m + 1)) ^ k := Nat.mul_le_mul_left _ hpow_pos
              have h3 : m.factorial * 3 ≤ m.factorial * ((k + 1) * (2 * (m + 1)) ^ k) :=
                Nat.mul_le_mul_left _ h2
              have hexp : 75 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial =
                  m.factorial * (74 * (k + 1) * (2 * (m + 1)) ^ k) +
                  m.factorial * ((k + 1) * (2 * (m + 1)) ^ k) := by ring
              have hexp2 : m.factorial * (74 * (k + 1) * (2 * (m + 1)) ^ k + 2) + m.factorial =
                  m.factorial * (74 * (k + 1) * (2 * (m + 1)) ^ k) + m.factorial * 3 := by ring
              omega
            have h80 : 5 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial +
                75 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial =
                80 * (k + 1) * (2 * (m + 1)) ^ k * m.factorial := by ring
            simp only [Nat.add_sub_cancel]
            omega

end JOpt

end OMA.P_mo_231671_c3

open OMA.S_mo_231671_c3 OMA.P_mo_231671_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_231671_c3.main := by
  refine ⟨fun k hk => Grid.part1_main k hk, ?_, ?_, ?_⟩
  · intro R _ _ n k w hn hk
    exact not_unique_of_le_one n k w hn hk
  · intro R _ _ _ _ n k w
    exact verifyKConvex_all n k w
  · intro R _ _ n k w huniq
    exact unique_is_global_opt w huniq
