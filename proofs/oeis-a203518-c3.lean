import OMAStatements.S_oeis_a203518_c3

namespace OMA.P_oeis_a203518_c3

open Finset
open OMA.S_oeis_a203518_c3

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Count equal pairs by partitioning the residue interval in two. -/
private def residuePairs (lo : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | 0, xs, ys => xs.count lo * ys.count lo
  | d + 1, xs, ys =>
    if xs.isEmpty || ys.isEmpty then 0
    else
      let mid := lo + 2 ^ d
      residuePairs lo d (xs.filter (fun x => x < mid)) (ys.filter (fun y => y < mid)) +
      residuePairs mid d (xs.filter (fun x => mid ≤ x)) (ys.filter (fun y => mid ≤ y))

private lemma residuePairs_eq (lo d : ℕ) (xs ys : List ℕ) :
    residuePairs lo d xs ys =
      ∑ r ∈ Ico lo (lo + 2 ^ d), xs.count r * ys.count r := by
  induction d generalizing lo xs ys with
  | zero => simp [residuePairs, Nat.Ico_succ_singleton]
  | succ d ih =>
    cases xs with
    | nil => simp [residuePairs]
    | cons x xs =>
      cases ys with
      | nil => simp [residuePairs]
      | cons y ys =>
        simp only [residuePairs, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, if_false]
        rw [ih, ih]
        simp only [pow_succ, Nat.mul_two, ← Nat.add_assoc]
        rw [← sum_Ico_consecutive _ (Nat.le_add_right lo (2 ^ d))
          (Nat.le_add_right (lo + 2 ^ d) (2 ^ d))]
        congr 1 <;> apply sum_congr rfl <;> intro r hr
        · have h : r < lo + 2 ^ d := (mem_Ico.mp hr).2
          simp [List.count_filter, h]
        · have h : lo + 2 ^ d ≤ r := (mem_Ico.mp hr).1
          simp [List.count_filter, h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_map_range (n r : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).count r = ∑ i ∈ range n, if f i = r then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, sum_range_succ]
    simp [List.count_cons]

private def fibResidue (m i : ℕ) : ℕ := Nat.fib (i + 2) % m

private def residues (m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, a, b => a :: residues m n b ((a + b) % m)

private lemma residues_eq (m n k : ℕ) :
    residues m n (Nat.fib k % m) (Nat.fib (k + 1) % m) =
      (List.range n).map (fun i => Nat.fib (i + k) % m) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [residues, ← Nat.add_mod, ← Nat.fib_add_two, ih (k + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.zero_add, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_right_comm i, Nat.add_assoc]

private def negativeResidue (m x : ℕ) : ℕ := (m - x) % m

private def computedCount (m d n : ℕ) : ℕ :=
  let xs := residues m n (1 % m) (2 % m)
  residuePairs 0 d xs (xs.map (negativeResidue m))

private lemma eq_negative_iff (m a b : ℕ) (hm : 0 < m) :
    a % m = negativeResidue m (b % m) ↔ m ∣ a + b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, negativeResidue]
  have hr := Nat.mod_lt a hm
  have hs := Nat.mod_lt b hm
  generalize a % m = r at *
  generalize b % m = s at *
  have hsum : (r + s) % m = if r + s < m then r + s else r + s - m := by
    split <;> rename_i h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : m ≤ r + s), Nat.mod_eq_of_lt (by omega)]
  rw [hsum]
  by_cases hz : s = 0
  · subst s
    simp [hr]
  · rw [Nat.mod_eq_of_lt (by omega : m - s < m)]
    split <;> omega

private def term (i j : ℕ) : ℕ := Nat.fib (i + 2) + Nat.fib (j + 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_correct (m d n : ℕ) (hm : 0 < m) (hd : m ≤ 2 ^ d) :
    computedCount m d n =
      ∑ i ∈ range n, ∑ j ∈ range n, if m ∣ term i j then 1 else 0 := by
  unfold computedCount
  have hres : residues m n (1 % m) (2 % m) = (List.range n).map (fibResidue m) := by
    exact residues_eq m n 2
  rw [hres, residuePairs_eq, List.map_map]
  simp_rw [count_map_range, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hi : fibResidue m i ∈ Ico 0 (0 + 2 ^ d) :=
    mem_Ico.mpr ⟨Nat.zero_le _, by simpa [fibResidue] using (Nat.mod_lt (Nat.fib (i + 2)) hm).trans_le hd⟩
  simp_rw [@eq_comm _ (fibResidue m i), ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', if_pos hi]
  change (if negativeResidue m (Nat.fib (j + 2) % m) = Nat.fib (i + 2) % m
      then 1 else 0) = if m ∣ Nat.fib (i + 2) + Nat.fib (j + 2) then 1 else 0
  have he : negativeResidue m (Nat.fib (j + 2) % m) = Nat.fib (i + 2) % m ↔
      m ∣ Nat.fib (i + 2) + Nat.fib (j + 2) :=
    eq_comm.trans (eq_negative_iff _ _ _ hm)
  simp only [he]

private lemma term_ne_zero (i j : ℕ) : term i j ≠ 0 := by
  unfold term
  have hi : 0 < Nat.fib (i + 2) := Nat.fib_pos.mpr (by omega)
  omega

private lemma term_comm (i j : ℕ) : term i j = term j i := by
  unfold term
  exact Nat.add_comm _ _

private lemma val_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 11 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 11 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValNat.mul (h i (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hs), ih hs]

private lemma twice_triangle_le_square (f : ℕ → ℕ → ℕ) (comm : ∀ i j, f i j = f j i)
    (n : ℕ) :
    2 * (∑ j ∈ range n, ∑ i ∈ range j, f i j) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have square :
        (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j) =
          (∑ i ∈ range n, ∑ j ∈ range n, f i j) +
            (∑ i ∈ range n, f i n) + (∑ j ∈ range n, f n j) + f n n := by
      simp_rw [sum_range_succ (n := n), sum_add_distrib]
      omega
    have row : (∑ j ∈ range n, f n j) = ∑ j ∈ range n, f j n :=
      sum_congr rfl (fun j _ => comm _ _)
    rw [square, row]
    omega

private lemma sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
                 simp

private lemma no_seventh {n : ℕ}
    (h : computedCount (11 ^ 7) 25 n = 0)
    {i j : ℕ} (hi : i ∈ range n) (hj : j ∈ range n) :
    ¬ 11 ^ 7 ∣ term i j := by
  rw [count_correct _ _ _ (by decide) (by decide)] at h
  intro hd
  have h1 : (if 11 ^ 7 ∣ term i j then 1 else 0) ≤
      ∑ k ∈ range n, if 11 ^ 7 ∣ term i k then 1 else 0 :=
    single_le_sum (f := fun k => if 11 ^ 7 ∣ term i k then 1 else 0)
      (fun _ _ => Nat.zero_le _) hj
  have h2 : (∑ k ∈ range n, if 11 ^ 7 ∣ term i k then 1 else 0) ≤
      ∑ l ∈ range n, ∑ k ∈ range n, if 11 ^ 7 ∣ term l k then 1 else 0 :=
    single_le_sum (f := fun l => ∑ k ∈ range n, if 11 ^ 7 ∣ term l k then 1 else 0)
      (fun _ _ => Nat.zero_le _) hi
  rw [if_pos hd] at h1
  omega

private lemma val_eq_indicators {t : ℕ} (ht : t ≠ 0) (h7 : ¬ 11 ^ 7 ∣ t) :
    padicValNat 11 t =
      (if 11 ^ 1 ∣ t then 1 else 0) + (if 11 ^ 2 ∣ t then 1 else 0) +
      (if 11 ^ 3 ∣ t then 1 else 0) + (if 11 ^ 4 ∣ t then 1 else 0) +
      (if 11 ^ 5 ∣ t then 1 else 0) + (if 11 ^ 6 ∣ t then 1 else 0) := by
  simp_rw [padicValNat_dvd_iff_le ht] at h7 ⊢
  interval_cases padicValNat 11 t <;> decide

private lemma square_val_eq (n : ℕ) (h7 : computedCount (11 ^ 7) 25 n = 0) :
    (∑ i ∈ range n, ∑ j ∈ range n, padicValNat 11 (term i j)) =
      computedCount (11 ^ 1) 4 n + computedCount (11 ^ 2) 7 n +
      computedCount (11 ^ 3) 11 n + computedCount (11 ^ 4) 14 n +
      computedCount (11 ^ 5) 18 n + computedCount (11 ^ 6) 21 n := by
  rw [count_correct (11 ^ 1) 4 n (by decide) (by decide),
    count_correct (11 ^ 2) 7 n (by decide) (by decide),
    count_correct (11 ^ 3) 11 n (by decide) (by decide),
    count_correct (11 ^ 4) 14 n (by decide) (by decide),
    count_correct (11 ^ 5) 18 n (by decide) (by decide),
    count_correct (11 ^ 6) 21 n (by decide) (by decide)]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    val_eq_indicators (term_ne_zero _ _) (no_seventh h7 hi hj)

private lemma val_a_bound (n : ℕ) :
    2 * padicValNat 11 (a n) ≤
      ∑ i ∈ range n, ∑ j ∈ range n, padicValNat 11 (term i j) := by
  change 2 * padicValNat 11 (∏ j ∈ range n, ∏ i ∈ range j, term i j) ≤ _
  rw [val_prod _ _ (fun _ _ => prod_ne_zero_iff.mpr (fun _ _ => term_ne_zero _ _))]
  simp_rw [val_prod _ _ (fun _ _ => term_ne_zero _ _)]
  exact twice_triangle_le_square _ (fun i j => congrArg (padicValNat 11) (term_comm i j)) n

private lemma val_sf (n : ℕ) (hn : n ≤ 11 ^ 4) :
    padicValNat 11 (sf (n - 1)) =
      ((List.range n).map (fun i => i / 11 + i / 121 + i / 1331)).sum := by
  cases n with
  | zero => simp [sf]
  | succ n =>
    simp only [Nat.add_sub_cancel, sum_map_range, sf]
    rw [val_prod _ _ (fun _ _ => Nat.factorial_ne_zero _)]
    apply sum_congr rfl
    intro i hi
    rw [padicValNat_factorial (b := 4)]
    · have hset : Ico 1 4 = {1, 2, 3} := by decide
      rw [hset]
      norm_num [sum_insert, Nat.add_assoc]
    · obtain rfl | hnz := eq_or_ne i 0
      · decide
      · exact Nat.log_lt_of_lt_pow hnz ((mem_range.mp hi).trans_le hn)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_one : computedCount (11 ^ 1) 4 3000 = 810000 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_two : computedCount (11 ^ 2) 7 3000 = 73633 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_three : computedCount (11 ^ 3) 11 3000 = 6556 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_four : computedCount (11 ^ 4) 14 3000 = 260 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_five : computedCount (11 ^ 5) 18 3000 = 26 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_six : computedCount (11 ^ 6) 21 3000 = 6 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma count_seven : computedCount (11 ^ 7) 25 3000 = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma divisor_value :
    ((List.range 3000).map (fun i => i / 11 + i / 121 + i / 1331)).sum = 445299 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma matching_terms_fail : ¬ sf (3000 - 1) ∣ a 3000 := by
  intro hd
  have ha : a 3000 ≠ 0 := by
    unfold a
    exact prod_ne_zero_iff.mpr fun j _ => prod_ne_zero_iff.mpr fun i _ => term_ne_zero i j
  have hs : sf (3000 - 1) ≠ 0 := by
    unfold sf
    exact prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero i
  have hb := val_a_bound 3000
  rw [square_val_eq 3000 count_seven, count_one, count_two, count_three,
    count_four, count_five, count_six] at hb
  have hsf := val_sf 3000 (by decide)
  rw [divisor_value] at hsf
  have hdiv : 11 ^ 445299 ∣ sf (3000 - 1) :=
    (padicValNat_dvd_iff_le hs).mpr (by omega)
  have hl := (padicValNat_dvd_iff_le ha).mp (hdiv.trans hd)
  omega

lemma equal_indices_fail : ¬ sf 2 ∣ a 2 := by decide

end OMA.P_oeis_a203518_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a203518_c3.main := by
  constructor
  · intro h
    exact OMA.P_oeis_a203518_c3.equal_indices_fail (h 2 (by decide))
  · intro h
    exact OMA.P_oeis_a203518_c3.matching_terms_fail (h 3000 (by decide))
