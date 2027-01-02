import OMAStatements.S_oeis_a224342_c3

/-!
Proof of `OMA.S_oeis_a224342_c3.main`.

The simultaneous recursive construction of `(a, b)` and the basic `count` lemmas are adapted
from `oeis-a224342-c2`. This proof adds:
1. Full verification of all 19 published DATA terms of OEIS A224341 (`tableA`) and all 20
   displayed positions of OEIS A224342 (`tableB`, with positions 16 through 20 corrected).
2. Complete classification of all solutions `(a', b') : (ℕ → ℕ) × (ℕ → ℕ)` to
   `transform a' = b' ∧ transform b' = a'`: any non-zero solution must contain `1` in both
   ranges (by looking at the least positive term), any non-constant solution must contain `2`
   in both ranges (by looking at the least term at least `2`), the Fibonacci-like lower bound
   `count S (j + 1) ≥ j + 2` for `j ≥ 3` forces `(a' 2, b' 2)` to be `(4, 3)` or `(3, 4)`,
   and strong induction uniquely determines every subsequent term.
-/

namespace OMA.P_oeis_a224342_c3

open OMA.S_oeis_a224342_c3
open scoped Classical

lemma count_zero (S : Set ℕ) : count S 0 = 1 := by rw [count]

lemma count_succ (S : Set ℕ) (n : ℕ) :
    count S (n + 1) = ∑ i : Fin (n + 1), if i.val + 1 ∈ S then count S (n - i.val) else 0 := by
  rw [count]

lemma count_succ' (S : Set ℕ) (n : ℕ) :
    count S (n + 1) = ∑ i ∈ Finset.range (n + 1), if i + 1 ∈ S then count S (n - i) else 0 := by
  rw [count_succ]
  exact Fin.sum_univ_eq_sum_range (fun i => if i + 1 ∈ S then count S (n - i) else 0) (n + 1)

lemma count_congr : ∀ (n : ℕ) (S T : Set ℕ),
    (∀ m, 1 ≤ m → m ≤ n → (m ∈ S ↔ m ∈ T)) → count S n = count T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S T h
    rcases n with _ | n
    · rw [count_zero, count_zero]
    · rw [count_succ, count_succ]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := i.isLt
      have hmem : (i.val + 1 ∈ S ↔ i.val + 1 ∈ T) := h _ (by omega) (by omega)
      have hc : count S (n - i.val) = count T (n - i.val) :=
        ih _ (by omega) S T (fun m h1 h2 => h m h1 (by omega))
      by_cases hS : i.val + 1 ∈ S
      · rw [if_pos hS, if_pos (hmem.mp hS), hc]
      · rw [if_neg hS, if_neg (fun hT => hS (hmem.mpr hT))]

lemma count_mono (S : Set ℕ) (h1 : 1 ∈ S) (n : ℕ) : count S n ≤ count S (n + 1) := by
  rw [count_succ, Fin.sum_univ_succ]
  simp [h1]

lemma count_two (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (n : ℕ) :
    count S (n + 1) + count S n ≤ count S (n + 2) := by
  rw [count_succ S (n + 1), Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [h1, h2]

lemma count_one (S : Set ℕ) (h1 : 1 ∈ S) : count S 1 = 1 := by
  rw [count_succ]
  simp [h1, count_zero]

lemma count_two_val (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) : count S 2 = 2 := by
  rw [count_succ', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [h1, h2, count_zero, count_one S h1]

lemma count_three_val (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) :
    count S 3 = 3 + (if 3 ∈ S then 1 else 0) := by
  rw [count_succ']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases h3 : 3 ∈ S <;> simp [h1, h2, h3, count_zero, count_one S h1, count_two_val S h1 h2]

lemma count_ge (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) :
    ∀ n, n + 5 ≤ count S (n + 4) ∧ n + 3 ≤ count S (n + 3) := by
  have c0 : count S 0 = 1 := count_zero S
  have c1 : count S 1 = 1 := count_one S h1
  have c2 : count S 1 + count S 0 ≤ count S 2 := count_two S h1 h2 0
  have c3 : count S 2 + count S 1 ≤ count S 3 := count_two S h1 h2 1
  have c4 : count S 3 + count S 2 ≤ count S 4 := count_two S h1 h2 2
  intro n
  induction n with
  | zero => show 5 ≤ count S 4 ∧ 3 ≤ count S 3; omega
  | succ n ih =>
    have h : count S (n + 4) + count S (n + 3) ≤ count S (n + 5) := count_two S h1 h2 (n + 3)
    show n + 6 ≤ count S (n + 5) ∧ n + 4 ≤ count S (n + 4)
    omega

lemma count_ge_succ (S : Set ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ S) (j : ℕ) (hj : 3 ≤ j) :
    j + 2 ≤ count S (j + 1) := by
  rw [show j + 1 = (j - 3) + 4 by omega]
  have := (count_ge S h1 h2 (j - 3)).1
  omega

/-- Simultaneous recursive definition of the canonical reciprocal pair `(a, b)`. -/
noncomputable def P : ℕ → ℕ × ℕ
  | j =>
    if j < 3 then
      (if j = 0 then 1 else if j = 1 then 2 else 4, if j = 0 then 1 else if j = 1 then 2 else 3)
    else
      (count {m | ∃ i, ∃ _ : i < j, (P i).2 = m} (j + 1),
        count {m | ∃ i, ∃ _ : i < j, (P i).1 = m} (j + 1))
termination_by j => j
decreasing_by all_goals omega

noncomputable def a (j : ℕ) : ℕ := (P j).1
noncomputable def b (j : ℕ) : ℕ := (P j).2

lemma a0 : a 0 = 1 := by simp only [a]; rw [P]; simp
lemma a1 : a 1 = 2 := by simp only [a]; rw [P]; simp
lemma a2 : a 2 = 4 := by simp only [a]; rw [P]; simp
lemma b0 : b 0 = 1 := by simp only [b]; rw [P]; simp
lemma b1 : b 1 = 2 := by simp only [b]; rw [P]; simp
lemma b2 : b 2 = 3 := by simp only [b]; rw [P]; simp

lemma a_big (j : ℕ) (hj : 3 ≤ j) : a j = count {m | ∃ i, ∃ _ : i < j, b i = m} (j + 1) := by
  simp only [a, b]; rw [P, if_neg (by omega)]

lemma b_big (j : ℕ) (hj : 3 ≤ j) : b j = count {m | ∃ i, ∃ _ : i < j, a i = m} (j + 1) := by
  simp only [a, b]; rw [P, if_neg (by omega)]

lemma a_ge (j : ℕ) (hj : 3 ≤ j) : j + 2 ≤ a j := by
  rw [a_big j hj]
  have m1 : (1 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, b i = m} : Set ℕ) := ⟨0, by omega, b0⟩
  have m2 : (2 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, b i = m} : Set ℕ) := ⟨1, by omega, b1⟩
  exact count_ge_succ _ m1 m2 j hj

lemma b_ge (j : ℕ) (hj : 3 ≤ j) : j + 2 ≤ b j := by
  rw [b_big j hj]
  have m1 : (1 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, a i = m} : Set ℕ) := ⟨0, by omega, a0⟩
  have m2 : (2 : ℕ) ∈ ({m | ∃ i, ∃ _ : i < j, a i = m} : Set ℕ) := ⟨1, by omega, a1⟩
  exact count_ge_succ _ m1 m2 j hj

lemma transform_b : transform b = a := by
  funext j
  simp only [transform]
  have r1 : 1 ∈ Set.range b := ⟨0, b0⟩
  have r2 : 2 ∈ Set.range b := ⟨1, b1⟩
  have r3 : 3 ∈ Set.range b := ⟨2, b2⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
  · subst h; rw [count_one _ r1, a0]
  · subst h; rw [count_two_val _ r1 r2, a1]
  · subst h; rw [count_three_val _ r1 r2, if_pos r3, a2]
  · rw [a_big j h]
    refine count_congr _ _ _ (fun m h1 h2 => ?_)
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i < j
      · exact ⟨i, hij, hi⟩
      · have := b_ge i (by omega); omega
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

lemma transform_a : transform a = b := by
  funext j
  simp only [transform]
  have r1 : 1 ∈ Set.range a := ⟨0, a0⟩
  have r2 : 2 ∈ Set.range a := ⟨1, a1⟩
  have r3 : 3 ∉ Set.range a := by
    rintro ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
    · subst h; rw [a0] at hi; omega
    · subst h; rw [a1] at hi; omega
    · subst h; rw [a2] at hi; omega
    · have := a_ge i h; omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
  · subst h; rw [count_one _ r1, b0]
  · subst h; rw [count_two_val _ r1 r2, b1]
  · subst h; rw [count_three_val _ r1 r2, if_neg r3, b2]
  · rw [b_big j h]
    refine count_congr _ _ _ (fun m h1 h2 => ?_)
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i < j
      · exact ⟨i, hij, hi⟩
      · have := a_ge i (by omega); omega
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩

lemma a_mono : Monotone a := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  rw [← transform_b]
  exact count_mono (Set.range b) ⟨0, b0⟩ (j + 1)

lemma b_mono : Monotone b := by
  refine monotone_nat_of_le_succ (fun j => ?_)
  rw [← transform_a]
  exact count_mono (Set.range a) ⟨0, a0⟩ (j + 1)

lemma a_pos (j : ℕ) : 0 < a j := by
  have := a_mono (Nat.zero_le j)
  rw [a0] at this
  omega

lemma b_pos (j : ℕ) : 0 < b j := by
  have := b_mono (Nat.zero_le j)
  rw [b0] at this
  omega

/-- Finite part set `{1, 2, 3, 6, 10, 18}` matching `Set.range b ∩ [1, 19]`. -/
def Tb : Set ℕ := {m | m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 10 ∨ m = 18}

lemma memTb (m : ℕ) : m ∈ Tb ↔ (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 10 ∨ m = 18) := Iff.rfl

/-- Finite part set `{1, 2, 4, 7, 13}` matching `Set.range a ∩ [1, 20]`. -/
def Ta : Set ℕ := {m | m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13}

lemma memTa (m : ℕ) : m ∈ Ta ↔ (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7 ∨ m = 13) := Iff.rfl

lemma vb0 : count Tb 0 = 1 := count_zero _
lemma vb1 : count Tb 1 = 1 := count_one Tb (by simp [memTb])
lemma vb2 : count Tb 2 = 2 := by rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1]
lemma vb3 : count Tb 3 = 4 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb1, vb2]
lemma vb4 : count Tb 4 = 7 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb1, vb2, vb3]
lemma vb5 : count Tb 5 = 13 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb2, vb3, vb4]
lemma vb6 : count Tb 6 = 25 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb3, vb4, vb5]
lemma vb7 : count Tb 7 = 46 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb1, vb4, vb5, vb6]
lemma vb8 : count Tb 8 = 86 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb2, vb5, vb6, vb7]
lemma vb9 : count Tb 9 = 161 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb3, vb6, vb7, vb8]
lemma vb10 : count Tb 10 = 301 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb4, vb7, vb8, vb9]
lemma vb11 : count Tb 11 = 562 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb1, vb5, vb8, vb9, vb10]
lemma vb12 : count Tb 12 = 1051 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb2, vb6, vb9, vb10, vb11]
lemma vb13 : count Tb 13 = 1964 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb3, vb7, vb10, vb11, vb12]
lemma vb14 : count Tb 14 = 3670 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb4, vb8, vb11, vb12, vb13]
lemma vb15 : count Tb 15 = 6859 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb5, vb9, vb12, vb13, vb14]
lemma vb16 : count Tb 16 = 12819 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb6, vb10, vb13, vb14, vb15]
lemma vb17 : count Tb 17 = 23956 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb7, vb11, vb14, vb15, vb16]
lemma vb18 : count Tb 18 = 44772 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb0, vb8, vb12, vb15, vb16, vb17]
lemma vb19 : count Tb 19 = 83673 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTb, vb1, vb9, vb13, vb16, vb17, vb18]

lemma va0 : count Ta 0 = 1 := count_zero _
lemma va1 : count Ta 1 = 1 := count_one Ta (by simp [memTa])
lemma va2 : count Ta 2 = 2 := by rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va1]
lemma va3 : count Ta 3 = 3 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va1, va2]
lemma va4 : count Ta 4 = 6 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va2, va3]
lemma va5 : count Ta 5 = 10 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va1, va3, va4]
lemma va6 : count Ta 6 = 18 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va2, va4, va5]
lemma va7 : count Ta 7 = 32 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va3, va5, va6]
lemma va8 : count Ta 8 = 57 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va1, va4, va6, va7]
lemma va9 : count Ta 9 = 101 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va2, va5, va7, va8]
lemma va10 : count Ta 10 = 179 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va3, va6, va8, va9]
lemma va11 : count Ta 11 = 318 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va4, va7, va9, va10]
lemma va12 : count Ta 12 = 564 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va5, va8, va10, va11]
lemma va13 : count Ta 13 = 1002 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va0, va6, va9, va11, va12]
lemma va14 : count Ta 14 = 1778 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va1, va7, va10, va12, va13]
lemma va15 : count Ta 15 = 3157 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va2, va8, va11, va13, va14]
lemma va16 : count Ta 16 = 5603 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va3, va9, va12, va14, va15]
lemma va17 : count Ta 17 = 9947 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va4, va10, va13, va15, va16]
lemma va18 : count Ta 18 = 17656 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va5, va11, va14, va16, va17]
lemma va19 : count Ta 19 = 31342 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va6, va12, va15, va17, va18]
lemma va20 : count Ta 20 = 55635 := by
  rw [count_succ']; simp [Finset.sum_range_succ, memTa, va7, va13, va16, va18, va19]

lemma a3 : a 3 = 7 := by
  rw [← transform_b, transform, ← vb4]
  refine count_congr _ _ _ (fun m h1 h2 => ?_)
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
    · subst h; simp [Tb, b0]
    · subst h; simp [Tb, b1]
    · subst h; simp [Tb, b2]
    · have := b_ge i h; omega
  · intro hm
    simp only [memTb] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, b0⟩
    · exact ⟨1, b1⟩
    · exact ⟨2, b2⟩
    · omega
    · omega
    · omega

lemma range_a_six (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 6) : (m ∈ Set.range a ↔ m ∈ Ta) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
    · subst h; simp [Ta, a0]
    · subst h; simp [Ta, a1]
    · subst h; simp [Ta, a2]
    · have := a_mono h; rw [a3] at this; omega
  · intro hm
    simp only [memTa] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, a0⟩
    · exact ⟨1, a1⟩
    · exact ⟨2, a2⟩
    · omega
    · omega

lemma b3 : b 3 = 6 := by
  rw [← transform_a, transform, ← va4]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_six m h1 (by omega))

lemma b4 : b 4 = 10 := by
  rw [← transform_a, transform, ← va5]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_six m h1 (by omega))

lemma b5 : b 5 = 18 := by
  rw [← transform_a, transform, ← va6]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_six m h1 (by omega))

lemma range_b_six (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 6) : (m ∈ Set.range b ↔ m ∈ Tb) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h | h
    · subst h; simp [Tb, b0]
    · subst h; simp [Tb, b1]
    · subst h; simp [Tb, b2]
    · subst h; simp [Tb, b3]
    · have := b_mono h; rw [b4] at this; omega
  · intro hm
    simp only [memTb] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, b0⟩
    · exact ⟨1, b1⟩
    · exact ⟨2, b2⟩
    · exact ⟨3, b3⟩
    · omega
    · omega

lemma a4 : a 4 = 13 := by
  rw [← transform_b, transform, ← vb5]
  exact count_congr _ _ _ (fun m h1 h2 => range_b_six m h1 (by omega))

lemma a5 : a 5 = 25 := by
  rw [← transform_b, transform, ← vb6]
  exact count_congr _ _ _ (fun m h1 h2 => range_b_six m h1 (by omega))

lemma range_a_twenty (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 20) : (m ∈ Set.range a ↔ m ∈ Ta) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i by omega) with h | h | h | h | h | h
    · subst h; simp [Ta, a0]
    · subst h; simp [Ta, a1]
    · subst h; simp [Ta, a2]
    · subst h; simp [Ta, a3]
    · subst h; simp [Ta, a4]
    · have := a_mono h; rw [a5] at this; omega
  · intro hm
    simp only [memTa] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, a0⟩
    · exact ⟨1, a1⟩
    · exact ⟨2, a2⟩
    · exact ⟨3, a3⟩
    · exact ⟨4, a4⟩

lemma b_ta (i : ℕ) (hi : i ≤ 19) : b i = count Ta (i + 1) := by
  rw [← transform_a, transform]
  exact count_congr _ _ _ (fun m h1 h2 => range_a_twenty m h1 (by omega))

lemma b6 : b 6 = 32 := by rw [b_ta 6 (by omega), va7]

lemma range_b_nineteen (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 19) : (m ∈ Set.range b ↔ m ∈ Tb) := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i by omega) with
      h | h | h | h | h | h | h
    · subst h; simp [Tb, b0]
    · subst h; simp [Tb, b1]
    · subst h; simp [Tb, b2]
    · subst h; simp [Tb, b3]
    · subst h; simp [Tb, b4]
    · subst h; simp [Tb, b5]
    · have := b_mono h; rw [b6] at this; omega
  · intro hm
    simp only [memTb] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, b0⟩
    · exact ⟨1, b1⟩
    · exact ⟨2, b2⟩
    · exact ⟨3, b3⟩
    · exact ⟨4, b4⟩
    · exact ⟨5, b5⟩

lemma a_tb (i : ℕ) (hi : i ≤ 18) : a i = count Tb (i + 1) := by
  rw [← transform_b, transform]
  exact count_congr _ _ _ (fun m h1 h2 => range_b_nineteen m h1 (by omega))

lemma count_zero_of_disjoint (S : Set ℕ) (n : ℕ)
    (hdisj : ∀ k, 1 ≤ k → k ≤ n + 1 → k ∉ S) : count S (n + 1) = 0 := by
  rw [count_succ]
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  rw [if_neg (hdisj (i.val + 1) (by omega) (by omega))]

lemma count_min_pos (S : Set ℕ) (m : ℕ) (hm : m + 1 ∈ S)
    (hmin : ∀ k, 1 ≤ k → k < m + 1 → k ∉ S) : count S (m + 1) = 1 := by
  rw [count_succ]
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
  · simp [hm, count_zero]
  · intro i _ hne
    have hi := i.isLt
    have hlt : i.val < m := by
      have : i.val ≠ m := fun h => hne (Fin.ext h)
      omega
    rw [if_neg (hmin (i.val + 1) (by omega) (by omega))]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma count_eq_one_of_only_one (S : Set ℕ) (h1 : 1 ∈ S) :
    ∀ n, (∀ k, 2 ≤ k → k ≤ n → k ∉ S) → count S n = 1 := by
  intro n
  induction n with
  | zero => intro _; exact count_zero S
  | succ n ih =>
    intro hno
    rw [count_succ, Fin.sum_univ_succ]
    have htail :
        ∑ i : Fin n, (if (i.succ : Fin (n + 1)).val + 1 ∈ S then count S (n - (i.succ : Fin (n + 1)).val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      have hnot : (i.succ : Fin (n + 1)).val + 1 ∉ S := hno _ (by simp) (by simp)
      rw [if_neg hnot]
    simp only [Fin.val_zero, zero_add, h1, ↓reduceIte, Nat.sub_zero, htail, add_zero]
    exact ih (fun k hk1 hk2 => hno k hk1 (by omega))

lemma count_min_ge_two (S : Set ℕ) (h1 : 1 ∈ S) (m : ℕ) (hm : m + 2 ∈ S)
    (hmin : ∀ k, 2 ≤ k → k < m + 2 → k ∉ S) : count S (m + 2) = 2 := by
  rw [count_succ, Fin.sum_univ_succ]
  have hfirst : count S (m + 1) = 1 :=
    count_eq_one_of_only_one S h1 (m + 1) (fun k hk1 hk2 => hmin k hk1 (by omega))
  have htail :
      ∑ i : Fin (m + 1),
        (if (i.succ : Fin (m + 2)).val + 1 ∈ S then count S (m + 1 - (i.succ : Fin (m + 2)).val) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
    · simp [hm, count_zero]
    · intro i _ hne
      have hi := i.isLt
      have hlt : i.val < m := by
        have : i.val ≠ m := fun h => hne (Fin.ext h)
        omega
      have hnot : (i.succ : Fin (m + 2)).val + 1 ∉ S := hmin _ (by simp) (by simp; omega)
      rw [if_neg hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [Fin.val_zero, zero_add, h1, ↓reduceIte, Nat.sub_zero, hfirst, htail]

lemma unique_of_init (a' b' : ℕ → ℕ) (hab : transform a' = b') (hba : transform b' = a')
    (ha0 : a' 0 = 1) (ha1 : a' 1 = 2) (ha2 : a' 2 = 4)
    (hb0 : b' 0 = 1) (hb1 : b' 1 = 2) (hb2 : b' 2 = 3) :
    a' = a ∧ b' = b := by
  have ra1 : 1 ∈ Set.range a' := ⟨0, ha0⟩
  have ra2 : 2 ∈ Set.range a' := ⟨1, ha1⟩
  have rb1 : 1 ∈ Set.range b' := ⟨0, hb0⟩
  have rb2 : 2 ∈ Set.range b' := ⟨1, hb1⟩
  have ha_ge : ∀ i, 3 ≤ i → i + 2 ≤ a' i := fun i hi => by
    rw [← hba, transform]
    exact count_ge_succ _ rb1 rb2 i hi
  have hb_ge : ∀ i, 3 ≤ i → i + 2 ≤ b' i := fun i hi => by
    rw [← hab, transform]
    exact count_ge_succ _ ra1 ra2 i hi
  have hboth : ∀ j, a' j = a j ∧ b' j = b j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
      · exact ⟨by rw [ha0, a0], by rw [hb0, b0]⟩
      · exact ⟨by rw [ha1, a1], by rw [hb1, b1]⟩
      · exact ⟨by rw [ha2, a2], by rw [hb2, b2]⟩
      · constructor
        · rw [← hba, ← transform_b, transform, transform]
          refine count_congr _ _ _ (fun m h1 h2 => ?_)
          constructor
          · rintro ⟨i, hi⟩
            by_cases hij : i < j
            · exact ⟨i, (ih i hij).2.symm.trans hi⟩
            · have := hb_ge i (by omega); omega
          · rintro ⟨i, hi⟩
            by_cases hij : i < j
            · exact ⟨i, (ih i hij).2.trans hi⟩
            · have := b_ge i (by omega); omega
        · rw [← hab, ← transform_a, transform, transform]
          refine count_congr _ _ _ (fun m h1 h2 => ?_)
          constructor
          · rintro ⟨i, hi⟩
            by_cases hij : i < j
            · exact ⟨i, (ih i hij).1.symm.trans hi⟩
            · have := ha_ge i (by omega); omega
          · rintro ⟨i, hi⟩
            by_cases hij : i < j
            · exact ⟨i, (ih i hij).1.trans hi⟩
            · have := a_ge i (by omega); omega
  exact ⟨funext (fun j => (hboth j).1), funext (fun j => (hboth j).2)⟩

lemma classify (a' b' : ℕ → ℕ) (hab : transform a' = b') (hba : transform b' = a') :
    (a' = (fun _ => 0) ∧ b' = (fun _ => 0)) ∨
    (a' = (fun _ => 1) ∧ b' = (fun _ => 1)) ∨
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  by_cases ha_zero : ∀ k, a' k = 0
  · left
    refine ⟨funext ha_zero, funext (fun j => ?_)⟩
    rw [← hab, transform]
    apply count_zero_of_disjoint
    rintro k hk1 _ ⟨i, hi⟩
    have := ha_zero i
    omega
  · push Not at ha_zero
    have hex_pos : ∃ m, 1 ≤ m ∧ m ∈ Set.range a' := by
      rcases ha_zero with ⟨k, hk⟩
      exact ⟨a' k, by omega, ⟨k, rfl⟩⟩
    let m := Nat.find hex_pos
    have hm : 1 ≤ m ∧ m ∈ Set.range a' := Nat.find_spec hex_pos
    have hm_min : ∀ k, 1 ≤ k → k < m → k ∉ Set.range a' := by
      intro k hk1 hk2 hkmem
      exact Nat.find_min hex_pos hk2 ⟨hk1, hkmem⟩
    have hbm : b' (m - 1) = 1 := by
      rw [← hab, transform, show m - 1 + 1 = m by omega]
      have h1 : m = (m - 1) + 1 := by omega
      rw [h1]
      exact count_min_pos (Set.range a') (m - 1) (by rw [← h1]; exact hm.2)
        (fun k hk1 hk2 => hm_min k hk1 (by omega))
    have rb1 : 1 ∈ Set.range b' := ⟨m - 1, hbm⟩
    have ha0 : a' 0 = 1 := by
      rw [← hba, transform]
      exact count_one (Set.range b') rb1
    have ra1 : 1 ∈ Set.range a' := ⟨0, ha0⟩
    have hb0 : b' 0 = 1 := by
      rw [← hab, transform]
      exact count_one (Set.range a') ra1
    have ha_mono : Monotone a' := by
      refine monotone_nat_of_le_succ (fun j => ?_)
      rw [← hba]
      exact count_mono (Set.range b') rb1 (j + 1)
    by_cases ha_one : ∀ k, a' k = 1
    · right; left
      refine ⟨funext ha_one, funext (fun j => ?_)⟩
      rw [← hab, transform]
      apply count_eq_one_of_only_one (Set.range a') ra1
      rintro k hk1 _ ⟨i, hi⟩
      have := ha_one i
      omega
    · push Not at ha_one
      have hex_two : ∃ n, 2 ≤ n ∧ n ∈ Set.range a' := by
        rcases ha_one with ⟨k, hk⟩
        have hge : 1 ≤ a' k := by
          have := ha_mono (Nat.zero_le k)
          omega
        exact ⟨a' k, by omega, ⟨k, rfl⟩⟩
      let n := Nat.find hex_two
      have hn : 2 ≤ n ∧ n ∈ Set.range a' := Nat.find_spec hex_two
      have hn_min : ∀ k, 2 ≤ k → k < n → k ∉ Set.range a' := by
        intro k hk1 hk2 hkmem
        exact Nat.find_min hex_two hk2 ⟨hk1, hkmem⟩
      have hbn : b' (n - 1) = 2 := by
        rw [← hab, transform]
        have h2 : n - 1 + 1 = (n - 2) + 2 := by omega
        rw [h2]
        exact count_min_ge_two (Set.range a') ra1 (n - 2)
          (by rw [show n - 2 + 2 = n by omega]; exact hn.2)
          (fun k hk1 hk2 => hn_min k hk1 (by omega))
      have rb2 : 2 ∈ Set.range b' := ⟨n - 1, hbn⟩
      have ha1 : a' 1 = 2 := by
        rw [← hba, transform]
        exact count_two_val (Set.range b') rb1 rb2
      have ra2 : 2 ∈ Set.range a' := ⟨1, ha1⟩
      have hb1 : b' 1 = 2 := by
        rw [← hab, transform]
        exact count_two_val (Set.range a') ra1 ra2
      have ha_ge : ∀ i, 3 ≤ i → i + 2 ≤ a' i := fun i hi => by
        rw [← hba, transform]
        exact count_ge_succ _ rb1 rb2 i hi
      have hb_ge : ∀ i, 3 ≤ i → i + 2 ≤ b' i := fun i hi => by
        rw [← hab, transform]
        exact count_ge_succ _ ra1 ra2 i hi
      have h3a_iff : 3 ∈ Set.range a' ↔ a' 2 = 3 := by
        constructor
        · rintro ⟨i, hi⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
          · omega
          · omega
          · exact hi
          · have := ha_ge i hi3; omega
        · intro h; exact ⟨2, h⟩
      have h3b_iff : 3 ∈ Set.range b' ↔ b' 2 = 3 := by
        constructor
        · rintro ⟨i, hi⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
          · omega
          · omega
          · exact hi
          · have := hb_ge i hi3; omega
        · intro h; exact ⟨2, h⟩
      have ha2_eq : a' 2 = 3 + (if 3 ∈ Set.range b' then 1 else 0) := by
        rw [← hba, transform]
        exact count_three_val (Set.range b') rb1 rb2
      have hb2_eq : b' 2 = 3 + (if 3 ∈ Set.range a' then 1 else 0) := by
        rw [← hab, transform]
        exact count_three_val (Set.range a') ra1 ra2
      by_cases h3a : a' 2 = 3
      · by_cases h3b : b' 2 = 3
        · rw [if_pos (h3b_iff.mpr h3b)] at ha2_eq
          omega
        · rw [if_pos (h3a_iff.mpr h3a)] at hb2_eq
          right; right; right
          have hswap := unique_of_init b' a' hba hab hb0 hb1 hb2_eq ha0 ha1 h3a
          exact ⟨hswap.2, hswap.1⟩
      · by_cases h3b : b' 2 = 3
        · rw [if_pos (h3b_iff.mpr h3b)] at ha2_eq
          right; right; left
          exact unique_of_init a' b' hab hba ha0 ha1 ha2_eq hb0 hb1 h3b
        · rw [if_neg (fun h => h3b (h3b_iff.mp h))] at ha2_eq
          omega

end OMA.P_oeis_a224342_c3

open OMA.P_oeis_a224342_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224342_c3.main := by
  refine ⟨a, b, a_pos, b_pos, ?_, ?_, transform_a, transform_b, classify⟩
  · intro i
    have hi := i.isLt
    rw [a_tb i (by omega)]
    fin_cases i <;> simp [OMA.S_oeis_a224342_c3.tableA, vb1, vb2, vb3, vb4, vb5, vb6, vb7, vb8,
      vb9, vb10, vb11, vb12, vb13, vb14, vb15, vb16, vb17, vb18, vb19]
  · intro i
    have hi := i.isLt
    rw [b_ta i (by omega)]
    fin_cases i <;> simp [OMA.S_oeis_a224342_c3.tableB, va1, va2, va3, va4, va5, va6, va7, va8,
      va9, va10, va11, va12, va13, va14, va15, va16, va17, va18, va19, va20]
