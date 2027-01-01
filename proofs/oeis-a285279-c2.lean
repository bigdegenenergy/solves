import OMAStatements.S_oeis_a285279_c2

open OMA.S_oeis_a285279_c2

namespace OMA
private noncomputable def s : ℝ := Real.sqrt 2
private lemma ss : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma slo : 1 < s := by
  have h : 0 ≤ s := Real.sqrt_nonneg _
  nlinarith [ss]
private lemma shi : s < 3 / 2 := by nlinarith [ss, slo]
private lemma qpos : 0 < 2 - s := by linarith [shi]

private def good (d : ℝ) : List ℕ → Prop
  | [] => True
  | x :: w =>
    ((x = 0 ∧ -s < d ∧ d < 1) ∨
     (x = 1 ∧ -1 - s < d ∧ d < 2 - s)) ∧
    good (d + (if x = 1 then s else 0) - 1) w

private lemma good_map (w : List ℕ) (d : ℝ) (h : good d w) :
    good ((2 - s) * d) (w.flatMap sigma) := by
  induction w generalizing d with
  | nil => simp [good]
  | cons x w ih =>
    rcases h with ⟨h | h, ht⟩
    · rcases h with ⟨rfl, lo, hi⟩
      have l := mul_lt_mul_of_pos_left lo qpos
      have u := mul_lt_mul_of_pos_left hi qpos
      simp only [List.flatMap_cons, sigma, List.cons_append, List.nil_append,
        good, Nat.one_ne_zero, zero_ne_one, and_true, true_and, false_and,
        false_or, or_false, if_true, if_false] at ht ⊢
      refine ⟨⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩,
        ⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩, ?_⟩
      convert ih _ ht using 1 <;> congr 1 <;> ring
    · rcases h with ⟨rfl, lo, hi⟩
      have l := mul_lt_mul_of_pos_left lo qpos
      have u := mul_lt_mul_of_pos_left hi qpos
      simp only [List.flatMap_cons, sigma, List.cons_append, List.nil_append,
        good, Nat.one_ne_zero, zero_ne_one, and_true, true_and, false_and,
        false_or, or_false, if_true, if_false] at ht ⊢
      refine ⟨⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩,
        ⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩,
        ⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩,
        ⟨by nlinarith [ss, slo, shi], by nlinarith [ss, slo, shi]⟩, ?_⟩
      convert ih _ ht using 1 <;> congr 1 <;> nlinarith [ss]

private lemma istep (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  exact Function.iterate_succ_apply' _ _ _

private lemma good_iter (k : ℕ) : good 0 (iter k) := by
  induction k with
  | zero =>
    change good 0 [0]
    exact ⟨Or.inl ⟨rfl, by linarith [slo], by norm_num⟩, trivial⟩
  | succ k ih => simpa [istep] using good_map (iter k) 0 ih

private lemma prefix_step (k : ℕ) : iter k <+: iter (k + 2) := by
  induction k with
  | zero => exact ⟨[1, 1, 1, 1, 0], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    change iter (k + 1) <+: iter (k + 2 + 1)
    exact ⟨t.flatMap sigma, by rw [istep, istep, ← List.flatMap_append, ht]⟩

private lemma pref (i j : ℕ) (h : i ≤ j) : iter (2*i+1) <+: iter (2*j+1) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ j h ih =>
    exact ih.trans (show iter (2*j+1) <+: iter (2*(j+1)+1) by
      convert prefix_step (2*j+1) using 2 <;> omega)

private lemma grow (k : ℕ) : k < (iter k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [istep]
    have h (w : List ℕ) : 2*w.length ≤ (w.flatMap sigma).length := by
      induction w with
      | nil => simp
      | cons x w ih => cases x <;> simp only [List.flatMap_cons, List.length_cons, List.length_append, sigma, List.length_nil] <;> omega
    have := h (iter k)
    omega

private lemma letter_agree (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    A285277 i = (iter (2*j+1)).getD (i-1) 0 := by
  obtain ⟨t, ht⟩ := pref i j hij
  unfold A285277
  have hl : i-1 < (iter (2*i+1)).length := by
    have := grow (2*i+1)
    omega
  rw [← ht, List.getD_eq_getElem _ _ hl,
    List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left hl]

private lemma good_drop (w : List ℕ) (d : ℝ) (h : good d w) (k : ℕ) :
    good (d + ((w.take k).count 1 : ℝ) * s - (k : ℝ)) (w.drop k) := by
  induction w generalizing k d with
  | nil => simp [good]
  | cons x w ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      have hh := ih (d + (if x = 1 then s else 0) - 1) h.2 k
      simp only [List.take_succ_cons, List.drop_succ_cons, Nat.cast_succ]
      convert hh using 1
      by_cases e : x = 1 <;> simp [List.count_cons, e, Ne.symm, Nat.cast_add] <;> ring

private lemma good_prefix (w : List ℕ) (h : good 0 w) (k : ℕ) (hk : k < w.length) :
    (w.getD k 0 = 0 ∧ -s < ((w.take k).count 1 : ℝ) * s - (k : ℝ) ∧
        ((w.take k).count 1 : ℝ) * s - (k : ℝ) < 1) ∨
    (w.getD k 0 = 1 ∧ -1-s < ((w.take k).count 1 : ℝ) * s - (k : ℝ) ∧
        ((w.take k).count 1 : ℝ) * s - (k : ℝ) < 2-s) := by
  have hh := good_drop w 0 h k
  rw [List.drop_eq_getElem_cons hk] at hh
  rw [List.getD_eq_getElem _ _ hk]
  simpa using hh.1

private lemma count_word (w : List ℕ) (k : ℕ) (hk : k ≤ w.length) :
    Nat.count (fun i => w.getD i 0 = 1) k = (w.take k).count 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ, ih (by omega), List.take_succ_eq_append_getElem (by omega),
      List.count_append]
    rw [List.getD_eq_getElem _ _ (by omega)]
    by_cases h : w[k] = 1 <;> simp [List.count_cons, h, Ne.symm]

private def P (i : ℕ) : Prop := 1 ≤ i ∧ A285277 i = 1
noncomputable local instance (i : ℕ) : Decidable (P i) := Classical.propDecidable _

private lemma count_agree (j k : ℕ) (h : k ≤ j) :
    Nat.count P (k+1) = ((iter (2*j+1)).take k).count 1 := by
  classical
  rw [← count_word _ _ (by have := grow (2*j+1); omega)]
  induction k with
  | zero => simp [Nat.count_one, P]
  | succ k ih =>
    rw [Nat.count_succ P (k+1), Nat.count_succ (fun i => (iter (2*j+1)).getD i 0 = 1) k, ih (by omega)]
    simp [P, letter_agree (k+1) j (by omega) (by omega)]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a285279_c2.main := by
  intro n hn
  classical
  have hi : (Set.ofPred P).Infinite := by
    intro hf
    let m := hf.toFinset.card
    let k := 2*m+4
    have hc := Nat.count_le_card (p := P) hf (k+1)
    rw [count_agree k k le_rfl] at hc
    have hl := grow (2*k+1)
    have hh := good_prefix (iter (2*k+1)) (good_iter _) k (by omega)
    have hc' : (((iter (2*k+1)).take k).count 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hc
    have hmul := mul_le_mul_of_nonneg_right hc' (by linarith [slo] : 0 ≤ s)
    have hms := mul_nonneg (by positivity : 0 ≤ (m : ℝ)) (by linarith [shi] : 0 ≤ 2-s)
    have hk : (k : ℝ) = 2*(m : ℝ)+4 := by simp [k]
    rcases hh with ⟨_, lo, _⟩ | ⟨_, lo, _⟩ <;> nlinarith [shi]
  let j := a n
  have hj : P j := Nat.nth_mem_of_infinite hi _
  have hc : Nat.count P j = n - 1 := Nat.count_nth_of_infinite (p := P) hi _
  obtain ⟨hj1, hjx⟩ := hj
  have he : j - 1 + 1 = j := by omega
  have hcount := count_agree j (j-1) (by omega)
  rw [he, hc] at hcount
  have hl := grow (2*j+1)
  have hh := good_prefix (iter (2*j+1)) (good_iter _) (j-1) (by omega)
  rw [← letter_agree j j hj1 le_rfl, hjx, ← hcount] at hh
  have hn' : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hj' : ((j-1 : ℕ) : ℝ) = (j : ℝ)-1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  rcases hh with ⟨h, _, _⟩ | ⟨_, lo, up⟩
  · omega
  · rw [hn', hj'] at lo up
    change -2 < (n : ℝ)*s - (j : ℝ) ∧ (n : ℝ)*s - (j : ℝ) < 1
    constructor <;> linarith
