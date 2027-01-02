import OMAStatements.S_oeis_a055187_c2

open OMA.S_oeis_a055187_c2
open scoped BigOperators

namespace OMA.Counting187

private def T (t : ℕ) := step^[t] [1]

private def keys (s : List ℕ) :=
  (List.range (s.foldr max 0 + 1)).filter (fun k => k ∈ s)

private theorem le_fold {s : List ℕ} {k : ℕ} (h : k ∈ s) :
    k ≤ s.foldr max 0 := by
  induction s with
  | nil => simp at h
  | cons x s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem mem_keys {s : List ℕ} {k : ℕ} : k ∈ keys s ↔ k ∈ s := by
  simp only [keys, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨by have := le_fold h; omega, h⟩⟩

private theorem card_keys (s : List ℕ) : (keys s).length = s.toFinset.card := by
  have h : (keys s).toFinset = s.toFinset := by
    ext k
    simp [mem_keys]
  rw [← h, List.toFinset_card_of_nodup]
  exact List.Nodup.filter _ List.nodup_range

private theorem sum_counts (s : List ℕ) (F : Finset ℕ)
    (h : ∀ k ∈ s, k ∈ F) : ∑ k ∈ F, s.count k = s.length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have hx := h x (by simp)
    have hs := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    calc
      ∑ k ∈ F, (x :: s).count k =
          ∑ k ∈ F, (s.count k + if k = x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases e : k = x
        · subst k
          simp [List.count_cons, Nat.add_comm]
        · simp [List.count_cons, e, Ne.symm e]
      _ = (x :: s).length := by simp [Finset.sum_add_distrib, hs, hx]

private theorem next (t : ℕ) :
    T (t+1) = T t ++ (keys (T t)).flatMap (fun k => [(T t).count k, k]) := by
  simp only [T, Function.iterate_succ_apply', step, keys] <;> rfl

private theorem prefix_eq {u v : ℕ} (h : u ≤ v) : ∃ l, T v = T u ++ l := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @step v h ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ _, by rw [next, hl, List.append_assoc]⟩

private theorem length_next (t : ℕ) :
    (T (t+1)).length = (T t).length + 2 * (T t).toFinset.card := by
  rw [next, List.length_append, ← card_keys]
  congr 1
  generalize keys (T t) = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem one_mem (t : ℕ) : 1 ∈ T t := by
  obtain ⟨l, hl⟩ := prefix_eq (Nat.zero_le t)
  rw [hl]
  simp [T]

private theorem length_gt (t : ℕ) : t < (T t).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 0 < (T t).toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using one_mem t⟩
    rw [length_next]
    omega

private theorem positive (t k : ℕ) (h : k ∈ T t) : 0 < k := by
  induction t generalizing k with
  | zero =>
    have e : k = 1 := by simpa [T] using h
    omega
  | succ t ih =>
    rw [next, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨j, hj, h⟩
    · exact ih k h
    · have hj' := mem_keys.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact List.count_pos_iff.mpr hj'
      · exact ih _ hj'

private theorem count_mem (t k : ℕ) (h : k ∈ T t) : (T t).count k ∈ T (t+1) := by
  rw [next, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨k, mem_keys.mpr h, by simp⟩

private theorem get_eq (t i : ℕ) (hi : i < (T t).length) :
    a (i+1) = (T t)[i] := by
  have hp : i < (T (i+1)).length := by have := length_gt (i+1); omega
  suffices (T (i+1))[i] = (T t)[i] by
    change (T (i+1)).getD (i+1-1) 0 = _
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    exact this
  rcases le_total (i+1) t with h | h
  · obtain ⟨l, hl⟩ := prefix_eq h
    have e : (T t)[i]? = (T (i+1))[i]? := by
      rw [hl, List.getElem?_append_left hp]
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp] using e.symm
  · obtain ⟨l, hl⟩ := prefix_eq h
    have e : (T (i+1))[i]? = (T t)[i]? := by
      rw [hl, List.getElem?_append_left hi]
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hp] using e

private theorem mem_le (n t k : ℕ) (hn : (T t).length ≤ n) (hk : k ∈ T t) :
    k ≤ (Finset.Icc 1 n).sup a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  rw [← get_eq t i hi]
  exact Finset.le_sup (f := a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem card_le (n t : ℕ) (hn : (T t).length ≤ n) :
    (T t).toFinset.card ≤ (Finset.Icc 1 n).sup a := by
  let M := (Finset.Icc 1 n).sup a
  have h : (T t).toFinset ⊆ Finset.Icc 1 M := by
    intro k hk
    have hk' := List.mem_toFinset.mp hk
    exact Finset.mem_Icc.mpr ⟨positive t k hk', mem_le n t k hn hk'⟩
  simpa [Nat.card_Icc] using Finset.card_le_card h

private theorem interval (n u : ℕ) (h : n < (T u).length) (hn : 1 ≤ n) :
    ∃ t, (T t).length ≤ n ∧ n < (T (t+1)).length := by
  induction u with
  | zero => simp [T] at h; omega
  | succ u ih =>
    by_cases hu : (T u).length ≤ n
    · exact ⟨u, hu, h⟩
    · exact ih (by omega)

private theorem bound (n : ℕ) (hn : 1 ≤ n) :
    n + 4 ≤ ((Finset.Icc 1 n).sup a + 2)^2 := by
  obtain ⟨t, ht, hu⟩ := interval n n (length_gt n) hn
  let M := (Finset.Icc 1 n).sup a
  cases t with
  | zero =>
    have hsmall : (T (0+1)).length = 3 := by decide
    have hm : 1 ≤ M := mem_le n 0 1 ht (one_mem 0)
    rw [hsmall] at hu
    change n + 4 ≤ (M+2)^2
    nlinarith
  | succ t =>
    have hprev : (T t).length ≤ n := by
      rw [length_next] at ht
      omega
    have hc : (T t).length ≤ (T t).toFinset.card * M := by
      rw [← sum_counts (T t) (T t).toFinset (fun k hk => List.mem_toFinset.mpr hk)]
      simpa using Finset.sum_le_sum (fun k hk => mem_le n (t+1) _ ht
        (count_mem t k (List.mem_toFinset.mp hk)))
    have hmul := Nat.mul_le_mul_right M (card_le n t hprev)
    have h1 : (T t).toFinset.card ≤ M := card_le n t hprev
    have h2 : (T (t+1)).toFinset.card ≤ M := card_le n (t+1) ht
    rw [length_next (t+1), length_next t] at hu
    change n + 4 ≤ (M+2)^2
    nlinarith

private theorem eventual (c : ℝ) (hc : c < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, c < (((Finset.Icc 1 n).sup a : ℕ) : ℝ) / Real.sqrt n := by
  have hd : 0 < 1-c := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2/(1-c))^2)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hs := Real.sq_sqrt hn0.le
  have hp := Real.sqrt_pos.2 hn0
  have hsmall : 2/(1-c) < Real.sqrt n := by
    by_contra! h
    have he := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2/(1-c) + Real.sqrt n by positivity)
    nlinarith
  have hlarge : 2 < Real.sqrt n * (1-c) := (div_lt_iff₀ hd).mp hsmall
  let M : ℝ := ((Finset.Icc 1 n).sup a : ℕ)
  have hb : (n : ℝ) + 4 ≤ (M+2)^2 := by
    dsimp only [M]
    exact_mod_cast bound n hn1
  have hm : 0 ≤ M := by positivity
  have hh : Real.sqrt n ≤ M+2 := by
    by_contra! h
    have he := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt n + (M+2) by positivity)
    nlinarith
  apply (lt_div_iff₀ hp).2
  change c * Real.sqrt n < M
  nlinarith

end OMA.Counting187

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055187_c2.main := by
  refine ⟨?_, OMA.Counting187.bound, OMA.Counting187.eventual⟩
  decide
