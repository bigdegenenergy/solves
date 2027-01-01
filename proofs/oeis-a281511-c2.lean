import OMAStatements.S_oeis_a281511_c2

open OMA.S_oeis_a281511_c2

private theorem getD_le_sum (l : List ℕ) (p : ℕ) : l.getD p 0 ≤ l.sum := by
  induction l generalizing p with
  | nil => simp
  | cons x xs ih =>
    cases p with
    | zero => simp
    | succ p =>
      have h := ih p
      simp at h ⊢
      omega

private theorem pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private theorem pre_get (n p : ℕ) (h : p < n) :
    (pre n).getD p 0 = a p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hp : p < n
    · have hl : p < (pre n).length := by simpa [pre_length] using hp
      rw [pre, List.getD_eq_getElem, List.getElem_append_left hl]
      exact (List.getD_eq_getElem (pre n) 0 hl).symm.trans (ih hp)
      · simpa [pre_length] using Nat.lt_succ_of_lt hp
    · have he : p = n := by omega
      subst p
      have hh : (pre n).length = n := pre_length n
      rw [pre, List.getD_eq_getElem, List.getElem_append_right]
      · simp [hh, a]
      · omega
      · simp [hh]

private theorem a_choice (n : ℕ) : a n ∈ choices (pre n) := by
  unfold a
  apply Nat.sInf_mem
  refine ⟨(pre n).sum + 1, Nat.zero_lt_succ _, ?_⟩
  rintro ⟨p, j, k, _, _, _, hp, _, _⟩
  have hle := getD_le_sum (pre n) p
  omega

private theorem a_avoids (p j k : ℕ) (hj : 1 ≤ j) (hk : j ≤ k)
    (h₁ : a p = a (p+j)) (h₂ : a p = a (p+k)) :
    a (p+j+k) ≠ a p := by
  intro h₃
  have hc := a_choice (p+j+k)
  change 0 < _ ∧ ¬ ∃ q u v : ℕ, 1 ≤ u ∧ u ≤ v ∧
    q + u + v = (pre (p+j+k)).length ∧
    (pre (p+j+k)).getD q 0 = a (p+j+k) ∧
    (pre (p+j+k)).getD (q+u) 0 = a (p+j+k) ∧
    (pre (p+j+k)).getD (q+v) 0 = a (p+j+k) at hc
  apply hc.2
  refine ⟨p, j, k, hj, hk, (pre_length _).symm, ?_, ?_, ?_⟩
  · rw [pre_get _ _ (by omega), h₃]
  · rw [pre_get _ _ (by omega), h₃, ← h₁]
  · rw [pre_get _ _ (by omega), h₃, ← h₂]

private def witness (t n : ℕ) : ℕ :=
  if n = 0 ∨ n = 1 ∨ n = t then 1 else n + 2

private theorem witness_pattern (t : ℕ) (ht : 3 ≤ t) :
    legal (witness t) ∧ occurs (witness t) 1 1 t := by
  have hw (n : ℕ) : witness t n = 1 ∨ witness t n = n + 2 := by
    unfold witness
    split <;> simp
  have hs (n : ℕ) (h : witness t n = 1) : n = 0 ∨ n = 1 ∨ n = t := by
    unfold witness at h
    split at h
    · assumption
    · omega
  constructor
  · refine ⟨fun n => by rcases hw n with h|h <;> omega, ?_⟩
    intro p j k hj hk h₁ h₂ h₃
    have hp : witness t p = 1 := by
      rcases hw p with h|h
      · exact h
      · rcases hw (p+j) with g|g <;> omega
    rcases hs p hp with h|h|h <;>
      rcases hs (p+j) (h₁.symm.trans hp) with u|u|u <;>
      rcases hs (p+k) (h₂.symm.trans hp) with v|v|v <;>
      rcases hs (p+j+k) (h₃.trans hp) with w|w|w <;> omega
  · exact ⟨0, by simp [witness], by simp [witness], by simp [witness]⟩

private theorem same_start (n m : ℕ) (hn : a n = 1) (hn' : a (n+1) = 1)
    (hm : a m = 1) (hm' : a (m+1) = 1) : n = m := by
  have impossible (x y : ℕ) (hxy : x < y) (hx : a x = 1) (hx' : a (x+1) = 1)
      (hy : a y = 1) (hy' : a (y+1) = 1) : False := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hxy)
    exact a_avoids x 1 k (by omega) (by omega) (hx.trans hx'.symm)
      (hx.trans hy.symm) ((congrArg a (by omega : x+1+k = x+k+1)).trans (hy'.trans hx.symm))
  rcases lt_trichotomy n m with h|h|h
  · exact (impossible n m h hn hn' hm hm').elim
  · exact h
  · exact (impossible m n h hm hm' hn hn').elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281511_c2.main) := by
  intro h
  obtain ⟨n, hn, hn', hn3⟩ := h 1 1 3 (by omega) (by omega) (by omega)
    ⟨witness 3, witness_pattern 3 (by omega)⟩
  obtain ⟨m, hm, hm', hm4⟩ := h 1 1 4 (by omega) (by omega) (by omega)
    ⟨witness 4, witness_pattern 4 (by omega)⟩
  obtain rfl := same_start n m hn hn' hm hm'
  exact a_avoids n 1 3 (by omega) (by omega) (hn.trans hn'.symm)
    (hn.trans hn3.symm) ((congrArg a (by omega : n+1+3 = n+4)).trans (hm4.trans hn.symm))
