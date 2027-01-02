import OMAStatements.S_mo_194510_c2

open OMA.S_mo_194510_c2

private def gap (a b : ℕ) : ℤ :=
  (b : ℤ) - a - (if a < b then 1 else 0)

private theorem gap_step (i a b : ℕ) (hne : a ≠ b) :
    gap (simple i a) (simple i b) ≤ gap a b + 1 := by
  unfold gap simple
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem gap_word (w : List ℕ) (a b : ℕ) (hne : a ≠ b) :
    gap (evaluate w a) (evaluate w b) ≤ gap a b + (w.length : ℤ) := by
  induction w with
  | nil => simp [evaluate]
  | cons i w ih =>
    have h := gap_step i (evaluate w a) (evaluate w b)
      (fun he => hne ((evaluate w).injective he))
    change gap (simple i (evaluate w a)) (simple i (evaluate w b)) ≤
      gap a b + ((w.length + 1 : ℕ) : ℤ)
    omega

private theorem word_data (n : ℕ) :
    (∀ i ∈ word n, i ≤ n) ∧
    evaluate (word n) = Equiv.swap 0 (n + 1) ∧
    (word n).length = 2 * n + 1 ∧
    (word n).count 0 = 1 ∧
    (0 < n → (word n).count n = 2) := by
  induction n with
  | zero => simp [word, evaluate, simple]
  | succ n ih =>
    obtain ⟨hm, he, hl, h0, _⟩ := ih
    have hn : n + 1 ∉ word n := fun h => by
      have := hm _ h
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [word, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h
      · omega
      · have := hm _ h
        omega
      · omega
    · simp only [word, evaluate, List.map_cons, List.map_append, List.prod_cons,
        List.prod_append, List.prod_nil, mul_one, List.map_nil] at *
      rw [he]
      unfold simple
      rw [← mul_assoc, Equiv.swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm]
    · simp [word, hl]
      omega
    · simp [word, List.count_cons, List.count_append, h0]
    · intro _
      have hz : (word n).count (n + 1) = 0 := List.count_eq_zero.mpr hn
      simp [word, List.count_cons, List.count_append, hz]

theorem OMA.solution : type_of% @OMA.S_mo_194510_c2.main := by
  intro n
  obtain ⟨hm, he, hl, h0, hc⟩ := word_data n
  refine ⟨hm, he, hl, ?_, fun hp => ⟨h0, hc hp⟩⟩
  intro w hw
  have h := gap_word w (n + 1) 0 (by omega)
  rw [hw] at h
  have hn : n + 1 ≠ 0 := by omega
  have hp : 0 < n + 1 := by omega
  simp [gap, Equiv.swap_apply_def, hn, hp, Ne.symm hn] at h
  omega
