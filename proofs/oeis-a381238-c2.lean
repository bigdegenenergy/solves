import OMAStatements.S_oeis_a381238_c2

/-- A floor of zero forces 0 ≤ b < 1, which contradicts b·c² = 1 with c² ≤ 1; a pole forces b = 0. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a381238_c2.main := by
  intro R _ _ _ c b a hc hb0 hrec hfl
  have key : ∀ n, a n = 0 ↔ ∃ m, n = m + 1 ∧ c (b m) = 0 := by
    intro n
    constructor
    · intro ha
      have h1 := (hfl n).2
      rw [ha] at h1
      simp only [Nat.cast_zero, zero_add] at h1
      have h0 := (hfl n).1
      rw [ha] at h0
      simp only [Nat.cast_zero] at h0
      rcases n with _ | m
      · rw [hb0] at h1; exact absurd h1 (lt_irrefl 1)
      · refine ⟨m, rfl, ?_⟩
        by_contra hne
        rcases hrec m with ⟨h, _⟩ | h
        · exact hne h
        · have hsq : c (b m) ^ 2 ≤ 1 := hc _
          have : b (m + 1) * c (b m) ^ 2 ≤ b (m + 1) * 1 :=
            mul_le_mul_of_nonneg_left hsq h0
          have : (1 : R) < 1 := by
            calc (1 : R) = b (m + 1) * c (b m) ^ 2 := h.symm
              _ ≤ b (m + 1) * 1 := this
              _ = b (m + 1) := mul_one _
              _ < 1 := h1
          exact lt_irrefl _ this
    · rintro ⟨m, rfl, hm⟩
      have hb : b (m + 1) = 0 := by
        rcases hrec m with ⟨_, h⟩ | h
        · exact h
        · rw [hm] at h; simp at h
      have h0 := (hfl (m + 1)).1
      rw [hb] at h0
      exact_mod_cast le_antisymm (by exact_mod_cast h0) (Nat.zero_le _)
  refine ⟨key, ?_⟩
  intro hne hsurj
  obtain ⟨n, hn⟩ := hsurj 0
  obtain ⟨m, _, hm⟩ := (key n).1 hn
  exact hne m hm
