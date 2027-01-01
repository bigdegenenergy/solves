import OMAStatements.S_mo_157673_c2

open OMA.S_mo_157673_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157673_c2.main) := by
  intro h
  have hd : 0 < (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ).totalDegree := by
    rw [MvPolynomial.totalDegree_X]
    exact Nat.zero_lt_one
  obtain ⟨c, C, X₀, hc, _, hb⟩ :=
    h 1 (MvPolynomial.X 0) id Nat.zero_lt_one hd Filter.tendsto_id
  let X : ℝ := max X₀ 1
  have hX : X₀ ≤ X := le_max_left _ _
  have hp : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz : count (MvPolynomial.X (0 : Fin 1)) X X = 0 := by
    unfold count
    have he : {x : Fin 1 → ℤ |
        -X ≤ (MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1)) : ℤ) ∧
        (MvPolynomial.eval x (MvPolynomial.X (0 : Fin 1)) : ℤ) ≤ X ∧
        (∃ i, X < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * X)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [Set.mem_setOf_eq, MvPolynomial.eval_X] at hx
      obtain ⟨hl, hu, ⟨i, hi⟩, _⟩ := hx
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst i
      exact (not_lt_of_ge (abs_le.mpr ⟨hl, hu⟩)) hi
    rw [he, Set.ncard_empty]
  have hlow := (hb X hX).1
  simp only [id_eq, hz, Nat.cast_zero] at hlow
  exact (not_le_of_gt (mul_pos hc (Real.rpow_pos_of_pos hp _))) hlow
