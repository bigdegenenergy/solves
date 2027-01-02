import OMAStatements.S_mo_261176_c2

open OMA.S_mo_261176_c2 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261176_c2.main) := by
  intro h
  let a : RV := fun w => if w then 1 else 0
  let b : RV := fun w => if w then 0 else 1
  let X : StepProcess := ⟨a, a⟩
  let Z : StepProcess := ⟨a, b⟩
  have he (t : ℝ) (f : ℝ → ℝ) :
      expectation (f ∘ value X t) = expectation (f ∘ value Z t) := by
    unfold value
    split_ifs <;> simp [expectation, Function.comp_def, X, Z, a, b, add_comm]
  have hl := h 1 (fun _ => X) Z
    (fun _ _ _ _ _ => le_rfl)
    (fun t _ f _ => (he t f).le)
    (fun t f _ _ => by
      rw [← he t f]
      exact tendsto_const_nhds)
  let f : ℝ → ℝ := fun x => min (x ^ 2) 4
  have hf : Continuous f := (continuous_id.pow 2).min continuous_const
  have hb : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
    refine ⟨4, fun x => ?_⟩
    exact (abs_of_nonneg (le_min (sq_nonneg x) (by norm_num))).trans_le
      (min_le_right _ _)
  have hc : expectation (f ∘ integral (drift 1) X) =
      expectation (f ∘ integral (drift 1) Z) :=
    tendsto_nhds_unique tendsto_const_nhds (hl f hf hb)
  norm_num [expectation, Function.comp_def, integral, drift, X, Z, a, b, f,
    min_def] at hc
