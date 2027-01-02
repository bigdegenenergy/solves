import OMAStatements.S_mo_136541_c2

open OMA.S_mo_136541_c2 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_136541_c2.main := by
  refine ⟨.jacobs2005_ex2_2_9, ?_, ?_⟩
  · intro S T P Q φ h t f hf s hs
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSpace T := ⊤
    change (∀ x, (P x).map φ = Q (φ x)) at h
    subst t
    change Integrable f (Q (φ s)).toMeasure ∧ _ at hf
    change Integrable (f ∘ φ) (P s).toMeasure ∧ _
    have hm : Measurable φ := fun _ _ => trivial
    have he : Measure.map φ (P s).toMeasure = (Q (φ s)).toMeasure := by
      rw [← h s, PMF.toMeasure_map φ (P s) hm]
    have ha : AEStronglyMeasurable f (Measure.map φ (P s).toMeasure) := by
      rw [he]
      exact hf.1.aestronglyMeasurable
    refine ⟨(integrable_map_measure ha hm.aemeasurable).mp (he ▸ hf.1), ?_⟩
    change (∫ u, f (φ u) ∂(P s).toMeasure) = f (φ s)
    rw [← integral_map hm.aemeasurable ha, he]
    exact hf.2
  · intro S T φ h Q
    obtain ⟨ψ, hψ⟩ := h.hasRightInverse
    refine ⟨fun s => (Q (φ s)).map ψ, ?_⟩
    change ∀ s, ((Q (φ s)).map ψ).map φ = Q (φ s)
    intro s
    rw [PMF.map_comp]
    have he : φ ∘ ψ = id := funext hψ
    rw [he, PMF.map_id]
