import OMAStatements.S_mo_208230_c2

open OMA.S_mo_208230_c2 MeasureTheory Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_208230_c2.main := by
  intro P
  constructor
  · rintro rfl R
    exact ⟨LinearIsometryEquiv.refl ℝ Space, by simp, by simp⟩
  · intro hP
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Sphere
    have hm : MeasurableSet D := hDc.measurableSet
    letI : NullSingletonClass area := Measure.nullSingletonClass_hausdorff Sphere (by norm_num)
    have hzero : area D = 0 := by
      exact hDc.measure_zero area
    have harea : area Dᶜ = area univ := by
      calc
        area Dᶜ = area (univ \ D) := by congr 1; ext x; simp
        _ = area univ := measure_sdiff_null hzero
    refine ⟨Dᶜ, hm.compl, ?_, harea, ?_⟩
    · rintro ⟨g, _, hg⟩
      obtain ⟨p, hp⟩ := hP
      simpa [hDd.interior_compl] using hg p hp
    · intro T _
      rw [harea]
      exact measure_mono (subset_univ T)
