import OMAStatements.S_mo_444183_c2

open OMA.S_mo_444183_c2
open Filter MeasureTheory
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_444183_c2.main := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (Real.exp y : ℂ))
      (Real.exp x : ℂ) x := fun x => (Real.hasDerivAt_exp x).ofReal_comp
  have he : deriv (fun y : ℝ => (Real.exp y : ℂ)) =
      fun y : ℝ => (Real.exp y : ℂ) := funext fun x => (hd x).deriv
  have hn : ∀ x : ℝ, ‖(Real.exp x : ℂ)‖ = Real.exp x := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
  refine ⟨fun _ => 0, fun x => (Real.exp x : ℂ), -1, contDiff_const,
    Complex.ofRealCLM.contDiff.comp Real.contDiff_exp, tendsto_const_nhds,
    tendsto_const_nhds, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro x
    rw [he, congrFun he x]
    simp
  · intro x hx
    exact (Real.exp_ne_zero x) (Complex.ofReal_eq_zero.mp hx)
  · simpa only [hn] using Real.tendsto_exp_atTop
  · intro h
    have hi : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Set.Ici 0)) := by
      apply h.integrableOn.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
      have hex : 1 ≤ Real.exp x := Real.one_le_exp (show 0 ≤ x from hx)
      rw [hn, norm_one]
      nlinarith
    have hf := (integrable_const_iff (μ := volume.restrict (Set.Ici (0 : ℝ)))).mp hi
    haveI : IsFiniteMeasure (volume.restrict (Set.Ici (0 : ℝ))) :=
      hf.resolve_left one_ne_zero
    have hvol := measure_lt_top (volume.restrict (Set.Ici (0 : ℝ))) Set.univ
    simpa [Measure.restrict_apply_univ, Real.volume_Ici] using hvol
