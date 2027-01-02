import OMAStatements.S_mo_295591_c2

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_295591_c2.main := by
  intro Y g c C y₀ hc hcC hy h0 hd hg
  have hC : 0 < C := hc.trans_le hcC
  have factor (a t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => Real.exp (a * s) * Y s)
        (Real.exp (a * t) * (a * Y t + g t)) t := by
    have ha : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have he := ha.exp.mul (hd t ht)
    rw [mul_add, ← mul_assoc]
    exact he
  have upper : AntitoneOn (fun t => Real.exp (c * t) * Y t) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (factor c t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (factor c t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(factor c t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hg t ht').2])
  have lower : MonotoneOn (fun t => Real.exp (C * t) * Y t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (factor C t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (factor C t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(factor C t ht').deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(hg t ht').1])
  have bounds t (ht : 0 ≤ t) :
      y₀ * Real.exp (-C * t) ≤ Y t ∧ Y t ≤ y₀ * Real.exp (-c * t) := by
    have hl := lower (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht ht
    have hu := upper (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht ht
    simp only [mul_zero, Real.exp_zero, one_mul, h0] at hl hu
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact ⟨by simpa [mul_comm] using hl, by simpa [mul_comm] using hu⟩
  have integral (a : ℝ) (ha : 0 < a) :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (y₀ * Real.exp (-a * t))) =
        ENNReal.ofReal (y₀ / a) := by
    have hi : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul y₀)]
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0) 0]
      simp [div_eq_mul_inv]
    · exact Filter.Eventually.of_forall (fun t => mul_nonneg hy (Real.exp_pos _).le)
  refine ⟨bounds, ?_, ?_⟩
  · rw [← integral C hC]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal (bounds t ht.le).1))
  · rw [← integral c hc]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal (bounds t ht.le).2))
