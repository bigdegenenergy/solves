import OMAStatements.S_mo_237897_c2

open OMA.S_mo_237897_c2 MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

/- Differentiate the integrated drift, never the Brownian path. -/
private theorem solvePath (a b σ α x t : ℝ) (hα : 0 < α) (ht : 0 ≤ t)
    (w v : ℝ → ℝ) (hw : ContinuousOn w (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (he : ∀ u, 0 ≤ u → v u = x + (∫ s in (0:ℝ)..u, a - b * exp (α * v s)) + σ*w u) :
    v t = pathValue a b σ α x t w := by
  let f := fun s : ℝ => a - b * exp (α * v (max s 0))
  have vc : Continuous (fun s => v (max s 0)) :=
    hv.comp_continuous (by fun_prop : Continuous (fun s : ℝ => max s 0)) (fun s => le_max_right s 0)
  have fc : Continuous f := continuous_const.sub (continuous_const.mul (continuous_const.mul vc).rexp)
  let D := fun u => ∫ s in (0:ℝ)..u, f s
  have hd (u : ℝ) : HasDerivAt D (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (fc.intervalIntegrable _ _)
      (fc.stronglyMeasurableAtFilter _ _) fc.continuousAt
  have ve (u : ℝ) (hu : 0 ≤ u) : v u = x + D u + σ*w u := by
    rw [he u hu]
    have eq : (∫ s in (0:ℝ)..u, a - b * exp (α * v s)) = D u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu]
      intro s hs
      simp [f, max_eq_left hs.1]
    rw [eq]
  let g := fun s => exp (α * (x + a*s + σ*w s))
  let H := fun s => exp (α * (a*s - D s))
  have hh (s : ℝ) : HasDerivAt H (H s * (α * (a * 1 - f s))) s :=
    (((((hasDerivAt_id' s).const_mul a).sub (hd s)).const_mul α)).exp
  have der (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt H (α*b*g s) s := by
    convert hh s using 1
    have heq : H s * exp (α * v s) = g s := by
      unfold H g
      rw [← exp_add, ve s hs.1.le]
      ring_nf
    rw [← heq]
    unfold f
    rw [max_eq_left hs.1.le]
    ring
  have gc : ContinuousOn g (Icc 0 t) := by
    have wc := hw.mono (show Icc 0 t ⊆ Ici 0 from fun _ h => h.1)
    unfold g
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (show ContinuousOn H (Icc 0 t) from (continuous_iff_continuousAt.mpr
      fun s => (hh s).continuousAt).continuousOn) der
    (ContinuousOn.intervalIntegrable_of_Icc ht (continuousOn_const.mul gc))
  rw [intervalIntegral.integral_const_mul, show H 0 = 1 by simp [H, D]] at hi
  have key : 1 + α*b * (∫ s in (0:ℝ)..t, g s) = H t := by linarith
  change v t = x + a*t + σ*w t - log (1 + α*b * (∫ s in (0:ℝ)..t, g s)) / α
  rw [key, ve t ht]
  unfold H
  rw [Real.log_exp]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_237897_c2.main := by
  intro Ω _ P _ a b σ α x hb hσ hα W v hm hB he t ht
  dsimp only
  let F := fun ω => pathValue a b σ α x t (fun s => W s ω)
  have eq : v t =ᵐ[P] F := by
    filter_upwards [he, hB.cont] with ω hv hw
    have wc : ContinuousOn (fun s => W s ω) (Ici 0) := by
      have h := (hw.comp continuous_real_toNNReal).continuousOn (s := Ici (0:ℝ))
      exact h.congr (fun s hs => by simp [Real.coe_toNNReal s hs])
    exact solvePath a b σ α x t hα ht _ _ wc hv.1 hv.2
  let G := fun z : ℝ × Ω => exp (α * (x + a*z.1 + σ * Function.uncurry W z))
  have hg : Measurable G := by unfold G; fun_prop
  have law (s : ℝ) (hs : 0 ≤ s) : P.map (W s) = gaussianReal 0 ⟨s,hs⟩ :=
    (hB.toIsPreBrownianReal.hasLaw_eval ⟨s,hs⟩).map_eq
  have split (s : ℝ) (ω : Ω) :
      G (s,ω) = exp (α*(x+a*s)) * exp ((α*σ)*W s ω) := by
    rw [← exp_add]
    simp only [G, Function.uncurry]
    ring_nf
  have gi : Integrable G ((volume.restrict (Ioc 0 t)).prod P) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp_rw [split]
      apply Integrable.const_mul
      rw [← mgf_pos_iff, mgf_gaussianReal (law s hs.1.le)]
      exact exp_pos _
    · have hc : Continuous (fun s : ℝ => exp (α*(x+a*s)) * exp (0 * (α*σ) + s*(α*σ)^2/2)) := by
        fun_prop
      apply (hc.integrableOn_Icc (a := 0) (b := t) |>.mono_set Ioc_subset_Icc_self).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hnorm (ω : Ω) : ‖G (s,ω)‖ = G (s,ω) := Real.norm_of_nonneg (exp_pos _).le
      simp_rw [hnorm, split]
      rw [integral_const_mul]
      exact congrArg (fun r => exp (α*(x+a*s))*r) (mgf_gaussianReal (law s hs.1.le) (α*σ)).symm
  let Y := fun ω => 1 + α*b * ∫ s in (0:ℝ)..t, G (s,ω)
  have yi : Integrable Y P := by
    unfold Y
    simp_rw [intervalIntegral.integral_of_le ht]
    exact (integrable_const _).add (gi.integral_prod_right.const_mul _)
  have yl : MemLp (fun ω => log (Y ω)) 2 P := by
    have ym : AEStronglyMeasurable (fun ω => log (Y ω)) P :=
      (Real.measurable_log.comp_aemeasurable yi.aemeasurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq ym).2 ?_
    apply (yi.const_mul 4).mono' (by fun_prop)
    filter_upwards with ω
    have hy : 1 ≤ Y ω := by
      have hp : 0 ≤ ∫ s in (0:ℝ)..t, G (s,ω) :=
        intervalIntegral.integral_nonneg ht (fun _ _ => (exp_pos _).le)
      unfold Y
      exact le_add_of_nonneg_right (by positivity)
    have hh := Real.add_one_le_exp (log (Y ω) / 2)
    have he2 : exp (log (Y ω) / 2) ^ 2 = Y ω := by
      rw [sq, ← exp_add, add_halves, exp_log (by linarith)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [log_nonneg hy, exp_pos (log (Y ω) / 2)]
  have wt : MemLp (W t) 2 P :=
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two
  have fl : MemLp F 2 P := by
    simp only [F, pathValue, div_eq_mul_inv]
    exact ((memLp_const (x + a*t)).add (wt.const_mul σ)).sub (yl.mul_const α⁻¹)
  refine ⟨fl.ae_eq eq.symm, integral_congr_ae eq, ?_⟩
  rw [variance_congr eq, variance_eq_integral fl.aemeasurable]
