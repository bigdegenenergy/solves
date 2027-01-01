import OMAStatements.S_mo_254203_c2

namespace OMA.P_mo_254203_c2

open MeasureTheory Filter Topology OMA.S_mo_254203_c2
open scoped ContDiff ENNReal Pointwise

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def mollifyVec {d : ℕ} (Ω : Set (Space d))
    (g : Space d → Space d) (ρ : Space d → ℝ) (r : ℝ) (x : Space d) : Space d :=
  ∫ y in Ω, ((r ^ d)⁻¹ * ρ (r⁻¹ • (x - y))) • g y

noncomputable def muRho {d : ℕ} (ρ : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity fun z => ENNReal.ofReal (ρ z)

lemma rho_eq_zero_of_not_mem_closedBall {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ)
    {z : Space d} (hz : z ∉ Metric.closedBall (0 : Space d) 1) : ρ z = 0 := by
  by_contra h
  exact hz (hρ.2.2.1 (subset_tsupport ρ h))

lemma rho_eq_zero_of_one_lt_norm {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ)
    {z : Space d} (hz : 1 < ‖z‖) : ρ z = 0 := by
  apply rho_eq_zero_of_not_mem_closedBall hρ
  simp [Metric.mem_closedBall, not_le.mpr hz]

lemma rho_scaled_eq_zero {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ)
    {r : ℝ} (hr : 0 < r) {x y : Space d} (hy : y ∉ Metric.closedBall x r) :
    ρ (r⁻¹ • (x - y)) = 0 := by
  rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
  apply rho_eq_zero_of_one_lt_norm hρ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact (one_lt_inv_mul₀ hr).mpr hy

lemma rho_integral_eq_one {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    (∫ x : Space d, ρ x) = 1 := by
  have h1 : (∫ x : Space d, ρ x) = ∫ x in Metric.closedBall (0 : Space d) 1, ρ x := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      rho_eq_zero_of_not_mem_closedBall hρ hx
  rw [h1]
  by_cases hd : d = 0
  · subst hd
    have hset : Metric.closedBall (0 : Space 0) 1 = Metric.ball (0 : Space 0) 1 := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hset]
    exact hρ.2.2.2.2
  · have hpos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nontrivial (Space d) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, hpos⟩ 1, by
        intro h
        have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hpos⟩
        simp at h0⟩⟩
    have hae : (Metric.closedBall (0 : Space d) 1 : Set (Space d)) =ᵐ[volume]
        Metric.ball (0 : Space d) 1 := by
      rw [← Metric.ball_union_sphere]
      exact union_ae_eq_left_of_ae_eq_empty
        (ae_eq_empty.mpr (Measure.addHaar_sphere volume (0 : Space d) 1))
    rw [setIntegral_congr_set hae]
    exact hρ.2.2.2.2

lemma rho_integrable {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    Integrable ρ volume :=
  hρ.1.continuous.integrable_of_hasCompactSupport hρ.2.1

lemma rho_bound {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Space d, ρ x ≤ M := by
  obtain ⟨C, hC⟩ := hρ.2.1.exists_bound_of_continuous hρ.1.continuous
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ.2.2.2.1 x)] at hx
  exact hx.trans (le_max_left _ _)

lemma fderiv_rho_bound {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Space d, ‖fderiv ℝ ρ x‖ ≤ M := by
  have hcont : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fderiv ℝ ρ) := hρ.2.1.fderiv ℝ
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcont
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

lemma isProbabilityMeasure_muRho {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    IsProbabilityMeasure (muRho ρ) := by
  refine ⟨?_⟩
  rw [muRho, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (rho_integrable hρ) (Eventually.of_forall hρ.2.2.2.1),
      rho_integral_eq_one hρ, ENNReal.ofReal_one]

lemma muRho_closedBall_eq_one {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    muRho ρ (Metric.closedBall (0 : Space d) 1) = 1 := by
  have := isProbabilityMeasure_muRho hρ
  have hcompl : muRho ρ (Metric.closedBall (0 : Space d) 1)ᶜ = 0 := by
    rw [muRho, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
    refine setLIntegral_eq_zero Metric.isClosed_closedBall.measurableSet.compl ?_
    intro z hz
    simp [rho_eq_zero_of_not_mem_closedBall hρ hz]
  have hadd := measure_add_measure_compl (μ := muRho ρ)
    (s := Metric.closedBall (0 : Space d) 1) Metric.isClosed_closedBall.measurableSet
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

lemma ae_mem_closedBall_muRho {d : ℕ} {ρ : Space d → ℝ} (hρ : IsMollifier ρ) :
    ∀ᵐ z ∂(muRho ρ), z ∈ Metric.closedBall (0 : Space d) 1 := by
  rw [ae_iff]
  change muRho ρ (Metric.closedBall (0 : Space d) 1)ᶜ = 0
  rw [muRho, withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl]
  refine setLIntegral_eq_zero Metric.isClosed_closedBall.measurableSet.compl ?_
  intro z hz
  simp [rho_eq_zero_of_not_mem_closedBall hρ hz]

lemma isProbabilityMeasure_muI :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  simp

lemma integral_comp_sub_smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Space d → F) (x : Space d) {r : ℝ} (hr : 0 < r) :
    (∫ y : Space d, (r ^ d)⁻¹ • h y) = ∫ z : Space d, h (x - r • z) := by
  have hsmul := Measure.integral_comp_smul (volume : Measure (Space d)) (fun w => h (x - w)) r
  have hfr : Module.finrank ℝ (Space d) = d := by simp
  rw [hfr] at hsmul
  have hsub : (∫ w : Space d, h (x - w)) = ∫ y : Space d, h y :=
    integral_sub_left_eq_self h volume x
  have habs : |(r ^ d)⁻¹| = (r ^ d)⁻¹ := abs_of_pos (inv_pos.mpr (pow_pos hr d))
  rw [hsmul, hsub, habs, integral_smul]

lemma mollification_eq_setIntegral_of_subset {d : ℕ} {Ω S : Set (Space d)}
    {u ρ : Space d → ℝ} (hρ : IsMollifier ρ) {r : ℝ} (hr : 0 < r) {x : Space d}
    (hxS : Metric.closedBall x r ⊆ S) (hxΩ : Metric.closedBall x r ⊆ Ω) :
    mollification Ω u ρ r x = ∫ y in S, u y * (r ^ d)⁻¹ * ρ (r⁻¹ • (x - y)) := by
  unfold mollification
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [rho_scaled_eq_zero hρ hr (fun h => hy (hxΩ h))]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [rho_scaled_eq_zero hρ hr (fun h => hy (hxS h))])]

lemma mollification_eq_integral_shift {d : ℕ} {Ω : Set (Space d)} {u ρ : Space d → ℝ}
    (hρ : IsMollifier ρ) {r : ℝ} (hr : 0 < r) {x : Space d}
    (hx : Metric.closedBall x r ⊆ Ω) :
    mollification Ω u ρ r x = ∫ z : Space d, u (x - r • z) * ρ z := by
  unfold mollification
  have hcompl : ∀ y ∈ Ωᶜ, u y * (r ^ d)⁻¹ * ρ (r⁻¹ • (x - y)) = 0 := fun y hy => by
    simp [rho_scaled_eq_zero hρ hr (fun h => hy (hx h))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hrew : (fun y : Space d => u y * (r ^ d)⁻¹ * ρ (r⁻¹ • (x - y))) =
      fun y : Space d => (r ^ d)⁻¹ • (u y * ρ (r⁻¹ • (x - y))) := by
    ext y; simp [smul_eq_mul]; ring
  rw [hrew, integral_comp_sub_smul (fun y => u y * ρ (r⁻¹ • (x - y))) x hr]
  congr 1; ext z
  have hz : r⁻¹ • (x - (x - r • z)) = z := by
    rw [sub_sub_cancel, inv_smul_smul₀ hr.ne']
  rw [hz]

lemma mollifyVec_eq_integral_shift {d : ℕ} {Ω : Set (Space d)} {g : Space d → Space d}
    {ρ : Space d → ℝ} (hρ : IsMollifier ρ) {r : ℝ} (hr : 0 < r) {x : Space d}
    (hx : Metric.closedBall x r ⊆ Ω) :
    mollifyVec Ω g ρ r x = ∫ z : Space d, ρ z • g (x - r • z) := by
  unfold mollifyVec
  have hcompl : ∀ y ∈ Ωᶜ, ((r ^ d)⁻¹ * ρ (r⁻¹ • (x - y))) • g y = 0 := fun y hy => by
    simp [rho_scaled_eq_zero hρ hr (fun h => hy (hx h))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hrew : (fun y : Space d => ((r ^ d)⁻¹ * ρ (r⁻¹ • (x - y))) • g y) =
      fun y : Space d => (r ^ d)⁻¹ • (ρ (r⁻¹ • (x - y)) • g y) := by
    ext y; rw [mul_smul]
  rw [hrew, integral_comp_sub_smul (fun y => ρ (r⁻¹ • (x - y)) • g y) x hr]
  congr 1; ext z
  have hz : r⁻¹ • (x - (x - r • z)) = z := by
    rw [sub_sub_cancel, inv_smul_smul₀ hr.ne']
  rw [hz]

lemma integrableOn_of_memLp_compact {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω S : Set (Space d)} {p : ℝ≥0∞} {f : Space d → F}
    (hf : MemLp f p (volume.restrict Ω)) (hp : 1 ≤ p) (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    IntegrableOn f S volume := by
  have hfS : MemLp f p (volume.restrict S) :=
    hf.mono_measure (Measure.restrict_mono hSΩ le_rfl)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using hS.measure_lt_top⟩
  exact hfS.integrable hp

lemma continuousAt_mollify_general {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω S : Set (Space d)} {f : Space d → F} {ρ : Space d → ℝ}
    (hρ : IsMollifier ρ) (hSΩ : S ⊆ Ω) (hfS : IntegrableOn f S volume)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {y₀ : Space d}
    (hball : Metric.closedBall y₀ (r + s) ⊆ S) :
    ContinuousAt (fun y => ∫ z in Ω, ((r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) • f z) y₀ := by
  have hsub : ∀ y ∈ Metric.ball y₀ s, Metric.closedBall y r ⊆ S := by
    intro y hy z hz
    apply hball
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy
    calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle z y y₀
      _ ≤ r + s := add_le_add hz hy.le
  have heq : (fun y => ∫ z in Ω, ((r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) • f z) =ᶠ[nhds y₀]
      (fun y => ∫ z in S, ((r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) • f z) := by
    filter_upwards [Metric.ball_mem_nhds y₀ hs] with y hy
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => by simp [rho_scaled_eq_zero hρ hr (fun h => hz (hSΩ (hsub y hy h)))]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz => by simp [rho_scaled_eq_zero hρ hr (fun h => hz (hsub y hy h))])]
  rw [continuousAt_congr heq]
  obtain ⟨M, hM0, hM⟩ := rho_bound hρ
  refine continuousAt_of_dominated
    (bound := fun z => (r ^ d)⁻¹ * M * ‖f z‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun y => ?_
    have hcont : Continuous (fun z : Space d => (r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) :=
      continuous_const.mul (hρ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul r⁻¹))
    exact hcont.aestronglyMeasurable.smul hfS.aestronglyMeasurable
  · refine Eventually.of_forall fun y => Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d)) (hρ.2.2.2.1 _))]
    gcongr
    exact hM _
  · exact (hfS.norm).const_mul ((r ^ d)⁻¹ * M)
  · refine Eventually.of_forall fun z => ?_
    have hcont : Continuous (fun y : Space d => ((r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) • f z) :=
      (continuous_const.mul
        (hρ.1.continuous.comp ((continuous_id.sub continuous_const).const_smul r⁻¹))).smul
        continuous_const
    exact hcont.continuousAt

lemma continuousAt_mollification {d : ℕ} {Ω S : Set (Space d)} {u ρ : Space d → ℝ}
    (hρ : IsMollifier ρ) (hSΩ : S ⊆ Ω) (huS : IntegrableOn u S volume)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {y₀ : Space d}
    (hball : Metric.closedBall y₀ (r + s) ⊆ S) :
    ContinuousAt (mollification Ω u ρ r) y₀ := by
  have h := continuousAt_mollify_general hρ hSΩ huS hr hs hball
  refine h.congr (Eventually.of_forall fun y => ?_)
  change (∫ z in Ω, ((r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))) • u z) =
    ∫ z in Ω, u z * (r ^ d)⁻¹ * ρ (r⁻¹ • (y - z))
  congr 1; ext z; simp only [smul_eq_mul]; ring

lemma hasFDerivAt_mollification {d : ℕ} {Ω S : Set (Space d)}
    {u ρ : Space d → ℝ} {g : Space d → Space d}
    (hρ : IsMollifier ρ) (hSΩ : S ⊆ Ω)
    (huS : IntegrableOn u S volume) (hgS : IntegrableOn g S volume)
    (hweak : HasWeakGrad Ω u g)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s) {y₀ : Space d}
    (hball : Metric.closedBall y₀ (η + s) ⊆ S) :
    HasFDerivAt (mollification Ω u ρ η) (innerSL ℝ (mollifyVec Ω g ρ η y₀)) y₀ := by
  have hsub : ∀ y ∈ Metric.ball y₀ s, Metric.closedBall y η ⊆ S := by
    intro y hy z hz
    apply hball
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy
    calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle z y y₀
      _ ≤ η + s := add_le_add hz hy.le
  have heq : mollification Ω u ρ η =ᶠ[nhds y₀]
      (fun y => ∫ z in S, u z * (η ^ d)⁻¹ * ρ (η⁻¹ • (y - z))) := by
    filter_upwards [Metric.ball_mem_nhds y₀ hs] with y hy
    exact mollification_eq_setIntegral_of_subset hρ hη (hsub y hy) ((hsub y hy).trans hSΩ)
  obtain ⟨Mf, hMf0, hMf⟩ := fderiv_rho_bound hρ
  obtain ⟨Mρ, hMρ0, hMρ⟩ := rho_bound hρ
  let F : Space d → Space d → ℝ := fun y z => u z * (η ^ d)⁻¹ * ρ (η⁻¹ • (y - z))
  let F' : Space d → Space d → (Space d →L[ℝ] ℝ) :=
    fun y z => (u z * (η ^ d)⁻¹ * η⁻¹) • fderiv ℝ ρ (η⁻¹ • (y - z))
  have hF_deriv : ∀ z : Space d, ∀ y : Space d, HasFDerivAt (fun y => F y z) (F' y z) y := by
    intro z y
    have hlin : HasFDerivAt (fun y : Space d => η⁻¹ • (y - z))
        (η⁻¹ • ContinuousLinearMap.id ℝ (Space d)) y :=
      ((hasFDerivAt_id y).sub_const z).const_smul η⁻¹
    have hρd : HasFDerivAt ρ (fderiv ℝ ρ (η⁻¹ • (y - z))) (η⁻¹ • (y - z)) :=
      (hρ.1.differentiable (by simp) _).hasFDerivAt
    have hcomp := hρd.comp y hlin
    have hmul : HasFDerivAt (fun y => F y z)
        ((u z * (η ^ d)⁻¹) • ((fderiv ℝ ρ (η⁻¹ • (y - z))).comp
          (η⁻¹ • ContinuousLinearMap.id ℝ (Space d)))) y := by
      simpa [F, mul_assoc] using hcomp.const_mul (u z * (η ^ d)⁻¹)
    refine hmul.congr_fderiv ?_
    ext v
    simp [F', smul_eq_mul]
    ring
  have hbound_int : Integrable (fun z => (η ^ d)⁻¹ * η⁻¹ * Mf * ‖u z‖) (volume.restrict S) :=
    (huS.norm).const_mul ((η ^ d)⁻¹ * η⁻¹ * Mf)
  have hF_int : Integrable (F y₀) (volume.restrict S) := by
    refine Integrable.mono' ((huS.norm).const_mul ((η ^ d)⁻¹ * Mρ)) ?_ ?_
    · have hcont : Continuous (fun z : Space d => (η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))) :=
        continuous_const.mul
          (hρ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul η⁻¹))
      have : F y₀ = fun z => u z * ((η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))) := by ext z; simp [F]; ring
      rw [this]
      exact huS.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      simp only [F, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hη.le d)),
        abs_of_nonneg (hρ.2.2.2.1 _)]
      have hle : |u z| * (η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z)) ≤ |u z| * (η ^ d)⁻¹ * Mρ := by
        gcongr; exact hMρ _
      linarith
  have hF'_meas : AEStronglyMeasurable (F' y₀) (volume.restrict S) := by
    have hcont : Continuous (fun z : Space d => fderiv ℝ ρ (η⁻¹ • (y₀ - z))) :=
      (hρ.1.continuous_fderiv (by simp)).comp
        ((continuous_const.sub continuous_id).const_smul η⁻¹)
    have hsc : AEStronglyMeasurable (fun z : Space d => u z * (η ^ d)⁻¹ * η⁻¹) (volume.restrict S) :=
      (huS.aestronglyMeasurable.mul_const _).mul_const _
    exact hsc.smul hcont.aestronglyMeasurable
  have hF'_bound : ∀ᵐ z ∂(volume.restrict S), ∀ y ∈ Metric.ball y₀ s,
      ‖F' y z‖ ≤ (η ^ d)⁻¹ * η⁻¹ * Mf * ‖u z‖ := by
    refine Eventually.of_forall fun z y _ => ?_
    simp only [F', norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hη.le d)),
      abs_of_nonneg (inv_nonneg.mpr hη.le)]
    have hle : |u z| * (η ^ d)⁻¹ * η⁻¹ * ‖fderiv ℝ ρ (η⁻¹ • (y - z))‖ ≤
        |u z| * (η ^ d)⁻¹ * η⁻¹ * Mf := by
      gcongr; exact hMf _
    linarith
  have hF_meas : ∀ᶠ y in nhds y₀, AEStronglyMeasurable (F y) (volume.restrict S) := by
    refine Eventually.of_forall fun y => ?_
    have hcont : Continuous (fun z : Space d => (η ^ d)⁻¹ * ρ (η⁻¹ • (y - z))) :=
      continuous_const.mul
        (hρ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul η⁻¹))
    have : F y = fun z => u z * ((η ^ d)⁻¹ * ρ (η⁻¹ • (y - z))) := by ext z; simp [F]; ring
    rw [this]
    exact huS.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have hderiv_S : HasFDerivAt (fun y => ∫ z in S, F y z) (∫ z in S, F' y₀ z) y₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds y₀ hs) hF_meas hF_int hF'_meas hF'_bound hbound_int
      (Eventually.of_forall fun z y _ => hF_deriv z y)
  have hF'_int : Integrable (F' y₀) (volume.restrict S) :=
    Integrable.mono' hbound_int hF'_meas
      (hF'_bound.mono fun z hz => hz y₀ (Metric.mem_ball_self hs))
  have hL_eq : (∫ z in S, F' y₀ z) = innerSL ℝ (mollifyVec Ω g ρ η y₀) := by
    have hbasis : ∀ i : Fin d, (∫ z in S, F' y₀ z) (EuclideanSpace.single i 1) =
        (mollifyVec Ω g ρ η y₀) i := by
      intro i
      rw [ContinuousLinearMap.integral_apply hF'_int]
      let φ : Space d → ℝ := fun z => (η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))
      have hφ_smooth : ContDiff ℝ ∞ φ :=
        contDiff_const.mul (hρ.1.comp ((contDiff_const.sub contDiff_id).const_smul η⁻¹))
      have hφ_supp : tsupport φ ⊆ Metric.closedBall y₀ η := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro z hz
        by_contra hnot
        exact hz (by simp [φ, rho_scaled_eq_zero hρ hη hnot])
      have hφ_cs : HasCompactSupport φ :=
        (isCompact_closedBall y₀ η).of_isClosed_subset isClosed_closure hφ_supp
      have hball0 : Metric.closedBall y₀ η ⊆ S := hsub y₀ (Metric.mem_ball_self hs)
      have hφ_sub : tsupport φ ⊆ Ω := hφ_supp.trans (hball0.trans hSΩ)
      have hφ_fderiv : ∀ z : Space d,
          fderiv ℝ φ z (EuclideanSpace.single i 1) =
            -((η ^ d)⁻¹ * η⁻¹ * fderiv ℝ ρ (η⁻¹ • (y₀ - z)) (EuclideanSpace.single i 1)) := by
        intro z
        have hlin : HasFDerivAt (fun w : Space d => η⁻¹ • (y₀ - w))
            (-(η⁻¹ • ContinuousLinearMap.id ℝ (Space d))) z := by
          have h1 : HasFDerivAt (fun w : Space d => y₀ - w)
              (-ContinuousLinearMap.id ℝ (Space d)) z := (hasFDerivAt_id z).const_sub y₀
          have h2 := h1.const_smul η⁻¹
          rw [smul_neg] at h2
          exact h2
        have hρd : HasFDerivAt ρ (fderiv ℝ ρ (η⁻¹ • (y₀ - z))) (η⁻¹ • (y₀ - z)) :=
          (hρ.1.differentiable (by simp) _).hasFDerivAt
        have hcomp : HasFDerivAt φ
            ((η ^ d)⁻¹ • ((fderiv ℝ ρ (η⁻¹ • (y₀ - z))).comp
              (-(η⁻¹ • ContinuousLinearMap.id ℝ (Space d))))) z :=
          (hρd.comp z hlin).const_mul (η ^ d)⁻¹
        rw [hcomp.fderiv]
        simp [smul_eq_mul]
        ring
      have hstep1 : (∫ z in S, (F' y₀ z) (EuclideanSpace.single i 1)) =
          -(∫ z in Ω, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)) := by
        have hcS : ∀ z ∈ Sᶜ, u z * fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 := by
          intro z hz
          have hnot : z ∉ tsupport φ := fun h => hz (hball0 (hφ_supp h))
          rw [image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_fderiv_subset ℝ h))]
          simp
        have hcΩ : ∀ z ∈ Ωᶜ, u z * fderiv ℝ φ z (EuclideanSpace.single i 1) = 0 := by
          intro z hz
          have hnot : z ∉ tsupport φ := fun h => hz (hφ_sub h)
          rw [image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_fderiv_subset ℝ h))]
          simp
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcΩ,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero hcS, ← integral_neg]
        congr 1; ext z
        simp only [F', smul_apply, smul_eq_mul, hφ_fderiv z]
        ring
      rw [hstep1, hweak i φ hφ_smooth hφ_cs hφ_sub, neg_neg]
      have hgφ_int : IntegrableOn (fun z => ((η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))) • g z) Ω volume := by
        have hcS : ∀ z, z ∉ S → ((η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))) • g z = 0 := fun z hz => by
          simp [rho_scaled_eq_zero hρ hη (fun h => hz (hball0 h))]
        have hintS : IntegrableOn (fun z => ((η ^ d)⁻¹ * ρ (η⁻¹ • (y₀ - z))) • g z) S volume := by
          refine Integrable.mono' ((hgS.norm).const_mul ((η ^ d)⁻¹ * Mρ)) ?_ ?_
          · exact hφ_smooth.continuous.aestronglyMeasurable.smul hgS.aestronglyMeasurable
          · refine Eventually.of_forall fun z => ?_
            rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hη.le d)) (hρ.2.2.2.1 _))]
            gcongr; exact hMρ _
        exact (hintS.integrable_of_forall_notMem_eq_zero hcS).integrableOn
      have hcomm := (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).integral_comp_comm hgφ_int
      change (∫ z in Ω, g z i * φ z) = (EuclideanSpace.proj i) (mollifyVec Ω g ρ η y₀)
      rw [mollifyVec, ← hcomm]
      congr 1; ext z
      simp [φ, EuclideanSpace.proj, mul_comm]
    ext v
    have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp_rw [map_smul, hbasis]
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hL_eq] at hderiv_S
  exact hderiv_S.congr_of_eventuallyEq heq

lemma enorm_mollification_sub_le {d : ℕ} {Ω K : Set (Space d)}
    {u ρ : Space d → ℝ} {g : Space d → Space d}
    (hρ : IsMollifier ρ) (hg_meas : Measurable g)
    {δ ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hεη : ε + η < δ)
    (hKδΩ : Metric.cthickening δ K ⊆ Ω)
    (huS : IntegrableOn u (Metric.cthickening δ K) volume)
    (hgS : IntegrableOn g (Metric.cthickening δ K) volume)
    (hweak : HasWeakGrad Ω u g)
    {x : Space d} (hx : x ∈ K) :
    ‖mollification Ω (mollification Ω u ρ η) ρ ε x - mollification Ω u ρ η x‖ₑ ≤
      ENNReal.ofReal ε *
        ∫⁻ z : Space d,
          (∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ w : Space d,
              ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
          ∂(muRho ρ) := by
  let S := Metric.cthickening δ K
  let s := (δ - ε - η) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hseg_ball : ∀ z ∈ Metric.closedBall (0 : Space d) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.closedBall (x - (t * ε) • z) (η + s) ⊆ S := by
    intro z hz t ht y hy
    refine Metric.closedBall_subset_cthickening hx δ ?_
    rw [Metric.mem_closedBall] at hz hy ⊢
    rw [dist_zero_right] at hz
    have h1 : dist (x - (t * ε) • z) x ≤ ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg ht.1 hε.le)]
      calc t * ε * ‖z‖ ≤ 1 * ε * 1 := by gcongr; exact ht.2
        _ = ε := by ring
    calc dist y x ≤ dist y (x - (t * ε) • z) + dist (x - (t * ε) • z) x := dist_triangle _ _ _
      _ ≤ (η + s) + ε := add_le_add hy h1
      _ ≤ δ := by dsimp [s]; linarith
  have hxεΩ : Metric.closedBall x ε ⊆ Ω := fun y hy =>
    hKδΩ (Metric.closedBall_subset_cthickening hx δ (Metric.closedBall_subset_closedBall (by linarith) hy))
  have hstep1 : mollification Ω (mollification Ω u ρ η) ρ ε x - mollification Ω u ρ η x =
      ∫ z : Space d, (mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x) * ρ z := by
    rw [mollification_eq_integral_shift hρ hε hxεΩ]
    have hconst : mollification Ω u ρ η x = ∫ z : Space d, mollification Ω u ρ η x * ρ z := by
      rw [integral_const_mul, rho_integral_eq_one hρ, mul_one]
    have hint1 : Integrable (fun z : Space d => mollification Ω u ρ η (x - ε • z) * ρ z) volume := by
      have hcont : ContinuousOn (fun z : Space d => mollification Ω u ρ η (x - ε • z))
          (Metric.closedBall 0 1) := by
        intro z hz
        have hc := continuousAt_mollification hρ hKδΩ huS hη hs
          (hseg_ball z hz 1 ⟨zero_le_one, le_rfl⟩)
        simp only [one_mul] at hc
        have haff : Continuous (fun w : Space d => x - ε • w) :=
          continuous_const.sub (continuous_id.const_smul ε)
        exact (ContinuousAt.comp (f := fun w : Space d => x - ε • w) hc haff.continuousAt).continuousWithinAt
      have hint_cb : IntegrableOn (fun z : Space d => mollification Ω u ρ η (x - ε • z) * ρ z)
          (Metric.closedBall 0 1) volume :=
        (hcont.mul hρ.1.continuous.continuousOn).integrableOn_compact (isCompact_closedBall 0 1)
      exact hint_cb.integrable_of_forall_notMem_eq_zero fun z hz => by
        simp [rho_eq_zero_of_not_mem_closedBall hρ hz]
    have hint2 : Integrable (fun z : Space d => mollification Ω u ρ η x * ρ z) volume :=
      (rho_integrable hρ).const_mul _
    conv_lhs => rw [hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; ext z; ring
  have hnorm_le : ‖mollification Ω (mollification Ω u ρ η) ρ ε x - mollification Ω u ρ η x‖ₑ ≤
      ∫⁻ z : Space d,
        ‖mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x‖ₑ * ENNReal.ofReal (ρ z) := by
    rw [hstep1]
    calc ‖∫ z : Space d, (mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x) * ρ z‖ₑ
        ≤ ∫⁻ z : Space d, ‖(mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x) * ρ z‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ z : Space d,
            ‖mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x‖ₑ * ENNReal.ofReal (ρ z) := by
          congr 1; ext z
          rw [enorm_mul, Real.enorm_eq_ofReal (hρ.2.2.2.1 z)]
  have hpt : ∀ z : Space d,
      ‖mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x‖ₑ * ENNReal.ofReal (ρ z) ≤
        (ENNReal.ofReal ε *
          ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ w : Space d,
              ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) *
          ENNReal.ofReal (ρ z) := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Space d) 1
    · gcongr
      have hderiv_seg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => mollification Ω u ρ η (x - (t * ε) • z))
            (-ε * inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hf := hasFDerivAt_mollification hρ hKδΩ huS hgS hweak hη hs (hseg_ball z hz t ht)
        have hpath : HasDerivAt (fun t : ℝ => x - (t * ε) • z) (-(ε • z)) t := by
          have h1 : HasDerivAt (fun t : ℝ => t * ε) ε t := by
            simpa using (hasDerivAt_id t).mul_const ε
          have h2 : HasDerivAt (fun t : ℝ => (t * ε) • z) (ε • z) t := h1.smul_const z
          exact h2.const_sub x
        have hcomp := (hf.comp t hpath.hasFDerivAt).hasDerivAt
        exact hcomp.congr_deriv (by simp [innerSL_apply_apply, inner_neg_right, inner_smul_right])
      have hcont_seg : ContinuousOn
          (fun t : ℝ => -ε * inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hc := continuousAt_mollify_general hρ hKδΩ hgS hη hs (hseg_ball z hz t ht)
        have hcpath : Continuous (fun t : ℝ => x - (t * ε) • z) :=
          continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const)
        have hcg : ContinuousAt (fun t : ℝ => mollifyVec Ω g ρ η (x - (t * ε) • z)) t :=
          ContinuousAt.comp (f := fun t : ℝ => x - (t * ε) • z) hc hcpath.continuousAt
        exact (continuousAt_const.mul (hcg.inner continuousAt_const)).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg
        (hcont_seg.intervalIntegrable)
      simp only [one_mul, zero_mul, zero_smul, sub_zero] at hftc
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
      have hle_Ioc : ‖∫ t in Set.Ioc (0 : ℝ) 1, -ε * inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z‖ₑ ≤
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖-ε * inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z‖ₑ :=
        enorm_integral_le_lintegral_enorm _
      refine hle_Ioc.trans ?_
      rw [setLIntegral_congr Ioc_ae_eq_Icc]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
      rw [enorm_mul, enorm_neg, Real.enorm_eq_ofReal hε.le]
      gcongr
      have hcs : ‖inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z‖ₑ ≤
          ‖mollifyVec Ω g ρ η (x - (t * ε) • z)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
        calc ‖inner ℝ (mollifyVec Ω g ρ η (x - (t * ε) • z)) z‖
            ≤ ‖mollifyVec Ω g ρ η (x - (t * ε) • z)‖ * ‖z‖ := norm_inner_le_norm _ _
          _ ≤ ‖mollifyVec Ω g ρ η (x - (t * ε) • z)‖ * 1 := by gcongr
          _ = ‖mollifyVec Ω g ρ η (x - (t * ε) • z)‖ := mul_one _
      refine hcs.trans ?_
      have hyηΩ : Metric.closedBall (x - (t * ε) • z) η ⊆ Ω := fun y hy =>
        hKδΩ (hseg_ball z hz t ht (Metric.closedBall_subset_closedBall (by linarith) hy))
      rw [mollifyVec_eq_integral_shift hρ hη hyηΩ]
      calc ‖∫ w : Space d, ρ w • g (x - (t * ε) • z - η • w)‖ₑ
          ≤ ∫⁻ w : Space d, ‖ρ w • g (x - (t * ε) • z - η • w)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ w : Space d, ENNReal.ofReal (ρ w) * ‖g (x - (t * ε) • z - η • w)‖ₑ := by
            congr 1; ext w
            rw [enorm_smul, Real.enorm_eq_ofReal (hρ.2.2.2.1 w)]
        _ = ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ) := by
            symm
            have hmw : Measurable (fun w : Space d => ‖g (x - (t * ε) • z - η • w)‖ₑ) :=
              (hg_meas.comp (continuous_const.sub (continuous_id.const_smul η)).measurable).enorm
            exact lintegral_withDensity_eq_lintegral_mul volume
              (hρ.1.continuous.measurable.ennreal_ofReal) hmw
    · simp [rho_eq_zero_of_not_mem_closedBall hρ hz]
  refine hnorm_le.trans ?_
  have : IsProbabilityMeasure (muRho ρ) := isProbabilityMeasure_muRho hρ
  have hmeas_outer : Measurable (fun z : Space d =>
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) := by
    have h1 : Measurable (fun p : (Space d × ℝ) × Space d =>
        ‖g (x - (p.1.2 * ε) • p.1.1 - η • p.2)‖ₑ) :=
      (hg_meas.comp
        ((continuous_const.sub
          ((continuous_fst.snd.mul continuous_const).smul continuous_fst.fst)).sub
          (continuous_snd.const_smul η)).measurable).enorm
    have h2 : Measurable (fun p : Space d × ℝ =>
        ∫⁻ w : Space d, ‖g (x - (p.2 * ε) • p.1 - η • w)‖ₑ ∂(muRho ρ)) :=
      h1.lintegral_prod_right'
    exact h2.lintegral_prod_right'
  calc ∫⁻ z : Space d,
        ‖mollification Ω u ρ η (x - ε • z) - mollification Ω u ρ η x‖ₑ * ENNReal.ofReal (ρ z)
      ≤ ∫⁻ z : Space d,
          (ENNReal.ofReal ε *
            ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ w : Space d,
                ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) *
            ENNReal.ofReal (ρ z) := lintegral_mono hpt
    _ = ENNReal.ofReal ε *
          ∫⁻ z : Space d,
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ w : Space d,
                ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
            ∂(muRho ρ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hwd := lintegral_withDensity_eq_lintegral_mul volume
          (hρ.1.continuous.measurable.ennreal_ofReal) (hmeas_outer.const_mul (ENNReal.ofReal ε))
        change (∫⁻ z : Space d,
            (ENNReal.ofReal ε *
              ∫⁻ t in Set.Icc (0 : ℝ) 1,
                ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) *
              ENNReal.ofReal (ρ z)) =
          ∫⁻ z : Space d,
            (ENNReal.ofReal ε *
              ∫⁻ t in Set.Icc (0 : ℝ) 1,
                ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
            ∂(volume.withDensity fun z => ENNReal.ofReal (ρ z))
        rw [hwd]
        congr 1; ext z; exact mul_comm _ _

lemma eLpNorm_mollification_sub_le {d : ℕ} {Ω K : Set (Space d)} {p : ℝ≥0∞}
    {u ρ : Space d → ℝ} {g : Space d → Space d}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hp : 1 ≤ p) (hρ : IsMollifier ρ)
    (hg_meas : Measurable g)
    {δ ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hεη : ε + η < δ)
    (hKδΩ : Metric.cthickening δ K ⊆ Ω)
    (huS : IntegrableOn u (Metric.cthickening δ K) volume)
    (hgS : IntegrableOn g (Metric.cthickening δ K) volume)
    (hweak : HasWeakGrad Ω u g) :
    eLpNorm (fun x => mollification Ω u ρ η x - mollification Ω (mollification Ω u ρ η) ρ ε x)
      p (volume.restrict K) ≤
      ENNReal.ofReal ε * eLpNorm g p (volume.restrict Ω) := by
  have : IsProbabilityMeasure (muRho ρ) := isProbabilityMeasure_muRho hρ
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_muI
  have hpt : ∀ x ∈ K,
      ‖mollification Ω u ρ η x - mollification Ω (mollification Ω u ρ η) ρ ε x‖ₑ ≤
        ENNReal.ofReal ε *
          ∫⁻ z : Space d,
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ w : Space d,
                ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
            ∂(muRho ρ) := by
    intro x hx
    rw [← enorm_neg, neg_sub]
    exact enorm_mollification_sub_le hρ hg_meas hε hη hεη hKδΩ huS hgS hweak hx
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    rw [ae_restrict_iff' hK.measurableSet]
    refine Eventually.of_forall fun x hx => ?_
    refine (hpt x hx).trans ?_
    gcongr
    set M := eLpNorm g ⊤ (volume.restrict Ω)
    have hM_ae : ∀ᵐ y ∂(volume.restrict Ω), ‖g y‖ₑ ≤ M := by
      simpa [M, eLpNorm_exponent_top] using
        enorm_ae_le_eLpNormEssSup g (volume.restrict Ω)
    let N : Set (Space d) := {y ∈ Ω | M < ‖g y‖ₑ}
    have hN0 : volume N = 0 := by
      rw [ae_restrict_iff' hΩ.measurableSet] at hM_ae
      rw [ae_iff] at hM_ae
      convert hM_ae using 2
      ext y; simp [N]
    have houter : ∀ᵐ z ∂(muRho ρ),
        (∫⁻ t in Set.Icc (0 : ℝ) 1,
          ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) ≤ M := by
      filter_upwards [ae_mem_closedBall_muRho hρ] with z hz
      have hmid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)) ≤ M := by
        intro t ht
        let a := x - (t * ε) • z
        have hpre0 : volume ((fun w : Space d => a - η • w) ⁻¹' N) = 0 := by
          have hset : (fun w : Space d => a - η • w) ⁻¹' N =
              η⁻¹ • ((fun y : Space d => a - y) ⁻¹' N) := by
            ext w
            simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hη.ne'),
              inv_inv]
          rw [hset, Measure.addHaar_smul,
              (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving.preimage_null hN0,
              mul_zero]
        have hpre_mu : muRho ρ ((fun w : Space d => a - η • w) ⁻¹' N) = 0 :=
          withDensity_absolutelyContinuous volume _ hpre0
        have hae_w : ∀ᵐ w ∂(muRho ρ), ‖g (a - η • w)‖ₑ ≤ M := by
          have hnotN : ∀ᵐ w ∂(muRho ρ), a - η • w ∉ N := by
            rw [ae_iff]
            convert hpre_mu using 2
            ext w; simp
          filter_upwards [ae_mem_closedBall_muRho hρ, hnotN] with w hw hwn
          have ha_mem : a - η • w ∈ Ω := by
            apply hKδΩ
            refine Metric.closedBall_subset_cthickening hx δ ?_
            rw [Metric.mem_closedBall] at hz hw ⊢
            rw [dist_zero_right] at hz hw
            have hnorm : ‖(t * ε) • z + η • w‖ ≤ δ := by
              calc ‖(t * ε) • z + η • w‖
                  ≤ ‖(t * ε) • z‖ + ‖η • w‖ := norm_add_le _ _
                _ = t * ε * ‖z‖ + η * ‖w‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                        abs_of_nonneg (mul_nonneg ht.1 hε.le), abs_of_nonneg hη.le]
                _ ≤ 1 * ε * 1 + η * 1 := by gcongr; exact ht.2
                _ ≤ δ := by linarith
            simpa [a, dist_eq_norm, sub_sub, norm_neg] using hnorm
          by_contra hlt
          exact hwn ⟨ha_mem, not_le.mp hlt⟩
        calc ∫⁻ w : Space d, ‖g (a - η • w)‖ₑ ∂(muRho ρ)
            ≤ ∫⁻ _ : Space d, M ∂(muRho ρ) := lintegral_mono_ae hae_w
          _ = M := by simp
      calc ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ)
          ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, M :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hmid)
        _ = M := by simp
    calc ∫⁻ z : Space d,
          (∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
          ∂(muRho ρ)
        ≤ ∫⁻ _ : Space d, M ∂(muRho ρ) := lintegral_mono_ae houter
      _ = M := by simp
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    set r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      have := ENNReal.toReal_mono hp_top hp
      simpa [r] using this
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let ν : Measure (Space d × ℝ × Space d) := (muRho ρ).prod (μI.prod (muRho ρ))
    have : IsProbabilityMeasure ν := by
      dsimp [ν]; infer_instance
    let shift : Space d × ℝ × Space d → Space d := fun s => (s.2.1 * ε) • s.1 + η • s.2.2
    have hshift_cont : Continuous shift :=
      ((continuous_snd.fst.mul continuous_const).smul continuous_fst).add
        (continuous_snd.snd.const_smul η)
    have hF_meas : Measurable (fun q : Space d × (Space d × ℝ × Space d) =>
        ‖g (q.1 - shift q.2)‖ₑ) :=
      (hg_meas.comp (continuous_fst.sub (hshift_cont.comp continuous_snd)).measurable).enorm
    have htrip : ∀ x : Space d,
        (∫⁻ z : Space d,
          (∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ w : Space d, ‖g (x - (t * ε) • z - η • w)‖ₑ ∂(muRho ρ))
          ∂(muRho ρ)) =
        ∫⁻ s : Space d × ℝ × Space d, ‖g (x - shift s)‖ₑ ∂ν := by
      intro x
      have hm1 : Measurable (fun s : Space d × ℝ × Space d => ‖g (x - shift s)‖ₑ) :=
        (hg_meas.comp (continuous_const.sub hshift_cont).measurable).enorm
      rw [lintegral_prod _ hm1.aemeasurable]
      congr 1; ext z
      have hm2 : Measurable (fun tw : ℝ × Space d => ‖g (x - shift (z, tw))‖ₑ) :=
        hm1.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm2.aemeasurable]
      congr 1; ext t; congr 1; ext w
      simp [shift, sub_sub]
    have hjensen : ∀ x : Space d,
        (∫⁻ s : Space d × ℝ × Space d, ‖g (x - shift s)‖ₑ ∂ν) ^ r ≤
          ∫⁻ s : Space d × ℝ × Space d, ‖g (x - shift s)‖ₑ ^ r ∂ν := by
      intro x
      by_cases hreq : r = 1
      · simp [hreq]
      · have hrgt : 1 < r := lt_of_le_of_ne hr1 (Ne.symm hreq)
        have hconj : r.HolderConjugate (Real.conjExponent r) :=
          Real.HolderConjugate.conjExponent hrgt
        have hm : Measurable (fun s : Space d × ℝ × Space d => ‖g (x - shift s)‖ₑ) :=
          (hg_meas.comp (continuous_const.sub hshift_cont).measurable).enorm
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hm.aemeasurable
          (aemeasurable_const (b := (1 : ℝ≥0∞)))
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhol
        have hpow := ENNReal.rpow_le_rpow hhol hr0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
        exact hpow
    have hS_good : ∀ᵐ s ∂ν, s.1 ∈ Metric.closedBall (0 : Space d) 1 ∧
        s.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ s.2.2 ∈ Metric.closedBall (0 : Space d) 1 := by
      let Sgood : Set (Space d × ℝ × Space d) :=
        Metric.closedBall (0 : Space d) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space d) 1)
      have hmeas_good : MeasurableSet Sgood :=
        Metric.isClosed_closedBall.measurableSet.prod
          (measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)
      have hvol : ν Sgood = 1 := by
        dsimp [ν, Sgood]
        rw [Measure.prod_prod, Measure.prod_prod, muRho_closedBall_eq_one hρ]
        have hI : μI (Set.Icc (0 : ℝ) 1) = 1 := by simp [μI]
        rw [hI, mul_one, mul_one]
      have hcompl : ν Sgoodᶜ = 0 := by
        have hadd := measure_add_measure_compl (μ := ν) hmeas_good
        rw [hvol, measure_univ] at hadd
        exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
      rw [ae_iff]
      convert hcompl using 2
      ext s; simp [Sgood]
    have hswap :
        (∫⁻ x in K, ∫⁻ s : Space d × ℝ × Space d, ‖g (x - shift s)‖ₑ ^ r ∂ν) =
          ∫⁻ s : Space d × ℝ × Space d, (∫⁻ x in K, ‖g (x - shift s)‖ₑ ^ r) ∂ν :=
      lintegral_lintegral_swap (hF_meas.pow_const r).aemeasurable
    have htrans : ∀ᵐ s ∂ν, (∫⁻ x in K, ‖g (x - shift s)‖ₑ ^ r) ≤ ∫⁻ y in Ω, ‖g y‖ₑ ^ r := by
      filter_upwards [hS_good] with s hs
      rcases hs with ⟨hs1, hs2, hs3⟩
      have hnorm : ‖shift s‖ ≤ δ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hs1 hs3
        calc ‖(s.2.1 * ε) • s.1 + η • s.2.2‖
            ≤ ‖(s.2.1 * ε) • s.1‖ + ‖η • s.2.2‖ := norm_add_le _ _
          _ = s.2.1 * ε * ‖s.1‖ + η * ‖s.2.2‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg hs2.1 hε.le), abs_of_nonneg hη.le]
          _ ≤ 1 * ε * 1 + η * 1 := by gcongr; exact hs2.2
          _ ≤ δ := by linarith
      rw [← lintegral_indicator hK.measurableSet, ← lintegral_indicator hΩ.measurableSet]
      rw [← lintegral_add_right_eq_self (μ := volume)
        (K.indicator fun x => ‖g (x - shift s)‖ₑ ^ r) (shift s)]
      refine lintegral_mono fun y => ?_
      by_cases hy : y + shift s ∈ K
      · have hyΩ : y ∈ Ω := by
          apply hKδΩ
          refine Metric.closedBall_subset_cthickening hy δ ?_
          rw [Metric.mem_closedBall, dist_eq_norm]
          simpa [sub_add_cancel_left, norm_neg] using hnorm
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyΩ, add_sub_cancel_right]
      · simp [Set.indicator_of_notMem hy]
    have hint_le : (∫⁻ x in K,
        ‖mollification Ω u ρ η x - mollification Ω (mollification Ω u ρ η) ρ ε x‖ₑ ^ r) ≤
        ENNReal.ofReal ε ^ r * ∫⁻ y in Ω, ‖g y‖ₑ ^ r := by
      calc ∫⁻ x in K,
            ‖mollification Ω u ρ η x - mollification Ω (mollification Ω u ρ η) ρ ε x‖ₑ ^ r
          ≤ ∫⁻ x in K, (ENNReal.ofReal ε * ∫⁻ s, ‖g (x - shift s)‖ₑ ∂ν) ^ r := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_)
            rw [← htrip x]
            exact ENNReal.rpow_le_rpow (hpt x hx) hr0.le
        _ = ENNReal.ofReal ε ^ r * ∫⁻ x in K, (∫⁻ s, ‖g (x - shift s)‖ₑ ∂ν) ^ r := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
            exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal ε ^ r * ∫⁻ x in K, ∫⁻ s, ‖g (x - shift s)‖ₑ ^ r ∂ν := by
            gcongr with x
            exact hjensen x
        _ = ENNReal.ofReal ε ^ r * ∫⁻ s, (∫⁻ x in K, ‖g (x - shift s)‖ₑ ^ r) ∂ν := by
            rw [hswap]
        _ ≤ ENNReal.ofReal ε ^ r * ∫⁻ _ : Space d × ℝ × Space d, (∫⁻ y in Ω, ‖g y‖ₑ ^ r) ∂ν :=
            mul_le_mul' le_rfl (lintegral_mono_ae htrans)
        _ = ENNReal.ofReal ε ^ r * ∫⁻ y in Ω, ‖g y‖ₑ ^ r := by simp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
    calc (∫⁻ x in K,
          ‖mollification Ω u ρ η x - mollification Ω (mollification Ω u ρ η) ρ ε x‖ₑ ^ r) ^ (1 / r)
        ≤ (ENNReal.ofReal ε ^ r * ∫⁻ y in Ω, ‖g y‖ₑ ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal ε * (∫⁻ y in Ω, ‖g y‖ₑ ^ r) ^ (1 / r) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

lemma mollification_comm {d : ℕ} {Ω K : Set (Space d)}
    {u ρ : Space d → ℝ}
    (hK : IsCompact K) (hρ : IsMollifier ρ)
    {δ ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hεη : ε + η < δ)
    (hKδΩ : Metric.cthickening δ K ⊆ Ω)
    (huS : IntegrableOn u (Metric.cthickening δ K) volume)
    {x : Space d} (hx : x ∈ K) :
    mollification Ω (mollification Ω u ρ η) ρ ε x =
      mollification Ω (mollification Ω u ρ ε) ρ η x := by
  let S := Metric.cthickening δ K
  have hS_compact : IsCompact S := hK.cthickening
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_compact.measure_lt_top⟩
  obtain ⟨Mρ, hMρ0, hMρ⟩ := rho_bound hρ
  have hxεS : Metric.closedBall x ε ⊆ S :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (Metric.closedBall_subset_cthickening hx δ)
  have hxηS : Metric.closedBall x η ⊆ S :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (Metric.closedBall_subset_cthickening hx δ)
  have hinner_η : ∀ y ∈ S,
      mollification Ω u ρ η y * (ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y)) =
        ∫ z in S, u z * (η ^ d)⁻¹ * ρ (η⁻¹ • (y - z)) * ((ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y))) := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall x ε
    · have hyηS : Metric.closedBall y η ⊆ S := by
        intro z hz
        refine Metric.closedBall_subset_cthickening hx δ ?_
        rw [Metric.mem_closedBall] at hy hz ⊢
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ ≤ η + ε := add_le_add hz hy
          _ ≤ δ := by linarith
      rw [mollification_eq_setIntegral_of_subset hρ hη hyηS (hyηS.trans hKδΩ),
          mul_assoc, ← integral_mul_const]
    · simp [rho_scaled_eq_zero hρ hε hy]
  have hinner_ε : ∀ y ∈ S,
      mollification Ω u ρ ε y * (η ^ d)⁻¹ * ρ (η⁻¹ • (x - y)) =
        ∫ z in S, u z * (ε ^ d)⁻¹ * ρ (ε⁻¹ • (y - z)) * ((η ^ d)⁻¹ * ρ (η⁻¹ • (x - y))) := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall x η
    · have hyεS : Metric.closedBall y ε ⊆ S := by
        intro z hz
        refine Metric.closedBall_subset_cthickening hx δ ?_
        rw [Metric.mem_closedBall] at hy hz ⊢
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ ≤ ε + η := add_le_add hz hy
          _ ≤ δ := by linarith
      rw [mollification_eq_setIntegral_of_subset hρ hε hyεS (hyεS.trans hKδΩ),
          mul_assoc, ← integral_mul_const]
    · simp [rho_scaled_eq_zero hρ hη hy]
  have hF_int : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      Integrable (Function.uncurry fun y z : Space d =>
        u z * (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - y))))
        ((volume.restrict S).prod (volume.restrict S)) := by
    intro a b ha hb
    let C := (a ^ d)⁻¹ * Mρ * ((b ^ d)⁻¹ * Mρ)
    have hbound : Integrable (fun q : Space d × Space d => C * ‖u q.2‖)
        ((volume.restrict S).prod (volume.restrict S)) :=
      (integrable_const C).mul_prod huS.norm
    refine Integrable.mono' hbound ?_ ?_
    · have hcont : Continuous (fun q : Space d × Space d =>
          (a ^ d)⁻¹ * ρ (a⁻¹ • (q.1 - q.2)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - q.1)))) :=
        (continuous_const.mul
          (hρ.1.continuous.comp ((continuous_fst.sub continuous_snd).const_smul a⁻¹))).mul
          (continuous_const.mul
            (hρ.1.continuous.comp ((continuous_const.sub continuous_fst).const_smul b⁻¹)))
      have hu2 : AEStronglyMeasurable (fun q : Space d × Space d => u q.2)
          ((volume.restrict S).prod (volume.restrict S)) :=
        huS.aestronglyMeasurable.comp_snd
      have hrew : Function.uncurry (fun y z : Space d =>
          u z * (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - y)))) =
          fun q => u q.2 * ((a ^ d)⁻¹ * ρ (a⁻¹ • (q.1 - q.2)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - q.1)))) := by
        ext ⟨y, z⟩; simp [Function.uncurry]; ring
      rw [hrew]
      exact hu2.mul hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨y, z⟩ => ?_
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le d)),
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le d)),
        abs_of_nonneg (hρ.2.2.2.1 _)]
      have h1 : |u z| * (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) ≤ |u z| * (a ^ d)⁻¹ * Mρ :=
        mul_le_mul_of_nonneg_left (hMρ _) (by positivity)
      have h2 : (b ^ d)⁻¹ * ρ (b⁻¹ • (x - y)) ≤ (b ^ d)⁻¹ * Mρ :=
        mul_le_mul_of_nonneg_left (hMρ _) (by positivity)
      have hle : |u z| * (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - y))) ≤
          |u z| * (a ^ d)⁻¹ * Mρ * ((b ^ d)⁻¹ * Mρ) :=
        mul_le_mul h1 h2 (mul_nonneg (by positivity) (hρ.2.2.2.1 _)) (by positivity)
      dsimp [C]; linarith
  rw [mollification_eq_setIntegral_of_subset hρ hε hxεS (hxεS.trans hKδΩ),
      mollification_eq_setIntegral_of_subset hρ hη hxηS (hxηS.trans hKδΩ)]
  rw [setIntegral_congr_fun hS_compact.measurableSet hinner_η,
      setIntegral_congr_fun hS_compact.measurableSet hinner_ε]
  rw [integral_integral_swap (hF_int η ε hη hε),
      integral_integral_swap (hF_int ε η hε hη)]
  congr 1; ext z
  have hfac : ∀ (a b : ℝ),
      (∫ y in S, u z * (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - y)))) =
      u z * ∫ y in S, (a ^ d)⁻¹ * ρ (a⁻¹ • (y - z)) * ((b ^ d)⁻¹ * ρ (b⁻¹ • (x - y))) := by
    intro a b
    rw [← integral_const_mul]
    congr 1; ext y; ring
  rw [hfac η ε, hfac ε η]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [rho_scaled_eq_zero hρ hε (fun h => hy (hxεS h))]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp [rho_scaled_eq_zero hρ hη (fun h => hy (hxηS h))])]
  have hsub := integral_sub_left_eq_self
    (fun y : Space d => (η ^ d)⁻¹ * ρ (η⁻¹ • (y - z)) * ((ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y))))
    volume (x + z)
  rw [← hsub]
  congr 1; ext y
  have h1 : x + z - y - z = x - y := by abel
  have h2 : x - (x + z - y) = y - z := by abel
  rw [h1, h2]
  ring

lemma ae_tendsto_mollification {d : ℕ} {Ω K : Set (Space d)}
    {u ρ : Space d → ℝ}
    (hK : IsCompact K) (hρ : IsMollifier ρ)
    {δ : ℝ} (hKδΩ : Metric.cthickening δ K ⊆ Ω)
    (huS : IntegrableOn u (Metric.cthickening δ K) volume)
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n) (hη_lt : ∀ n, η n < δ)
    (hη_tendsto : Tendsto η atTop (nhdsWithin 0 (Set.Ioi 0))) :
    ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => mollification Ω u ρ (η n) x) atTop (nhds (u x)) := by
  let S := Metric.cthickening δ K
  have hS_compact : IsCompact S := hK.cthickening
  let f : Space d → ℝ := S.indicator u
  have hf_int : Integrable f volume := huS.integrable_indicator hS_compact.measurableSet
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (Space d))) hf_int.locallyIntegrable 1
  obtain ⟨Mρ, hMρ0, hMρ⟩ := rho_bound hρ
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [hleb] with x hx_leb hxK
  have havg : Tendsto (fun n => ⨍ y in Metric.closedBall x (η n), ‖f y - f x‖) atTop (nhds 0) :=
    hx_leb (fun _ => x) η hη_tendsto (Eventually.of_forall fun n => by
      simp [Metric.mem_closedBall, (hη_pos n).le])
  have hbound : ∀ n : ℕ,
      ‖mollification Ω u ρ (η n) x - u x‖ ≤
        Mρ * volume.real (Metric.ball (0 : Space d) 1) *
          ⨍ y in Metric.closedBall x (η n), ‖f y - f x‖ := by
    intro n
    have hηn : 0 < η n := hη_pos n
    have hballS : Metric.closedBall x (η n) ⊆ S :=
      (Metric.closedBall_subset_closedBall (hη_lt n).le).trans (Metric.closedBall_subset_cthickening hxK δ)
    have hballΩ : Metric.closedBall x (η n) ⊆ Ω := hballS.trans hKδΩ
    have h1 : (∫ y in Metric.closedBall x (η n), ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) = 1 := by
      have hm := mollification_eq_integral_shift (Ω := Ω) (u := fun _ => (1 : ℝ)) hρ hηn hballΩ
      rw [mollification_eq_setIntegral_of_subset hρ hηn Set.Subset.rfl hballΩ] at hm
      simp only [one_mul, rho_integral_eq_one hρ] at hm
      exact hm
    have hu_const : u x = ∫ y in Metric.closedBall x (η n),
        u x * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)) := by
      have : (fun y : Space d => u x * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) =
          fun y => u x * (((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) := by ext y; ring
      rw [this, integral_const_mul, h1, mul_one]
    have hint1 : IntegrableOn (fun y => u y * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)))
        (Metric.closedBall x (η n)) volume := by
      have hu_cb : IntegrableOn u (Metric.closedBall x (η n)) volume := huS.mono_set hballS
      refine Integrable.mono' ((hu_cb.norm).const_mul (((η n) ^ d)⁻¹ * Mρ)) ?_ ?_
      · have hcont : Continuous (fun y : Space d => ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) :=
          continuous_const.mul
            (hρ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul (η n)⁻¹))
        have : (fun y : Space d => u y * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) =
            fun y => u y * (((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) := by ext y; ring
        rw [this]
        exact hu_cb.aestronglyMeasurable.mul hcont.aestronglyMeasurable
      · refine Eventually.of_forall fun y => ?_
        simp only [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hηn.le d)),
          abs_of_nonneg (hρ.2.2.2.1 _)]
        have hle : |u y| * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)) ≤
            |u y| * ((η n) ^ d)⁻¹ * Mρ :=
          mul_le_mul_of_nonneg_left (hMρ _) (by positivity)
        linarith
    have hint2 : IntegrableOn (fun y => u x * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)))
        (Metric.closedBall x (η n)) volume := by
      have hcont : Continuous (fun y : Space d => u x * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y))) :=
        continuous_const.mul
          (hρ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul (η n)⁻¹))
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall x (η n))
    have hdiff : mollification Ω u ρ (η n) x - u x =
        ∫ y in Metric.closedBall x (η n),
          (u y - u x) * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)) := by
      rw [mollification_eq_setIntegral_of_subset hρ hηn Set.Subset.rfl hballΩ]
      conv_lhs => rw [hu_const]
      rw [← integral_sub hint1 hint2]
      congr 1; ext y; ring
    have hle1 : ‖mollification Ω u ρ (η n) x - u x‖ ≤
        ∫ y in Metric.closedBall x (η n), ‖f y - f x‖ * (((η n) ^ d)⁻¹ * Mρ) := by
      rw [hdiff]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on ?_ ?_ Metric.isClosed_closedBall.measurableSet ?_
      · exact ((hint1.sub hint2).congr_fun (fun y _ => by dsimp; ring)
          Metric.isClosed_closedBall.measurableSet).norm
      · exact ((hf_int.integrableOn.sub
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))).norm).mul_const _
      · intro y hy
        have hxS : x ∈ S := hballS (Metric.mem_closedBall_self hηn.le)
        have hyS : y ∈ S := hballS hy
        simp only [f, Set.indicator_of_mem hxS, Set.indicator_of_mem hyS, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hηn.le d)),
          abs_of_nonneg (hρ.2.2.2.1 _)]
        have hle : |u y - u x| * ((η n) ^ d)⁻¹ * ρ ((η n)⁻¹ • (x - y)) ≤
            |u y - u x| * ((η n) ^ d)⁻¹ * Mρ :=
          mul_le_mul_of_nonneg_left (hMρ _) (by positivity)
        linarith
    refine hle1.trans_eq ?_
    rw [integral_mul_const]
    have hvol : volume.real (Metric.closedBall x (η n)) =
        (η n) ^ d * volume.real (Metric.ball (0 : Space d) 1) := by
      have hfr : Module.finrank ℝ (Space d) = d := by simp
      rw [Measure.real, Measure.addHaar_closedBall volume x (hη_pos n).le,
          hfr, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (hη_pos n).le d)]
      rfl
    have hvol_pos : 0 < volume.real (Metric.ball (0 : Space d) 1) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, hvol]
    have hηd : (η n) ^ d ≠ 0 := (pow_pos (hη_pos n) d).ne'
    field_simp [hηd, hvol_pos.ne']
  have hzero : Tendsto (fun n => Mρ * volume.real (Metric.ball (0 : Space d) 1) *
      ⨍ y in Metric.closedBall x (η n), ‖f y - f x‖) atTop (nhds 0) := by
    simpa using havg.const_mul (Mρ * volume.real (Metric.ball (0 : Space d) 1))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hbound hzero)

lemma tendsto_mollification_of_continuousAt {d : ℕ} {Ω : Set (Space d)}
    {f ρ : Space d → ℝ} (hρ : IsMollifier ρ) {x : Space d}
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_tendsto : Tendsto η atTop (nhds 0))
    (hball : ∀ n, Metric.closedBall x (η n) ⊆ Ω)
    (hcont : ∀ n, ContinuousOn f (Metric.closedBall x (η n)))
    (hcont_x : ContinuousAt f x) :
    Tendsto (fun n => mollification Ω f ρ (η n) x) atTop (nhds (f x)) := by
  rw [Metric.tendsto_atTop]
  intro τ hτ
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hcont_x (τ / 2) (half_pos hτ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hη_tendsto r hr
  refine ⟨N, fun n hn => ?_⟩
  have hηr : η n < r := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hη_pos n)] at this
  have hdiff : mollification Ω f ρ (η n) x - f x =
      ∫ z : Space d, (f (x - η n • z) - f x) * ρ z := by
    rw [mollification_eq_integral_shift hρ (hη_pos n) (hball n)]
    have hconst : f x = ∫ z : Space d, f x * ρ z := by
      rw [integral_const_mul, rho_integral_eq_one hρ, mul_one]
    have hint1 : Integrable (fun z : Space d => f (x - η n • z) * ρ z) volume := by
      have hmaps : Set.MapsTo (fun z : Space d => x - η n • z)
          (Metric.closedBall 0 1) (Metric.closedBall x (η n)) := by
        intro z hz
        rw [Metric.mem_closedBall] at hz ⊢
        rw [dist_zero_right] at hz
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hη_pos n)]
        calc η n * ‖z‖ ≤ η n * 1 := mul_le_mul_of_nonneg_left hz (hη_pos n).le
          _ = η n := mul_one _
      have hc : ContinuousOn (fun z : Space d => f (x - η n • z) * ρ z)
          (Metric.closedBall 0 1) :=
        ((hcont n).comp (continuous_const.sub (continuous_id.const_smul (η n))).continuousOn hmaps).mul
          hρ.1.continuous.continuousOn
      exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).integrable_of_forall_notMem_eq_zero
        fun z hz => by simp [rho_eq_zero_of_not_mem_closedBall hρ hz]
    have hint2 : Integrable (fun z : Space d => f x * ρ z) volume :=
      (rho_integrable hρ).const_mul _
    conv_lhs => rw [hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; ext z; ring
  rw [dist_eq_norm, hdiff]
  have hle : ‖∫ z : Space d, (f (x - η n • z) - f x) * ρ z‖ ≤ ∫ z : Space d, (τ / 2) * ρ z := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((rho_integrable hρ).const_mul _) (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : Space d) 1
    · dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.2.2.2.1 z)]
      have hdist : dist (x - η n • z) x < r := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hη_pos n)]
        calc η n * ‖z‖ ≤ η n * 1 := mul_le_mul_of_nonneg_left hz (hη_pos n).le
          _ = η n := mul_one _
          _ < r := hηr
      have hfx : |f (x - η n • z) - f x| ≤ τ / 2 := by
        have hlt := hfr hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
      exact mul_le_mul_of_nonneg_right hfx (hρ.2.2.2.1 z)
    · simp [rho_eq_zero_of_not_mem_closedBall hρ hz]
  rw [integral_const_mul, rho_integral_eq_one hρ, mul_one] at hle
  linarith

theorem main_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen Ω → IsCompact K → K ⊆ Ω →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (p : ℝ≥0∞), 1 ≤ p →
          ∀ (ρ : EuclideanSpace ℝ (Fin d) → ℝ), IsMollifier ρ →
          ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
            (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
            InW1p Ω p u g →
            ∀ ε : ℝ, 0 < ε → ε < δ →
              eLpNorm (fun x => u x - mollification Ω u ρ ε x) p (volume.restrict K) ≤
                ENNReal.ofReal (C * ε) * eLpNorm g p (volume.restrict Ω) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro d Ω K hΩ hK hKΩ
  by_cases hKe : K = ∅
  · subst hKe
    refine ⟨1, zero_lt_one, ?_⟩
    intro p _ ρ _ u g _ ε _ _
    simp
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, ?_⟩
    intro p _ ρ hρ u g _ ε _ _
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hKe
    have hΩu : Ω = Set.univ := Set.eq_univ_of_forall fun x => by
      simpa [Subsingleton.elim x x₀] using hKΩ hx₀
    have hzero : ∀ x : Space 0, u x - mollification Ω u ρ ε x = 0 := by
      intro x
      unfold mollification
      rw [hΩu, Measure.restrict_univ]
      have hrew : (fun y : Space 0 => u y * (ε ^ 0)⁻¹ * ρ (ε⁻¹ • (x - y))) =
          fun y => u x * ρ y := by
        ext y
        have hyx : y = x := Subsingleton.elim y x
        have h0y : ε⁻¹ • (x - y) = y := Subsingleton.elim _ _
        rw [h0y, hyx, pow_zero, inv_one, mul_one]
      rw [hrew, integral_const_mul, rho_integral_eq_one hρ, mul_one, sub_self]
    simp [hzero]
  obtain ⟨δ, hδ, hKδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨δ, hδ, ?_⟩
  intro p hp ρ hρ u g ⟨hu, hg, hweak⟩ ε hε hεδ
  rw [one_mul]
  let S := Metric.cthickening δ K
  have hS_compact : IsCompact S := hK.cthickening
  let u₀ : Space d → ℝ := hu.aestronglyMeasurable.mk u
  let g₀ : Space d → Space d := hg.aestronglyMeasurable.mk g
  have hu_ae : u =ᵐ[volume.restrict Ω] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[volume.restrict Ω] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu₀_memLp : MemLp u₀ p (volume.restrict Ω) := hu.ae_eq hu_ae
  have hg₀_memLp : MemLp g₀ p (volume.restrict Ω) := hg.ae_eq hg_ae
  have hu₀_int : IntegrableOn u₀ S volume :=
    integrableOn_of_memLp_compact hu₀_memLp hp hS_compact hKδΩ
  have hg₀_int : IntegrableOn g₀ S volume :=
    integrableOn_of_memLp_compact hg₀_memLp hp hS_compact hKδΩ
  have hweak₀ : HasWeakGrad Ω u₀ g₀ := by
    intro i φ hφ_sm hφ_cs hφ_sub
    have h1 : (∫ x in Ω, u₀ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (hu_ae.symm.mono fun x hx => by simp [hx])
    have h2 : (∫ x in Ω, g₀ x i * φ x) = ∫ x in Ω, g x i * φ x :=
      integral_congr_ae (hg_ae.symm.mono fun x hx => by simp [hx])
    rw [h1, h2]
    exact hweak i φ hφ_sm hφ_cs hφ_sub
  have hmoll_eq : ∀ r x, mollification Ω u ρ r x = mollification Ω u₀ ρ r x := by
    intro r x
    unfold mollification
    exact integral_congr_ae (hu_ae.mono fun y hy => by simp [hy])
  have hLHS_eq : eLpNorm (fun x => u x - mollification Ω u ρ ε x) p (volume.restrict K) =
      eLpNorm (fun x => u₀ x - mollification Ω u₀ ρ ε x) p (volume.restrict K) := by
    refine eLpNorm_congr_ae ?_
    have hu_aeK : u =ᵐ[volume.restrict K] u₀ :=
      ae_mono (Measure.restrict_mono hKΩ le_rfl) hu_ae
    exact hu_aeK.mono fun x hx => by simp [hx, hmoll_eq]
  have hRHS_eq : eLpNorm g p (volume.restrict Ω) = eLpNorm g₀ p (volume.restrict Ω) :=
    eLpNorm_congr_ae hg_ae
  rw [hLHS_eq, hRHS_eq]
  let η : ℕ → ℝ := fun n => (δ - ε) / ((n : ℝ) + 2)
  have hη_pos : ∀ n, 0 < η n := fun n => div_pos (by linarith) (by positivity)
  have hη_sum : ∀ n, ε + η n < δ := by
    intro n
    have h1 : η n < δ - ε := by
      dsimp [η]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    linarith
  have hη_lt : ∀ n, η n < δ := fun n => by linarith [hη_sum n]
  have hη_tendsto0 : Tendsto η atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [η] using tendsto_const_nhds.div_atTop h1
  have hη_within : Tendsto η atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tendsto0
      (Eventually.of_forall fun n => hη_pos n)
  let Fseq : ℕ → Space d → ℝ := fun n x =>
    mollification Ω u₀ ρ (η n) x - mollification Ω (mollification Ω u₀ ρ (η n)) ρ ε x
  have hseq_bound : ∀ n : ℕ,
      eLpNorm (Fseq n) p (volume.restrict K) ≤ ENNReal.ofReal ε * eLpNorm g₀ p (volume.restrict Ω) :=
    fun n => eLpNorm_mollification_sub_le hΩ hK hp hρ hg₀_meas hε (hη_pos n) (hη_sum n)
      hKδΩ hu₀_int hg₀_int hweak₀
  have hseq_cont : ∀ n : ℕ, ContinuousOn (Fseq n) K := by
    intro n x hx
    have h1 : ContinuousAt (mollification Ω u₀ ρ (η n)) x := by
      have hs : 0 < (δ - η n) / 2 := by linarith [hη_lt n]
      refine continuousAt_mollification hρ hKδΩ hu₀_int (hη_pos n) hs ?_
      exact (Metric.closedBall_subset_closedBall (by linarith)).trans
        (Metric.closedBall_subset_cthickening hx δ)
    have h2 : ContinuousAt (mollification Ω (mollification Ω u₀ ρ ε) ρ (η n)) x := by
      have hs : 0 < (δ - ε - η n) / 2 := by linarith [hη_sum n]
      have hcont_uε : ContinuousOn (mollification Ω u₀ ρ ε)
          (Metric.cthickening (η n + (δ - ε - η n) / 2) K) := by
        intro y hy
        have hball_y : Metric.closedBall y (ε + (δ - ε - η n) / 4) ⊆ S := by
          intro z hz
          have hneK : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
          obtain ⟨x', hx', hdist⟩ := hK.exists_infDist_eq_dist hneK y
          have hinf : Metric.infDist y K ≤ η n + (δ - ε - η n) / 2 :=
            ENNReal.toReal_le_of_le_ofReal (by linarith [hη_pos n, hη_sum n])
              (Metric.mem_cthickening_iff.mp hy)
          refine Metric.closedBall_subset_cthickening hx' δ ?_
          rw [Metric.mem_closedBall] at hz ⊢
          calc dist z x' ≤ dist z y + dist y x' := dist_triangle z y x'
            _ ≤ (ε + (δ - ε - η n) / 4) + (η n + (δ - ε - η n) / 2) :=
                add_le_add hz (hdist ▸ hinf)
            _ ≤ δ := by linarith [hη_sum n]
        exact continuousAt_mollification hρ hKδΩ hu₀_int hε (by linarith) hball_y |>.continuousWithinAt
      have hint_uε : IntegrableOn (mollification Ω u₀ ρ ε)
          (Metric.cthickening (η n + (δ - ε - η n) / 2) K) volume :=
        hcont_uε.integrableOn_compact hK.cthickening
      have hsubΩ : Metric.cthickening (η n + (δ - ε - η n) / 2) K ⊆ Ω :=
        (Metric.cthickening_mono (by linarith) K).trans hKδΩ
      exact continuousAt_mollification hρ hsubΩ hint_uε (hη_pos n) hs
        (Metric.closedBall_subset_cthickening hx (η n + (δ - ε - η n) / 2))
    have hcomm_on : ∀ y ∈ K, Fseq n y =
        mollification Ω u₀ ρ (η n) y - mollification Ω (mollification Ω u₀ ρ ε) ρ (η n) y := by
      intro y hy
      simp only [Fseq, mollification_comm hK hρ hε (hη_pos n) (hη_sum n) hKδΩ hu₀_int hy]
    exact ((h1.sub h2).continuousWithinAt).congr (fun y hy => hcomm_on y hy) (hcomm_on x hx)
  have hae_tendsto : ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n => Fseq n x) atTop (nhds (u₀ x - mollification Ω u₀ ρ ε x)) := by
    have h1 := ae_tendsto_mollification hK hρ hKδΩ hu₀_int hη_pos hη_lt hη_within
    have hK_mem : ∀ᵐ x ∂(volume.restrict K), x ∈ K := ae_restrict_mem hK.measurableSet
    filter_upwards [h1, hK_mem] with x hx1 hxK
    have h2 : Tendsto (fun n => mollification Ω (mollification Ω u₀ ρ ε) ρ (η n) x)
        atTop (nhds (mollification Ω u₀ ρ ε x)) := by
      have hball : ∀ n, Metric.closedBall x (η n) ⊆ Ω := fun n =>
        ((Metric.closedBall_subset_closedBall (hη_lt n).le).trans
          (Metric.closedBall_subset_cthickening hxK δ)).trans hKδΩ
      have hcont_n : ∀ n, ContinuousOn (mollification Ω u₀ ρ ε) (Metric.closedBall x (η n)) := by
        intro n y hy
        have hball_y : Metric.closedBall y (ε + (δ - ε - η n) / 2) ⊆ S := by
          intro z hz
          refine Metric.closedBall_subset_cthickening hxK δ ?_
          rw [Metric.mem_closedBall] at hy hz ⊢
          calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
            _ ≤ (ε + (δ - ε - η n) / 2) + η n := add_le_add hz hy
            _ ≤ δ := by linarith [hη_sum n]
        exact (continuousAt_mollification hρ hKδΩ hu₀_int hε (by linarith [hη_sum n]) hball_y).continuousWithinAt
      have hcont_x : ContinuousAt (mollification Ω u₀ ρ ε) x := by
        refine continuousAt_mollification hρ hKδΩ hu₀_int hε (by linarith : 0 < (δ - ε) / 2) ?_
        exact (Metric.closedBall_subset_closedBall (by linarith)).trans
          (Metric.closedBall_subset_cthickening hxK δ)
      exact tendsto_mollification_of_continuousAt hρ hη_pos hη_tendsto0 hball hcont_n hcont_x
    have hcomm : (fun n => Fseq n x) =
        fun n => mollification Ω u₀ ρ (η n) x - mollification Ω (mollification Ω u₀ ρ ε) ρ (η n) x := by
      ext n
      simp only [Fseq, mollification_comm hK hρ hε (hη_pos n) (hη_sum n) hKδΩ hu₀_int hxK]
    rw [hcomm]
    exact hx1.sub h2
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    have hall : ∀ᵐ x ∂(volume.restrict K), ∀ n : ℕ,
        ‖Fseq n x‖ₑ ≤ ENNReal.ofReal ε * eLpNorm g₀ ⊤ (volume.restrict Ω) := by
      rw [ae_all_iff]
      intro n
      have hle := hseq_bound n
      rw [eLpNorm_exponent_top] at hle
      exact (enorm_ae_le_eLpNormEssSup (Fseq n) (volume.restrict K)).mono fun x hx => hx.trans hle
    filter_upwards [hae_tendsto, hall] with x hxt hxb
    have hten : Tendsto (fun n => ‖Fseq n x‖ₑ) atTop (nhds ‖u₀ x - mollification Ω u₀ ρ ε x‖ₑ) :=
      (continuous_enorm.tendsto _).comp hxt
    exact le_of_tendsto hten (Eventually.of_forall hxb)
  · have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    set r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      have := ENNReal.toReal_mono hp_top hp
      simpa [r] using this
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
    have hliminf :
        (∫⁻ x in K, ‖u₀ x - mollification Ω u₀ ρ ε x‖ₑ ^ r) ≤
          liminf (fun n => ∫⁻ x in K, ‖Fseq n x‖ₑ ^ r) atTop := by
      have hae_eq : (fun x => ‖u₀ x - mollification Ω u₀ ρ ε x‖ₑ ^ r) =ᵐ[volume.restrict K]
          fun x => liminf (fun n => ‖Fseq n x‖ₑ ^ r) atTop := by
        filter_upwards [hae_tendsto] with x hxt
        have hten : Tendsto (fun n => ‖Fseq n x‖ₑ ^ r) atTop
            (nhds (‖u₀ x - mollification Ω u₀ ρ ε x‖ₑ ^ r)) :=
          ((ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_enorm.tendsto _).comp hxt))
        exact hten.liminf_eq.symm
      rw [lintegral_congr_ae hae_eq]
      refine lintegral_liminf_le' fun n => ?_
      have hmeas : AEMeasurable (Fseq n) (volume.restrict K) :=
        (hseq_cont n).aestronglyMeasurable hK.measurableSet |>.aemeasurable
      exact (hmeas.enorm).pow_const r
    have hbound_n : ∀ n : ℕ,
        (∫⁻ x in K, ‖Fseq n x‖ₑ ^ r) ≤ (ENNReal.ofReal ε * eLpNorm g₀ p (volume.restrict Ω)) ^ r := by
      intro n
      have hle := hseq_bound n
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top] at hle
      have hpow := ENNReal.rpow_le_rpow hle hr0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
      exact hpow
    have hliminf_le : liminf (fun n => ∫⁻ x in K, ‖Fseq n x‖ₑ ^ r) atTop ≤
        (ENNReal.ofReal ε * eLpNorm g₀ p (volume.restrict Ω)) ^ r :=
      liminf_le_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound_n n))
    have htot := hliminf.trans hliminf_le
    calc (∫⁻ x in K, ‖u₀ x - mollification Ω u₀ ρ ε x‖ₑ ^ r) ^ (1 / r)
        ≤ ((ENNReal.ofReal ε * eLpNorm g₀ p (volume.restrict Ω)) ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow htot (by positivity)
      _ = ENNReal.ofReal ε * eLpNorm g₀ p (volume.restrict Ω) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

end OMA.P_mo_254203_c2

theorem OMA.solution : type_of% @OMA.S_mo_254203_c2.main :=
  OMA.P_mo_254203_c2.main_proof
