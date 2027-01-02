import OMAStatements.S_mo_321900_c3

/-!
Proof of the bilateral Watson classification of self-dual product-kernel
integral transforms on L2(R, C) for mo-321900-c3.
-/

namespace OMA.P_mo_321900_c3

open MeasureTheory OMA.S_mo_321900_c3
open scoped FourierTransform ComplexConjugate InnerProductSpace

/-! Section 1: Basic L2 utilities -/

lemma toL2_eq_of_memLp {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ)) :
    toL2 g = hg.toLp g := by
  unfold toL2
  exact dif_pos hg

lemma toL2_coeFn {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ)) :
    (toL2 g : ℝ → ℂ) =ᵐ[volume] g := by
  rw [toL2_eq_of_memLp hg]
  exact hg.coeFn_toLp

lemma toL2_congr {g₁ g₂ : ℝ → ℂ} (h₁ : MemLp g₁ 2 (volume : Measure ℝ))
    (h : g₁ =ᵐ[volume] g₂) : toL2 g₁ = toL2 g₂ := by
  have h₂ : MemLp g₂ 2 (volume : Measure ℝ) := h₁.ae_eq h
  rw [toL2_eq_of_memLp h₁, toL2_eq_of_memLp h₂]
  exact MemLp.toLp_congr h₁ h₂ h

noncomputable def fourierL2 : L2R ≃ₗᵢ[ℂ] L2R :=
  Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)

lemma fourierL2_schwartz (φ : SchwartzMap ℝ ℂ) :
    fourierL2 (φ.toLp 2 (volume : Measure ℝ)) = (𝓕 φ).toLp 2 (volume : Measure ℝ) :=
  SchwartzMap.toLp_fourier_eq φ

lemma fourierL2_symm_schwartz (φ : SchwartzMap ℝ ℂ) :
    fourierL2.symm (φ.toLp 2 (volume : Measure ℝ)) = (𝓕⁻ φ).toLp 2 (volume : Measure ℝ) :=
  SchwartzMap.toLp_fourierInv_eq φ

lemma integrableOn_of_memLp_two {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ))
    {s : Set ℝ} (hs : volume s < ⊤) : IntegrableOn g s volume := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hs⟩
  exact (hg.restrict s).integrable one_le_two

lemma memLp_conj {g : ℝ → ℂ} {p : ENNReal} (hg : MemLp g p (volume : Measure ℝ)) :
    MemLp (fun x : ℝ => conj (g x)) p (volume : Measure ℝ) :=
  hg.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by simp)

lemma memLp_comp_neg {g : ℝ → ℂ} {p : ENNReal} (hg : MemLp g p (volume : Measure ℝ)) :
    MemLp (fun x : ℝ => g (-x)) p (volume : Measure ℝ) :=
  hg.comp_measurePreserving (Measure.measurePreserving_neg volume)

noncomputable def reflL2 : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => toL2 (fun x => (f : ℝ → ℂ) (-x))
      map_add' := fun f g => by
        have hf := memLp_comp_neg (Lp.memLp f)
        have hg := memLp_comp_neg (Lp.memLp g)
        have hfg := memLp_comp_neg (Lp.memLp (f + g))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hg, toL2_eq_of_memLp hfg]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hfg, MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
          Lp.coeFn_add (hf.toLp _) (hg.toLp _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (Lp.coeFn_add f g)]
          with x hx1 hx2 hx3 hx4 hx5
        simp only [Pi.add_apply] at hx4 hx5 ⊢
        rw [hx1, hx4, hx2, hx3, hx5]
      map_smul' := fun c f => by
        have hf := memLp_comp_neg (Lp.memLp f)
        have hcf := memLp_comp_neg (Lp.memLp (c • f))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hcf]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hcf, MemLp.coeFn_toLp hf,
          Lp.coeFn_smul c (hf.toLp _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)]
          with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply, Pi.smul_apply] at hx3 hx4 ⊢
        rw [hx1, hx3, hx2, hx4] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hf := memLp_comp_neg (Lp.memLp f)
      rw [toL2_eq_of_memLp hf, Lp.norm_toLp, Lp.norm_def]
      have heq : eLpNorm (fun x => (f : ℝ → ℂ) (-x)) 2 volume = eLpNorm (f : ℝ → ℂ) 2 volume :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (Measure.measurePreserving_neg volume)
      rw [heq])

lemma reflL2_coeFn (f : L2R) :
    (reflL2 f : ℝ → ℂ) =ᵐ[volume] fun x => (f : ℝ → ℂ) (-x) :=
  toL2_coeFn (memLp_comp_neg (Lp.memLp f))

lemma reflL2_norm (f : L2R) : ‖reflL2 f‖ = ‖f‖ := by
  have hf := memLp_comp_neg (Lp.memLp f)
  change ‖toL2 (fun x => (f : ℝ → ℂ) (-x))‖ = ‖f‖
  rw [toL2_eq_of_memLp hf, Lp.norm_toLp, Lp.norm_def]
  have heq : eLpNorm (fun x => (f : ℝ → ℂ) (-x)) 2 volume = eLpNorm (f : ℝ → ℂ) 2 volume :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (Measure.measurePreserving_neg volume)
  rw [heq]

lemma reflL2_reflL2 (f : L2R) : reflL2 (reflL2 f) = f := by
  apply Lp.ext
  filter_upwards [reflL2_coeFn (reflL2 f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn f)] with x hx1 hx2
  simpa using hx1.trans hx2

lemma memLp_mul_of_memLp_top {m g : ℝ → ℂ} (hm : MemLp m ⊤ (volume : Measure ℝ))
    (hg : MemLp g 2 (volume : Measure ℝ)) :
    MemLp (fun x => m x * g x) 2 (volume : Measure ℝ) := by
  have hbound : ∀ᵐ x : ℝ, ‖m x‖ ≤ (eLpNorm m ⊤ volume).toReal := by
    have hlt : eLpNorm m ⊤ volume < ⊤ := hm.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := (volume : Measure ℝ))] with x hx
    rw [eLpNorm_exponent_top] at hlt ⊢
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp (by simpa [enorm_eq_nnnorm] using hx)
  refine (hg.norm.const_mul (eLpNorm m ⊤ volume).toReal).mono'
    (hm.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hbound] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

noncomputable def mulL2 (m : ℝ → ℂ) (hm : MemLp m ⊤ (volume : Measure ℝ)) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => toL2 (fun x => m x * (f : ℝ → ℂ) x)
      map_add' := fun f g => by
        have hf := memLp_mul_of_memLp_top hm (Lp.memLp f)
        have hg := memLp_mul_of_memLp_top hm (Lp.memLp g)
        have hfg := memLp_mul_of_memLp_top hm (Lp.memLp (f + g))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hg, toL2_eq_of_memLp hfg]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hfg, MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
          Lp.coeFn_add (hf.toLp _) (hg.toLp _), Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hx5
        simp only [Pi.add_apply] at hx4 hx5 ⊢
        rw [hx1, hx4, hx2, hx3, hx5, mul_add]
      map_smul' := fun c f => by
        have hf := memLp_mul_of_memLp_top hm (Lp.memLp f)
        have hcf := memLp_mul_of_memLp_top hm (Lp.memLp (c • f))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hcf]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hcf, MemLp.coeFn_toLp hf,
          Lp.coeFn_smul c (hf.toLp _), Lp.coeFn_smul c f] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx3 hx4 ⊢
        rw [hx1, hx3, hx2, hx4]
        ring }
    (eLpNorm m ⊤ volume).toReal
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hf := memLp_mul_of_memLp_top hm (Lp.memLp f)
      rw [toL2_eq_of_memLp hf, Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (fun x => m x * (f : ℝ → ℂ) x) 2 volume ≤
          eLpNorm m ⊤ volume * eLpNorm (f : ℝ → ℂ) 2 volume := by
        change eLpNorm (m • (f : ℝ → ℂ)) 2 volume ≤ _
        exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (p := 2) (Lp.aestronglyMeasurable f) m
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_lt_top.ne (Lp.eLpNorm_ne_top f)) hle)

lemma mulL2_coeFn (m : ℝ → ℂ) (hm : MemLp m ⊤ (volume : Measure ℝ)) (f : L2R) :
    (mulL2 m hm f : ℝ → ℂ) =ᵐ[volume] fun x => m x * (f : ℝ → ℂ) x :=
  toL2_coeFn (memLp_mul_of_memLp_top hm (Lp.memLp f))

noncomputable def weight (ξ : ℝ) : ℂ :=
  (1 / 2 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)

lemma weight_ne_zero (ξ : ℝ) : weight ξ ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [weight] at hre

lemma norm_weight_ge (ξ : ℝ) : (1 / 2 : ℝ) ≤ ‖weight ξ‖ := by
  have h := Complex.abs_re_le_norm (weight ξ)
  have hre : (weight ξ).re = 1 / 2 := by simp [weight]
  rw [hre, abs_of_pos (by norm_num)] at h
  exact h

lemma norm_weight_sq (ξ : ℝ) : ‖weight ξ‖ ^ 2 = (1 / 4 : ℝ) + (2 * Real.pi * ξ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (weight ξ).re = 1 / 2 := by simp [weight]
  have him : (weight ξ).im = 2 * Real.pi * ξ := by simp [weight]
  rw [hre, him]
  ring

lemma inv_weight_memLp_top : MemLp (fun ξ : ℝ => (weight ξ)⁻¹) ⊤ (volume : Measure ℝ) := by
  refine memLp_top_of_bound (Continuous.aestronglyMeasurable ?_) 2 ?_
  · exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).inv₀ weight_ne_zero
  · filter_upwards with ξ
    rw [norm_inv]
    have h := norm_weight_ge ξ
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h) (by norm_num)]
    linarith

lemma inv_weight_memLp_two : MemLp (fun ξ : ℝ => (weight ξ)⁻¹) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm]
  · have h_int : Integrable (fun ξ : ℝ => 4 * (1 + (4 * Real.pi * ξ) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := h1.comp_mul_left' (show (4 * Real.pi : ℝ) ≠ 0 by positivity)
      exact h2.const_mul 4
    refine h_int.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [norm_inv, inv_pow, norm_weight_sq]
    field_simp
    ring
  · exact Continuous.aestronglyMeasurable
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).inv₀ weight_ne_zero)

/-! Section 2: Change of variables and unitary Mellin decomposition -/

lemma exp_image_univ : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ Real.exp_pos u, fun hx => ⟨Real.log x, Real.exp_log hx⟩⟩

lemma lintegral_Ioi_zero_eq_exp (g : ℝ → ENNReal) :
    ∫⁻ x in Set.Ioi (0 : ℝ), g x = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * g (Real.exp u) := by
  rw [← exp_image_univ]
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn g
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _)] at h
  exact h

lemma integral_Ioi_zero_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x in Set.Ioi (0 : ℝ), g x = ∫ u : ℝ, Real.exp u • g (Real.exp u) := by
  rw [← exp_image_univ]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn g
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _)] at h
  exact h

lemma integral_Iio_zero_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x in Set.Iio (0 : ℝ), g x = ∫ u : ℝ, Real.exp u • g (-Real.exp u) := by
  have h1 : ∫ x in Set.Iio (0 : ℝ), g x = ∫ x in Set.Iic (0 : ℝ), g x :=
    setIntegral_congr_set Iio_ae_eq_Iic
  have h2 : ∫ x in Set.Iic (0 : ℝ), g x = ∫ x in Set.Ioi (0 : ℝ), g (-x) := by
    simpa using (integral_comp_neg_Ioi (c := (0 : ℝ)) g).symm
  rw [h1, h2]
  exact integral_Ioi_zero_eq_exp (fun x => g (-x))

lemma integral_Ioc_zero_exp (g : ℝ → ℂ) (v : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) (Real.exp v), g t =
      ∫ u in Set.Iic v, ((Real.exp u : ℝ) : ℂ) * g (Real.exp u) := by
  have himg : Real.exp '' Set.Iic v = Set.Ioc (0 : ℝ) (Real.exp v) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos u, Real.exp_le_exp.mpr hu⟩
    · rintro ⟨hx0, hxv⟩
      exact ⟨Real.log x, (Real.exp_le_exp.mp (by rwa [Real.exp_log hx0])), Real.exp_log hx0⟩
  rw [← himg]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Iic v)
    measurableSet_Iic (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn g
  refine h.trans ?_
  congr 1; ext u
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]

lemma lintegral_Iic_zero_eq_exp (g : ℝ → ENNReal) :
    ∫⁻ x in Set.Iic (0 : ℝ), g x = ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * g (-Real.exp u) := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have h1 : ∫⁻ x in Set.Iic (0 : ℝ), g x = ∫⁻ x in Set.Iio (0 : ℝ), g x :=
    setLIntegral_congr Iio_ae_eq_Iic.symm
  rw [h1]
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x; simp
  rw [← hpre]
  have h2 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => g (-x)) (Set.Ioi 0)
  simp only [neg_neg] at h2
  rw [h2, lintegral_Ioi_zero_eq_exp]

lemma qmp_exp : Measure.QuasiMeasurePreserving Real.exp (volume : Measure ℝ) volume := by
  refine ⟨Real.continuous_exp.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply Real.continuous_exp.measurable hs]
  have h1 : ∫⁻ x in Set.Ioi (0 : ℝ), s.indicator (fun _ => (1 : ENNReal)) x = 0 := by
    rw [lintegral_indicator hs, setLIntegral_one, Measure.restrict_apply hs]
    exact measure_mono_null Set.inter_subset_left h0
  rw [lintegral_Ioi_zero_eq_exp] at h1
  have hmeas : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp u) * s.indicator (fun _ => (1 : ENNReal)) (Real.exp u)) :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.mul
      ((measurable_const.indicator hs).comp Real.continuous_exp.measurable)
  have hae := (lintegral_eq_zero_iff hmeas).mp h1
  have hsub : Real.exp ⁻¹' s ⊆ {u : ℝ | ENNReal.ofReal (Real.exp u) * s.indicator (fun _ => (1 : ENNReal)) (Real.exp u) ≠ 0} := by
    intro u hu
    have hu' : Real.exp u ∈ s := hu
    change ENNReal.ofReal (Real.exp u) * s.indicator (fun _ => (1 : ENNReal)) (Real.exp u) ≠ 0
    rw [Set.indicator_of_mem hu', mul_one, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos u
  exact measure_mono_null hsub hae

lemma qmp_neg_exp : Measure.QuasiMeasurePreserving (fun u : ℝ => -Real.exp u)
    (volume : Measure ℝ) volume :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp qmp_exp

lemma lintegral_univ_eq_exp (g : ℝ → ENNReal) (hg : AEMeasurable g volume) :
    ∫⁻ x : ℝ, g x =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp u) * (g (Real.exp u) + g (-Real.exp u)) := by
  have hsplit : (volume : Measure ℝ) = volume.restrict (Set.Ioi 0) + volume.restrict (Set.Iic 0) := by
    rw [← Measure.restrict_union (Set.Ioi_disjoint_Iic le_rfl) measurableSet_Iic]
    simp [Set.Ioi_union_Iic]
  conv_lhs => rw [hsplit]
  rw [lintegral_add_measure, lintegral_Ioi_zero_eq_exp, lintegral_Iic_zero_eq_exp]
  have hm1 : AEMeasurable (fun u : ℝ => ENNReal.ofReal (Real.exp u) * g (Real.exp u)) volume :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.aemeasurable.mul
      (hg.comp_quasiMeasurePreserving qmp_exp)
  rw [← lintegral_add_left' hm1]
  congr 1; ext u; rw [mul_add]

lemma integral_univ_eq_exp {g : ℝ → ℂ} (hg : Integrable g volume) :
    ∫ x : ℝ, g x =
      ∫ u : ℝ, ((Real.exp u : ℝ) : ℂ) * (g (Real.exp u) + g (-Real.exp u)) := by
  have hsplit : ∫ x : ℝ, g x = (∫ x in Set.Ioi (0 : ℝ), g x) + ∫ x in Set.Iic (0 : ℝ), g x := by
    rw [← setIntegral_union (Set.Ioi_disjoint_Iic le_rfl) measurableSet_Iic hg.integrableOn hg.integrableOn]
    simp [Set.Ioi_union_Iic]
  rw [hsplit, setIntegral_congr_set Iio_ae_eq_Iic.symm, integral_Ioi_zero_eq_exp, integral_Iio_zero_eq_exp]
  have h_int_pos : Integrable (fun u : ℝ => Real.exp u • g (Real.exp u)) volume := by
    have h := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn g).mp (by rw [exp_image_univ]; exact hg.integrableOn)
    simpa [abs_of_pos (Real.exp_pos _)] using h
  have h_int_neg : Integrable (fun u : ℝ => Real.exp u • g (-Real.exp u)) volume := by
    have hg_neg : Integrable (fun x : ℝ => g (-x)) volume := hg.comp_neg
    have h := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn (fun x => g (-x))).mp (by rw [exp_image_univ]; exact hg_neg.integrableOn)
    simpa [abs_of_pos (Real.exp_pos _)] using h
  rw [← integral_add h_int_pos h_int_neg]
  congr 1; ext u
  simp [Complex.real_smul, mul_add]

lemma ae_eq_of_exp_ae_eq {g₁ g₂ : ℝ → ℂ}
    (hm₁ : AEStronglyMeasurable g₁ volume) (hm₂ : AEStronglyMeasurable g₂ volume)
    (hpos : ∀ᵐ u : ℝ, g₁ (Real.exp u) = g₂ (Real.exp u))
    (hneg : ∀ᵐ u : ℝ, g₁ (-Real.exp u) = g₂ (-Real.exp u)) :
    g₁ =ᵐ[volume] g₂ := by
  have hmeas : AEMeasurable (fun x : ℝ => ‖g₁ x - g₂ x‖ₑ) volume :=
    (hm₁.sub hm₂).enorm
  have hzero : ∫⁻ x : ℝ, ‖g₁ x - g₂ x‖ₑ = 0 := by
    rw [lintegral_univ_eq_exp _ hmeas]
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.aemeasurable.mul
        ((hmeas.comp_quasiMeasurePreserving qmp_exp).add
          (hmeas.comp_quasiMeasurePreserving qmp_neg_exp))
    · filter_upwards [hpos, hneg] with u hu1 hu2
      simp [hu1, hu2]
  have hae := (lintegral_eq_zero_iff' hmeas).mp hzero
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (enorm_eq_zero.mp hx)

lemma qmp_log_Ioi : Measure.QuasiMeasurePreserving Real.log
    ((volume : Measure ℝ).restrict (Set.Ioi 0)) volume := by
  refine ⟨Real.measurable_log, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply (Real.measurable_log hs)]
  have h1 : ∫⁻ x in Set.Ioi (0 : ℝ), (Real.log ⁻¹' s).indicator (fun _ => (1 : ENNReal)) x = 0 := by
    rw [lintegral_Ioi_zero_eq_exp]
    have hpre : ∀ u : ℝ, (Real.log ⁻¹' s).indicator (fun _ => (1 : ENNReal)) (Real.exp u) =
        s.indicator (fun _ => (1 : ENNReal)) u := by
      intro u
      by_cases hu : u ∈ s
      · have hu' : Real.exp u ∈ Real.log ⁻¹' s := by simp [Set.mem_preimage, Real.log_exp, hu]
        rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
      · have hu' : Real.exp u ∉ Real.log ⁻¹' s := by simp [Set.mem_preimage, Real.log_exp, hu]
        rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
    simp_rw [hpre]
    have hae : s.indicator (fun _ => (1 : ENNReal)) =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr h0] with u hu
      simp [Set.indicator_of_notMem hu]
    refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
    · exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.aemeasurable.mul
        (measurable_const.indicator hs).aemeasurable
    · filter_upwards [hae] with u hu
      simp [hu]
  rw [lintegral_indicator (Real.measurable_log hs), setLIntegral_one, Measure.restrict_apply (Real.measurable_log hs)] at h1
  exact h1

lemma qmp_log_neg_Iio : Measure.QuasiMeasurePreserving (fun x : ℝ => Real.log (-x))
    ((volume : Measure ℝ).restrict (Set.Iio 0)) volume := by
  have hmp : MeasurePreserving (fun x : ℝ => -x)
      ((volume : Measure ℝ).restrict (Set.Iio 0)) ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (Set.Ioi 0)
    rwa [hpre] at h1
  exact qmp_log_Ioi.comp hmp.quasiMeasurePreserving

/-! Unitary Mellin decomposition maps `E_even`, `E_odd`, `E_inv_even`, `E_inv_odd` -/

noncomputable def rawE (sign : ℂ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) * (f (Real.exp u) + sign * f (-Real.exp u))

lemma rawE_aestronglyMeasurable (sign : ℂ) {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (rawE sign f) volume := by
  have hc : Continuous (fun u : ℝ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2)))
  exact hc.aestronglyMeasurable.mul
    ((hf.comp_quasiMeasurePreserving qmp_exp).add
      ((hf.comp_quasiMeasurePreserving qmp_neg_exp).const_mul sign))

lemma rawE_eLpNorm_le {sign : ℂ} (hsign : ‖sign‖ = 1) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (rawE sign f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hmeas : AEMeasurable (fun x : ℝ => ‖f x‖ₑ ^ (2 : ℝ)) volume :=
    hf.aestronglyMeasurable.enorm.pow_const 2
  rw [lintegral_univ_eq_exp _ hmeas]
  refine lintegral_mono fun u => ?_
  have hpt : ‖rawE sign f u‖ ^ 2 ≤ Real.exp u * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2) := by
    unfold rawE
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.exp_pos _)]
    have htri : ‖f (Real.exp u) + sign * f (-Real.exp u)‖ ^ 2 ≤
        2 * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2) := by
      have h1 : ‖f (Real.exp u) + sign * f (-Real.exp u)‖ ≤ ‖f (Real.exp u)‖ + ‖f (-Real.exp u)‖ := by
        calc ‖f (Real.exp u) + sign * f (-Real.exp u)‖
            ≤ ‖f (Real.exp u)‖ + ‖sign * f (-Real.exp u)‖ := norm_add_le _ _
          _ = ‖f (Real.exp u)‖ + ‖f (-Real.exp u)‖ := by rw [norm_mul, hsign, one_mul]
      have hsq : (‖f (Real.exp u)‖ + ‖f (-Real.exp u)‖) ^ 2 ≤
          2 * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖f (Real.exp u)‖ - ‖f (-Real.exp u)‖)]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) hsq
    calc ((Real.sqrt 2)⁻¹ * Real.exp (u / 2) * ‖f (Real.exp u) + sign * f (-Real.exp u)‖) ^ 2
        = ((Real.sqrt 2) ^ 2)⁻¹ * (Real.exp (u / 2) ^ 2) *
            ‖f (Real.exp u) + sign * f (-Real.exp u)‖ ^ 2 := by ring
      _ = (2 : ℝ)⁻¹ * Real.exp u * ‖f (Real.exp u) + sign * f (-Real.exp u)‖ ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]; ring_nf
      _ ≤ (2 : ℝ)⁻¹ * Real.exp u * (2 * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Real.exp u * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2) := by ring
  have h1 : ‖rawE sign f u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawE sign f u‖ ^ 2) := by
    rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : ENNReal.ofReal (Real.exp u) *
      (‖f (Real.exp u)‖ₑ ^ (2 : ℝ) + ‖f (-Real.exp u)‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (Real.exp u * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2)) := by
    have ha : ‖f (Real.exp u)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f (Real.exp u)‖ ^ 2) := by
      rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
    have hb : ‖f (-Real.exp u)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f (-Real.exp u)‖ ^ 2) := by
      rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
    rw [ha, hb, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_pos u).le]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal hpt

lemma rawE_memLp {sign : ℂ} (hsign : ‖sign‖ = 1) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (rawE sign f) 2 volume :=
  ⟨rawE_aestronglyMeasurable sign hf.aestronglyMeasurable,
   lt_of_le_of_lt (rawE_eLpNorm_le hsign hf) hf.eLpNorm_lt_top⟩

noncomputable def E_chan (sign : ℂ) (hsign : ‖sign‖ = 1) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun f => toL2 (rawE sign (f : ℝ → ℂ))
      map_add' := fun f g => by
        have hf := rawE_memLp hsign (Lp.memLp f)
        have hg := rawE_memLp hsign (Lp.memLp g)
        have hfg := rawE_memLp hsign (Lp.memLp (f + g))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hg, toL2_eq_of_memLp hfg]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hfg, MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
          Lp.coeFn_add (hf.toLp _) (hg.toLp _),
          qmp_exp.ae (Lp.coeFn_add f g), qmp_neg_exp.ae (Lp.coeFn_add f g)]
          with u h1 h2 h3 h4 h5 h6
        simp only [Pi.add_apply] at h4 h5 h6 ⊢
        rw [h1, h4, h2, h3]
        unfold rawE
        rw [h5, h6]
        ring
      map_smul' := fun c f => by
        have hf := rawE_memLp hsign (Lp.memLp f)
        have hcf := rawE_memLp hsign (Lp.memLp (c • f))
        rw [toL2_eq_of_memLp hf, toL2_eq_of_memLp hcf]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp hcf, MemLp.coeFn_toLp hf,
          Lp.coeFn_smul c (hf.toLp _),
          qmp_exp.ae (Lp.coeFn_smul c f), qmp_neg_exp.ae (Lp.coeFn_smul c f)]
          with u h1 h2 h3 h4 h5
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 h5 ⊢
        rw [h1, h3, h2]
        unfold rawE
        rw [h4, h5]
        ring }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hf := rawE_memLp hsign (Lp.memLp f)
      rw [toL2_eq_of_memLp hf, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (rawE_eLpNorm_le hsign (Lp.memLp f)))

noncomputable def E_even : L2R →L[ℂ] L2R := E_chan 1 (by simp)
noncomputable def E_odd : L2R →L[ℂ] L2R := E_chan (-1) (by simp)

lemma E_even_coeFn (f : L2R) :
    (E_even f : ℝ → ℂ) =ᵐ[volume] rawE 1 (f : ℝ → ℂ) :=
  toL2_coeFn (rawE_memLp (by simp) (Lp.memLp f))

lemma E_odd_coeFn (f : L2R) :
    (E_odd f : ℝ → ℂ) =ᵐ[volume] rawE (-1) (f : ℝ → ℂ) :=
  toL2_coeFn (rawE_memLp (by simp) (Lp.memLp f))

noncomputable def rawEInv (sign : ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt x : ℝ)⁻¹ : ℂ) * g (Real.log x)
  else if x < 0 then
    sign * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (-x) : ℝ)⁻¹ : ℂ) * g (Real.log (-x))
  else 0

lemma rawEInv_aestronglyMeasurable (sign : ℂ) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (rawEInv sign g) volume := by
  let f1 : ℝ → ℂ := fun x => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt x : ℝ)⁻¹ : ℂ) * g (Real.log x)
  let f2 : ℝ → ℂ := fun x => sign * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (-x) : ℝ)⁻¹ : ℂ) * g (Real.log (-x))
  have h1 : AEStronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator f1) volume := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    have hm : Measurable (fun x : ℝ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt x : ℝ)⁻¹ : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).inv
    exact hm.aestronglyMeasurable.mul (hg.comp_quasiMeasurePreserving qmp_log_Ioi)
  have h2 : AEStronglyMeasurable ((Set.Iio (0 : ℝ)).indicator f2) volume := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio]
    have hm : Measurable (fun x : ℝ => sign * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (-x) : ℝ)⁻¹ : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp measurable_neg)).inv
    exact hm.aestronglyMeasurable.mul (hg.comp_quasiMeasurePreserving qmp_log_neg_Iio)
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  by_cases hx1 : 0 < x
  · have hm1 : x ∈ Set.Ioi (0 : ℝ) := hx1
    have hm2 : x ∉ Set.Iio (0 : ℝ) := not_lt.mpr hx1.le
    rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, add_zero]
    simp [rawEInv, f1, hx1]
  · by_cases hx2 : x < 0
    · have hm1 : x ∉ Set.Ioi (0 : ℝ) := hx1
      have hm2 : x ∈ Set.Iio (0 : ℝ) := hx2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_add]
      simp [rawEInv, f2, hx1, hx2]
    · have hm1 : x ∉ Set.Ioi (0 : ℝ) := hx1
      have hm2 : x ∉ Set.Iio (0 : ℝ) := hx2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, add_zero]
      simp [rawEInv, hx1, hx2]

lemma rawEInv_eLpNorm_eq {sign : ℂ} (hsign : ‖sign‖ = 1) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    eLpNorm (rawEInv sign g) 2 volume = eLpNorm g 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  have hmeas : AEMeasurable (fun x : ℝ => ‖rawEInv sign g x‖ₑ ^ (2 : ℝ)) volume :=
    (rawEInv_aestronglyMeasurable sign hg.aestronglyMeasurable).enorm.pow_const 2
  rw [lintegral_univ_eq_exp _ hmeas]
  refine lintegral_congr fun u => ?_
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hneg_lt : -Real.exp u < 0 := neg_lt_zero.mpr hexp_pos
  have hneg_not_pos : ¬ 0 < -Real.exp u := not_lt.mpr hneg_lt.le
  have hpt1 : ‖rawEInv sign g (Real.exp u)‖ ^ 2 = (2 : ℝ)⁻¹ * (Real.exp u)⁻¹ * ‖g u‖ ^ 2 := by
    simp only [rawEInv, if_pos hexp_pos, Real.log_exp]
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.sqrt_pos.mpr hexp_pos)]
    calc ((Real.sqrt 2)⁻¹ * (Real.sqrt (Real.exp u))⁻¹ * ‖g u‖) ^ 2
        = ((Real.sqrt 2) ^ 2)⁻¹ * ((Real.sqrt (Real.exp u)) ^ 2)⁻¹ * ‖g u‖ ^ 2 := by ring
      _ = (2 : ℝ)⁻¹ * (Real.exp u)⁻¹ * ‖g u‖ ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hexp_pos.le]
  have hpt2 : ‖rawEInv sign g (-Real.exp u)‖ ^ 2 = (2 : ℝ)⁻¹ * (Real.exp u)⁻¹ * ‖g u‖ ^ 2 := by
    simp only [rawEInv, if_neg hneg_not_pos, if_pos hneg_lt, neg_neg, Real.log_exp]
    rw [norm_mul, norm_mul, norm_mul, hsign, one_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
        abs_of_pos (Real.sqrt_pos.mpr hexp_pos)]
    calc ((Real.sqrt 2)⁻¹ * (Real.sqrt (Real.exp u))⁻¹ * ‖g u‖) ^ 2
        = ((Real.sqrt 2) ^ 2)⁻¹ * ((Real.sqrt (Real.exp u)) ^ 2)⁻¹ * ‖g u‖ ^ 2 := by ring
      _ = (2 : ℝ)⁻¹ * (Real.exp u)⁻¹ * ‖g u‖ ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hexp_pos.le]
  have ha : ‖rawEInv sign g (Real.exp u)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawEInv sign g (Real.exp u)‖ ^ 2) := by
    rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
  have hb : ‖rawEInv sign g (-Real.exp u)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖rawEInv sign g (-Real.exp u)‖ ^ 2) := by
    rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
  have hc : ‖g u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖g u‖ ^ 2) := by
    rw [← ofReal_norm]; norm_cast; rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [ha, hb, hc, hpt1, hpt2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hexp_pos.le]
  congr 1
  field_simp [hexp_pos.ne']
  ring

lemma rawEInv_memLp {sign : ℂ} (hsign : ‖sign‖ = 1) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (rawEInv sign g) 2 volume :=
  ⟨rawEInv_aestronglyMeasurable sign hg.aestronglyMeasurable,
   by rw [rawEInv_eLpNorm_eq hsign hg]; exact hg.eLpNorm_lt_top⟩

noncomputable def E_inv_chan (sign : ℂ) (hsign : ‖sign‖ = 1) : L2R →L[ℂ] L2R :=
  LinearMap.mkContinuous
    { toFun := fun g => toL2 (rawEInv sign (g : ℝ → ℂ))
      map_add' := fun g₁ g₂ => by
        have h1 := rawEInv_memLp hsign (Lp.memLp g₁)
        have h2 := rawEInv_memLp hsign (Lp.memLp g₂)
        have h12 := rawEInv_memLp hsign (Lp.memLp (g₁ + g₂))
        rw [toL2_eq_of_memLp h1, toL2_eq_of_memLp h2, toL2_eq_of_memLp h12]
        apply Lp.ext
        have hadd := Lp.coeFn_add g₁ g₂
        have hpos : ∀ᵐ u : ℝ, rawEInv sign ((g₁ + g₂ : L2R) : ℝ → ℂ) (Real.exp u) =
            (rawEInv sign (g₁ : ℝ → ℂ) + rawEInv sign (g₂ : ℝ → ℂ)) (Real.exp u) := by
          filter_upwards [hadd] with u hu
          simp only [Pi.add_apply] at hu ⊢
          simp only [rawEInv, if_pos (Real.exp_pos u), Real.log_exp]
          rw [hu]; ring
        have hneg : ∀ᵐ u : ℝ, rawEInv sign ((g₁ + g₂ : L2R) : ℝ → ℂ) (-Real.exp u) =
            (rawEInv sign (g₁ : ℝ → ℂ) + rawEInv sign (g₂ : ℝ → ℂ)) (-Real.exp u) := by
          filter_upwards [hadd] with u hu
          have hlt : -Real.exp u < 0 := neg_lt_zero.mpr (Real.exp_pos u)
          simp only [Pi.add_apply] at hu ⊢
          simp only [rawEInv, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
          rw [hu]; ring
        have hraw : rawEInv sign ((g₁ + g₂ : L2R) : ℝ → ℂ) =ᵐ[volume]
            rawEInv sign (g₁ : ℝ → ℂ) + rawEInv sign (g₂ : ℝ → ℂ) :=
          ae_eq_of_exp_ae_eq (rawEInv_aestronglyMeasurable sign (Lp.aestronglyMeasurable (g₁ + g₂)))
            ((rawEInv_aestronglyMeasurable sign (Lp.aestronglyMeasurable g₁)).add
              (rawEInv_aestronglyMeasurable sign (Lp.aestronglyMeasurable g₂))) hpos hneg
        filter_upwards [MemLp.coeFn_toLp h12, MemLp.coeFn_toLp h1, MemLp.coeFn_toLp h2,
          Lp.coeFn_add (h1.toLp _) (h2.toLp _), hraw] with x hx1 hx2 hx3 hx4 hx5
        simp only [Pi.add_apply] at hx4 hx5 ⊢
        rw [hx1, hx4, hx2, hx3, hx5]
      map_smul' := fun c g => by
        have h1 := rawEInv_memLp hsign (Lp.memLp g)
        have hc1 := rawEInv_memLp hsign (Lp.memLp (c • g))
        rw [toL2_eq_of_memLp h1, toL2_eq_of_memLp hc1]
        apply Lp.ext
        have hsm := Lp.coeFn_smul c g
        have hpos : ∀ᵐ u : ℝ, rawEInv sign ((c • g : L2R) : ℝ → ℂ) (Real.exp u) =
            (fun x => c * rawEInv sign (g : ℝ → ℂ) x) (Real.exp u) := by
          filter_upwards [hsm] with u hu
          simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
          simp only [rawEInv, if_pos (Real.exp_pos u), Real.log_exp]
          rw [hu]; ring
        have hneg : ∀ᵐ u : ℝ, rawEInv sign ((c • g : L2R) : ℝ → ℂ) (-Real.exp u) =
            (fun x => c * rawEInv sign (g : ℝ → ℂ) x) (-Real.exp u) := by
          filter_upwards [hsm] with u hu
          have hlt : -Real.exp u < 0 := neg_lt_zero.mpr (Real.exp_pos u)
          simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
          simp only [rawEInv, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
          rw [hu]; ring
        have hraw : rawEInv sign ((c • g : L2R) : ℝ → ℂ) =ᵐ[volume]
            fun x => c * rawEInv sign (g : ℝ → ℂ) x :=
          ae_eq_of_exp_ae_eq (rawEInv_aestronglyMeasurable sign (Lp.aestronglyMeasurable (c • g)))
            ((rawEInv_aestronglyMeasurable sign (Lp.aestronglyMeasurable g)).const_mul c) hpos hneg
        filter_upwards [MemLp.coeFn_toLp hc1, MemLp.coeFn_toLp h1,
          Lp.coeFn_smul c (h1.toLp _), hraw] with x hx1 hx2 hx3 hx4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx3 hx4 ⊢
        rw [hx1, hx3, hx2, hx4] }
    1
    (fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hg := rawEInv_memLp hsign (Lp.memLp g)
      rw [toL2_eq_of_memLp hg, Lp.norm_toLp, Lp.norm_def, rawEInv_eLpNorm_eq hsign (Lp.memLp g)])

noncomputable def E_inv_even : L2R →L[ℂ] L2R := E_inv_chan 1 (by simp)
noncomputable def E_inv_odd : L2R →L[ℂ] L2R := E_inv_chan (-1) (by simp)

lemma E_inv_chan_coeFn {sign : ℂ} (hsign : ‖sign‖ = 1) (g : L2R) :
    (E_inv_chan sign hsign g : ℝ → ℂ) =ᵐ[volume] rawEInv sign (g : ℝ → ℂ) :=
  toL2_coeFn (rawEInv_memLp hsign (Lp.memLp g))

lemma E_inv_chan_norm {sign : ℂ} (hsign : ‖sign‖ = 1) (g : L2R) :
    ‖E_inv_chan sign hsign g‖ = ‖g‖ := by
  have hg := rawEInv_memLp hsign (Lp.memLp g)
  change ‖toL2 (rawEInv sign (g : ℝ → ℂ))‖ = ‖g‖
  rw [toL2_eq_of_memLp hg, Lp.norm_toLp, Lp.norm_def, rawEInv_eLpNorm_eq hsign (Lp.memLp g)]

lemma exp_half_mul_sqrt_exp_inv (u : ℝ) :
    Real.exp (u / 2) * (Real.sqrt (Real.exp u))⁻¹ = 1 := by
  have h : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos u).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  rw [h, mul_inv_cancel₀ (Real.exp_pos _).ne']

lemma E_chan_E_inv_chan {s₁ s₂ : ℂ} (hs₁ : ‖s₁‖ = 1) (hs₂ : ‖s₂‖ = 1) (g : L2R) :
    E_chan s₁ hs₁ (E_inv_chan s₂ hs₂ g) = ((1 + s₁ * s₂) / 2) • g := by
  apply Lp.ext
  have h1 := toL2_coeFn (rawE_memLp hs₁ (Lp.memLp (E_inv_chan s₂ hs₂ g)))
  have h2 := E_inv_chan_coeFn hs₂ g
  filter_upwards [h1, qmp_exp.ae h2, qmp_neg_exp.ae h2, Lp.coeFn_smul ((1 + s₁ * s₂) / 2) g]
    with u hu1 hu2 hu3 hu4
  simp only [Pi.smul_apply, smul_eq_mul] at hu4 ⊢
  rw [hu4]
  change (toL2 (rawE s₁ (E_inv_chan s₂ hs₂ g : ℝ → ℂ)) : ℝ → ℂ) u = _
  rw [hu1]
  unfold rawE
  rw [hu2, hu3]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hlt : -Real.exp u < 0 := neg_lt_zero.mpr hpos
  simp only [rawEInv, if_pos hpos, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
  have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hexp : ((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) = 1 := by
    norm_cast; exact exp_half_mul_sqrt_exp_inv u
  calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) * (g : ℝ → ℂ) u +
         s₁ * (s₂ * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) * (g : ℝ → ℂ) u))
      = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
        (((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ)) *
        (1 + s₁ * s₂) * (g : ℝ → ℂ) u := by ring
    _ = (1 + s₁ * s₂) / 2 * (g : ℝ → ℂ) u := by rw [hsq2, hexp]; ring

lemma E_even_E_inv_even (g : L2R) : E_even (E_inv_even g) = g := by
  have h := E_chan_E_inv_chan (s₁ := 1) (s₂ := 1) (by simp) (by simp) g
  simpa [E_even, E_inv_even] using h

lemma E_odd_E_inv_even (g : L2R) : E_odd (E_inv_even g) = 0 := by
  have h := E_chan_E_inv_chan (s₁ := -1) (s₂ := 1) (by simp) (by simp) g
  simpa [E_odd, E_inv_even] using h

lemma E_even_E_inv_odd (g : L2R) : E_even (E_inv_odd g) = 0 := by
  have h := E_chan_E_inv_chan (s₁ := 1) (s₂ := -1) (by simp) (by simp) g
  simpa [E_even, E_inv_odd] using h

lemma E_odd_E_inv_odd (g : L2R) : E_odd (E_inv_odd g) = g := by
  have h := E_chan_E_inv_chan (s₁ := -1) (s₂ := -1) (by simp) (by simp) g
  simpa [E_odd, E_inv_odd] using h

lemma E_reconstruct (f : L2R) : E_inv_even (E_even f) + E_inv_odd (E_odd f) = f := by
  apply Lp.ext
  have hpos : ∀ᵐ u : ℝ,
      ((E_inv_even (E_even f) + E_inv_odd (E_odd f) : L2R) : ℝ → ℂ) (Real.exp u) = (f : ℝ → ℂ) (Real.exp u) := by
    have h1_ae : (E_inv_even (E_even f) : ℝ → ℂ) =ᵐ[volume] rawEInv 1 (E_even f : ℝ → ℂ) :=
      E_inv_chan_coeFn (sign := 1) (by simp) (E_even f)
    have h2_ae : (E_inv_odd (E_odd f) : ℝ → ℂ) =ᵐ[volume] rawEInv (-1) (E_odd f : ℝ → ℂ) :=
      E_inv_chan_coeFn (sign := -1) (by simp) (E_odd f)
    filter_upwards [qmp_exp.ae (Lp.coeFn_add (E_inv_even (E_even f)) (E_inv_odd (E_odd f))),
      qmp_exp.ae h1_ae, qmp_exp.ae h2_ae, E_even_coeFn f, E_odd_coeFn f] with u hadd h1 h2 h3 h4
    simp only [Pi.add_apply] at hadd
    rw [hadd, h1, h2]
    simp only [rawEInv, if_pos (Real.exp_pos u), Real.log_exp]
    rw [h3, h4]
    unfold rawE
    have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hexp : ((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) = 1 := by
      norm_cast; exact exp_half_mul_sqrt_exp_inv u
    calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
            ((f : ℝ → ℂ) (Real.exp u) + 1 * (f : ℝ → ℂ) (-Real.exp u))) +
         ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
            ((f : ℝ → ℂ) (Real.exp u) + (-1) * (f : ℝ → ℂ) (-Real.exp u)))
        = 2 * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ)) *
          (f : ℝ → ℂ) (Real.exp u) := by ring
      _ = (f : ℝ → ℂ) (Real.exp u) := by rw [hsq2, hexp]; ring
  have hneg : ∀ᵐ u : ℝ,
      ((E_inv_even (E_even f) + E_inv_odd (E_odd f) : L2R) : ℝ → ℂ) (-Real.exp u) = (f : ℝ → ℂ) (-Real.exp u) := by
    have h1_ae : (E_inv_even (E_even f) : ℝ → ℂ) =ᵐ[volume] rawEInv 1 (E_even f : ℝ → ℂ) :=
      E_inv_chan_coeFn (sign := 1) (by simp) (E_even f)
    have h2_ae : (E_inv_odd (E_odd f) : ℝ → ℂ) =ᵐ[volume] rawEInv (-1) (E_odd f : ℝ → ℂ) :=
      E_inv_chan_coeFn (sign := -1) (by simp) (E_odd f)
    filter_upwards [qmp_neg_exp.ae (Lp.coeFn_add (E_inv_even (E_even f)) (E_inv_odd (E_odd f))),
      qmp_neg_exp.ae h1_ae, qmp_neg_exp.ae h2_ae, E_even_coeFn f, E_odd_coeFn f] with u hadd h1 h2 h3 h4
    simp only [Pi.add_apply] at hadd
    rw [hadd, h1, h2]
    have hlt : -Real.exp u < 0 := neg_lt_zero.mpr (Real.exp_pos u)
    simp only [rawEInv, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
    rw [h3, h4]
    unfold rawE
    have hsq2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hexp : ((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) = 1 := by
      norm_cast; exact exp_half_mul_sqrt_exp_inv u
    calc 1 * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
            ((f : ℝ → ℂ) (Real.exp u) + 1 * (f : ℝ → ℂ) (-Real.exp u))) +
         (-1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
            ((f : ℝ → ℂ) (Real.exp u) + (-1) * (f : ℝ → ℂ) (-Real.exp u)))
        = 2 * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.sqrt (Real.exp u) : ℝ)⁻¹ : ℂ)) *
          (f : ℝ → ℂ) (-Real.exp u) := by ring
      _ = (f : ℝ → ℂ) (-Real.exp u) := by rw [hsq2, hexp]; ring
  exact ae_eq_of_exp_ae_eq (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hpos hneg

lemma logKernelEven_memLp {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁) :
    MemLp (logKernelEven K₁) 2 (volume : Measure ℝ) := by
  have h := (rawE_memLp (sign := 1) (by simp) hK.2).const_mul ((Real.sqrt 2 : ℝ) : ℂ)
  refine h.ae_eq (Filter.Eventually.of_forall fun u => ?_)
  unfold rawE logKernelEven
  have hexp : ((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ)⁻¹ = ((Real.exp (-u / 2) : ℝ) : ℂ) := by
    norm_cast
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [div_eq_mul_inv, Complex.ofReal_neg, inv_neg, one_mul]
  calc ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
        (K₁ (Real.exp u) * ((Real.exp u : ℝ) : ℂ)⁻¹ + K₁ (-Real.exp u) * -((Real.exp u : ℝ) : ℂ)⁻¹))
      = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
        (((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ)⁻¹) *
        (K₁ (Real.exp u) - K₁ (-Real.exp u)) := by ring
    _ = ((Real.exp (-u / 2) : ℝ) : ℂ) * (K₁ (Real.exp u) - K₁ (-Real.exp u)) := by
        rw [hsq, hexp, one_mul]

lemma logKernelOdd_memLp {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁) :
    MemLp (logKernelOdd K₁) 2 (volume : Measure ℝ) := by
  have h := (rawE_memLp (sign := -1) (by simp) hK.2).const_mul ((Real.sqrt 2 : ℝ) : ℂ)
  refine h.ae_eq (Filter.Eventually.of_forall fun u => ?_)
  unfold rawE logKernelOdd
  have hexp : ((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ)⁻¹ = ((Real.exp (-u / 2) : ℝ) : ℂ) := by
    norm_cast
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
    norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [div_eq_mul_inv, Complex.ofReal_neg, inv_neg]
  calc ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
        (K₁ (Real.exp u) * ((Real.exp u : ℝ) : ℂ)⁻¹ + (-1) * (K₁ (-Real.exp u) * -((Real.exp u : ℝ) : ℂ)⁻¹)))
      = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
        (((Real.exp (u / 2) : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ)⁻¹) *
        (K₁ (Real.exp u) + K₁ (-Real.exp u)) := by ring
    _ = ((Real.exp (-u / 2) : ℝ) : ℂ) * (K₁ (Real.exp u) + K₁ (-Real.exp u)) := by
        rw [hsq, hexp, one_mul]

/-! Section 3: Fourier / Plancherel bridge lemmas on L2R -/

lemma dense_schwartz_toLp : DenseRange (fun φ : SchwartzMap ℝ ℂ => φ.toLp 2 (volume : Measure ℝ)) := by
  have h := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (by norm_num) (μ := volume)
  have heq : (⇑(SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ))) =
      fun φ : SchwartzMap ℝ ℂ => φ.toLp 2 (volume : Measure ℝ) :=
    funext fun φ => SchwartzMap.toLpCLM_apply
  rwa [heq] at h

lemma eq_of_inner_schwartz_eq {u v : L2R}
    (h : ∀ φ : SchwartzMap ℝ ℂ, ⟪φ.toLp 2 (volume : Measure ℝ), u⟫_ℂ = ⟪φ.toLp 2 (volume : Measure ℝ), v⟫_ℂ) :
    u = v := by
  have heq : (fun g : L2R => ⟪g, u⟫_ℂ) = (fun g : L2R => ⟪g, v⟫_ℂ) :=
    dense_schwartz_toLp.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (funext h)
  have hsub : ⟪u - v, u - v⟫_ℂ = 0 := by
    rw [inner_sub_right, congr_fun heq (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

lemma fourierL2_eq_of_integrable {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hF2 : MemLp (𝓕 f) 2 volume) :
    fourierL2 (toL2 f) = toL2 (𝓕 f) := by
  apply eq_of_inner_schwartz_eq
  intro φ
  have h1 : ⟪φ.toLp 2, fourierL2 (toL2 f)⟫_ℂ = ⟪fourierL2.symm (φ.toLp 2), toL2 f⟫_ℂ := by
    calc ⟪φ.toLp 2, fourierL2 (toL2 f)⟫_ℂ
        = ⟪fourierL2 (fourierL2.symm (φ.toLp 2)), fourierL2 (toL2 f)⟫_ℂ := by
            rw [fourierL2.apply_symm_apply]
      _ = ⟪fourierL2.symm (φ.toLp 2), toL2 f⟫_ℂ := fourierL2.inner_map_map _ _
  rw [h1]
  have hsymm : fourierL2.symm (φ.toLp 2) = (𝓕⁻ φ).toLp 2 := by
    change 𝓕⁻ (φ.toLp 2) = (𝓕⁻ φ).toLp 2
    exact SchwartzMap.toLp_fourierInv_eq φ
  rw [hsymm, L2.inner_def, L2.inner_def]
  have hlhs : ∫ x : ℝ, ⟪((𝓕⁻ φ).toLp 2 : ℝ → ℂ) x, (toL2 f : ℝ → ℂ) x⟫_ℂ =
      ∫ x : ℝ, conj (𝓕⁻ (φ : ℝ → ℂ) x) * f x := by
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume, toL2_coeFn hf2] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply', SchwartzMap.fourierInv_coe]
  have hrhs : ∫ ξ : ℝ, ⟪(φ.toLp 2 : ℝ → ℂ) ξ, (toL2 (𝓕 f) : ℝ → ℂ) ξ⟫_ℂ =
      ∫ ξ : ℝ, conj (φ ξ) * (𝓕 f ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume, toL2_coeFn hF2] with ξ hξ1 hξ2
    rw [hξ1, hξ2, RCLike.inner_apply']
  rw [hlhs, hrhs]
  have hprod : Integrable (Function.uncurry fun x ξ : ℝ =>
      Complex.exp ((-(2 * Real.pi * x * ξ) : ℝ) * Complex.I) * conj (φ ξ) * f x) (volume.prod volume) := by
    have hnorm : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
      hf1.norm.mul_prod φ.integrable.norm
    refine hnorm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc : Continuous (fun p : ℝ × ℝ => Complex.exp ((-(2 * Real.pi * p.1 * p.2) : ℝ) * Complex.I) *
          conj (φ p.2)) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd).neg).mul continuous_const)).mul
          (Complex.continuous_conj.comp (φ.continuous.comp continuous_snd))
      exact hc.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
    · dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj, mul_comm]
  have hswap := MeasureTheory.integral_integral_swap hprod
  have hL : (∫ x : ℝ, conj (𝓕⁻ (φ : ℝ → ℂ) x) * f x) =
      ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp ((-(2 * Real.pi * x * ξ) : ℝ) * Complex.I) * conj (φ ξ) * f x := by
    congr 1; ext x
    have hinv : 𝓕⁻ (φ : ℝ → ℂ) x = ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * x * ξ : ℝ) * Complex.I) * φ ξ := by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      congr 1; ext ξ
      simp only [smul_eq_mul]; congr 2; push_cast; ring
    rw [hinv, ← integral_conj, ← integral_mul_const]
    congr 1; ext ξ
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, map_ofNat]
  have hR : (∫ ξ : ℝ, conj (φ ξ) * 𝓕 f ξ) =
      ∫ ξ : ℝ, ∫ x : ℝ, Complex.exp ((-(2 * Real.pi * x * ξ) : ℝ) * Complex.I) * conj (φ ξ) * f x := by
    congr 1; ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    congr 1; ext x
    simp only [smul_eq_mul]; ring_nf
  rw [hL, hR, hswap]

lemma ae_eq_zero_of_fourierInv_eq_zero {H : ℝ → ℂ} (hH1 : Integrable H volume)
    (hH2 : MemLp H 2 volume)
    (hzero : ∀ v : ℝ, ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * H ξ = 0) :
    H =ᵐ[volume] 0 := by
  have hsymm_zero : fourierL2.symm (toL2 H) = 0 := by
    apply eq_of_inner_schwartz_eq
    intro φ
    rw [inner_zero_right]
    have h1 : ⟪φ.toLp 2, fourierL2.symm (toL2 H)⟫_ℂ = ⟪fourierL2 (φ.toLp 2), toL2 H⟫_ℂ := by
      calc ⟪φ.toLp 2, fourierL2.symm (toL2 H)⟫_ℂ
          = ⟪fourierL2 (φ.toLp 2), fourierL2 (fourierL2.symm (toL2 H))⟫_ℂ :=
              (fourierL2.inner_map_map _ _).symm
        _ = ⟪fourierL2 (φ.toLp 2), toL2 H⟫_ℂ := by rw [fourierL2.apply_symm_apply]
    rw [h1]
    have hf : fourierL2 (φ.toLp 2) = (𝓕 φ).toLp 2 := by
      change 𝓕 (φ.toLp 2) = (𝓕 φ).toLp 2
      exact SchwartzMap.toLp_fourier_eq φ
    rw [hf, L2.inner_def]
    have hlhs : ∫ ξ : ℝ, ⟪((𝓕 φ).toLp 2 : ℝ → ℂ) ξ, (toL2 H : ℝ → ℂ) ξ⟫_ℂ =
        ∫ ξ : ℝ, conj (𝓕 (φ : ℝ → ℂ) ξ) * H ξ := by
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 φ).coeFn_toLp 2 volume, toL2_coeFn hH2] with ξ hξ1 hξ2
      rw [hξ1, hξ2, RCLike.inner_apply', SchwartzMap.fourier_coe]
    rw [hlhs]
    have hprod : Integrable (Function.uncurry fun ξ v : ℝ =>
        Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (φ v) * H ξ) (volume.prod volume) := by
      have hnorm : Integrable (fun p : ℝ × ℝ => ‖H p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hH1.norm.mul_prod φ.integrable.norm
      refine hnorm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
      · have hc : Continuous (fun p : ℝ × ℝ => Complex.exp ((2 * Real.pi * p.2 * p.1 : ℝ) * Complex.I) *
            conj (φ p.2)) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul continuous_fst)).mul continuous_const)).mul
            (Complex.continuous_conj.comp (φ.continuous.comp continuous_snd))
        exact hc.aestronglyMeasurable.mul (hH1.aestronglyMeasurable.comp_fst)
      · dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj, mul_comm]
    have hswap := MeasureTheory.integral_integral_swap hprod
    have hL : (∫ ξ : ℝ, conj (𝓕 (φ : ℝ → ℂ) ξ) * H ξ) =
        ∫ ξ : ℝ, ∫ v : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (φ v) * H ξ := by
      congr 1; ext ξ
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj, ← integral_mul_const]
      congr 1; ext v
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hL, hswap]
    have hinner : ∀ v : ℝ, (∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (φ v) * H ξ) = 0 := by
      intro v
      have : (fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (φ v) * H ξ) =
          fun ξ : ℝ => conj (φ v) * (Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * H ξ) := by
        ext ξ; ring
      rw [this, integral_const_mul, hzero v, mul_zero]
    simp_rw [hinner]
    simp
  have hzeroL2 : toL2 H = 0 := by
    have := congr_arg fourierL2 hsymm_zero
    simpa using this
  have hcoe0 : (toL2 H : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hzeroL2]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  filter_upwards [toL2_coeFn hH2, hcoe0] with ξ h1 h2
  exact h1.symm.trans h2

noncomputable def phi0 (w : ℝ) : ℂ :=
  if w ≤ 0 then ((Real.exp (w / 2) : ℝ) : ℂ) else 0

lemma phi0_integrable : Integrable phi0 volume := by
  have h1 : IntegrableOn (fun w : ℝ => Complex.exp (((1 / 2 : ℂ)) * (w : ℂ))) (Set.Iic 0) volume := by
    exact integrableOn_exp_mul_complex_Iic (by simp) 0
  have h2 : Integrable ((Set.Iic (0 : ℝ)).indicator (fun w : ℝ => Complex.exp ((1 / 2 : ℂ) * (w : ℂ)))) volume :=
    (integrable_indicator_iff measurableSet_Iic).mpr h1
  refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ≤ 0
  · have hmem : w ∈ Set.Iic (0 : ℝ) := hw
    rw [Set.indicator_of_mem hmem]
    simp only [phi0, if_pos hw, ← Complex.ofReal_exp]
    congr 1; push_cast; ring
  · have hmem : w ∉ Set.Iic (0 : ℝ) := hw
    rw [Set.indicator_of_notMem hmem]
    simp [phi0, hw]

lemma phi0_memLp : MemLp phi0 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm]
  · have h1 : IntegrableOn (fun w : ℝ => Real.exp (1 * w)) (Set.Iic 0) volume :=
      integrableOn_exp_mul_Iic (by norm_num) 0
    have h2 : Integrable ((Set.Iic (0 : ℝ)).indicator (fun w : ℝ => Real.exp (1 * w))) volume :=
      (integrable_indicator_iff measurableSet_Iic).mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ≤ 0
    · have hmem : w ∈ Set.Iic (0 : ℝ) := hw
      rw [Set.indicator_of_mem hmem]
      simp only [phi0, if_pos hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul]
      congr 1; ring
    · have hmem : w ∉ Set.Iic (0 : ℝ) := hw
      rw [Set.indicator_of_notMem hmem]
      simp [phi0, hw]
  · exact phi0_integrable.aestronglyMeasurable

lemma fourier_phi0_shift (v ξ : ℝ) :
    𝓕 (fun u : ℝ => phi0 (u - v)) ξ =
      Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => Complex.exp ((-(2 * Real.pi * (u + v) * ξ) : ℝ) * Complex.I) • phi0 u) v
  have heq : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) • phi0 (u - v)) =
      fun u : ℝ => Complex.exp ((-(2 * Real.pi * ((u - v) + v) * ξ) : ℝ) * Complex.I) • phi0 (u - v) := by
    ext u; congr 3; ring
  rw [heq, hshift]
  have hfact : ∀ w : ℝ,
      Complex.exp ((-(2 * Real.pi * (w + v) * ξ) : ℝ) * Complex.I) • phi0 w =
      Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) *
        (Set.Iic (0 : ℝ)).indicator (fun w : ℝ => Complex.exp (conj (weight ξ) * (w : ℂ))) w := by
    intro w
    by_cases hw : w ≤ 0
    · have hmem : w ∈ Set.Iic (0 : ℝ) := hw
      rw [Set.indicator_of_mem hmem]
      simp only [phi0, if_pos hw, smul_eq_mul]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [weight, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    · have hmem : w ∉ Set.Iic (0 : ℝ) := hw
      rw [Set.indicator_of_notMem hmem]
      simp [phi0, hw]
  simp_rw [hfact]
  rw [integral_const_mul, integral_indicator measurableSet_Iic]
  have hre : 0 < (conj (weight ξ)).re := by
    simp [weight]
  rw [integral_exp_mul_complex_Iic hre 0]
  simp [div_eq_mul_inv]

lemma fourierL2_phi0_shift (v : ℝ) :
    fourierL2 (toL2 (fun u : ℝ => phi0 (u - v))) =
      toL2 (fun ξ : ℝ => Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ)) := by
  have hint : Integrable (fun u : ℝ => phi0 (u - v)) volume := phi0_integrable.comp_sub_right v
  have h2 : MemLp (fun u : ℝ => phi0 (u - v)) 2 volume :=
    phi0_memLp.comp_measurePreserving (measurePreserving_sub_right volume v)
  have hF2 : MemLp (fun ξ : ℝ => Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ)) 2 volume := by
    have hcont : Continuous (fun ξ : ℝ =>
        Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id).neg).mul continuous_const)).div
        (Complex.continuous_conj.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        (fun ξ => (map_ne_zero (starRingEnd ℂ)).mpr (weight_ne_zero ξ))
    refine inv_weight_memLp_two.norm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, one_div, Complex.norm_conj, norm_inv]
  have hF_eq : 𝓕 (fun u : ℝ => phi0 (u - v)) =
      fun ξ : ℝ => Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ) :=
    funext (fourier_phi0_shift v)
  rw [← hF_eq] at hF2 ⊢
  exact fourierL2_eq_of_integrable hint h2 hF2

lemma plancherel_phi0 (g : L2R) (v : ℝ) :
    (∫ u : ℝ, phi0 (u - v) * (g : ℝ → ℂ) u) =
      ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
        (weight ξ)⁻¹ * (fourierL2 g : ℝ → ℂ) ξ := by
  have hα : MemLp (fun u : ℝ => phi0 (u - v)) 2 volume :=
    phi0_memLp.comp_measurePreserving (measurePreserving_sub_right volume v)
  have hinner := fourierL2.inner_map_map (toL2 (fun u : ℝ => phi0 (u - v))) g
  rw [fourierL2_phi0_shift v, L2.inner_def, L2.inner_def] at hinner
  have hF2 : MemLp (fun ξ : ℝ => Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ)) 2 volume := by
    have hcont : Continuous (fun ξ : ℝ =>
        Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) / conj (weight ξ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id).neg).mul continuous_const)).div
        (Complex.continuous_conj.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
        (fun ξ => (map_ne_zero (starRingEnd ℂ)).mpr (weight_ne_zero ξ))
    refine inv_weight_memLp_two.norm.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, one_div, Complex.norm_conj, norm_inv]
  have hL : (∫ u : ℝ, ⟪(toL2 (fun u : ℝ => phi0 (u - v)) : ℝ → ℂ) u, (g : ℝ → ℂ) u⟫_ℂ) =
      ∫ u : ℝ, phi0 (u - v) * (g : ℝ → ℂ) u := by
    refine integral_congr_ae ?_
    filter_upwards [toL2_coeFn hα] with u hu
    rw [hu, RCLike.inner_apply']
    have hreal : conj (phi0 (u - v)) = phi0 (u - v) := by
      unfold phi0
      split_ifs
      · exact Complex.conj_ofReal _
      · exact map_zero _
    rw [hreal]
  have hR : (∫ ξ : ℝ, ⟪(toL2 (fun ξ : ℝ => Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) /
        conj (weight ξ)) : ℝ → ℂ) ξ, (fourierL2 g : ℝ → ℂ) ξ⟫_ℂ) =
      ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
        (weight ξ)⁻¹ * (fourierL2 g : ℝ → ℂ) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [toL2_coeFn hF2] with ξ hξ
    rw [hξ, RCLike.inner_apply', map_div₀, ← Complex.exp_conj, starRingEnd_self_apply]
    have hexp : conj (((-(2 * Real.pi * v * ξ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hexp, div_eq_mul_inv]
  rw [← hL, ← hR, hinner]

lemma fourierL2_translate_conj (ψ : L2R) (v : ℝ) :
    (fourierL2 (toL2 (fun u : ℝ => conj ((ψ : ℝ → ℂ) (u + v)))) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
        conj ((fourierL2 ψ : ℝ → ℂ) (-ξ)) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) v
  let lhsMap : L2R → L2R := fun f => fourierL2 (toL2 (fun u : ℝ => conj ((f : ℝ → ℂ) (u + v))))
  let rhsMap : L2R → L2R := fun f => toL2 (fun ξ : ℝ =>
    Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj ((fourierL2 f : ℝ → ℂ) (-ξ)))
  have hmemL : ∀ f : L2R, MemLp (fun u : ℝ => conj ((f : ℝ → ℂ) (u + v))) 2 volume := fun f =>
    memLp_conj ((Lp.memLp f).comp_measurePreserving hmp)
  have hmemR : ∀ f : L2R, MemLp (fun ξ : ℝ =>
      Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj ((fourierL2 f : ℝ → ℂ) (-ξ))) 2 volume := by
    intro f
    have h1 : MemLp (fun ξ : ℝ => conj ((fourierL2 f : ℝ → ℂ) (-ξ))) 2 volume :=
      memLp_conj (memLp_comp_neg (Lp.memLp (fourierL2 f)))
    refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.mul
        h1.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcontL : Continuous lhsMap := by
    have hiso : Isometry lhsMap := by
      refine Isometry.of_dist_eq fun f g => ?_
      simp only [lhsMap, fourierL2.isometry.dist_eq, dist_eq_norm]
      have hsub : toL2 (fun u : ℝ => conj ((f : ℝ → ℂ) (u + v))) -
          toL2 (fun u : ℝ => conj ((g : ℝ → ℂ) (u + v))) =
          toL2 (fun u : ℝ => conj (((f - g : L2R) : ℝ → ℂ) (u + v))) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (toL2 (fun u : ℝ => conj ((f : ℝ → ℂ) (u + v))))
            (toL2 (fun u : ℝ => conj ((g : ℝ → ℂ) (u + v)))),
          toL2_coeFn (hmemL f), toL2_coeFn (hmemL g),
          toL2_coeFn (hmemL (f - g)), hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub f g)]
          with u h1 h2 h3 h4 h5
        simp only [Pi.sub_apply] at h1 h5 ⊢
        rw [h1, h2, h3, h4, h5, map_sub]
      rw [hsub, toL2_eq_of_memLp (hmemL (f - g)), Lp.norm_toLp, Lp.norm_def]
      have heq : eLpNorm (fun u : ℝ => conj (((f - g : L2R) : ℝ → ℂ) (u + v))) 2 volume =
          eLpNorm ((f - g : L2R) : ℝ → ℂ) 2 volume := by
        have hconj : eLpNorm (fun u : ℝ => conj (((f - g : L2R) : ℝ → ℂ) (u + v))) 2 volume =
            eLpNorm (fun u : ℝ => ((f - g : L2R) : ℝ → ℂ) (u + v)) 2 volume :=
          eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun u => Complex.norm_conj _)
        rw [hconj]
        exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp
      rw [heq]
    exact hiso.continuous
  have hcontR : Continuous rhsMap := by
    have hiso : Isometry rhsMap := by
      refine Isometry.of_dist_eq fun f g => ?_
      simp only [rhsMap, dist_eq_norm]
      have hsub : rhsMap f - rhsMap g = rhsMap (f - g) := by
        apply Lp.ext
        have hFsub : ((fourierL2 (f - g) : L2R) : ℝ → ℂ) =ᵐ[volume]
            (fourierL2 f : ℝ → ℂ) - (fourierL2 g : ℝ → ℂ) := by
          rw [map_sub]; exact Lp.coeFn_sub (fourierL2 f) (fourierL2 g)
        filter_upwards [Lp.coeFn_sub (rhsMap f) (rhsMap g), toL2_coeFn (hmemR f), toL2_coeFn (hmemR g),
          toL2_coeFn (hmemR (f - g)),
          (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hFsub]
          with ξ h1 h2 h3 h4 h5
        simp only [Pi.sub_apply] at h1 h5 ⊢
        rw [h1, h2, h3, h4, h5, map_sub, mul_sub]
      rw [hsub]
      change ‖toL2 (fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
        conj ((fourierL2 (f - g) : ℝ → ℂ) (-ξ)))‖ = ‖f - g‖
      rw [toL2_eq_of_memLp (hmemR (f - g)), Lp.norm_toLp, ← fourierL2.norm_map (f - g), Lp.norm_def]
      have hnorm : eLpNorm (fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
          conj ((fourierL2 (f - g) : ℝ → ℂ) (-ξ))) 2 volume =
          eLpNorm (fun ξ : ℝ => (fourierL2 (f - g) : ℝ → ℂ) (-ξ)) 2 volume := by
        refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      have hcomp : eLpNorm (fun ξ : ℝ => (fourierL2 (f - g) : ℝ → ℂ) (-ξ)) 2 volume =
          eLpNorm ((fourierL2 (f - g) : L2R) : ℝ → ℂ) 2 volume :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
          (Measure.measurePreserving_neg (volume : Measure ℝ))
      rw [hnorm, hcomp]
    exact hiso.continuous
  have hEq : lhsMap = rhsMap := by
    refine dense_schwartz_toLp.equalizer hcontL hcontR (funext fun φ => ?_)
    have hL1 : toL2 (fun u : ℝ => conj ((φ.toLp 2 (volume : Measure ℝ) : ℝ → ℂ) (u + v))) =
        toL2 (fun u : ℝ => conj (φ (u + v))) := by
      refine toL2_congr (hmemL (φ.toLp 2 volume)) ?_
      filter_upwards [hmp.quasiMeasurePreserving.ae (φ.coeFn_toLp 2 volume)] with u hu
      rw [hu]
    have hR1 : toL2 (fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
          conj ((fourierL2 (φ.toLp 2 volume) : ℝ → ℂ) (-ξ))) =
        toL2 (fun ξ : ℝ =>
          Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (𝓕 (φ : ℝ → ℂ) (-ξ))) := by
      refine toL2_congr (hmemR (φ.toLp 2 volume)) ?_
      have hff : ((fourierL2 (φ.toLp 2 volume) : L2R) : ℝ → ℂ) =ᵐ[volume] ⇑(𝓕 φ : SchwartzMap ℝ ℂ) := by
        rw [fourierL2_schwartz φ]; exact (𝓕 φ).coeFn_toLp 2 volume
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hff]
        with ξ hξ
      rw [hξ, SchwartzMap.fourier_coe]
    dsimp only [Function.comp_apply, lhsMap, rhsMap]
    rw [hL1, hR1]
    have hF_calc : 𝓕 (fun u : ℝ => conj (φ (u + v))) =
        fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) * conj (𝓕 (φ : ℝ → ℂ) (-ξ)) := by
      ext ξ
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun w : ℝ => Complex.exp ((-(2 * Real.pi * (w - v) * ξ) : ℝ) * Complex.I) • conj (φ w)) v
      have heq : (fun u : ℝ => Complex.exp (((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I) • conj (φ (u + v))) =
          fun u : ℝ => Complex.exp ((-(2 * Real.pi * ((u + v) - v) * ξ) : ℝ) * Complex.I) • conj (φ (u + v)) := by
        ext u; congr 3; ring
      rw [heq, hshift, ← integral_conj, ← integral_const_mul]
      congr 1; ext w
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp [Complex.conj_ofReal, map_ofNat]; ring
    have hint : Integrable (fun u : ℝ => conj (φ (u + v))) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (φ.integrable.comp_add_right v)
    have h2 : MemLp (fun u : ℝ => conj (φ (u + v))) 2 volume :=
      memLp_conj ((φ.memLp 2 volume).comp_measurePreserving hmp)
    have hF2 : MemLp (𝓕 (fun u : ℝ => conj (φ (u + v)))) 2 volume := by
      rw [hF_calc]
      have h1 : MemLp (fun ξ : ℝ => conj (𝓕 (φ : ℝ → ℂ) (-ξ))) 2 volume := by
        have hFφ : MemLp (𝓕 (φ : ℝ → ℂ)) 2 volume := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).memLp 2 volume
        exact memLp_conj (memLp_comp_neg hFφ)
      refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.mul
          h1.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hF_calc]
    exact fourierL2_eq_of_integrable hint h2 hF2
  have hψ := congr_fun hEq ψ
  change (lhsMap ψ : ℝ → ℂ) =ᵐ[volume] _
  rw [hψ]
  exact toL2_coeFn (hmemR ψ)

lemma plancherel_psi_shift (ψ h : L2R) (v : ℝ) :
    (∫ u : ℝ, (ψ : ℝ → ℂ) (u + v) * (h : ℝ → ℂ) u) =
      ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
        (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 h : ℝ → ℂ) (-ξ) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) v
  have hβ : MemLp (fun u : ℝ => conj ((ψ : ℝ → ℂ) (u + v))) 2 volume :=
    memLp_conj ((Lp.memLp ψ).comp_measurePreserving hmp)
  have hinner := fourierL2.inner_map_map (toL2 (fun u : ℝ => conj ((ψ : ℝ → ℂ) (u + v)))) h
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : (∫ u : ℝ, ⟪(toL2 (fun u : ℝ => conj ((ψ : ℝ → ℂ) (u + v))) : ℝ → ℂ) u, (h : ℝ → ℂ) u⟫_ℂ) =
      ∫ u : ℝ, (ψ : ℝ → ℂ) (u + v) * (h : ℝ → ℂ) u := by
    refine integral_congr_ae ?_
    filter_upwards [toL2_coeFn hβ] with u hu
    rw [hu, RCLike.inner_apply', starRingEnd_self_apply]
  have hR : (∫ ξ : ℝ, ⟪(fourierL2 (toL2 (fun u : ℝ => conj ((ψ : ℝ → ℂ) (u + v)))) : ℝ → ℂ) ξ,
        (fourierL2 h : ℝ → ℂ) ξ⟫_ℂ) =
      ∫ ξ : ℝ, Complex.exp ((-(2 * Real.pi * v * ξ) : ℝ) * Complex.I) *
        (fourierL2 ψ : ℝ → ℂ) (-ξ) * (fourierL2 h : ℝ → ℂ) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [fourierL2_translate_conj ψ v] with ξ hξ
    rw [hξ, RCLike.inner_apply', map_mul, ← Complex.exp_conj, starRingEnd_self_apply]
    have hexp : conj (((2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * v * ξ) : ℝ) : ℂ) * Complex.I := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hexp]
  rw [← hL, ← hinner, hR]
  rw [← integral_neg_eq_self (fun ξ : ℝ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
      (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 h : ℝ → ℂ) (-ξ))]
  congr 1; ext ξ
  simp only [neg_neg]; congr 3; ring

/-! Section 4: Equivalence of HasWatsonKernel and Mellin-Fourier multipliers -/

lemma qmp_mul_right {y : ℝ} (hy : y ≠ 0) :
    Measure.QuasiMeasurePreserving (fun x : ℝ => x * y) (volume : Measure ℝ) volume := by
  refine ⟨measurable_mul_const y, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_mul_const y) hs, Real.volume_preimage_mul_right hy, h0, mul_zero]

lemma hasWatsonKernel_iff_log_channels {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁)
    (T : L2R →L[ℂ] L2R) :
    HasWatsonKernel K₁ T ↔
      (∀ (f : L2R) (v : ℝ),
        (∫ u : ℝ, phi0 (u - v) * (E_even (T f) : ℝ → ℂ) u) =
          ∫ u : ℝ, (toL2 (logKernelEven K₁) : ℝ → ℂ) (u + v) * (E_even f : ℝ → ℂ) u) ∧
      (∀ (f : L2R) (v : ℝ),
        (∫ u : ℝ, phi0 (u - v) * (E_odd (T f) : ℝ → ℂ) u) =
          ∫ u : ℝ, (toL2 (logKernelOdd K₁) : ℝ → ℂ) (u + v) * (E_odd f : ℝ → ℂ) u) := by
  have hL_even : ∀ (g : L2R) (v : ℝ),
      (∫ t in (0 : ℝ)..(Real.exp v), (g : ℝ → ℂ) t) - (∫ t in (0 : ℝ)..(-Real.exp v), (g : ℝ → ℂ) t) =
        ((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) *
          ∫ u : ℝ, phi0 (u - v) * (E_even g : ℝ → ℂ) u := by
    intro g v
    have hpos : 0 ≤ Real.exp v := (Real.exp_pos v).le
    rw [intervalIntegral.integral_of_le hpos,
        intervalIntegral.integral_symm, sub_neg_eq_add,
        intervalIntegral.integral_of_le (neg_nonpos.mpr hpos)]
    have hneg_int : ∫ t in Set.Ioc (-Real.exp v) 0, (g : ℝ → ℂ) t =
        ∫ t in Set.Ioc (0 : ℝ) (Real.exp v), (g : ℝ → ℂ) (-t) := by
      have h1 : ∫ t in Set.Ioc (-Real.exp v) 0, (g : ℝ → ℂ) t =
          ∫ t in (-Real.exp v)..(-0), (g : ℝ → ℂ) t := by
        simp [intervalIntegral.integral_of_le (neg_nonpos.mpr hpos)]
      rw [h1, ← intervalIntegral.integral_comp_neg]
      simp [intervalIntegral.integral_of_le hpos]
    rw [hneg_int]
    have hg1 : IntegrableOn (g : ℝ → ℂ) (Set.Ioc 0 (Real.exp v)) volume :=
      integrableOn_of_memLp_two (Lp.memLp g) (by simp)
    have hg2 : IntegrableOn (fun t => (g : ℝ → ℂ) (-t)) (Set.Ioc 0 (Real.exp v)) volume :=
      integrableOn_of_memLp_two (memLp_comp_neg (Lp.memLp g)) (by simp)
    rw [← integral_add hg1 hg2, integral_Ioc_zero_exp]
    rw [← integral_indicator measurableSet_Iic, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [E_even_coeFn g] with u hu
    rw [hu]
    by_cases huv : u ≤ v
    · have hmem : u ∈ Set.Iic v := huv
      have hsub : u - v ≤ 0 := sub_nonpos.mpr huv
      rw [Set.indicator_of_mem hmem]
      simp only [phi0, if_pos hsub, rawE, one_mul]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hexp : ((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp ((u - v) / 2) : ℝ) : ℂ) *
          ((Real.exp (u / 2) : ℝ) : ℂ) = ((Real.exp u : ℝ) : ℂ) := by
        norm_cast; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [Complex.ofReal_mul]
      calc ((Real.exp u : ℝ) : ℂ) * ((g : ℝ → ℂ) (Real.exp u) + (g : ℝ → ℂ) (-Real.exp u))
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp ((u - v) / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) *
            ((g : ℝ → ℂ) (Real.exp u) + (g : ℝ → ℂ) (-Real.exp u)) := by rw [hsq, hexp, one_mul]
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.exp (v / 2) : ℝ) : ℂ) *
            (((Real.exp ((u - v) / 2) : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
              ((g : ℝ → ℂ) (Real.exp u) + (g : ℝ → ℂ) (-Real.exp u)))) := by ring
    · have hmem : u ∉ Set.Iic v := huv
      have hsub : ¬ u - v ≤ 0 := fun h => huv (sub_nonpos.mp h)
      rw [Set.indicator_of_notMem hmem]
      simp [phi0, hsub]
  have hL_odd : ∀ (g : L2R) (v : ℝ),
      (∫ t in (0 : ℝ)..(Real.exp v), (g : ℝ → ℂ) t) + (∫ t in (0 : ℝ)..(-Real.exp v), (g : ℝ → ℂ) t) =
        ((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) *
          ∫ u : ℝ, phi0 (u - v) * (E_odd g : ℝ → ℂ) u := by
    intro g v
    have hpos : 0 ≤ Real.exp v := (Real.exp_pos v).le
    rw [intervalIntegral.integral_of_le hpos,
        intervalIntegral.integral_symm, ← sub_eq_add_neg,
        intervalIntegral.integral_of_le (neg_nonpos.mpr hpos)]
    have hneg_int : ∫ t in Set.Ioc (-Real.exp v) 0, (g : ℝ → ℂ) t =
        ∫ t in Set.Ioc (0 : ℝ) (Real.exp v), (g : ℝ → ℂ) (-t) := by
      have h1 : ∫ t in Set.Ioc (-Real.exp v) 0, (g : ℝ → ℂ) t =
          ∫ t in (-Real.exp v)..(-0), (g : ℝ → ℂ) t := by
        simp [intervalIntegral.integral_of_le (neg_nonpos.mpr hpos)]
      rw [h1, ← intervalIntegral.integral_comp_neg]
      simp [intervalIntegral.integral_of_le hpos]
    rw [hneg_int]
    have hg1 : IntegrableOn (g : ℝ → ℂ) (Set.Ioc 0 (Real.exp v)) volume :=
      integrableOn_of_memLp_two (Lp.memLp g) (by simp)
    have hg2 : IntegrableOn (fun t => (g : ℝ → ℂ) (-t)) (Set.Ioc 0 (Real.exp v)) volume :=
      integrableOn_of_memLp_two (memLp_comp_neg (Lp.memLp g)) (by simp)
    rw [← integral_sub hg1 hg2, integral_Ioc_zero_exp]
    rw [← integral_indicator measurableSet_Iic, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [E_odd_coeFn g] with u hu
    rw [hu]
    by_cases huv : u ≤ v
    · have hmem : u ∈ Set.Iic v := huv
      have hsub : u - v ≤ 0 := sub_nonpos.mpr huv
      rw [Set.indicator_of_mem hmem]
      simp only [phi0, if_pos hsub, rawE]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hexp : ((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp ((u - v) / 2) : ℝ) : ℂ) *
          ((Real.exp (u / 2) : ℝ) : ℂ) = ((Real.exp u : ℝ) : ℂ) := by
        norm_cast; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [Complex.ofReal_mul]
      calc ((Real.exp u : ℝ) : ℂ) * ((g : ℝ → ℂ) (Real.exp u) - (g : ℝ → ℂ) (-Real.exp u))
          = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
            (((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp ((u - v) / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) *
            ((g : ℝ → ℂ) (Real.exp u) + (-1) * (g : ℝ → ℂ) (-Real.exp u)) := by rw [hsq, hexp]; ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.exp (v / 2) : ℝ) : ℂ) *
            (((Real.exp ((u - v) / 2) : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
              ((g : ℝ → ℂ) (Real.exp u) + (-1) * (g : ℝ → ℂ) (-Real.exp u)))) := by ring
    · have hmem : u ∉ Set.Iic v := huv
      have hsub : ¬ u - v ≤ 0 := fun h => huv (sub_nonpos.mp h)
      rw [Set.indicator_of_notMem hmem]
      simp [phi0, hsub]
  have hK_mul_memLp : ∀ (y : ℝ), MemLp (fun x : ℝ => K₁ (x * y) / (x : ℂ)) 2 volume := by
    intro y
    by_cases hy : y = 0
    · simp only [hy, mul_zero, hK.1, zero_div]
      exact MemLp.zero
    · have hbase : MemLp (fun x : ℝ => K₁ (x * y) / ((x * y : ℝ) : ℂ)) 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm]
        · have hint : Integrable (fun x : ℝ => ‖K₁ x / (x : ℂ)‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm hK.2.aestronglyMeasurable).mp hK.2
          simpa using hint.comp_mul_right' hy
        · exact hK.2.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_mul_right hy)
      have hmul := hbase.const_mul (y : ℂ)
      refine hmul.ae_eq (Filter.Eventually.of_forall fun x => ?_)
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
      push_cast
      field_simp [hyc]
  have hK_mul_int : ∀ (f : L2R) (y : ℝ), Integrable (fun x : ℝ => (K₁ (x * y) / (x : ℂ)) * (f : ℝ → ℂ) x) volume :=
    fun f y => (hK_mul_memLp y).integrable_mul (Lp.memLp f)
  have hR_even : ∀ (f : L2R) (v : ℝ),
      (∫ x : ℝ, (K₁ (x * Real.exp v) / (x : ℂ)) * (f : ℝ → ℂ) x) -
      (∫ x : ℝ, (K₁ (x * (-Real.exp v)) / (x : ℂ)) * (f : ℝ → ℂ) x) =
        ((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) *
          ∫ u : ℝ, (toL2 (logKernelEven K₁) : ℝ → ℂ) (u + v) * (E_even f : ℝ → ℂ) u := by
    intro f v
    rw [← integral_sub (hK_mul_int f (Real.exp v)) (hK_mul_int f (-Real.exp v))]
    have hsub_int : Integrable (fun a : ℝ => (K₁ (a * Real.exp v) / (a : ℂ)) * (f : ℝ → ℂ) a -
        (K₁ (a * (-Real.exp v)) / (a : ℂ)) * (f : ℝ → ℂ) a) volume :=
      (hK_mul_int f (Real.exp v)).sub (hK_mul_int f (-Real.exp v))
    rw [integral_univ_eq_exp hsub_int]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hmp := measurePreserving_add_right (volume : Measure ℝ) v
    filter_upwards [hmp.quasiMeasurePreserving.ae (toL2_coeFn (logKernelEven_memLp hK)), E_even_coeFn f]
      with u hψ hf
    rw [hψ, hf]
    unfold logKernelEven rawE
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
      norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp_mul : Real.exp u * Real.exp v = Real.exp (u + v) := (Real.exp_add u v).symm
    have hexp_neg : (-Real.exp u) * (-Real.exp v) = Real.exp (u + v) := by
      rw [neg_mul_neg, hexp_mul]
    have hexp_m1 : Real.exp u * (-Real.exp v) = -Real.exp (u + v) := by
      rw [mul_neg, hexp_mul]
    have hexp_m2 : (-Real.exp u) * Real.exp v = -Real.exp (u + v) := by
      rw [neg_mul, hexp_mul]
    have hexp_u_ne : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    have hexp_comb : ((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(u + v) / 2) : ℝ) : ℂ) *
        ((Real.exp (u / 2) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero; ring
    simp only [hexp_mul, hexp_neg, hexp_m1, hexp_m2, Complex.ofReal_neg, one_mul]
    rw [Complex.ofReal_mul]
    calc ((Real.exp u : ℝ) : ℂ) *
          ((K₁ (Real.exp (u + v)) / ((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u) -
            K₁ (-Real.exp (u + v)) / ((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)) +
           (K₁ (-Real.exp (u + v)) / -((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (-Real.exp u) -
            K₁ (Real.exp (u + v)) / -((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (-Real.exp u)))
        = (K₁ (Real.exp (u + v)) - K₁ (-Real.exp (u + v))) *
          ((f : ℝ → ℂ) (Real.exp u) + (f : ℝ → ℂ) (-Real.exp u)) := by
            field_simp [hexp_u_ne]; ring
      _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(u + v) / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) *
          (K₁ (Real.exp (u + v)) - K₁ (-Real.exp (u + v))) *
          ((f : ℝ → ℂ) (Real.exp u) + (f : ℝ → ℂ) (-Real.exp u)) := by rw [hsq, hexp_comb, one_mul, one_mul]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.exp (v / 2) : ℝ) : ℂ) *
          (((Real.exp (-(u + v) / 2) : ℝ) : ℂ) * (K₁ (Real.exp (u + v)) - K₁ (-Real.exp (u + v))) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
              ((f : ℝ → ℂ) (Real.exp u) + (f : ℝ → ℂ) (-Real.exp u)))) := by ring
  have hR_odd : ∀ (f : L2R) (v : ℝ),
      (∫ x : ℝ, (K₁ (x * Real.exp v) / (x : ℂ)) * (f : ℝ → ℂ) x) +
      (∫ x : ℝ, (K₁ (x * (-Real.exp v)) / (x : ℂ)) * (f : ℝ → ℂ) x) =
        ((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) *
          ∫ u : ℝ, (toL2 (logKernelOdd K₁) : ℝ → ℂ) (u + v) * (E_odd f : ℝ → ℂ) u := by
    intro f v
    rw [← integral_add (hK_mul_int f (Real.exp v)) (hK_mul_int f (-Real.exp v))]
    have hadd_int : Integrable (fun a : ℝ => (K₁ (a * Real.exp v) / (a : ℂ)) * (f : ℝ → ℂ) a +
        (K₁ (a * (-Real.exp v)) / (a : ℂ)) * (f : ℝ → ℂ) a) volume :=
      (hK_mul_int f (Real.exp v)).add (hK_mul_int f (-Real.exp v))
    rw [integral_univ_eq_exp hadd_int]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hmp := measurePreserving_add_right (volume : Measure ℝ) v
    filter_upwards [hmp.quasiMeasurePreserving.ae (toL2_coeFn (logKernelOdd_memLp hK)), E_odd_coeFn f]
      with u hψ hf
    rw [hψ, hf]
    unfold logKernelOdd rawE
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
      norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hexp_mul : Real.exp u * Real.exp v = Real.exp (u + v) := (Real.exp_add u v).symm
    have hexp_neg : (-Real.exp u) * (-Real.exp v) = Real.exp (u + v) := by
      rw [neg_mul_neg, hexp_mul]
    have hexp_m1 : Real.exp u * (-Real.exp v) = -Real.exp (u + v) := by
      rw [mul_neg, hexp_mul]
    have hexp_m2 : (-Real.exp u) * Real.exp v = -Real.exp (u + v) := by
      rw [neg_mul, hexp_mul]
    have hexp_u_ne : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    have hexp_comb : ((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(u + v) / 2) : ℝ) : ℂ) *
        ((Real.exp (u / 2) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero; ring
    simp only [hexp_mul, hexp_neg, hexp_m1, hexp_m2, Complex.ofReal_neg]
    rw [Complex.ofReal_mul]
    calc ((Real.exp u : ℝ) : ℂ) *
          ((K₁ (Real.exp (u + v)) / ((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u) +
            K₁ (-Real.exp (u + v)) / ((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (Real.exp u)) +
           (K₁ (-Real.exp (u + v)) / -((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (-Real.exp u) +
            K₁ (Real.exp (u + v)) / -((Real.exp u : ℝ) : ℂ) * (f : ℝ → ℂ) (-Real.exp u)))
        = (K₁ (Real.exp (u + v)) + K₁ (-Real.exp (u + v))) *
          ((f : ℝ → ℂ) (Real.exp u) + (-1) * (f : ℝ → ℂ) (-Real.exp u)) := by
            field_simp [hexp_u_ne]; ring
      _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(u + v) / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) *
          (K₁ (Real.exp (u + v)) + K₁ (-Real.exp (u + v))) *
          ((f : ℝ → ℂ) (Real.exp u) + (-1) * (f : ℝ → ℂ) (-Real.exp u)) := by rw [hsq, hexp_comb, one_mul, one_mul]
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.exp (v / 2) : ℝ) : ℂ) *
          (((Real.exp (-(u + v) / 2) : ℝ) : ℂ) * (K₁ (Real.exp (u + v)) + K₁ (-Real.exp (u + v))) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) *
              ((f : ℝ → ℂ) (Real.exp u) + (-1) * (f : ℝ → ℂ) (-Real.exp u)))) := by ring
  have hc_ne : ∀ v : ℝ, ((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) ≠ 0 := by
    intro v; exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _)).ne'
  constructor
  · intro hW
    constructor
    · intro f v
      have h1 := hW f (Real.exp v)
      have h2 := hW f (-Real.exp v)
      have hsub := congr_arg₂ (· - ·) h1 h2
      rw [hL_even (T f) v, hR_even f v] at hsub
      exact mul_left_cancel₀ (hc_ne v) hsub
    · intro f v
      have h1 := hW f (Real.exp v)
      have h2 := hW f (-Real.exp v)
      have hadd := congr_arg₂ (· + ·) h1 h2
      rw [hL_odd (T f) v, hR_odd f v] at hadd
      exact mul_left_cancel₀ (hc_ne v) hadd
  · rintro ⟨heven, hodd⟩ f y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hypos : 0 < -y := neg_pos.mpr hy
      set v := Real.log (-y)
      have hv : -Real.exp v = y := by rw [Real.exp_log hypos, neg_neg]
      have hsub := congr_arg (((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) * ·) (heven f v)
      have hadd := congr_arg (((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) * ·) (hodd f v)
      rw [← hL_even (T f) v, ← hR_even f v] at hsub
      rw [← hL_odd (T f) v, ← hR_odd f v] at hadd
      rw [← hv]
      linear_combination (hadd - hsub) / 2
    · simp [hK.1]
    · set v := Real.log y
      have hv : Real.exp v = y := Real.exp_log hy
      have hsub := congr_arg (((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) * ·) (heven f v)
      have hadd := congr_arg (((Real.sqrt 2 * Real.exp (v / 2) : ℝ) : ℂ) * ·) (hodd f v)
      rw [← hL_even (T f) v, ← hR_even f v] at hsub
      rw [← hL_odd (T f) v, ← hR_odd f v] at hadd
      rw [← hv]
      linear_combination (hadd + hsub) / 2

lemma memLp_top_of_channel_bound {ψ : L2R} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ h : ℝ → ℂ, MemLp h 2 volume → MemLp h ⊤ volume →
      ∃ g : L2R, ‖g‖ ≤ M * ‖toL2 h‖ ∧
        ((g : ℝ → ℂ) =ᵐ[volume] fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ * h ξ)) :
    MemLp (fun ξ : ℝ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) ⊤ volume := by
  let m : ℝ → ℂ := fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ
  have hm_meas : AEStronglyMeasurable m volume :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (fourierL2 ψ))
  refine memLp_top_of_bound hm_meas M ?_
  by_contra hnot
  have hpos_set : volume {ξ : ℝ | M < ‖m ξ‖} ≠ 0 := by
    intro h0
    apply hnot
    filter_upwards [compl_mem_ae_iff.mpr h0] with ξ hξ
    change ‖m ξ‖ ≤ M
    exact not_lt.mp hξ
  have hunion : {ξ : ℝ | M < ‖m ξ‖} =
      ⋃ (n : ℕ) (k : ℕ), ({ξ : ℝ | M + (1 / (n + 1 : ℝ)) ≤ ‖m ξ‖} ∩ Set.Icc (-(k : ℝ)) k) := by
    ext ξ
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨k, hk⟩ := exists_nat_ge |ξ|
      refine ⟨n, k, ?_, abs_le.mp hk⟩
      linarith
    · rintro ⟨n, k, h1, _⟩
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
  rw [hunion] at hpos_set
  have hexists : ∃ n k : ℕ, volume ({ξ : ℝ | M + (1 / (n + 1 : ℝ)) ≤ ‖m ξ‖} ∩ Set.Icc (-(k : ℝ)) k) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hpos_set
    refine measure_iUnion_null fun n => measure_iUnion_null fun k => hall n k
  obtain ⟨n, k, hne⟩ := hexists
  let A := {ξ : ℝ | M + (1 / (n + 1 : ℝ)) ≤ ‖m ξ‖} ∩ Set.Icc (-(k : ℝ)) k
  have hA_meas : NullMeasurableSet A volume := by
    have h1 : NullMeasurableSet {ξ : ℝ | M + (1 / (n + 1 : ℝ)) ≤ ‖m ξ‖} volume :=
      hm_meas.norm.aemeasurable.nullMeasurable measurableSet_Ici
    exact h1.inter measurableSet_Icc.nullMeasurableSet
  have hA_fin : volume A < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp)
  have hA_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hne hA_fin.ne
  let B := toMeasurable volume A
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume A
  have hB_vol : volume B = volume A := measure_toMeasurable A
  have hB_fin : volume B < ⊤ := by rwa [hB_vol]
  have hAB_ae : ∀ᵐ ξ : ℝ, (ξ ∈ A) ↔ (ξ ∈ B) := by
    have hsub : A ⊆ B := subset_toMeasurable volume A
    have hdiff : volume (B \ A) = 0 := by
      have h1 := measure_sdiff hsub hA_meas (ne_of_lt hA_fin)
      rw [hB_vol, tsub_self] at h1
      exact h1
    filter_upwards [compl_mem_ae_iff.mpr hdiff] with ξ hξ
    exact ⟨fun h => hsub h, fun h => by by_contra hna; exact hξ ⟨h, hna⟩⟩
  let h : ℝ → ℂ := B.indicator (fun _ => (1 : ℂ))
  have hh2 : MemLp h 2 volume := memLp_indicator_const 2 hB_meas 1 (Or.inr hB_fin.ne)
  have hhTop : MemLp h ⊤ volume :=
    memLp_top_of_bound (measurable_const.indicator hB_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => by by_cases hB : ξ ∈ B <;> simp [h, hB])
  obtain ⟨g, hg_norm, hg_ae⟩ := hbound h hh2 hhTop
  have hnorm_h : ‖toL2 h‖ = Real.sqrt (volume B).toReal := by
    rw [toL2_eq_of_memLp hh2, Lp.norm_toLp]
    have h1 := eLpNorm_indicator_const (μ := (volume : Measure ℝ)) (c := (1 : ℂ)) hB_meas (p := 2) (by norm_num) (by norm_num)
    rw [h1]
    simp only [enorm_one, one_mul, ENNReal.toReal_ofNat, ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  have hlower : (M + 1 / (n + 1 : ℝ)) * Real.sqrt (volume B).toReal ≤ ‖g‖ := by
    have hMpos : 0 ≤ M + 1 / (n + 1 : ℝ) := by positivity
    rw [← Real.sqrt_sq hMpos, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq (norm_nonneg g)]
    refine Real.sqrt_le_sqrt ?_
    have hg_sq_int : Integrable (fun ξ : ℝ => ‖(g : ℝ → ℂ) ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hg_sq : ‖g‖ ^ 2 = ∫ ξ : ℝ, ‖(g : ℝ → ℂ) ξ‖ ^ 2 := by
      have hinner : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      have hre := congr_arg Complex.re hinner
      rw [L2.inner_def] at hre
      have hint_in : Integrable (fun a : ℝ => ⟪(g : ℝ → ℂ) a, (g : ℝ → ℂ) a⟫_ℂ) volume := by
        have h1 : Integrable (fun a : ℝ => ((‖(g : ℝ → ℂ) a‖ ^ 2 : ℝ) : ℂ)) volume := hg_sq_int.ofReal
        refine h1.congr (Filter.Eventually.of_forall fun a => ?_)
        dsimp only
        rw [RCLike.inner_apply', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcomp := Complex.reCLM.integral_comp_comm hint_in
      simp only [Complex.reCLM_apply] at hcomp
      rw [← hcomp, Complex.ofReal_re] at hre
      rw [← hre]
      congr 1; ext ξ
      rw [RCLike.inner_apply', mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hg_sq]
    have hge : ∀ᵐ ξ : ℝ, B.indicator (fun _ => (M + 1 / (n + 1 : ℝ)) ^ 2) ξ ≤ ‖(g : ℝ → ℂ) ξ‖ ^ 2 := by
      filter_upwards [hg_ae, hAB_ae] with ξ hξ hAB
      by_cases hB : ξ ∈ B
      · have hA : ξ ∈ A := hAB.mpr hB
        rw [Set.indicator_of_mem hB, hξ]
        dsimp only [h]
        rw [Set.indicator_of_mem hB, mul_one]
        exact pow_le_pow_left₀ hMpos hA.1 2
      · rw [Set.indicator_of_notMem hB]
        exact sq_nonneg _
    have hint1 : Integrable (B.indicator (fun _ => (M + 1 / (n + 1 : ℝ)) ^ 2)) volume :=
      (integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := hB_fin.ne) (C := (M + 1 / (n + 1 : ℝ)) ^ 2))
    have hle := integral_mono_ae hint1 hg_sq_int hge
    rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm] at hle
    exact hle
  have hcontr : (M + 1 / (n + 1 : ℝ)) * Real.sqrt (volume B).toReal ≤ M * Real.sqrt (volume B).toReal := by
    calc (M + 1 / (n + 1 : ℝ)) * Real.sqrt (volume B).toReal
        ≤ ‖g‖ := hlower
      _ ≤ M * ‖toL2 h‖ := hg_norm
      _ = M * Real.sqrt (volume B).toReal := by rw [hnorm_h]
  have hsqrt_pos : 0 < Real.sqrt (volume B).toReal := Real.sqrt_pos.mpr (by rwa [hB_vol])
  have h1 : M + 1 / (n + 1 : ℝ) ≤ M := le_of_mul_le_mul_right hcontr hsqrt_pos
  have hpos_eps : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  linarith

lemma hasWatsonKernel_iff_mellin {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁)
    (T : L2R →L[ℂ] L2R) :
    HasWatsonKernel K₁ T ↔
      MemLp (mellinMultEven K₁) ⊤ volume ∧
      MemLp (mellinMultOdd K₁) ⊤ volume ∧
      (∀ f : L2R,
        ((fourierL2 (E_even (T f)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ => mellinMultEven K₁ ξ * (fourierL2 (E_even f) : ℝ → ℂ) (-ξ)) ∧
        ((fourierL2 (E_odd (T f)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ => mellinMultOdd K₁ ξ * (fourierL2 (E_odd f) : ℝ → ℂ) (-ξ))) := by
  rw [hasWatsonKernel_iff_log_channels hK T]
  let ψE : L2R := toL2 (logKernelEven K₁)
  let ψO : L2R := toL2 (logKernelOdd K₁)
  have hE_chan_norm_le : ∀ (s : ℂ) (hs : ‖s‖ = 1) (f : L2R), ‖E_chan s hs f‖ ≤ ‖f‖ := by
    intro s hs f
    have hf := rawE_memLp hs (Lp.memLp f)
    change ‖toL2 (rawE s (f : ℝ → ℂ))‖ ≤ ‖f‖
    rw [toL2_eq_of_memLp hf, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (rawE_eLpNorm_le hs (Lp.memLp f))
  have hchan : ∀ (ψ : L2R) (E_op E_inv E_inv_other : L2R →L[ℂ] L2R)
      (hE_le : ∀ f, ‖E_op f‖ ≤ ‖f‖) (hE_inv_norm : ∀ g, ‖E_inv g‖ = ‖g‖)
      (hE_left : ∀ g, E_op (E_inv g) = g)
      (hE_other : ∀ g, E_op (E_inv_other g) = 0)
      (hspan : ∀ f : L2R, ∃ g₁ g₂ : L2R, f = E_inv g₁ + E_inv_other g₂),
      (∀ (f : L2R) (v : ℝ),
        (∫ u : ℝ, phi0 (u - v) * (E_op (T f) : ℝ → ℂ) u) =
          ∫ u : ℝ, (ψ : ℝ → ℂ) (u + v) * (E_op f : ℝ → ℂ) u) ↔
      MemLp (fun ξ : ℝ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) ⊤ volume ∧
      ∀ f : L2R,
        (fourierL2 (E_op (T f)) : ℝ → ℂ) =ᵐ[volume]
          fun ξ => (weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ) := by
    intro ψ E_op E_inv E_inv_other hE_le hE_inv_norm hE_left hE_other hspan
    constructor
    · intro hEq
      have h_on_bd : ∀ (f : L2R) (h : ℝ → ℂ), MemLp h ⊤ volume →
          ((fun ξ => (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) =ᵐ[volume] h) →
          (fourierL2 (E_op (T f)) : ℝ → ℂ) =ᵐ[volume]
            fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ * h ξ := by
        intro f h hhTop hf_neg
        have hH1_mem : MemLp (fun ξ => (weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ) 2 volume :=
          memLp_mul_of_memLp_top inv_weight_memLp_top (Lp.memLp _)
        have hH1_int : Integrable (fun ξ => (weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ) volume :=
          inv_weight_memLp_two.integrable_mul (Lp.memLp _)
        have hH2_mem : MemLp (fun ξ => (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) 2 volume := by
          have h1 : MemLp (fun ξ => h ξ * (fourierL2 ψ : ℝ → ℂ) ξ) 2 volume :=
            memLp_mul_of_memLp_top hhTop (Lp.memLp _)
          refine h1.ae_eq ?_
          filter_upwards [hf_neg] with ξ hξ
          rw [hξ, mul_comm]
        have hH2_int : Integrable (fun ξ => (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) volume :=
          (Lp.memLp (fourierL2 ψ)).integrable_mul (memLp_comp_neg (Lp.memLp _))
        have hdiff_zero : ∀ v : ℝ,
            ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
              ((weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ -
               (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) = 0 := by
          intro v
          have hI1 : Integrable (fun ξ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
              ((weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ)) volume := by
            refine hH1_int.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
            · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.mul
                hH1_int.aestronglyMeasurable
            · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hI2 : Integrable (fun ξ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
              ((fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ))) volume := by
            refine hH2_int.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
            · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.mul
                hH2_int.aestronglyMeasurable
            · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hmul_sub : (fun ξ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
              ((weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ -
               (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ))) =
              fun ξ => Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
                ((weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ) -
                Complex.exp ((2 * Real.pi * v * ξ : ℝ) * Complex.I) *
                ((fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) := by
            ext ξ; ring
          rw [hmul_sub, integral_sub hI1 hI2]
          have hv := hEq f v
          rw [plancherel_phi0 (E_op (T f)) v, plancherel_psi_shift ψ (E_op f) v] at hv
          simp only [mul_assoc] at hv ⊢
          exact sub_eq_zero.mpr hv
        have hae := ae_eq_zero_of_fourierInv_eq_zero (hH1_int.sub hH2_int) (hH1_mem.sub hH2_mem) hdiff_zero
        filter_upwards [hae, hf_neg] with ξ hξ1 hξ2
        have hsub0 : (weight ξ)⁻¹ * (fourierL2 (E_op (T f)) : ℝ → ℂ) ξ =
            (fourierL2 ψ : ℝ → ℂ) ξ * (fourierL2 (E_op f) : ℝ → ℂ) (-ξ) := sub_eq_zero.mp hξ1
        have := congr_arg (weight ξ * ·) hsub0
        rw [← mul_assoc, mul_inv_cancel₀ (weight_ne_zero ξ), one_mul, hξ2] at this
        simpa [mul_assoc] using this
      have hm_top : MemLp (fun ξ : ℝ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) ⊤ volume := by
        refine memLp_top_of_channel_bound (norm_nonneg T) fun h hh2 hhTop => ?_
        let f := E_inv (fourierL2.symm (reflL2 (toL2 h)))
        have hf_neg : (fun ξ => (fourierL2 (E_op f) : ℝ → ℂ) (-ξ)) =ᵐ[volume] h := by
          have h1 : fourierL2 (E_op f) = reflL2 (toL2 h) := by
            simp only [f, hE_left, fourierL2.apply_symm_apply]
          rw [h1]
          filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn (toL2 h)),
            toL2_coeFn hh2] with ξ h1 h2
          rw [neg_neg] at h1
          exact h1.trans h2
        refine ⟨fourierL2 (E_op (T f)), ?_, h_on_bd f h hhTop hf_neg⟩
        calc ‖fourierL2 (E_op (T f))‖
            = ‖E_op (T f)‖ := fourierL2.norm_map _
          _ ≤ ‖T f‖ := hE_le _
          _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
          _ = ‖T‖ * ‖toL2 h‖ := by
              rw [hE_inv_norm, fourierL2.symm.norm_map, reflL2_norm]
      refine ⟨hm_top, fun f => ?_⟩
      let L1 : L2R →L[ℂ] L2R := (fourierL2.toContinuousLinearEquiv.toContinuousLinearMap.comp E_op).comp T
      let L2 : L2R →L[ℂ] L2R := (mulL2 (fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) hm_top).comp
        (reflL2.comp (fourierL2.toContinuousLinearEquiv.toContinuousLinearMap.comp E_op))
      have hL_on_inv : ∀ g : L2R, L1 (E_inv g) = L2 (E_inv g) := by
        let G1 : L2R → L2R := fun w => L1 (E_inv (fourierL2.symm (reflL2 w)))
        let G2 : L2R → L2R := fun w => L2 (E_inv (fourierL2.symm (reflL2 w)))
        have hG_eq : G1 = G2 := by
          refine dense_schwartz_toLp.equalizer
            (L1.continuous.comp (E_inv.continuous.comp (fourierL2.symm.continuous.comp reflL2.continuous)))
            (L2.continuous.comp (E_inv.continuous.comp (fourierL2.symm.continuous.comp reflL2.continuous)))
            (funext fun φ => ?_)
          have hφTop : MemLp (φ : ℝ → ℂ) ⊤ volume := φ.memLp ⊤ volume
          let fφ := E_inv (fourierL2.symm (reflL2 (φ.toLp 2)))
          have hR_eq : reflL2 (fourierL2 (E_op fφ)) = φ.toLp 2 := by
            simp only [fφ, hE_left, fourierL2.apply_symm_apply, reflL2_reflL2]
          have hf_neg : (fun ξ => (fourierL2 (E_op fφ) : ℝ → ℂ) (-ξ)) =ᵐ[volume] (φ : ℝ → ℂ) := by
            have h1 : (reflL2 (fourierL2 (E_op fφ)) : ℝ → ℂ) =ᵐ[volume] (φ : ℝ → ℂ) := by
              rw [hR_eq]; exact φ.coeFn_toLp 2 volume
            filter_upwards [reflL2_coeFn (fourierL2 (E_op fφ)), h1] with ξ ha hb
            exact ha.symm.trans hb
          have hbd := h_on_bd fφ (φ : ℝ → ℂ) hφTop hf_neg
          apply Lp.ext
          filter_upwards [hbd, mulL2_coeFn (fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) hm_top (φ.toLp 2),
            φ.coeFn_toLp 2 volume] with ξ h1 h2 h3
          change (fourierL2 (E_op (T fφ)) : ℝ → ℂ) ξ =
            (mulL2 _ hm_top (reflL2 (fourierL2 (E_op fφ))) : ℝ → ℂ) ξ
          rw [hR_eq, h1, h2, h3]
        intro g
        have := congr_fun hG_eq (reflL2 (fourierL2 g))
        simpa [G1, G2, reflL2_reflL2] using this
      have hL_on_other : ∀ g : L2R, L1 (E_inv_other g) = L2 (E_inv_other g) := by
        intro g
        have hf0 : E_op (E_inv_other g) = 0 := hE_other g
        have hf_neg : (fun ξ => (fourierL2 (E_op (E_inv_other g)) : ℝ → ℂ) (-ξ)) =ᵐ[volume] (0 : ℝ → ℂ) := by
          rw [hf0, map_zero]
          filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
            (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))] with ξ hξ
          exact hξ
        have hbd := h_on_bd (E_inv_other g) 0 MemLp.zero hf_neg
        apply Lp.ext
        have hL2_0 : L2 (E_inv_other g) = 0 := by
          change mulL2 _ hm_top (reflL2 (fourierL2 (E_op (E_inv_other g)))) = 0
          rw [hf0, map_zero, map_zero, map_zero]
        rw [hL2_0]
        filter_upwards [hbd, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
        change (fourierL2 (E_op (T (E_inv_other g))) : ℝ → ℂ) ξ = _
        rw [h1, h2]; simp
      obtain ⟨g₁, g₂, rfl⟩ := hspan f
      have hL_eq : L1 (E_inv g₁ + E_inv_other g₂) = L2 (E_inv g₁ + E_inv_other g₂) := by
        rw [map_add, map_add, hL_on_inv g₁, hL_on_other g₂]
      filter_upwards [congr_arg (fun x : L2R => (x : ℝ → ℂ)) hL_eq |> Filter.EventuallyEq.of_eq,
        mulL2_coeFn (fun ξ => weight ξ * (fourierL2 ψ : ℝ → ℂ) ξ) hm_top
          (reflL2 (fourierL2 (E_op (E_inv g₁ + E_inv_other g₂)))),
        reflL2_coeFn (fourierL2 (E_op (E_inv g₁ + E_inv_other g₂)))] with ξ h1 h2 h3
      change (L1 (E_inv g₁ + E_inv_other g₂) : ℝ → ℂ) ξ = _
      rw [h1]
      change (mulL2 _ hm_top (reflL2 (fourierL2 (E_op (E_inv g₁ + E_inv_other g₂)))) : ℝ → ℂ) ξ = _
      rw [h2, h3]
    · rintro ⟨hm_top, hmult⟩ f v
      rw [plancherel_phi0 (E_op (T f)) v, plancherel_psi_shift ψ (E_op f) v]
      refine integral_congr_ae ?_
      filter_upwards [hmult f] with ξ hξ
      rw [hξ]
      have hw := weight_ne_zero ξ
      field_simp [hw]
  constructor
  · rintro ⟨h1, h2⟩
    have r1 := (hchan ψE E_even E_inv_even E_inv_odd (hE_chan_norm_le 1 (by simp))
      (E_inv_chan_norm (by simp)) E_even_E_inv_even E_even_E_inv_odd
      (fun f => ⟨E_even f, E_odd f, (E_reconstruct f).symm⟩)).mp h1
    have r2 := (hchan ψO E_odd E_inv_odd E_inv_even (hE_chan_norm_le (-1) (by simp))
      (E_inv_chan_norm (by simp)) E_odd_E_inv_odd E_odd_E_inv_even
      (fun f => ⟨E_odd f, E_even f, by rw [add_comm]; exact (E_reconstruct f).symm⟩)).mp h2
    exact ⟨r1.1, r2.1, fun f => ⟨r1.2 f, r2.2 f⟩⟩
  · rintro ⟨hmE, hmO, hmult⟩
    constructor
    · exact (hchan ψE E_even E_inv_even E_inv_odd (hE_chan_norm_le 1 (by simp))
        (E_inv_chan_norm (by simp)) E_even_E_inv_even E_even_E_inv_odd
        (fun f => ⟨E_even f, E_odd f, (E_reconstruct f).symm⟩)).mpr ⟨hmE, fun f => (hmult f).1⟩
    · exact (hchan ψO E_odd E_inv_odd E_inv_even (hE_chan_norm_le (-1) (by simp))
        (E_inv_chan_norm (by simp)) E_odd_E_inv_odd E_odd_E_inv_even
        (fun f => ⟨E_odd f, E_even f, by rw [add_comm]; exact (E_reconstruct f).symm⟩)).mpr
        ⟨hmO, fun f => (hmult f).2⟩

/-! Section 5: Part 1 (Classification of self-dual Watson kernels) -/

lemma isAdmissibleKernel_flip (signFlip : Bool) {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁) :
    IsAdmissibleKernel (flipKernel signFlip K₁) := by
  cases signFlip
  · exact hK
  · refine ⟨by simp [flipKernel, hK.1], ?_⟩
    have hneg := memLp_comp_neg hK.2
    refine hneg.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp [flipKernel, div_eq_mul_inv]

lemma mellinMultEven_flip (signFlip : Bool) (K₁ : ℝ → ℂ) :
    mellinMultEven (flipKernel signFlip K₁) = mellinMultEven K₁ := by
  cases signFlip
  · rfl
  · ext ξ
    unfold mellinMultEven
    have hlog : logKernelEven (flipKernel true K₁) = logKernelEven K₁ := by
      ext u; simp [logKernelEven, flipKernel]; ring
    rw [hlog]

lemma mellinMultOdd_flip (signFlip : Bool) {K₁ : ℝ → ℂ} (hK : IsAdmissibleKernel K₁) :
    mellinMultOdd (flipKernel signFlip K₁) =ᵐ[volume]
      fun ξ => (if signFlip then (-1 : ℂ) else 1) * mellinMultOdd K₁ ξ := by
  cases signFlip
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, flipKernel]
    exact Filter.EventuallyEq.rfl
  · have hlog : logKernelOdd (flipKernel true K₁) = fun u => -logKernelOdd K₁ u := by
      ext u; simp [logKernelOdd, flipKernel]; ring
    have htoL2 : toL2 (logKernelOdd (flipKernel true K₁)) = -toL2 (logKernelOdd K₁) := by
      rw [hlog]
      have h1 := logKernelOdd_memLp hK
      have h1neg : MemLp (fun u => -logKernelOdd K₁ u) 2 volume := h1.neg
      rw [toL2_eq_of_memLp h1neg, toL2_eq_of_memLp h1]
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp h1neg, Lp.coeFn_neg (h1.toLp _), MemLp.coeFn_toLp h1] with u hu1 hu2 hu3
      simp only [Pi.neg_apply] at hu2 ⊢
      rw [hu1, hu2, hu3]
    have hF : fourierL2 (toL2 (logKernelOdd (flipKernel true K₁))) =
        -fourierL2 (toL2 (logKernelOdd K₁)) := by
      rw [htoL2, map_neg]
    have hFcoe : (fourierL2 (toL2 (logKernelOdd (flipKernel true K₁))) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => -(fourierL2 (toL2 (logKernelOdd K₁)) : ℝ → ℂ) ξ := by
      rw [hF]; exact Lp.coeFn_neg _
    filter_upwards [hFcoe] with ξ hξ
    unfold mellinMultOdd
    change weight ξ * (fourierL2 (toL2 (logKernelOdd (flipKernel true K₁))) : ℝ → ℂ) ξ =
      (-1 : ℂ) * (weight ξ * (fourierL2 (toL2 (logKernelOdd K₁)) : ℝ → ℂ) ξ)
    rw [hξ]; ring

lemma ae_eq_one_of_mul_all_L2 {m : ℝ → ℂ}
    (h : ∀ g : L2R, (fun ξ : ℝ => m ξ * (g : ℝ → ℂ) ξ) =ᵐ[volume] (g : ℝ → ℂ)) :
    ∀ᵐ ξ : ℝ, m ξ = 1 := by
  have hN : ∀ n : ℕ, ∀ᵐ ξ : ℝ, ξ ∈ Set.Icc (-(n : ℝ)) n → m ξ = 1 := by
    intro n
    have hmem : MemLp ((Set.Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_Icc 1 (Or.inr (by simp))
    let g : L2R := toL2 ((Set.Icc (-(n : ℝ)) n).indicator (fun _ => (1 : ℂ)))
    filter_upwards [h g, toL2_coeFn hmem] with ξ h1 h2 hξ
    rw [h2, Set.indicator_of_mem hξ, mul_one] at h1
    exact h1
  rw [← ae_all_iff] at hN
  filter_upwards [hN] with ξ hξ
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ|
  exact hξ n (abs_le.mp hn)

lemma part1_classification (signFlip : Bool) (K₁ : ℝ → ℂ) (hK : IsAdmissibleKernel K₁) :
    IsSelfDualKernel signFlip K₁ ↔
      MemLp (mellinMultEven K₁) ⊤ (volume : Measure ℝ) ∧
      MemLp (mellinMultOdd K₁) ⊤ (volume : Measure ℝ) ∧
      (∀ᵐ ξ : ℝ, mellinMultEven K₁ ξ * mellinMultEven K₁ (-ξ) = 1) ∧
      (∀ᵐ ξ : ℝ, mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ) =
        if signFlip then -1 else 1) := by
  constructor
  · rintro ⟨T, S, hT, hS, hST, hTS⟩
    obtain ⟨hmE, hmO, hT_mult⟩ := (hasWatsonKernel_iff_mellin hK T).mp hT
    obtain ⟨_, _, hS_mult⟩ := (hasWatsonKernel_iff_mellin (isAdmissibleKernel_flip signFlip hK) S).mp hS
    refine ⟨hmE, hmO, ?_, ?_⟩
    · refine ae_eq_one_of_mul_all_L2 fun g => ?_
      let f := E_inv_even (fourierL2.symm g)
      have hSTf : S (T f) = f := by
        have := congr_arg (fun L : L2R →L[ℂ] L2R => L f) hST
        simpa using this
      have hf_eq : fourierL2 (E_even f) = g := by
        simp [f, E_even_E_inv_even]
      have h1 := (hS_mult (T f)).1
      have h2 := (hT_mult f).1
      rw [hSTf, hf_eq, mellinMultEven_flip] at h1
      rw [hf_eq] at h2
      filter_upwards [h1, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h2] with ξ ha hb
      rw [hb] at ha
      simpa [mul_assoc] using ha.symm
    · have hsign : ∀ᵐ ξ : ℝ, ((if signFlip then (-1 : ℂ) else 1) *
          (mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ))) = 1 := by
        refine ae_eq_one_of_mul_all_L2 fun g => ?_
        let f := E_inv_odd (fourierL2.symm g)
        have hSTf : S (T f) = f := by
          have := congr_arg (fun L : L2R →L[ℂ] L2R => L f) hST
          simpa using this
        have hf_eq : fourierL2 (E_odd f) = g := by
          simp [f, E_odd_E_inv_odd]
        have h1 := (hS_mult (T f)).2
        have h2 := (hT_mult f).2
        rw [hSTf, hf_eq] at h1
        rw [hf_eq] at h2
        filter_upwards [h1, mellinMultOdd_flip signFlip hK,
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h2] with ξ ha hfl hb
        rw [hfl, hb] at ha
        simpa [mul_assoc] using ha.symm
      filter_upwards [hsign] with ξ hξ
      cases signFlip <;> simp at hξ ⊢
      · exact hξ
      · exact neg_eq_iff_eq_neg.mp hξ
  · rintro ⟨hmE, hmO, hE_inv_eq, hO_inv_eq⟩
    let F_clm : L2R →L[ℂ] L2R := fourierL2.toContinuousLinearEquiv.toContinuousLinearMap
    let Fi_clm : L2R →L[ℂ] L2R := fourierL2.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let T_even : L2R →L[ℂ] L2R := Fi_clm.comp ((mulL2 (mellinMultEven K₁) hmE).comp (reflL2.comp (F_clm.comp E_even)))
    let T_odd : L2R →L[ℂ] L2R := Fi_clm.comp ((mulL2 (mellinMultOdd K₁) hmO).comp (reflL2.comp (F_clm.comp E_odd)))
    let T : L2R →L[ℂ] L2R := E_inv_even.comp T_even + E_inv_odd.comp T_odd
    let σ : ℂ := if signFlip then -1 else 1
    have hmO_flip : MemLp (fun ξ => σ * mellinMultOdd K₁ ξ) ⊤ volume := hmO.const_mul σ
    let S_even : L2R →L[ℂ] L2R := Fi_clm.comp ((mulL2 (mellinMultEven K₁) hmE).comp (reflL2.comp (F_clm.comp E_even)))
    let S_odd : L2R →L[ℂ] L2R := Fi_clm.comp ((mulL2 (fun ξ => σ * mellinMultOdd K₁ ξ) hmO_flip).comp (reflL2.comp (F_clm.comp E_odd)))
    let S : L2R →L[ℂ] L2R := E_inv_even.comp S_even + E_inv_odd.comp S_odd
    have hT_even : ∀ f : L2R, E_even (T f) = T_even f := fun f => by
      simp [T, map_add, E_even_E_inv_even, E_even_E_inv_odd]
    have hT_odd : ∀ f : L2R, E_odd (T f) = T_odd f := fun f => by
      simp [T, map_add, E_odd_E_inv_even, E_odd_E_inv_odd]
    have hS_even : ∀ f : L2R, E_even (S f) = S_even f := fun f => by
      simp [S, map_add, E_even_E_inv_even, E_even_E_inv_odd]
    have hS_odd : ∀ f : L2R, E_odd (S f) = S_odd f := fun f => by
      simp [S, map_add, E_odd_E_inv_even, E_odd_E_inv_odd]
    have hWT : HasWatsonKernel K₁ T := by
      rw [hasWatsonKernel_iff_mellin hK T]
      refine ⟨hmE, hmO, fun f => ⟨?_, ?_⟩⟩
      · rw [hT_even]
        have hF : fourierL2 (T_even f) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))) := by
          simp [T_even, F_clm, Fi_clm]
        rw [hF]
        filter_upwards [mulL2_coeFn (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))),
          reflL2_coeFn (fourierL2 (E_even f))] with ξ h1 h2
        rw [h1, h2]
      · rw [hT_odd]
        have hF : fourierL2 (T_odd f) = mulL2 (mellinMultOdd K₁) hmO (reflL2 (fourierL2 (E_odd f))) := by
          simp [T_odd, F_clm, Fi_clm]
        rw [hF]
        filter_upwards [mulL2_coeFn (mellinMultOdd K₁) hmO (reflL2 (fourierL2 (E_odd f))),
          reflL2_coeFn (fourierL2 (E_odd f))] with ξ h1 h2
        rw [h1, h2]
    have hWS : HasWatsonKernel (flipKernel signFlip K₁) S := by
      rw [hasWatsonKernel_iff_mellin (isAdmissibleKernel_flip signFlip hK) S]
      have hmE_f : MemLp (mellinMultEven (flipKernel signFlip K₁)) ⊤ volume := by
        rw [mellinMultEven_flip]; exact hmE
      have hmO_f : MemLp (mellinMultOdd (flipKernel signFlip K₁)) ⊤ volume :=
        hmO_flip.ae_eq (mellinMultOdd_flip signFlip hK).symm
      refine ⟨hmE_f, hmO_f, fun f => ⟨?_, ?_⟩⟩
      · rw [hS_even, mellinMultEven_flip]
        have hF : fourierL2 (S_even f) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))) := by
          simp [S_even, F_clm, Fi_clm]
        rw [hF]
        filter_upwards [mulL2_coeFn (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))),
          reflL2_coeFn (fourierL2 (E_even f))] with ξ h1 h2
        rw [h1, h2]
      · rw [hS_odd]
        have hF : fourierL2 (S_odd f) =
            mulL2 (fun ξ => σ * mellinMultOdd K₁ ξ) hmO_flip (reflL2 (fourierL2 (E_odd f))) := by
          simp [S_odd, F_clm, Fi_clm]
        rw [hF]
        filter_upwards [mulL2_coeFn (fun ξ => σ * mellinMultOdd K₁ ξ) hmO_flip (reflL2 (fourierL2 (E_odd f))),
          reflL2_coeFn (fourierL2 (E_odd f)), mellinMultOdd_flip signFlip hK] with ξ h1 h2 h3
        rw [h1, h2, h3]
    have hST : S.comp T = ContinuousLinearMap.id ℂ L2R := by
      ext1 f
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      conv_lhs => rw [← E_reconstruct (S (T f))]
      conv_rhs => rw [← E_reconstruct f]
      congr 1
      · congr 1
        apply fourierL2.injective
        rw [hS_even]
        have h1 : fourierL2 (S_even (T f)) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even (T f)))) := by
          simp [S_even, F_clm, Fi_clm]
        have h2 : fourierL2 (E_even (T f)) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))) := by
          rw [hT_even]; simp [T_even, F_clm, Fi_clm]
        rw [h1, h2]
        apply Lp.ext
        filter_upwards [mulL2_coeFn _ hmE _,
          reflL2_coeFn (mulL2 _ hmE (reflL2 (fourierL2 (E_even f)))),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (mulL2_coeFn _ hmE _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn (fourierL2 (E_even f))),
          hE_inv_eq] with ξ ha hb hc hd he
        rw [ha, hb, hc, hd, neg_neg, ← mul_assoc, he, one_mul]
      · congr 1
        apply fourierL2.injective
        rw [hS_odd]
        have h1 : fourierL2 (S_odd (T f)) =
            mulL2 (fun ξ => σ * mellinMultOdd K₁ ξ) hmO_flip (reflL2 (fourierL2 (E_odd (T f)))) := by
          simp [S_odd, F_clm, Fi_clm]
        have h2 : fourierL2 (E_odd (T f)) = mulL2 (mellinMultOdd K₁) hmO (reflL2 (fourierL2 (E_odd f))) := by
          rw [hT_odd]; simp [T_odd, F_clm, Fi_clm]
        rw [h1, h2]
        apply Lp.ext
        filter_upwards [mulL2_coeFn _ hmO_flip _,
          reflL2_coeFn (mulL2 _ hmO (reflL2 (fourierL2 (E_odd f)))),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (mulL2_coeFn _ hmO _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn (fourierL2 (E_odd f))),
          hO_inv_eq] with ξ ha hb hc hd he
        rw [ha, hb, hc, hd, neg_neg]
        have hσ_mul : σ * (mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ)) = 1 := by
          rw [he]; cases signFlip <;> simp [σ]
        calc σ * mellinMultOdd K₁ ξ * (mellinMultOdd K₁ (-ξ) * (fourierL2 (E_odd f) : ℝ → ℂ) ξ)
            = (σ * (mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ))) * (fourierL2 (E_odd f) : ℝ → ℂ) ξ := by ring
          _ = (fourierL2 (E_odd f) : ℝ → ℂ) ξ := by rw [hσ_mul, one_mul]
    have hTS : T.comp S = ContinuousLinearMap.id ℂ L2R := by
      ext1 f
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      conv_lhs => rw [← E_reconstruct (T (S f))]
      conv_rhs => rw [← E_reconstruct f]
      congr 1
      · congr 1
        apply fourierL2.injective
        rw [hT_even]
        have h1 : fourierL2 (T_even (S f)) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even (S f)))) := by
          simp [T_even, F_clm, Fi_clm]
        have h2 : fourierL2 (E_even (S f)) = mulL2 (mellinMultEven K₁) hmE (reflL2 (fourierL2 (E_even f))) := by
          rw [hS_even]; simp [S_even, F_clm, Fi_clm]
        rw [h1, h2]
        apply Lp.ext
        filter_upwards [mulL2_coeFn _ hmE _,
          reflL2_coeFn (mulL2 _ hmE (reflL2 (fourierL2 (E_even f)))),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (mulL2_coeFn _ hmE _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn (fourierL2 (E_even f))),
          hE_inv_eq] with ξ ha hb hc hd he
        rw [ha, hb, hc, hd, neg_neg, ← mul_assoc, he, one_mul]
      · congr 1
        apply fourierL2.injective
        rw [hT_odd]
        have h1 : fourierL2 (T_odd (S f)) = mulL2 (mellinMultOdd K₁) hmO (reflL2 (fourierL2 (E_odd (S f)))) := by
          simp [T_odd, F_clm, Fi_clm]
        have h2 : fourierL2 (E_odd (S f)) =
            mulL2 (fun ξ => σ * mellinMultOdd K₁ ξ) hmO_flip (reflL2 (fourierL2 (E_odd f))) := by
          rw [hS_odd]; simp [S_odd, F_clm, Fi_clm]
        rw [h1, h2]
        apply Lp.ext
        filter_upwards [mulL2_coeFn _ hmO _,
          reflL2_coeFn (mulL2 _ hmO_flip (reflL2 (fourierL2 (E_odd f)))),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (mulL2_coeFn _ hmO_flip _),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (reflL2_coeFn (fourierL2 (E_odd f))),
          hO_inv_eq] with ξ ha hb hc hd he
        rw [ha, hb, hc, hd, neg_neg]
        have hσ_mul : σ * (mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ)) = 1 := by
          rw [he]; cases signFlip <;> simp [σ]
        calc mellinMultOdd K₁ ξ * (σ * mellinMultOdd K₁ (-ξ) * (fourierL2 (E_odd f) : ℝ → ℂ) ξ)
            = (σ * (mellinMultOdd K₁ ξ * mellinMultOdd K₁ (-ξ))) * (fourierL2 (E_odd f) : ℝ → ℂ) ξ := by ring
          _ = (fourierL2 (E_odd f) : ℝ → ℂ) ξ := by rw [hσ_mul, one_mul]
    exact ⟨T, S, hWT, hWS, hST, hTS⟩

/-! Section 6: Part 2 (Realizability and uniqueness a.e.) -/

lemma part2_realizability (signFlip : Bool) (m_even m_odd : ℝ → ℂ)
    (hm_even : MemLp m_even ⊤ (volume : Measure ℝ))
    (hm_odd : MemLp m_odd ⊤ (volume : Measure ℝ))
    (hE_eq : ∀ᵐ ξ : ℝ, m_even ξ * m_even (-ξ) = 1)
    (hO_eq : ∀ᵐ ξ : ℝ, m_odd ξ * m_odd (-ξ) = if signFlip then -1 else 1) :
    ∃ K₁ : ℝ → ℂ,
      IsAdmissibleKernel K₁ ∧
      IsSelfDualKernel signFlip K₁ ∧
      (mellinMultEven K₁ =ᵐ[volume] m_even) ∧
      (mellinMultOdd K₁ =ᵐ[volume] m_odd) ∧
      (∀ K₂ : ℝ → ℂ, IsAdmissibleKernel K₂ →
        mellinMultEven K₂ =ᵐ[volume] m_even →
        mellinMultOdd K₂ =ᵐ[volume] m_odd →
        K₂ =ᵐ[volume] K₁) := by
  have hgE_mem : MemLp (fun ξ : ℝ => m_even ξ * (weight ξ)⁻¹) 2 volume :=
    memLp_mul_of_memLp_top hm_even inv_weight_memLp_two
  have hgO_mem : MemLp (fun ξ : ℝ => m_odd ξ * (weight ξ)⁻¹) 2 volume :=
    memLp_mul_of_memLp_top hm_odd inv_weight_memLp_two
  let ψE : L2R := fourierL2.symm (toL2 (fun ξ : ℝ => m_even ξ * (weight ξ)⁻¹))
  let ψO : L2R := fourierL2.symm (toL2 (fun ξ : ℝ => m_odd ξ * (weight ξ)⁻¹))
  let K₁ : ℝ → ℂ := fun x =>
    if 0 < x then
      ((Real.sqrt x / 2 : ℝ) : ℂ) * ((ψE : ℝ → ℂ) (Real.log x) + (ψO : ℝ → ℂ) (Real.log x))
    else if x < 0 then
      ((Real.sqrt (-x) / 2 : ℝ) : ℂ) * ((ψO : ℝ → ℂ) (Real.log (-x)) - (ψE : ℝ → ℂ) (Real.log (-x)))
    else 0
  have hK1_0 : K₁ 0 = 0 := by simp [K₁]
  have hK1_div_mem : MemLp (fun x : ℝ => K₁ x / (x : ℂ)) 2 volume := by
    have h1 := ((rawEInv_memLp (sign := 1) (by simp) (Lp.memLp ψE)).add
      (rawEInv_memLp (sign := -1) (by simp) (Lp.memLp ψO))).const_mul ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    by_cases hx1 : 0 < x
    · have hx2 : ¬ x < 0 := not_lt.mpr hx1.le
      simp only [K₁, rawEInv, if_pos hx1, if_neg hx2]
      have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
        have h : (Real.sqrt 2 / 2) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
        rw [h]; norm_num
      have hsqx : ((Real.sqrt x : ℝ) : ℂ) / (x : ℂ) = ((Real.sqrt x : ℝ)⁻¹ : ℂ) := by
        have h : Real.sqrt x / x = (Real.sqrt x)⁻¹ := by
          have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx1
          rw [div_eq_iff hx1.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hpos.ne', Real.mul_self_sqrt hx1.le]
        exact_mod_cast h
      calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
            (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt x : ℝ)⁻¹ : ℂ) * (ψE : ℝ → ℂ) (Real.log x) +
             ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt x : ℝ)⁻¹ : ℂ) * (ψO : ℝ → ℂ) (Real.log x))
          = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * ((Real.sqrt x : ℝ)⁻¹ : ℂ) *
            ((ψE : ℝ → ℂ) (Real.log x) + (ψO : ℝ → ℂ) (Real.log x)) := by ring
        _ = (2 : ℂ)⁻¹ * (((Real.sqrt x : ℝ) : ℂ) / (x : ℂ)) *
            ((ψE : ℝ → ℂ) (Real.log x) + (ψO : ℝ → ℂ) (Real.log x)) := by rw [hsq2, hsqx]
        _ = ((Real.sqrt x / 2 : ℝ) : ℂ) *
            ((ψE : ℝ → ℂ) (Real.log x) + (ψO : ℝ → ℂ) (Real.log x)) / (x : ℂ) := by
            rw [Complex.ofReal_div]; push_cast; ring
    · by_cases hx2 : x < 0
      · simp only [K₁, rawEInv, if_neg hx1, if_pos hx2]
        have hnx : 0 < -x := neg_pos.mpr hx2
        have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
          have h : (Real.sqrt 2 / 2) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          rw [h]; norm_num
        have hsqx : ((Real.sqrt (-x) : ℝ) : ℂ) / (x : ℂ) = -((Real.sqrt (-x) : ℝ)⁻¹ : ℂ) := by
          have h : Real.sqrt (-x) / x = -(Real.sqrt (-x))⁻¹ := by
            have hpos : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr hnx
            rw [div_eq_iff hx2.ne, neg_mul, eq_neg_iff_add_eq_zero]
            have hmul : (Real.sqrt (-x))⁻¹ * (-x) = Real.sqrt (-x) := by
              rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', Real.mul_self_sqrt hnx.le]
            linarith
          exact_mod_cast h
        calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
              (1 * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (-x) : ℝ)⁻¹ : ℂ) * (ψE : ℝ → ℂ) (Real.log (-x)) +
               (-1) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt (-x) : ℝ)⁻¹ : ℂ) * (ψO : ℝ → ℂ) (Real.log (-x)))
            = (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (-((Real.sqrt (-x) : ℝ)⁻¹ : ℂ)) *
              ((ψO : ℝ → ℂ) (Real.log (-x)) - (ψE : ℝ → ℂ) (Real.log (-x))) := by ring
          _ = (2 : ℂ)⁻¹ * (((Real.sqrt (-x) : ℝ) : ℂ) / (x : ℂ)) *
              ((ψO : ℝ → ℂ) (Real.log (-x)) - (ψE : ℝ → ℂ) (Real.log (-x))) := by rw [hsq2, hsqx]
          _ = ((Real.sqrt (-x) / 2 : ℝ) : ℂ) *
              ((ψO : ℝ → ℂ) (Real.log (-x)) - (ψE : ℝ → ℂ) (Real.log (-x))) / (x : ℂ) := by
              rw [Complex.ofReal_div]; push_cast; ring
      · simp [K₁, rawEInv, hx1, hx2]
  have hK1_adm : IsAdmissibleKernel K₁ := ⟨hK1_0, hK1_div_mem⟩
  have hlogE : logKernelEven K₁ = (ψE : ℝ → ℂ) := by
    ext u
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hlt : -Real.exp u < 0 := neg_lt_zero.mpr hpos
    simp only [logKernelEven, K₁, if_pos hpos, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
    have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq hpos.le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    have hexp : ((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [← Real.exp_add]; convert Real.exp_zero; ring
    rw [hsq, Complex.ofReal_div]
    calc ((Real.exp (-u / 2) : ℝ) : ℂ) *
          (((Real.exp (u / 2) : ℝ) : ℂ) / (2 : ℂ) * ((ψE : ℝ → ℂ) u + (ψO : ℝ → ℂ) u) -
           ((Real.exp (u / 2) : ℝ) : ℂ) / (2 : ℂ) * ((ψO : ℝ → ℂ) u - (ψE : ℝ → ℂ) u))
        = (((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) * (ψE : ℝ → ℂ) u := by ring
      _ = (ψE : ℝ → ℂ) u := by rw [hexp, one_mul]
  have hlogO : logKernelOdd K₁ = (ψO : ℝ → ℂ) := by
    ext u
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hlt : -Real.exp u < 0 := neg_lt_zero.mpr hpos
    simp only [logKernelOdd, K₁, if_pos hpos, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg, Real.log_exp]
    have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq hpos.le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    have hexp : ((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ) = 1 := by
      norm_cast; rw [← Real.exp_add]; convert Real.exp_zero; ring
    rw [hsq, Complex.ofReal_div]
    calc ((Real.exp (-u / 2) : ℝ) : ℂ) *
          (((Real.exp (u / 2) : ℝ) : ℂ) / (2 : ℂ) * ((ψE : ℝ → ℂ) u + (ψO : ℝ → ℂ) u) +
           ((Real.exp (u / 2) : ℝ) : ℂ) / (2 : ℂ) * ((ψO : ℝ → ℂ) u - (ψE : ℝ → ℂ) u))
        = (((Real.exp (-u / 2) : ℝ) : ℂ) * ((Real.exp (u / 2) : ℝ) : ℂ)) * (ψO : ℝ → ℂ) u := by ring
      _ = (ψO : ℝ → ℂ) u := by rw [hexp, one_mul]
  have hmE_ae : mellinMultEven K₁ =ᵐ[volume] m_even := by
    have hto : toL2 (logKernelEven K₁) = ψE := by
      rw [hlogE, toL2_eq_of_memLp (Lp.memLp ψE), Lp.toLp_coeFn]
    have hF : fourierL2 (toL2 (logKernelEven K₁)) = toL2 (fun ξ : ℝ => m_even ξ * (weight ξ)⁻¹) := by
      rw [hto]; simp [ψE]
    have hFcoe : (fourierL2 (toL2 (logKernelEven K₁)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ => m_even ξ * (weight ξ)⁻¹ := by
      rw [hF]; exact toL2_coeFn hgE_mem
    filter_upwards [hFcoe] with ξ hξ
    unfold mellinMultEven
    change weight ξ * (fourierL2 (toL2 (logKernelEven K₁)) : ℝ → ℂ) ξ = m_even ξ
    rw [hξ, ← mul_assoc, mul_comm (weight ξ), mul_assoc, mul_inv_cancel₀ (weight_ne_zero ξ), mul_one]
  have hmO_ae : mellinMultOdd K₁ =ᵐ[volume] m_odd := by
    have hto : toL2 (logKernelOdd K₁) = ψO := by
      rw [hlogO, toL2_eq_of_memLp (Lp.memLp ψO), Lp.toLp_coeFn]
    have hF : fourierL2 (toL2 (logKernelOdd K₁)) = toL2 (fun ξ : ℝ => m_odd ξ * (weight ξ)⁻¹) := by
      rw [hto]; simp [ψO]
    have hFcoe : (fourierL2 (toL2 (logKernelOdd K₁)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ => m_odd ξ * (weight ξ)⁻¹ := by
      rw [hF]; exact toL2_coeFn hgO_mem
    filter_upwards [hFcoe] with ξ hξ
    unfold mellinMultOdd
    change weight ξ * (fourierL2 (toL2 (logKernelOdd K₁)) : ℝ → ℂ) ξ = m_odd ξ
    rw [hξ, ← mul_assoc, mul_comm (weight ξ), mul_assoc, mul_inv_cancel₀ (weight_ne_zero ξ), mul_one]
  have hSD : IsSelfDualKernel signFlip K₁ := by
    rw [part1_classification signFlip K₁ hK1_adm]
    refine ⟨hm_even.ae_eq hmE_ae.symm, hm_odd.ae_eq hmO_ae.symm, ?_, ?_⟩
    · filter_upwards [hmE_ae, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hmE_ae, hE_eq]
        with ξ h1 h2 h3
      rw [h1, h2, h3]
    · filter_upwards [hmO_ae, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hmO_ae, hO_eq]
        with ξ h1 h2 h3
      rw [h1, h2, h3]
  refine ⟨K₁, hK1_adm, hSD, hmE_ae, hmO_ae, fun K₂ hK2 h2E h2O => ?_⟩
  have hFE : fourierL2 (toL2 (logKernelEven K₂)) = fourierL2 (toL2 (logKernelEven K₁)) := by
    apply Lp.ext
    filter_upwards [h2E, hmE_ae] with ξ h1 h2
    have heq : mellinMultEven K₂ ξ = mellinMultEven K₁ ξ := h1.trans h2.symm
    exact mul_left_cancel₀ (weight_ne_zero ξ) heq
  have hFO : fourierL2 (toL2 (logKernelOdd K₂)) = fourierL2 (toL2 (logKernelOdd K₁)) := by
    apply Lp.ext
    filter_upwards [h2O, hmO_ae] with ξ h1 h2
    have heq : mellinMultOdd K₂ ξ = mellinMultOdd K₁ ξ := h1.trans h2.symm
    exact mul_left_cancel₀ (weight_ne_zero ξ) heq
  have hlogE_eq : logKernelEven K₂ =ᵐ[volume] logKernelEven K₁ := by
    have h : toL2 (logKernelEven K₂) = toL2 (logKernelEven K₁) := fourierL2.injective hFE
    have hcoe : (toL2 (logKernelEven K₂) : ℝ → ℂ) =ᵐ[volume] (toL2 (logKernelEven K₁) : ℝ → ℂ) := by
      rw [h]
    filter_upwards [toL2_coeFn (logKernelEven_memLp hK2), toL2_coeFn (logKernelEven_memLp hK1_adm), hcoe]
      with u h1 h2 h3
    exact h1.symm.trans (h3.trans h2)
  have hlogO_eq : logKernelOdd K₂ =ᵐ[volume] logKernelOdd K₁ := by
    have h : toL2 (logKernelOdd K₂) = toL2 (logKernelOdd K₁) := fourierL2.injective hFO
    have hcoe : (toL2 (logKernelOdd K₂) : ℝ → ℂ) =ᵐ[volume] (toL2 (logKernelOdd K₁) : ℝ → ℂ) := by
      rw [h]
    filter_upwards [toL2_coeFn (logKernelOdd_memLp hK2), toL2_coeFn (logKernelOdd_memLp hK1_adm), hcoe]
      with u h1 h2 h3
    exact h1.symm.trans (h3.trans h2)
  have hpos : ∀ᵐ u : ℝ, K₂ (Real.exp u) = K₁ (Real.exp u) := by
    filter_upwards [hlogE_eq, hlogO_eq] with u hE hO
    have hexp_ne : ((Real.exp (-u / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have h1 := mul_left_cancel₀ hexp_ne hE
    have h2 := mul_left_cancel₀ hexp_ne hO
    linear_combination (h1 + h2) / 2
  have hneg : ∀ᵐ u : ℝ, K₂ (-Real.exp u) = K₁ (-Real.exp u) := by
    filter_upwards [hlogE_eq, hlogO_eq] with u hE hO
    have hexp_ne : ((Real.exp (-u / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have h1 := mul_left_cancel₀ hexp_ne hE
    have h2 := mul_left_cancel₀ hexp_ne hO
    linear_combination (h2 - h1) / 2
  have hmK2 : AEStronglyMeasurable K₂ volume := by
    have h := hK2.2.aestronglyMeasurable.mul Complex.continuous_ofReal.aestronglyMeasurable
    refine h.congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp [div_mul_cancel₀ _ hxc]
  have hmK1 : AEStronglyMeasurable K₁ volume := by
    have h := hK1_adm.2.aestronglyMeasurable.mul Complex.continuous_ofReal.aestronglyMeasurable
    refine h.congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp [div_mul_cancel₀ _ hxc]
  exact ae_eq_of_exp_ae_eq hmK2 hmK1 hpos hneg

/-! Section 7: Part 3 (Classical Fourier transform membership) -/

lemma continuous_fourierWatsonKernel : Continuous fourierWatsonKernel := by
  unfold fourierWatsonKernel
  exact (continuous_const.sub (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id).neg).mul continuous_const))).div_const _

lemma isAdmissibleKernel_fourier : IsAdmissibleKernel fourierWatsonKernel := by
  refine ⟨by simp [fourierWatsonKernel], ?_⟩
  have hmeas_div : AEStronglyMeasurable (fun x : ℝ => fourierWatsonKernel x / (x : ℂ)) volume := by
    have h1 : Measurable (fun x : ℝ => fourierWatsonKernel x * ((x : ℂ)⁻¹)) :=
      continuous_fourierWatsonKernel.measurable.mul Complex.continuous_ofReal.measurable.inv
    simpa [div_eq_mul_inv] using h1.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas_div]
  have hbound_int : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹ * (2 : ℝ)) volume :=
    integrable_inv_one_add_sq.mul_const 2
  refine hbound_int.mono' (hmeas_div.norm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx0 : x = 0
  · simp [hx0, fourierWatsonKernel]
  · have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hnorm : ‖fourierWatsonKernel x / (x : ℂ)‖ = |Real.sin (Real.pi * x)| / (Real.pi * |x|) := by
      unfold fourierWatsonKernel
      have heq : (1 - Complex.exp ((-(2 * Real.pi * x) : ℝ) * Complex.I)) =
          -(Complex.exp (Complex.I * ((-(2 * Real.pi * x) : ℝ) : ℂ)) - 1) := by
        congr 2; push_cast; ring
      rw [norm_div, norm_div, heq, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Complex.norm_real, Real.norm_eq_abs]
      have hden : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hpi_pos, Complex.norm_I, mul_one]
      rw [hden]
      have hsin : |Real.sin (-(2 * Real.pi * x) / 2)| = |Real.sin (Real.pi * x)| := by
        have : -(2 * Real.pi * x) / 2 = -(Real.pi * x) := by ring
        rw [this, Real.sin_neg, abs_neg]
      rw [hsin]
      field_simp [hpi_pos.ne', (abs_pos.mpr hx0).ne']
    rw [hnorm]
    by_cases hx1 : |x| ≤ 1
    · have hle1 : |Real.sin (Real.pi * x)| / (Real.pi * |x|) ≤ 1 := by
        rw [div_le_one (mul_pos hpi_pos (abs_pos.mpr hx0))]
        have h1 := Real.abs_sin_le_abs (x := Real.pi * x)
        rwa [abs_mul, abs_of_pos hpi_pos] at h1
      have hsq1 : (|Real.sin (Real.pi * x)| / (Real.pi * |x|)) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg (abs_nonneg (Real.sin (Real.pi * x))) (mul_pos hpi_pos (abs_pos.mpr hx0)).le]
      have h12 : (1 : ℝ) ≤ (1 + x ^ 2)⁻¹ * 2 := by
        have hxsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        rw [mul_comm, le_mul_inv_iff₀ (by positivity)]
        linarith
      exact le_trans hsq1 h12
    · push Not at hx1
      have hle2 : |Real.sin (Real.pi * x)| / (Real.pi * |x|) ≤ 1 / |x| := by
        have h1 : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : |x| ≤ Real.pi * |x| := le_mul_of_one_le_left (abs_nonneg x) (by linarith [Real.pi_gt_three])
        calc |Real.sin (Real.pi * x)| / (Real.pi * |x|)
            ≤ 1 / (Real.pi * |x|) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / |x| := one_div_le_one_div_of_le (abs_pos.mpr hx0) h2
      have hsq2 : (|Real.sin (Real.pi * x)| / (Real.pi * |x|)) ^ 2 ≤ 1 / x ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hle2 2
        simpa [div_pow, sq_abs] using this
      have h22 : 1 / x ^ 2 ≤ (1 + x ^ 2)⁻¹ * 2 := by
        have hxsq : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        rw [div_le_iff₀ (by positivity), mul_right_comm, inv_mul_eq_div, div_mul_eq_mul_div,
            le_div_iff₀ (by positivity)]
        nlinarith
      exact le_trans hsq2 h22

lemma hasWatsonKernel_fourier_aux (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (T : L2R →L[ℂ] L2R)
    (K₁ : ℝ → ℂ) (hK : IsAdmissibleKernel K₁)
    (hK_def : ∀ t : ℝ, K₁ t = (1 - Complex.exp ((-(sign * 2 * Real.pi * t) : ℝ) * Complex.I)) /
      (sign * 2 * (Real.pi : ℂ) * Complex.I))
    (hT_schwartz : ∀ φ : SchwartzMap ℝ ℂ,
      (T (φ.toLp 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun t => ∫ x : ℝ, Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I) * φ x) :
    HasWatsonKernel K₁ T := by
  intro f y
  have hK_mem : MemLp (fun x : ℝ => K₁ (x * y) / (x : ℂ)) 2 volume := by
    by_cases hy : y = 0
    · simp only [hy, mul_zero, hK.1, zero_div]; exact MemLp.zero
    · have hbase : MemLp (fun x : ℝ => K₁ (x * y) / ((x * y : ℝ) : ℂ)) 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm]
        · have hint := (memLp_two_iff_integrable_sq_norm hK.2.aestronglyMeasurable).mp hK.2
          simpa using hint.comp_mul_right' hy
        · exact hK.2.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_mul_right hy)
      refine (hbase.const_mul (y : ℂ)).ae_eq (Filter.Eventually.of_forall fun x => ?_)
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
      push_cast; field_simp [hyc]
  let lhsCLM : L2R → ℂ := fun g => ∫ t in (0 : ℝ)..y, (T g : ℝ → ℂ) t
  let rhsCLM : L2R → ℂ := fun g => ∫ x : ℝ, (K₁ (x * y) / (x : ℂ)) * (g : ℝ → ℂ) x
  have hlhs_cont : Continuous lhsCLM := by
    let ind : ℝ → ℂ := (Set.uIoc (0 : ℝ) y).indicator (fun _ => (1 : ℂ))
    have hind : MemLp ind 2 volume := memLp_indicator_const 2 measurableSet_uIoc 1 (Or.inr (by simp))
    have heq : lhsCLM = fun g => (if 0 ≤ y then (1 : ℂ) else -1) * ⟪toL2 ind, T g⟫_ℂ := by
      ext g
      rw [L2.inner_def]
      have h1 : (∫ t : ℝ, ⟪(toL2 ind : ℝ → ℂ) t, (T g : ℝ → ℂ) t⟫_ℂ) =
          ∫ t in Set.uIoc (0 : ℝ) y, (T g : ℝ → ℂ) t := by
        rw [← integral_indicator measurableSet_uIoc]
        refine integral_congr_ae ?_
        filter_upwards [toL2_coeFn hind] with t ht
        rw [ht, RCLike.inner_apply']
        by_cases hmem : t ∈ Set.uIoc 0 y
        · simp [ind, Set.indicator_of_mem hmem]
        · simp [ind, Set.indicator_of_notMem hmem]
      rw [h1]
      by_cases hy : 0 ≤ y
      · simp [lhsCLM, if_pos hy, intervalIntegral.integral_of_le hy, Set.uIoc_of_le hy]
      · push Not at hy
        simp [lhsCLM, if_neg (not_le.mpr hy), intervalIntegral.integral_of_ge hy.le, Set.uIoc_of_ge hy.le]
    rw [heq]
    exact continuous_const.mul (continuous_const.inner T.continuous)
  have hrhs_cont : Continuous rhsCLM := by
    have heq : rhsCLM = fun g => ⟪toL2 (fun x : ℝ => conj (K₁ (x * y) / (x : ℂ))), g⟫_ℂ := by
      ext g
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toL2_coeFn (memLp_conj hK_mem)] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_self_apply]
    rw [heq]
    exact continuous_const.inner continuous_id
  have heq_all : lhsCLM = rhsCLM := by
    refine dense_schwartz_toLp.equalizer hlhs_cont hrhs_cont (funext fun φ => ?_)
    change (∫ t in (0 : ℝ)..y, (T (φ.toLp 2) : ℝ → ℂ) t) =
      ∫ x : ℝ, (K₁ (x * y) / (x : ℂ)) * (φ.toLp 2 : ℝ → ℂ) x
    have hL1 : (∫ t in (0 : ℝ)..y, (T (φ.toLp 2) : ℝ → ℂ) t) =
        ∫ t in (0 : ℝ)..y, ∫ x : ℝ, Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I) * φ x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hT_schwartz φ] with t ht _
      exact ht
    have hR1 : (∫ x : ℝ, (K₁ (x * y) / (x : ℂ)) * (φ.toLp 2 : ℝ → ℂ) x) =
        ∫ x : ℝ, (K₁ (x * y) / (x : ℂ)) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp 2 volume] with x hx
      rw [hx]
    rw [hL1, hR1]
    have hFub : (∫ t in (0 : ℝ)..y, ∫ x : ℝ, Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I) * φ x) =
        ∫ x : ℝ, ∫ t in (0 : ℝ)..y, Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I) * φ x := by
      have hprod : Integrable (Function.uncurry fun t x : ℝ =>
          Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I) * φ x)
          ((volume.restrict (Set.uIoc (0 : ℝ) y)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc (0 : ℝ) y)) :=
          integrableOn_const (hs := by simp) (C := (1 : ℝ))
        have hnorm : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖φ p.2‖)
            ((volume.restrict (Set.uIoc (0 : ℝ) y)).prod volume) :=
          h1.mul_prod φ.integrable.norm
        refine hnorm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
        · have hc : Continuous (fun p : ℝ × ℝ =>
              Complex.exp ((-(sign * 2 * Real.pi * p.2 * p.1) : ℝ) * Complex.I) * φ p.2) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_snd).mul continuous_fst).neg).mul continuous_const)).mul
              (φ.continuous.comp continuous_snd)
          exact hc.aestronglyMeasurable
        · dsimp only [Function.uncurry]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      have hswap := MeasureTheory.integral_integral_swap hprod
      by_cases hy : 0 ≤ y
      · simp only [intervalIntegral.integral_of_le hy]
        rwa [Set.uIoc_of_le hy] at hswap
      · push Not at hy
        simp only [intervalIntegral.integral_of_ge hy.le, integral_neg]
        rw [Set.uIoc_of_ge hy.le] at hswap
        rw [hswap]
    rw [hFub]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    rw [intervalIntegral.integral_mul_const]
    congr 1
    have hc_ne : (-(sign * 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)) ≠ 0 := by
      have hsn : (sign : ℂ) ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsn (by norm_num)) hpi) hxc) Complex.I_ne_zero)
    have hexp_eq : (fun t : ℝ => Complex.exp ((-(sign * 2 * Real.pi * x * t) : ℝ) * Complex.I)) =
        fun t : ℝ => Complex.exp ((-(sign * 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)) * (t : ℂ)) := by
      ext t; congr 1; push_cast; ring
    rw [hexp_eq, integral_exp_mul_complex hc_ne, hK_def (x * y)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have harg : (-(sign * 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)) * (y : ℂ) =
        ((-(sign * 2 * Real.pi * (x * y)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hsn : (sign : ℂ) ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    field_simp [hsn, hpi, hxc, Complex.I_ne_zero]
    ring
  exact congr_fun heq_all f

lemma part3_fourier :
    IsAdmissibleKernel fourierWatsonKernel ∧
    HasWatsonKernel fourierWatsonKernel
      (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap ∧
    HasWatsonKernel (flipKernel true fourierWatsonKernel)
      (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
    IsSelfDualKernel true fourierWatsonKernel := by
  have hadm := isAdmissibleKernel_fourier
  have hF : HasWatsonKernel fourierWatsonKernel
      (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine hasWatsonKernel_fourier_aux 1 (Or.inl rfl) _ fourierWatsonKernel hadm (fun t => by
      simp [fourierWatsonKernel]) (fun φ => ?_)
    have hcoe : (((Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
        (φ.toLp 2 volume) : L2R) : ℝ → ℂ) =ᵐ[volume] ⇑(𝓕 φ : SchwartzMap ℝ ℂ) := by
      have h1 : (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
          (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume := fourierL2_schwartz φ
      rw [h1]; exact (𝓕 φ).coeFn_toLp 2 volume
    filter_upwards [hcoe] with t ht
    rw [ht, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext x; simp only [smul_eq_mul]; congr 2; push_cast; ring
  have hFinv : HasWatsonKernel (flipKernel true fourierWatsonKernel)
      (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine hasWatsonKernel_fourier_aux (-1) (Or.inr rfl) _ (flipKernel true fourierWatsonKernel)
      (isAdmissibleKernel_flip true hadm) (fun t => by
        simp only [flipKernel, if_true, fourierWatsonKernel]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        have harg : (-(2 * Real.pi * -t) : ℝ) = -(-1 * 2 * Real.pi * t) := by ring
        rw [harg]
        field_simp [hpi, Complex.I_ne_zero]
        push_cast; ring) (fun φ => ?_)
    have hcoe : (((Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (φ.toLp 2 volume) : L2R) : ℝ → ℂ) =ᵐ[volume] ⇑(𝓕⁻ φ : SchwartzMap ℝ ℂ) := by
      have h1 : (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (φ.toLp 2 volume) = (𝓕⁻ φ).toLp 2 volume := fourierL2_symm_schwartz φ
      rw [h1]; exact (𝓕⁻ φ).coeFn_toLp 2 volume
    filter_upwards [hcoe] with t ht
    rw [ht, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext x
    simp only [smul_eq_mul]; congr 2; push_cast; ring
  refine ⟨hadm, hF, hFinv, ?_⟩
  refine ⟨_, _, hF, hFinv, ?_, ?_⟩
  · ext1 f; simp
  · ext1 f; simp

end OMA.P_mo_321900_c3

theorem OMA.solution : type_of% @OMA.S_mo_321900_c3.main :=
  ⟨OMA.P_mo_321900_c3.part1_classification,
   OMA.P_mo_321900_c3.part2_realizability,
   OMA.P_mo_321900_c3.part3_fourier⟩


