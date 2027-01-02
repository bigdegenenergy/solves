import OMAStatements.S_mo_191706

open OMA.S_mo_191706
open Set Filter MeasureTheory Topology
open scoped ENat InnerProductSpace

namespace OMA.P_mo_191706

/-! ### Section 1: Basic calculus helpers -/

lemma abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

lemma smooth_ne : smooth ≠ 0 := by simp [smooth]

lemma one_le_smooth : (1 : WithTop ℕ∞) ≤ smooth := by
  change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

lemma two_le_smooth : (2 : WithTop ℕ∞) ≤ smooth := by
  change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

lemma contDiff_deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) :
    ContDiff ℝ smooth (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

lemma intervalIntegral_pos_of_pos_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hpos : ∀ x ∈ Icc a b, 0 < f x) :
    0 < ∫ x in a..b, f x := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable a b)
    (fun x hx => hpos x ⟨hx.1.le, hx.2.le⟩) hab

lemma locallyIntegrable_mul_of_hasCompactSupport {h ρ : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) (hρ : Continuous ρ) (hcs : HasCompactSupport ρ) :
    Integrable (fun x => h x * ρ x) volume := by
  have h := hh.integrable_smul_left_of_hasCompactSupport hρ hcs
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  ring

lemma hcs_mul {f g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => f x * g x) := hg.mul_left

lemma contDiff_smooth_iff {f : ℝ → ℝ} :
    ContDiff ℝ smooth f ↔ ∀ n : ℕ, ContDiff ℝ n f :=
  contDiff_infty

lemma contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) :
    ContDiff ℝ smooth (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) := by
  have hD : ∀ x, HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) = f from funext fun x => (hD x).deriv]
  exact hf

lemma contDiff_sqrt_pos {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) (hpos : ∀ x, 0 < f x) :
    ContDiff ℝ smooth (fun x => Real.sqrt (f x)) := by
  exact hf.sqrt (fun x => (hpos x).ne')

/-! ### Section 2: Properties of bump, kernel0, kernel, width, and scale -/

lemma bump_eq_expNegInvGlue : bump = expNegInvGlue := by
  ext t
  unfold bump expNegInvGlue
  by_cases ht : 0 < t
  · have hnot : ¬ t ≤ 0 := not_le.mpr ht
    simp [ht, hnot, neg_div, one_div]
  · have hle : t ≤ 0 := not_lt.mp ht
    simp [ht, hle]

lemma contDiff_bump : ContDiff ℝ smooth bump := by
  rw [bump_eq_expNegInvGlue]
  exact expNegInvGlue.contDiff

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  rw [bump_eq_expNegInvGlue]
  exact expNegInvGlue.nonneg t

lemma bump_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < bump t := by
  rw [bump_eq_expNegInvGlue]
  exact expNegInvGlue.pos_of_pos ht

lemma bump_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : bump t = 0 := by
  rw [bump_eq_expNegInvGlue]
  exact expNegInvGlue.zero_of_nonpos ht

lemma contDiff_kernel0 : ContDiff ℝ smooth kernel0 := by
  unfold kernel0
  exact (contDiff_bump.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_bump.comp (contDiff_const.sub contDiff_id))

lemma kernel0_nonneg (t : ℝ) : 0 ≤ kernel0 t :=
  mul_nonneg (bump_nonneg _) (bump_nonneg _)

lemma kernel0_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : 0 < kernel0 t := by
  unfold kernel0
  exact mul_pos (bump_pos_of_pos (by linarith [ht.1])) (bump_pos_of_pos (by linarith [ht.2]))

lemma kernel0_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : kernel0 t = 0 := by
  unfold kernel0
  by_cases h1 : t ≤ 1 / 4
  · rw [bump_eq_zero_of_nonpos (by linarith), zero_mul]
  · have h2 : 3 / 4 ≤ t := by
      by_contra hlt
      exact ht ⟨not_le.mp h1, not_le.mp hlt⟩
    rw [bump_eq_zero_of_nonpos (t := 3 / 4 - t) (by linarith), mul_zero]

lemma hasCompactSupport_kernel0 : HasCompactSupport kernel0 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) (fun t ht => ?_)
  have hmem : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    by_contra hnot
    exact ht (kernel0_eq_zero_of_not_mem_Ioo hnot)
  exact ⟨hmem.1.le, hmem.2.le⟩

lemma integral_kernel0_pos : 0 < ∫ s, kernel0 s := by
  have hint : Integrable kernel0 :=
    contDiff_kernel0.continuous.integrable_of_hasCompactSupport hasCompactSupport_kernel0
  rw [integral_pos_iff_support_of_nonneg kernel0_nonneg hint]
  have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Function.support kernel0 := fun t ht =>
    (kernel0_pos_of_mem_Ioo ht).ne'
  have hlt : (0 : ENNReal) < volume (Ioo (1 / 4 : ℝ) (3 / 4)) := by
    rw [Real.volume_Ioo]
    norm_num
  exact lt_of_lt_of_le hlt (measure_mono hsub)

lemma contDiff_kernel : ContDiff ℝ smooth kernel :=
  contDiff_kernel0.div_const _

lemma kernel_nonneg (t : ℝ) : 0 ≤ kernel t :=
  div_nonneg (kernel0_nonneg t) integral_kernel0_pos.le

lemma kernel_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : kernel t = 0 := by
  unfold kernel
  rw [kernel0_eq_zero_of_not_mem_Ioo ht, zero_div]

lemma hasCompactSupport_kernel : HasCompactSupport kernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) (fun t ht => ?_)
  have hmem : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    by_contra hnot
    exact ht (kernel_eq_zero_of_not_mem_Ioo hnot)
  exact ⟨hmem.1.le, hmem.2.le⟩

lemma integral_kernel : ∫ t, kernel t = 1 := by
  unfold kernel
  rw [integral_div, div_self integral_kernel0_pos.ne']

lemma one_le_width : 1 ≤ width := by
  unfold width
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg (fun _ => abs_nonneg _)
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg (fun _ => abs_nonneg _)
  linarith

lemma width_pos : 0 < width := lt_of_lt_of_le zero_lt_one one_le_width

noncomputable def scaledKernel (t : ℝ) : ℝ := kernel (t / width) / width

lemma contDiff_scaledKernel : ContDiff ℝ smooth scaledKernel :=
  (contDiff_kernel.comp (contDiff_id.div_const width)).div_const width

lemma scaledKernel_nonneg (t : ℝ) : 0 ≤ scaledKernel t :=
  div_nonneg (kernel_nonneg _) width_pos.le

lemma scaledKernel_eq_zero_of_not_mem_Ioo {t : ℝ}
    (ht : t ∉ Ioo (width / 4) (3 * width / 4)) : scaledKernel t = 0 := by
  unfold scaledKernel
  have hnot : t / width ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro hmem
    apply ht
    have h1 : width / 4 < t := by
      have := (lt_div_iff₀ width_pos).mp hmem.1
      linarith
    have h2 : t < 3 * width / 4 := by
      have := (div_lt_iff₀ width_pos).mp hmem.2
      linarith
    exact ⟨h1, h2⟩
  rw [kernel_eq_zero_of_not_mem_Ioo hnot, zero_div]

lemma hasCompactSupport_scaledKernel : HasCompactSupport scaledKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := width / 4) (b := 3 * width / 4)) (fun t ht => ?_)
  have hmem : t ∈ Ioo (width / 4) (3 * width / 4) := by
    by_contra hnot
    exact ht (scaledKernel_eq_zero_of_not_mem_Ioo hnot)
  exact ⟨hmem.1.le, hmem.2.le⟩

lemma integral_scaledKernel : ∫ t, scaledKernel t = 1 := by
  unfold scaledKernel
  rw [integral_div]
  have hsub : ∫ t : ℝ, kernel (t / width) = |width| * ∫ s : ℝ, kernel s := by
    have h := Measure.integral_comp_div (g := kernel) width
    simpa [smul_eq_mul] using h
  rw [hsub, abs_of_pos width_pos, integral_kernel, mul_one, div_self width_pos.ne']

lemma deriv_scaledKernel (t : ℝ) :
    deriv scaledKernel t = deriv kernel (t / width) / width ^ 2 := by
  unfold scaledKernel
  have h1 : HasDerivAt (fun x : ℝ => x / width) (1 / width) t :=
    (hasDerivAt_id t).div_const width
  have h2 : HasDerivAt (fun x : ℝ => kernel (x / width))
      (deriv kernel (t / width) * (1 / width)) t :=
    (contDiff_kernel.differentiable smooth_ne _).hasDerivAt.comp t h1
  have h3 : HasDerivAt (fun x : ℝ => kernel (x / width) / width)
      ((deriv kernel (t / width) * (1 / width)) / width) t :=
    h2.div_const width
  refine h3.deriv.trans ?_
  ring

lemma deriv_deriv_scaledKernel (t : ℝ) :
    deriv (deriv scaledKernel) t = deriv (deriv kernel) (t / width) / width ^ 3 := by
  have hEq : deriv scaledKernel = fun x => deriv kernel (x / width) / width ^ 2 :=
    funext deriv_scaledKernel
  rw [hEq]
  have hd : ContDiff ℝ smooth (deriv kernel) := contDiff_deriv_smooth contDiff_kernel
  have h1 : HasDerivAt (fun x : ℝ => x / width) (1 / width) t :=
    (hasDerivAt_id t).div_const width
  have h2 : HasDerivAt (fun x : ℝ => deriv kernel (x / width))
      (deriv (deriv kernel) (t / width) * (1 / width)) t :=
    (hd.differentiable smooth_ne _).hasDerivAt.comp t h1
  have h3 : HasDerivAt (fun x : ℝ => deriv kernel (x / width) / width ^ 2)
      ((deriv (deriv kernel) (t / width) * (1 / width)) / width ^ 2) t :=
    h2.div_const (width ^ 2)
  refine h3.deriv.trans ?_
  ring

lemma integral_abs_deriv_scaledKernel_le : ∫ t, |deriv scaledKernel t| ≤ 1 / 100 := by
  have hEq : (fun t => |deriv scaledKernel t|) =
      fun t => |deriv kernel (t / width)| / width ^ 2 := by
    ext t
    rw [deriv_scaledKernel, abs_div, abs_of_pos (pow_pos width_pos 2)]
  rw [hEq, integral_div]
  have hsub : ∫ t : ℝ, |deriv kernel (t / width)| = |width| * ∫ s : ℝ, |deriv kernel s| := by
    have h := Measure.integral_comp_div (g := fun s => |deriv kernel s|) width
    simpa [smul_eq_mul] using h
  rw [hsub, abs_of_pos width_pos]
  have hw := width_pos
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg (fun _ => abs_nonneg _)
  have hbound : 100 * ∫ s, |deriv kernel s| ≤ width := by
    unfold width
    linarith
  rw [div_le_div_iff₀ (pow_pos hw 2) (by norm_num : (0 : ℝ) < 100)]
  nlinarith [mul_le_mul_of_nonneg_left hbound hw.le]

lemma integral_abs_deriv_deriv_scaledKernel_le :
    ∫ t, |deriv (deriv scaledKernel) t| ≤ 1 / 100 := by
  have hEq : (fun t => |deriv (deriv scaledKernel) t|) =
      fun t => |deriv (deriv kernel) (t / width)| / width ^ 3 := by
    ext t
    rw [deriv_deriv_scaledKernel, abs_div, abs_of_pos (pow_pos width_pos 3)]
  rw [hEq, integral_div]
  have hsub : ∫ t : ℝ, |deriv (deriv kernel) (t / width)| =
      |width| * ∫ s : ℝ, |deriv (deriv kernel) s| := by
    have h := Measure.integral_comp_div (g := fun s => |deriv (deriv kernel) s|) width
    simpa [smul_eq_mul] using h
  rw [hsub, abs_of_pos width_pos]
  have hw1 : 1 ≤ width := one_le_width
  have hw := width_pos
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg (fun _ => abs_nonneg _)
  have hbound : 100 * ∫ s, |deriv (deriv kernel) s| ≤ width := by
    unfold width
    linarith
  have hsq : width ^ 2 ≤ width ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
  rw [div_le_div_iff₀ (pow_pos hw 3) (by norm_num : (0 : ℝ) < 100)]
  nlinarith [mul_le_mul_of_nonneg_left hbound hw.le]

/-! ### Section 3: Properties of b = scale H -/

section ScaleProps

variable {H : ℝ → ℝ}
variable (hHmono : MonotoneOn H (Ici 0))
variable (hHge : ∀ r ≥ 0, 1 ≤ H r)
variable (hHint : IntegrableOn (fun r => (H r)⁻¹) (Ici 0))

noncomputable def envInv (H : ℝ → ℝ) (u : ℝ) : ℝ := (H (max u 0))⁻¹

lemma envInv_antitone (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) :
    Antitone (envInv H) := by
  intro x y hxy
  unfold envInv
  have hx0 : 0 ≤ max x 0 := le_max_right _ _
  have hy0 : 0 ≤ max y 0 := le_max_right _ _
  have hHpos : 0 < H (max x 0) := lt_of_lt_of_le zero_lt_one (hHge _ hx0)
  have hle : H (max x 0) ≤ H (max y 0) := hHmono hx0 hy0 (max_le_max hxy le_rfl)
  exact inv_anti₀ hHpos hle

lemma envInv_pos (hHge : ∀ r ≥ 0, 1 ≤ H r) (u : ℝ) : 0 < envInv H u := by
  unfold envInv
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hHge _ (le_max_right _ _)))

lemma envInv_le_one (hHge : ∀ r ≥ 0, 1 ≤ H r) (u : ℝ) : envInv H u ≤ 1 := by
  unfold envInv
  exact inv_le_one_of_one_le₀ (hHge _ (le_max_right _ _))

lemma locallyIntegrable_envInv (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) :
    LocallyIntegrable (envInv H) volume := by
  exact (envInv_antitone hHmono hHge).locallyIntegrable

noncomputable def scalePos (H : ℝ → ℝ) : ℝ → ℝ :=
  convolution scaledKernel (envInv H) (ContinuousLinearMap.mul ℝ ℝ) volume

lemma scale_eq_scalePos_abs (r : ℝ) : scale H r = scalePos H |r| := by
  unfold scale scalePos convolution
  have h1 : ∀ t, kernel (t / width) / width / H (max (|r| - t) 0) =
      scaledKernel t * envInv H (|r| - t) := by
    intro t
    unfold scaledKernel envInv
    rw [div_eq_mul_inv]
  simp_rw [h1, ContinuousLinearMap.mul_apply']

lemma scale_even (r : ℝ) : scale H (-r) = scale H r := by
  rw [scale_eq_scalePos_abs, scale_eq_scalePos_abs, abs_neg]

lemma scale_eq_const_near_zero {r : ℝ} (hr : |r| < width / 4) :
    scale H r = (H 0)⁻¹ := by
  unfold scale
  have hEq : (fun t => kernel (t / width) / width / H (max (|r| - t) 0)) =
      fun t => scaledKernel t * (H 0)⁻¹ := by
    ext t
    by_cases ht : t ∈ Ioo (width / 4) (3 * width / 4)
    · have hle : |r| - t ≤ 0 := by linarith [ht.1]
      unfold scaledKernel
      rw [max_eq_right hle, div_eq_mul_inv]
    · have hz := scaledKernel_eq_zero_of_not_mem_Ioo ht
      change scaledKernel t / H (max (|r| - t) 0) = scaledKernel t * (H 0)⁻¹
      rw [hz, zero_div, zero_mul]
  rw [hEq, integral_mul_const, integral_scaledKernel, one_mul]

lemma contDiff_scalePos (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) :
    ContDiff ℝ smooth (scalePos H) :=
  hasCompactSupport_scaledKernel.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    contDiff_scaledKernel (locallyIntegrable_envInv hHmono hHge)

lemma contDiff_scale (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) :
    ContDiff ℝ smooth (scale H) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : |r| < width / 4
  · have hEv : scale H =ᶠ[𝓝 r] fun _ => (H 0)⁻¹ := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hr] with x hx
      exact scale_eq_const_near_zero hx
    exact contDiffAt_const.congr_of_eventuallyEq hEv
  · have hne : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hr
      linarith [width_pos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEv : scale H =ᶠ[𝓝 r] fun x => scalePos H (-x) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
        rw [scale_eq_scalePos_abs, abs_of_neg hx]
      exact ((contDiff_scalePos hHmono hHge).comp contDiff_neg).contDiffAt.congr_of_eventuallyEq hEv
    · have hEv : scale H =ᶠ[𝓝 r] scalePos H := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
        rw [scale_eq_scalePos_abs, abs_of_pos hx]
      exact (contDiff_scalePos hHmono hHge).contDiffAt.congr_of_eventuallyEq hEv

lemma scale_lower_bound (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    (H |r|)⁻¹ ≤ scale H r := by
  rw [scale_eq_scalePos_abs]
  unfold scalePos convolution
  have hpt : ∀ t, scaledKernel t * (H |r|)⁻¹ ≤ scaledKernel t * envInv H (|r| - t) := by
    intro t
    by_cases ht : t ∈ Ioo (width / 4) (3 * width / 4)
    · apply mul_le_mul_of_nonneg_left _ (scaledKernel_nonneg t)
      have hsub : |r| - t ≤ |r| := by linarith [ht.1, width_pos]
      have := envInv_antitone hHmono hHge hsub
      simpa [envInv, max_eq_left (abs_nonneg r)] using this
    · rw [scaledKernel_eq_zero_of_not_mem_Ioo ht, zero_mul, zero_mul]
  have hint1 : Integrable (fun t => scaledKernel t * (H |r|)⁻¹) :=
    (contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport
      hasCompactSupport_scaledKernel).mul_const _
  have hint2 : Integrable (fun t => scaledKernel t * envInv H (|r| - t)) := by
    refine Integrable.mono' (g := fun t => scaledKernel t)
      (contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_scaledKernel) ?_ ?_
    · exact contDiff_scaledKernel.continuous.aestronglyMeasurable.mul
        ((envInv_antitone hHmono hHge).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledKernel_nonneg t),
        abs_of_pos (envInv_pos hHge _)]
      exact mul_le_of_le_one_right (scaledKernel_nonneg t) (envInv_le_one hHge _)
  calc (H |r|)⁻¹ = ∫ t, scaledKernel t * (H |r|)⁻¹ := by
        rw [integral_mul_const, integral_scaledKernel, one_mul]
    _ ≤ ∫ t, scaledKernel t * envInv H (|r| - t) := integral_mono hint1 hint2 hpt

lemma scale_pos (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    0 < scale H r :=
  lt_of_lt_of_le (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hHge |r| (abs_nonneg r))))
    (scale_lower_bound hHmono hHge r)

lemma scale_le_one (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    scale H r ≤ 1 := by
  rw [scale_eq_scalePos_abs]
  unfold scalePos convolution
  have hint1 : Integrable (fun t => scaledKernel t * envInv H (|r| - t)) := by
    refine Integrable.mono' (g := scaledKernel)
      (contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_scaledKernel) ?_ ?_
    · exact contDiff_scaledKernel.continuous.aestronglyMeasurable.mul
        ((envInv_antitone hHmono hHge).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledKernel_nonneg t),
        abs_of_pos (envInv_pos hHge _)]
      exact mul_le_of_le_one_right (scaledKernel_nonneg t) (envInv_le_one hHge _)
  have hint2 : Integrable scaledKernel :=
    contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport hasCompactSupport_scaledKernel
  calc ∫ t, (ContinuousLinearMap.mul ℝ ℝ) (scaledKernel t) (envInv H (|r| - t))
      ≤ ∫ t, scaledKernel t := by
        apply integral_mono hint1 hint2
        intro t
        simp only [ContinuousLinearMap.mul_apply']
        exact mul_le_of_le_one_right (scaledKernel_nonneg t) (envInv_le_one hHge _)
    _ = 1 := integral_scaledKernel

lemma abs_deriv_scalePos_le (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    |deriv (scalePos H) r| ≤ 1 / 100 := by
  have hderiv : HasDerivAt (scalePos H)
      (convolution (deriv scaledKernel) (envInv H) (ContinuousLinearMap.mul ℝ ℝ) volume r) r :=
    hasCompactSupport_scaledKernel.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (contDiff_scaledKernel.of_le (by first | exact one_le_smooth | exact two_le_smooth)) (locallyIntegrable_envInv hHmono hHge) r
  rw [hderiv.deriv]
  unfold convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hint : Integrable (fun t => |deriv scaledKernel t|) := by
    have hd : ContDiff ℝ smooth (deriv scaledKernel) := contDiff_deriv_smooth contDiff_scaledKernel
    exact (hd.continuous.abs).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledKernel.deriv.comp_left abs_zero)
  calc |∫ t, deriv scaledKernel t * envInv H (r - t)|
      ≤ ∫ t, |deriv scaledKernel t * envInv H (r - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |deriv scaledKernel t| := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) hint
        filter_upwards with t
        rw [abs_mul, abs_of_pos (envInv_pos hHge _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (envInv_le_one hHge _)
    _ ≤ 1 / 100 := integral_abs_deriv_scaledKernel_le

lemma abs_deriv_deriv_scalePos_le (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r)
    (r : ℝ) : |deriv (deriv (scalePos H)) r| ≤ 1 / 100 := by
  have hEq : deriv (scalePos H) =
      convolution (deriv scaledKernel) (envInv H) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext x
    exact (hasCompactSupport_scaledKernel.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (contDiff_scaledKernel.of_le (by first | exact one_le_smooth | exact two_le_smooth)) (locallyIntegrable_envInv hHmono hHge) x).deriv
  rw [hEq]
  have hd : ContDiff ℝ smooth (deriv scaledKernel) := contDiff_deriv_smooth contDiff_scaledKernel
  have hderiv : HasDerivAt
      (convolution (deriv scaledKernel) (envInv H) (ContinuousLinearMap.mul ℝ ℝ) volume)
      (convolution (deriv (deriv scaledKernel)) (envInv H) (ContinuousLinearMap.mul ℝ ℝ) volume r)
      r :=
    hasCompactSupport_scaledKernel.deriv.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (hd.of_le (by first | exact one_le_smooth | exact two_le_smooth)) (locallyIntegrable_envInv hHmono hHge) r
  rw [hderiv.deriv]
  unfold convolution
  simp only [ContinuousLinearMap.mul_apply']
  have hint : Integrable (fun t => |deriv (deriv scaledKernel) t|) := by
    have hdd : ContDiff ℝ smooth (deriv (deriv scaledKernel)) := contDiff_deriv_smooth hd
    exact (hdd.continuous.abs).integrable_of_hasCompactSupport
      (hasCompactSupport_scaledKernel.deriv.deriv.comp_left abs_zero)
  calc |∫ t, deriv (deriv scaledKernel) t * envInv H (r - t)|
      ≤ ∫ t, |deriv (deriv scaledKernel) t * envInv H (r - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |deriv (deriv scaledKernel) t| := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) hint
        filter_upwards with t
        rw [abs_mul, abs_of_pos (envInv_pos hHge _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (envInv_le_one hHge _)
    _ ≤ 1 / 100 := integral_abs_deriv_deriv_scaledKernel_le

lemma abs_deriv_scale_le (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    |deriv (scale H) r| ≤ 1 / 100 := by
  by_cases hr : |r| < width / 4
  · have hEv : scale H =ᶠ[𝓝 r] fun _ => (H 0)⁻¹ := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hr] with x hx
      exact scale_eq_const_near_zero hx
    rw [hEv.deriv_eq, deriv_const, abs_zero]
    norm_num
  · have hne : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hr
      linarith [width_pos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEv : scale H =ᶠ[𝓝 r] fun x => scalePos H (-x) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
        rw [scale_eq_scalePos_abs, abs_of_neg hx]
      rw [hEv.deriv_eq, deriv_comp_neg, abs_neg]
      exact abs_deriv_scalePos_le hHmono hHge (-r)
    · have hEv : scale H =ᶠ[𝓝 r] scalePos H := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
        rw [scale_eq_scalePos_abs, abs_of_pos hx]
      rw [hEv.deriv_eq]
      exact abs_deriv_scalePos_le hHmono hHge r

lemma abs_deriv_deriv_scale_le (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r)
    (r : ℝ) : |deriv (deriv (scale H)) r| ≤ 1 / 100 := by
  by_cases hr : |r| < width / 4
  · have hEv : scale H =ᶠ[𝓝 r] fun _ => (H 0)⁻¹ := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hr] with x hx
      exact scale_eq_const_near_zero hx
    have hEv' : deriv (scale H) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [hEv.eventuallyEq_nhds] with x hx
      rw [hx.deriv_eq, deriv_const]
    rw [hEv'.deriv_eq, deriv_const, abs_zero]
    norm_num
  · have hne : r ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hr
      linarith [width_pos]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hEv : deriv (scale H) =ᶠ[𝓝 r] fun x => -deriv (scalePos H) (-x) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
        have hloc : scale H =ᶠ[𝓝 x] fun y => scalePos H (-y) := by
          filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
          rw [scale_eq_scalePos_abs, abs_of_neg hy]
        rw [hloc.deriv_eq, deriv_comp_neg]
      rw [hEv.deriv_eq, deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact abs_deriv_deriv_scalePos_le hHmono hHge (-r)
    · have hEv : deriv (scale H) =ᶠ[𝓝 r] deriv (scalePos H) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
        have hloc : scale H =ᶠ[𝓝 x] scalePos H := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          rw [scale_eq_scalePos_abs, abs_of_pos hy]
        exact hloc.deriv_eq
      rw [hEv.deriv_eq]
      exact abs_deriv_deriv_scalePos_le hHmono hHge r

lemma integrable_scale (hHmono : MonotoneOn H (Ici 0)) (hHge : ∀ r ≥ 0, 1 ≤ H r)
    (hHint : IntegrableOn (fun r => (H r)⁻¹) (Ici 0)) : Integrable (scale H) := by
  have hcont : Continuous (scale H) := (contDiff_scale hHmono hHge).continuous
  have hIci_w : IntegrableOn (scale H) (Ici width) := by
    have hshift : IntegrableOn (fun r => (H (r - width))⁻¹) (Ici width) := by
      have h0 := (integrable_indicator_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hHint
      have h := (h0.comp_sub_right width).integrableOn (s := Ici width)
      refine h.congr_fun (fun r hr => ?_) measurableSet_Ici
      have hr' : r - width ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp hr))
      simp only [Set.indicator_of_mem hr']
    refine hshift.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_eq_abs, abs_of_pos (scale_pos hHmono hHge r)]
    rw [scale_eq_scalePos_abs, abs_of_nonneg (le_trans width_pos.le hr)]
    unfold scalePos convolution
    have hint1 : Integrable (fun t => scaledKernel t * envInv H (r - t)) := by
      refine Integrable.mono' (g := scaledKernel)
        (contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport
          hasCompactSupport_scaledKernel) ?_ ?_
      · exact contDiff_scaledKernel.continuous.aestronglyMeasurable.mul
          ((envInv_antitone hHmono hHge).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledKernel_nonneg t),
          abs_of_pos (envInv_pos hHge _)]
        exact mul_le_of_le_one_right (scaledKernel_nonneg t) (envInv_le_one hHge _)
    have hint2 : Integrable (fun t => scaledKernel t * (H (r - width))⁻¹) :=
      (contDiff_scaledKernel.continuous.integrable_of_hasCompactSupport
        hasCompactSupport_scaledKernel).mul_const _
    calc ∫ t, (ContinuousLinearMap.mul ℝ ℝ) (scaledKernel t) (envInv H (r - t))
        ≤ ∫ t, scaledKernel t * (H (r - width))⁻¹ := by
          apply integral_mono hint1 hint2
          intro t
          simp only [ContinuousLinearMap.mul_apply']
          by_cases ht : t ∈ Ioo (width / 4) (3 * width / 4)
          · apply mul_le_mul_of_nonneg_left _ (scaledKernel_nonneg t)
            have hle : r - width ≤ r - t := by linarith [ht.2, width_pos]
            have hsub0 : 0 ≤ r - width := sub_nonneg.mpr hr
            have := envInv_antitone hHmono hHge hle
            simpa [envInv, max_eq_left hsub0] using this
          · rw [scaledKernel_eq_zero_of_not_mem_Ioo ht, zero_mul, zero_mul]
      _ = (H (r - width))⁻¹ := by
          rw [integral_mul_const, integral_scaledKernel, one_mul]
  have hIci0 : IntegrableOn (scale H) (Ici 0) := by
    have hsub : Ici (0 : ℝ) = Icc 0 width ∪ Ici width := by
      ext x
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hx
        by_cases hxw : x ≤ width
        · exact Or.inl ⟨hx, hxw⟩
        · exact Or.inr (le_of_not_ge hxw)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact le_trans width_pos.le hx
    rw [hsub]
    exact (hcont.integrableOn_Icc).union hIci_w
  have hIic0 : IntegrableOn (scale H) (Iic 0) := by
    have h0 := (integrable_indicator_iff (measurableSet_Ici (a := (0 : ℝ)))).mpr hIci0
    have h := (h0.comp_neg).integrableOn (s := Iic 0)
    refine h.congr_fun (fun r hr => ?_) measurableSet_Iic
    have hr' : -r ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hr))
    simp only [Set.indicator_of_mem hr', scale_even]
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hIic0.union hIci0

end ScaleProps

/-! ### Section 4: Properties of phase, radius, height, gaussianCurvature, surface -/

section RadiusProps

variable {b : ℝ → ℝ}
variable (hbSmooth : ContDiff ℝ smooth b)
variable (hbPos : ∀ r, 0 < b r)
variable (hbLe : ∀ r, b r ≤ 1)
variable (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100)
variable (hbDeriv2 : ∀ r, |deriv (deriv b) r| ≤ 1 / 100)

lemma contDiff_phase (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r) :
    ContDiff ℝ smooth (phase b) :=
  contDiff_primitive (hbSmooth.inv (fun r => (hbPos r).ne'))

lemma deriv_phase (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r) (r : ℝ) :
    deriv (phase b) r = (b r)⁻¹ := by
  unfold phase
  have hcont : Continuous (fun t => (b t)⁻¹) := hbSmooth.continuous.inv₀ (fun t => (hbPos t).ne')
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv

lemma contDiff_radius (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r) :
    ContDiff ℝ smooth (radius b) := by
  unfold radius
  exact hbSmooth.mul (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_phase hbSmooth hbPos))))

lemma radius_lower (hbPos : ∀ r, 0 < b r) (r : ℝ) : (7 / 4 : ℝ) * b r ≤ radius b r := by
  unfold radius
  have hsin : -1 ≤ Real.sin (phase b r) := Real.neg_one_le_sin _
  nlinarith [hbPos r]

lemma radius_upper (hbPos : ∀ r, 0 < b r) (r : ℝ) : radius b r ≤ (9 / 4 : ℝ) * b r := by
  unfold radius
  have hsin : Real.sin (phase b r) ≤ 1 := Real.sin_le_one _
  nlinarith [hbPos r]

lemma radius_pos (hbPos : ∀ r, 0 < b r) (r : ℝ) : 0 < radius b r :=
  lt_of_lt_of_le (by linarith [hbPos r]) (radius_lower hbPos r)

lemma deriv_radius (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r) (r : ℝ) :
    deriv (radius b) r =
      deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        (1 / 4 : ℝ) * Real.cos (phase b r) := by
  unfold radius
  have hbD : HasDerivAt b (deriv b r) r := (hbSmooth.differentiable smooth_ne r).hasDerivAt
  have hpD : HasDerivAt (phase b) (b r)⁻¹ r := by
    have h := ((contDiff_phase hbSmooth hbPos).differentiable smooth_ne r).hasDerivAt
    rwa [deriv_phase hbSmooth hbPos r] at h
  have hsinD : HasDerivAt (fun x => Real.sin (phase b x)) (Real.cos (phase b r) * (b r)⁻¹) r :=
    (Real.hasDerivAt_sin (phase b r)).comp r hpD
  have hfacD : HasDerivAt (fun x => 2 + (1 / 4 : ℝ) * Real.sin (phase b x))
      ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹)) r := by
    exact (hsinD.const_mul (1 / 4 : ℝ)).const_add 2
  refine (hbD.fun_mul hfacD).deriv.trans ?_
  have hne : b r ≠ 0 := (hbPos r).ne'
  field_simp

lemma abs_deriv_radius_lt (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100) (r : ℝ) :
    |deriv (radius b) r| < 1 / 2 := by
  rw [deriv_radius hbSmooth hbPos r]
  have hsin : |Real.sin (phase b r)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos (phase b r)| ≤ 1 := Real.abs_cos_le_one _
  have hfac : |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 9 / 4 := by
    calc |2 + (1 / 4 : ℝ) * Real.sin (phase b r)|
        ≤ |2| + |(1 / 4 : ℝ) * Real.sin (phase b r)| := abs_add_le _ _
      _ = 2 + (1 / 4 : ℝ) * |Real.sin (phase b r)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ 9 / 4 := by linarith
  calc |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
          (1 / 4 : ℝ) * Real.cos (phase b r)|
      ≤ |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| +
          |(1 / 4 : ℝ) * Real.cos (phase b r)| := abs_add_le _ _
    _ = |deriv b r| * |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| +
          (1 / 4 : ℝ) * |Real.cos (phase b r)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ (1 / 100) * (9 / 4) + (1 / 4) * 1 := by
        gcongr
        exact hbDeriv r
    _ < 1 / 2 := by norm_num

lemma deriv_deriv_radius (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r) (r : ℝ) :
    deriv (deriv (radius b)) r =
      deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        (deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
          (1 / 4 : ℝ) * Real.sin (phase b r)) / b r := by
  have hEq : deriv (radius b) = fun x =>
      deriv b x * (2 + (1 / 4 : ℝ) * Real.sin (phase b x)) +
        (1 / 4 : ℝ) * Real.cos (phase b x) := funext (deriv_radius hbSmooth hbPos)
  rw [hEq]
  have hbd : ContDiff ℝ smooth (deriv b) := contDiff_deriv_smooth hbSmooth
  have hbdD : HasDerivAt (deriv b) (deriv (deriv b) r) r :=
    (hbd.differentiable smooth_ne r).hasDerivAt
  have hpD : HasDerivAt (phase b) (b r)⁻¹ r := by
    have h := ((contDiff_phase hbSmooth hbPos).differentiable smooth_ne r).hasDerivAt
    rwa [deriv_phase hbSmooth hbPos r] at h
  have hsinD : HasDerivAt (fun x => Real.sin (phase b x)) (Real.cos (phase b r) * (b r)⁻¹) r :=
    (Real.hasDerivAt_sin (phase b r)).comp r hpD
  have hcosD : HasDerivAt (fun x => Real.cos (phase b x)) (-Real.sin (phase b r) * (b r)⁻¹) r :=
    (Real.hasDerivAt_cos (phase b r)).comp r hpD
  have hfacD : HasDerivAt (fun x => 2 + (1 / 4 : ℝ) * Real.sin (phase b x))
      ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹)) r := by
    exact (hsinD.const_mul (1 / 4 : ℝ)).const_add 2
  refine ((hbdD.fun_mul hfacD).fun_add (hcosD.const_mul (1 / 4 : ℝ))).deriv.trans ?_
  have hne : b r ≠ 0 := (hbPos r).ne'
  field_simp
  try ring

lemma abs_gaussianCurvature_le (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbLe : ∀ r, b r ≤ 1) (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100)
    (hbDeriv2 : ∀ r, |deriv (deriv b) r| ≤ 1 / 100) (r : ℝ) :
    |gaussianCurvature (radius b) r| ≤ (b r)⁻¹ ^ 2 := by
  unfold gaussianCurvature
  rw [abs_div, abs_neg, abs_of_pos (radius_pos hbPos r), deriv_deriv_radius hbSmooth hbPos r]
  have hbr : 0 < b r := hbPos r
  have hbr1 : b r ≤ 1 := hbLe r
  have har : (7 / 4 : ℝ) * b r ≤ radius b r := radius_lower hbPos r
  have hsin : |Real.sin (phase b r)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos (phase b r)| ≤ 1 := Real.abs_cos_le_one _
  have hfac : |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 9 / 4 := by
    calc |2 + (1 / 4 : ℝ) * Real.sin (phase b r)|
        ≤ |2| + |(1 / 4 : ℝ) * Real.sin (phase b r)| := abs_add_le _ _
      _ = 2 + (1 / 4 : ℝ) * |Real.sin (phase b r)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ 9 / 4 := by linarith
  have hnum1 : |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| ≤ 9 / 400 := by
    rw [abs_mul]
    calc |deriv (deriv b) r| * |2 + (1 / 4 : ℝ) * Real.sin (phase b r)|
        ≤ (1 / 100) * (9 / 4) := by gcongr; exact hbDeriv2 r
      _ = 9 / 400 := by norm_num
  have hnum2 : |deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
      (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 101 / 400 := by
    calc |deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) - (1 / 4 : ℝ) * Real.sin (phase b r)|
        ≤ |deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r))| +
            |(1 / 4 : ℝ) * Real.sin (phase b r)| := abs_sub_le_add _ _
      _ = |deriv b r| * ((1 / 4 : ℝ) * |Real.cos (phase b r)|) +
            (1 / 4 : ℝ) * |Real.sin (phase b r)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (1 / 100) * ((1 / 4 : ℝ) * 1) + (1 / 4 : ℝ) * 1 := by
          gcongr
          exact hbDeriv r
      _ = 101 / 400 := by norm_num
  have hnum : |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
      (deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
        (1 / 4 : ℝ) * Real.sin (phase b r)) / b r| ≤ 1 / b r := by
    calc |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
            (deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
              (1 / 4 : ℝ) * Real.sin (phase b r)) / b r|
        ≤ |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| +
            |(deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
              (1 / 4 : ℝ) * Real.sin (phase b r)) / b r| := abs_add_le _ _
      _ ≤ 9 / 400 + (101 / 400) / b r := by
          rw [abs_div, abs_of_pos hbr]
          gcongr
      _ ≤ (9 / 400) / b r + (101 / 400) / b r := by
          have : (9 / 400 : ℝ) ≤ (9 / 400) / b r := by
            rw [le_div_iff₀ hbr]; nlinarith
          linarith
      _ ≤ 1 / b r := by
          rw [← add_div]
          gcongr
          norm_num
  calc |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
          (deriv b r * ((1 / 4 : ℝ) * Real.cos (phase b r)) -
            (1 / 4 : ℝ) * Real.sin (phase b r)) / b r| / radius b r
      ≤ (1 / b r) / ((7 / 4 : ℝ) * b r) := by
        apply div_le_div₀ (by positivity) hnum (by positivity) har
    _ ≤ (b r)⁻¹ ^ 2 := by
        have h : (1 / b r) / ((7 / 4 : ℝ) * b r) = 4 / 7 * (b r)⁻¹ ^ 2 := by
          field_simp
        rw [h]
        nlinarith [pow_pos (inv_pos.mpr hbr) 2]

lemma contDiff_height {a : ℝ → ℝ} (haSmooth : ContDiff ℝ smooth a)
    (haDeriv : ∀ r, |deriv a r| < 1 / 2) : ContDiff ℝ smooth (height a) := by
  unfold height
  apply contDiff_primitive
  apply contDiff_sqrt_pos
  · exact contDiff_const.sub ((contDiff_deriv_smooth haSmooth).pow 2)
  · intro r
    have h := haDeriv r
    rw [abs_lt] at h
    nlinarith

lemma deriv_height {a : ℝ → ℝ} (haSmooth : ContDiff ℝ smooth a)
    (haDeriv : ∀ r, |deriv a r| < 1 / 2) (r : ℝ) :
    deriv (height a) r = Real.sqrt (1 - (deriv a r) ^ 2) := by
  unfold height
  have hcont : Continuous (fun t => Real.sqrt (1 - (deriv a t) ^ 2)) :=
    (contDiff_const.sub ((contDiff_deriv_smooth haSmooth).pow 2)).continuous.sqrt
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv

lemma deriv_radius_sq_add_deriv_height_sq {a : ℝ → ℝ} (haSmooth : ContDiff ℝ smooth a)
    (haDeriv : ∀ r, |deriv a r| < 1 / 2) (r : ℝ) :
    (deriv a r) ^ 2 + (deriv (height a) r) ^ 2 = 1 := by
  rw [deriv_height haSmooth haDeriv r, Real.sq_sqrt]
  · ring
  · have h := haDeriv r
    rw [abs_lt] at h
    nlinarith

lemma isClosedEmbedding_surface {a : ℝ → ℝ} (haSmooth : ContDiff ℝ smooth a)
    (haPos : ∀ r, 0 < a r) (haDeriv : ∀ r, |deriv a r| < 1 / 2) :
    IsClosedEmbedding (surface a) := by
  have hdh : ∀ r, (1 / 2 : ℝ) ≤ deriv (height a) r := by
    intro r
    rw [deriv_height haSmooth haDeriv r]
    have h := haDeriv r
    rw [abs_lt] at h
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 - (deriv a r) ^ 2 := by nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  have hhSmooth := contDiff_height haSmooth haDeriv
  have hhDiff : Differentiable ℝ (height a) := hhSmooth.differentiable smooth_ne
  have hhLip : ∀ x y, x ≤ y → (1 / 2 : ℝ) * (y - x) ≤ height a y - height a x := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (height a) hlt
        hhSmooth.continuous.continuousOn (fun z _ => hhDiff.differentiableAt.differentiableWithinAt)
      have h1 := hdh c
      rw [hc, le_div_iff₀ (sub_pos.mpr hlt)] at h1
      linarith
  have hhStrict : StrictMono (height a) := by
    intro x y hlt
    have := hhLip x y hlt.le
    linarith
  have hhTop : Tendsto (height a) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun x => height a 0 + (1 / 2 : ℝ) * x) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      linarith [hhLip 0 x hx]
    · exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  have hhBot : Tendsto (height a) atBot atBot := by
    refine tendsto_atBot_mono' atBot (f₁ := fun x => height a 0 + (1 / 2 : ℝ) * x) ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      linarith [hhLip x 0 hx]
    · exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot (by norm_num))
  have hhSurj : Function.Surjective (height a) :=
    hhSmooth.continuous.surjective hhTop hhBot
  have hhHomeo : ∃ e : ℝ ≃ₜ ℝ, (e : ℝ → ℝ) = height a := by
    let e := StrictMono.orderIsoOfSurjective (height a) hhStrict hhSurj
    exact ⟨e.toHomeomorph, rfl⟩
  rcases hhHomeo with ⟨e, he⟩
  have heInv : ∀ z, height a (e.symm z) = z := by
    intro z
    rw [← he]
    exact e.apply_symm_apply z
  have heLeft : ∀ r, e.symm (height a r) = r := by
    intro r
    rw [← he]
    exact e.symm_apply_apply r
  have hcont : Continuous (surface a) := by
    unfold surface
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (haSmooth.continuous.comp continuous_fst).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact (haSmooth.continuous.comp continuous_fst).mul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · exact hhSmooth.continuous.comp continuous_fst
  have hinj : Function.Injective (surface a) := by
    rintro ⟨r₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨r₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ hEq
    unfold surface at hEq
    simp only [Prod.mk.injEq] at hEq
    have hr : r₁ = r₂ := hhStrict.injective hEq.2.2
    subst hr
    have hne : a r₁ ≠ 0 := (haPos r₁).ne'
    have hx : x₁ = x₂ := mul_left_cancel₀ hne hEq.1
    have hy : y₁ = y₂ := mul_left_cancel₀ hne hEq.2.1
    subst hx hy
    rfl
  have hrange : Set.range (surface a) =
      {p : ℝ × ℝ × ℝ | (p.1 / a (e.symm p.2.2)) ^ 2 + (p.2.1 / a (e.symm p.2.2)) ^ 2 = 1} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨r, ⟨⟨u, v⟩, huv⟩⟩, hEq⟩
      unfold surface at hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rw [heLeft r, mul_div_cancel_left₀ _ (haPos r).ne', mul_div_cancel_left₀ _ (haPos r).ne']
      exact huv
    · intro hEq
      refine ⟨⟨e.symm z, ⟨(x / a (e.symm z), y / a (e.symm z)), hEq⟩⟩, ?_⟩
      unfold surface
      simp only [Prod.mk.injEq]
      have hne := (haPos (e.symm z)).ne'
      exact ⟨by field_simp, by field_simp, heInv z⟩
  have hclosed : IsClosed (Set.range (surface a)) := by
    rw [hrange]
    have hfc : Continuous (fun p : ℝ × ℝ × ℝ =>
        (p.1 / a (e.symm p.2.2)) ^ 2 + (p.2.1 / a (e.symm p.2.2)) ^ 2) := by
      have hcomp : Continuous (fun p : ℝ × ℝ × ℝ => a (e.symm p.2.2)) :=
        haSmooth.continuous.comp (e.symm.continuous.comp (continuous_snd.comp continuous_snd))
      have hne : ∀ p : ℝ × ℝ × ℝ, a (e.symm p.2.2) ≠ 0 := fun p => (haPos _).ne'
      exact ((continuous_fst.div hcomp hne).pow 2).add
        (((continuous_fst.comp continuous_snd).div hcomp hne).pow 2)
    exact isClosed_eq hfc continuous_const
  let g : Set.range (surface a) → ℝ × UnitCircle := fun p =>
    ⟨e.symm p.1.2.2, ⟨(p.1.1 / a (e.symm p.1.2.2), p.1.2.1 / a (e.symm p.1.2.2)), by
      exact (Set.ext_iff.mp hrange p.1).mp p.2⟩⟩
  have hg_cont : Continuous g := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact e.symm.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    · exact (continuous_fst.comp continuous_subtype_val).div
        (haSmooth.continuous.comp (e.symm.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
        (fun p => (haPos _).ne')
    · exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div
        (haSmooth.continuous.comp (e.symm.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
        (fun p => (haPos _).ne')
  have hg_left : ∀ q, g ⟨surface a q, ⟨q, rfl⟩⟩ = q := by
    rintro ⟨r, ⟨⟨u, v⟩, huv⟩⟩
    ext
    · exact heLeft r
    · simp [g, surface, heLeft, mul_div_cancel_left₀ _ (haPos r).ne']
    · simp [g, surface, heLeft, mul_div_cancel_left₀ _ (haPos r).ne']
  let rf : ℝ × UnitCircle → Set.range (surface a) := fun q => ⟨surface a q, ⟨q, rfl⟩⟩
  have hrf : Continuous rf := hcont.subtype_mk _
  have hcomp : g ∘ rf = id := funext hg_left
  have hE : Topology.IsEmbedding rf :=
    Topology.IsEmbedding.of_comp hrf hg_cont (by rw [hcomp]; exact Topology.IsEmbedding.id)
  have hE2 : Topology.IsEmbedding (surface a) := Topology.IsEmbedding.subtypeVal.comp hE
  exact ⟨hE2, hclosed⟩

end RadiusProps

/-! ### Section 5: Key 1D radial inequality (IBP trick) and Clause A -/

section RadialInequality

/-- Key 1D oscillation inequality: for any C^2 function w on [A, B],
    ∫_A^B |w'| ≤ 10 ∫_A^B |a'| |w'| + 2 ∫_A^B a |w''| + 2 b(B) |w'(B)| + 2 b(A) |w'(A)|. -/
lemma radial_L1_deriv_bound {b : ℝ → ℝ}
    (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100)
    {w : ℝ → ℝ} (hwSmooth : ContDiff ℝ 2 w) {A B : ℝ} (hAB : A ≤ B) :
    ∫ r in A..B, |deriv w r| ≤
      10 * (∫ r in A..B, |deriv (radius b) r| * |deriv w r|) +
      2 * (∫ r in A..B, radius b r * |deriv (deriv w) r|) +
      2 * b B * |deriv w B| + 2 * b A * |deriv w A| := by
  let a := radius b
  let φ := phase b
  let g : ℝ → ℝ := fun r => b r * Real.sin (φ r) * Real.cos (φ r)
  have hφSmooth : ContDiff ℝ smooth φ := contDiff_phase hbSmooth hbPos
  have hgDeriv : ∀ r, HasDerivAt g
      (deriv b r * Real.sin (φ r) * Real.cos (φ r) +
        (Real.cos (φ r) ^ 2 - Real.sin (φ r) ^ 2)) r := by
    intro r
    have hbD : HasDerivAt b (deriv b r) r := (hbSmooth.differentiable smooth_ne r).hasDerivAt
    have hpD : HasDerivAt φ (b r)⁻¹ r := by
      have h := (hφSmooth.differentiable smooth_ne r).hasDerivAt
      rwa [deriv_phase hbSmooth hbPos r] at h
    have hsinD : HasDerivAt (fun x => Real.sin (φ x)) (Real.cos (φ r) * (b r)⁻¹) r :=
      (Real.hasDerivAt_sin (φ r)).comp r hpD
    have hcosD : HasDerivAt (fun x => Real.cos (φ x)) (-Real.sin (φ r) * (b r)⁻¹) r :=
      (Real.hasDerivAt_cos (φ r)).comp r hpD
    refine ((hbD.fun_mul hsinD).fun_mul hcosD).congr_deriv ?_
    have hne : b r ≠ 0 := (hbPos r).ne'
    field_simp [hne]
    ring
  have hgBound : ∀ r, |g r| ≤ b r := by
    intro r
    dsimp [g]
    rw [abs_mul, abs_mul, abs_of_pos (hbPos r)]
    have h1 : |Real.sin (φ r)| * |Real.cos (φ r)| ≤ 1 :=
      mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 := mul_le_mul_of_nonneg_left h1 (hbPos r).le
    rw [mul_one, ← mul_assoc] at h2
    exact h2
  have hw1Cont : Continuous (deriv w) :=
    (hwSmooth.continuous_deriv (by norm_num))
  have hw2Cont : Continuous (deriv (deriv w)) := by
    have hw1 : ContDiff ℝ 1 (deriv w) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w by
        rw [one_add_one_eq_two]; exact hwSmooth)).2.2
    exact hw1.continuous_deriv le_rfl
  have haCont : Continuous a := (contDiff_radius hbSmooth hbPos).continuous
  have ha'Cont : Continuous (deriv a) :=
    (contDiff_radius hbSmooth hbPos).continuous_deriv one_le_smooth
  -- Show (81 / 100) * ∫ |w'| ≤ 8 ∫ |a'| |w'| + ∫ a |w''| + b B |w' B| + b A |w' A| + C * δ for all δ > 0
  have hmain : (81 / 100 : ℝ) * (∫ r in A..B, |deriv w r|) ≤
      8 * (∫ r in A..B, |deriv a r| * |deriv w r|) +
      (∫ r in A..B, a r * |deriv (deriv w) r|) +
      b B * |deriv w B| + b A * |deriv w A| := by
    apply le_of_forall_pos_le_add
    intro ε hε
    -- Choose δ > 0 small enough
    let M : ℝ := 8 * (∫ r in A..B, |deriv a r|) + b B + b A + 1
    have hMpos : 0 < M := by
      have h1 : 0 ≤ ∫ r in A..B, |deriv a r| :=
        intervalIntegral.integral_nonneg hAB (fun _ _ => abs_nonneg _)
      linarith [hbPos B, hbPos A]
    let δ : ℝ := ε / M
    have hδpos : 0 < δ := div_pos hε hMpos
    let ψ : ℝ → ℝ := fun r => Real.sqrt ((deriv w r) ^ 2 + δ ^ 2)
    have hψpos : ∀ r, 0 < ψ r := fun r => Real.sqrt_pos.mpr (by positivity)
    have hψ_ge : ∀ r, |deriv w r| ≤ ψ r := by
      intro r
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hψ_le : ∀ r, ψ r ≤ |deriv w r| + δ := by
      intro r
      apply Real.sqrt_le_iff.mpr
      refine ⟨add_nonneg (abs_nonneg _) hδpos.le, ?_⟩
      have : (deriv w r) ^ 2 = |deriv w r| ^ 2 := (sq_abs _).symm
      nlinarith [mul_nonneg (abs_nonneg (deriv w r)) hδpos.le]
    have hψDeriv : ∀ r, HasDerivAt ψ (deriv w r * deriv (deriv w) r / ψ r) r := by
      intro r
      have hw1 : ContDiff ℝ 1 (deriv w) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w by
          rw [one_add_one_eq_two]; exact hwSmooth)).2.2
      have hw1D : HasDerivAt (deriv w) (deriv (deriv w) r) r :=
        (hw1.differentiable one_ne_zero r).hasDerivAt
      have hsqD : HasDerivAt (fun x => (deriv w x) ^ 2 + δ ^ 2)
          (2 * deriv w r * deriv (deriv w) r) r := by
        refine ((hw1D.fun_pow 2).add_const (δ ^ 2)).congr_deriv ?_
        simp
      have hne : (deriv w r) ^ 2 + δ ^ 2 ≠ 0 := by positivity
      refine (hsqD.sqrt hne).congr_deriv ?_
      change 2 * deriv w r * deriv (deriv w) r / (2 * ψ r) = _
      have := (hψpos r).ne'
      field_simp
    have hψ'Bound : ∀ r, |deriv w r * deriv (deriv w) r / ψ r| ≤ |deriv (deriv w) r| := by
      intro r
      rw [abs_div, abs_mul, abs_of_pos (hψpos r)]
      rw [div_le_iff₀ (hψpos r), mul_comm |deriv (deriv w) r| (ψ r)]
      exact mul_le_mul_of_nonneg_right (hψ_ge r) (abs_nonneg _)
    have hψCont : Continuous ψ := ((hw1Cont.pow 2).add continuous_const).sqrt
    have hψ'Cont : Continuous (fun r => deriv w r * deriv (deriv w) r / ψ r) :=
      (hw1Cont.mul hw2Cont).div hψCont (fun r => (hψpos r).ne')
    have hgCont : Continuous g :=
      (hbSmooth.continuous.mul (Real.continuous_sin.comp hφSmooth.continuous)).mul
        (Real.continuous_cos.comp hφSmooth.continuous)
    have hg'Cont : Continuous (fun r =>
        deriv b r * Real.sin (φ r) * Real.cos (φ r) +
          (Real.cos (φ r) ^ 2 - Real.sin (φ r) ^ 2)) := by
      have hbdCont : Continuous (deriv b) := hbSmooth.continuous_deriv one_le_smooth
      exact ((hbdCont.mul (Real.continuous_sin.comp hφSmooth.continuous)).mul
        (Real.continuous_cos.comp hφSmooth.continuous)).add
        (((Real.continuous_cos.comp hφSmooth.continuous).pow 2).sub
          ((Real.continuous_sin.comp hφSmooth.continuous).pow 2))
    -- Integration by parts on [A, B]: ∫ g' * ψ = g(B) ψ(B) - g(A) ψ(A) - ∫ g * ψ'
    have hibp : ∫ r in A..B, (deriv b r * Real.sin (φ r) * Real.cos (φ r) +
        (Real.cos (φ r) ^ 2 - Real.sin (φ r) ^ 2)) * ψ r =
        g B * ψ B - g A * ψ A -
          ∫ r in A..B, g r * (deriv w r * deriv (deriv w) r / ψ r) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun r _ => hgDeriv r) (fun r _ => hψDeriv r)
        (hg'Cont.intervalIntegrable A B) (hψ'Cont.intervalIntegrable A B)
      linarith
    -- Pointwise identity: ψ r = 2 cos²(φ r) ψ r + b' sin φ cos φ ψ r - g'(r) ψ r
    have hid : ∀ r, ψ r =
        (2 * Real.cos (φ r) ^ 2 + deriv b r * Real.sin (φ r) * Real.cos (φ r)) * ψ r -
        (deriv b r * Real.sin (φ r) * Real.cos (φ r) +
          (Real.cos (φ r) ^ 2 - Real.sin (φ r) ^ 2)) * ψ r := by
      intro r
      have hsc : Real.cos (φ r) ^ 2 + Real.sin (φ r) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ r)
      linear_combination (-(ψ r)) * hsc
    have hint_id1 : IntervalIntegrable
        (fun r => (2 * Real.cos (φ r) ^ 2 + deriv b r * Real.sin (φ r) * Real.cos (φ r)) * ψ r)
        volume A B := by
      have hbdCont : Continuous (deriv b) := hbSmooth.continuous_deriv one_le_smooth
      exact (((continuous_const.mul ((Real.continuous_cos.comp hφSmooth.continuous).pow 2)).add
        ((hbdCont.mul (Real.continuous_sin.comp hφSmooth.continuous)).mul
          (Real.continuous_cos.comp hφSmooth.continuous))).mul hψCont).intervalIntegrable A B
    have hint_id2 : IntervalIntegrable
        (fun r => (deriv b r * Real.sin (φ r) * Real.cos (φ r) +
          (Real.cos (φ r) ^ 2 - Real.sin (φ r) ^ 2)) * ψ r) volume A B :=
      (hg'Cont.mul hψCont).intervalIntegrable A B
    have hsplit : ∫ r in A..B, ψ r =
        (∫ r in A..B, (2 * Real.cos (φ r) ^ 2 + deriv b r * Real.sin (φ r) * Real.cos (φ r)) * ψ r) -
        (g B * ψ B - g A * ψ A -
          ∫ r in A..B, g r * (deriv w r * deriv (deriv w) r / ψ r)) := by
      rw [← hibp, ← intervalIntegral.integral_sub hint_id1 hint_id2]
      exact intervalIntegral.integral_congr (fun r _ => hid r)
    -- Pointwise bound on first integrand: ≤ (8 |a'| + 19/100) ψ
    have hpt1 : ∀ r, (2 * Real.cos (φ r) ^ 2 + deriv b r * Real.sin (φ r) * Real.cos (φ r)) * ψ r ≤
        (8 * |deriv a r| + 19 / 100) * ψ r := by
      intro r
      apply mul_le_mul_of_nonneg_right _ (hψpos r).le
      have hcos_eq : (1 / 4 : ℝ) * Real.cos (φ r) =
          deriv a r - deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (φ r)) := by
        linarith [deriv_radius hbSmooth hbPos r]
      have hsin1 : |Real.sin (φ r)| ≤ 1 := Real.abs_sin_le_one _
      have hcos1 : |Real.cos (φ r)| ≤ 1 := Real.abs_cos_le_one _
      have hfac : |2 + (1 / 4 : ℝ) * Real.sin (φ r)| ≤ 9 / 4 := by
        calc |2 + (1 / 4 : ℝ) * Real.sin (φ r)|
            ≤ |2| + |(1 / 4 : ℝ) * Real.sin (φ r)| := abs_add_le _ _
          _ = 2 + (1 / 4 : ℝ) * |Real.sin (φ r)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          _ ≤ 9 / 4 := by linarith
      have hcos_le : |Real.cos (φ r)| ≤ 4 * |deriv a r| + 9 / 100 := by
        have h1 : (1 / 4 : ℝ) * |Real.cos (φ r)| ≤ |deriv a r| + 9 / 400 := by
          have : |(1 / 4 : ℝ) * Real.cos (φ r)| = (1 / 4 : ℝ) * |Real.cos (φ r)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          rw [← this, hcos_eq]
          calc |deriv a r - deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (φ r))|
              ≤ |deriv a r| + |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (φ r))| := abs_sub_le_add _ _
            _ = |deriv a r| + |deriv b r| * |2 + (1 / 4 : ℝ) * Real.sin (φ r)| := by rw [abs_mul]
            _ ≤ |deriv a r| + (1 / 100) * (9 / 4) := by gcongr; exact hbDeriv r
            _ = |deriv a r| + 9 / 400 := by norm_num
        linarith
      have hcos2 : 2 * Real.cos (φ r) ^ 2 ≤ 8 * |deriv a r| + 18 / 100 := by
        have hsq : Real.cos (φ r) ^ 2 ≤ |Real.cos (φ r)| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (Real.cos (φ r))]
        linarith
      have hbsc : deriv b r * Real.sin (φ r) * Real.cos (φ r) ≤ 1 / 100 := by
        calc deriv b r * Real.sin (φ r) * Real.cos (φ r)
            ≤ |deriv b r * Real.sin (φ r) * Real.cos (φ r)| := le_abs_self _
          _ = |deriv b r| * |Real.sin (φ r)| * |Real.cos (φ r)| := by rw [abs_mul, abs_mul]
          _ ≤ (1 / 100) * 1 * 1 := by gcongr; exact hbDeriv r
          _ = 1 / 100 := by ring
      linarith
    -- Pointwise bound on second integrand: g * ψ' ≤ a * |w''|
    have hpt2 : ∀ r, g r * (deriv w r * deriv (deriv w) r / ψ r) ≤ a r * |deriv (deriv w) r| := by
      intro r
      calc g r * (deriv w r * deriv (deriv w) r / ψ r)
          ≤ |g r * (deriv w r * deriv (deriv w) r / ψ r)| := le_abs_self _
        _ = |g r| * |deriv w r * deriv (deriv w) r / ψ r| := abs_mul _ _
        _ ≤ b r * |deriv (deriv w) r| := by exact mul_le_mul (hgBound r) (hψ'Bound r) (abs_nonneg _) (hbPos r).le
        _ ≤ a r * |deriv (deriv w) r| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have := radius_lower hbPos r
            have := hbPos r
            change b r ≤ radius b r
            linarith
    -- Boundary bound
    have hbdry : -(g B * ψ B - g A * ψ A) ≤ b B * ψ B + b A * ψ A := by
      have hB : -(g B * ψ B) ≤ b B * ψ B := by
        have := neg_abs_le (g B * ψ B)
        rw [abs_mul, abs_of_pos (hψpos B)] at this
        linarith [mul_le_mul_of_nonneg_right (hgBound B) (hψpos B).le]
      have hA : g A * ψ A ≤ b A * ψ A := by
        have := le_abs_self (g A * ψ A)
        rw [abs_mul, abs_of_pos (hψpos A)] at this
        linarith [mul_le_mul_of_nonneg_right (hgBound A) (hψpos A).le]
      linarith
    have hint_rhs1 : IntervalIntegrable (fun r => (8 * |deriv a r| + 19 / 100) * ψ r) volume A B :=
      (((continuous_const.mul ha'Cont.abs).add continuous_const).mul hψCont).intervalIntegrable A B
    have hint_rhs2 : IntervalIntegrable (fun r => a r * |deriv (deriv w) r|) volume A B :=
      (haCont.mul hw2Cont.abs).intervalIntegrable A B
    have hI1 : ∫ r in A..B, (2 * Real.cos (φ r) ^ 2 + deriv b r * Real.sin (φ r) * Real.cos (φ r)) * ψ r ≤
        8 * (∫ r in A..B, |deriv a r| * ψ r) + (19 / 100 : ℝ) * (∫ r in A..B, ψ r) := by
      have h1 := intervalIntegral.integral_mono_on hAB hint_id1 hint_rhs1 (fun r _ => hpt1 r)
      have hEq : ∫ r in A..B, (8 * |deriv a r| + 19 / 100) * ψ r =
          8 * (∫ r in A..B, |deriv a r| * ψ r) + (19 / 100 : ℝ) * (∫ r in A..B, ψ r) := by
        have hsub : (fun r => (8 * |deriv a r| + 19 / 100) * ψ r) =
            fun r => 8 * (|deriv a r| * ψ r) + (19 / 100 : ℝ) * ψ r := by ext r; ring
        rw [hsub, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) A B)
          (Continuous.intervalIntegrable (by fun_prop) A B),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hI2 : ∫ r in A..B, g r * (deriv w r * deriv (deriv w) r / ψ r) ≤
        ∫ r in A..B, a r * |deriv (deriv w) r| :=
      intervalIntegral.integral_mono_on hAB ((hgCont.mul hψ'Cont).intervalIntegrable A B)
        hint_rhs2 (fun r _ => hpt2 r)
    have h81 : (81 / 100 : ℝ) * (∫ r in A..B, ψ r) ≤
        8 * (∫ r in A..B, |deriv a r| * ψ r) +
        (∫ r in A..B, a r * |deriv (deriv w) r|) +
        b B * ψ B + b A * ψ A := by linarith
    have hLower : ∫ r in A..B, |deriv w r| ≤ ∫ r in A..B, ψ r :=
      intervalIntegral.integral_mono_on hAB (hw1Cont.abs.intervalIntegrable A B)
        (hψCont.intervalIntegrable A B) (fun r _ => hψ_ge r)
    have hUpper : ∫ r in A..B, |deriv a r| * ψ r ≤
        (∫ r in A..B, |deriv a r| * |deriv w r|) + δ * (∫ r in A..B, |deriv a r|) := by
      have h1 : ∫ r in A..B, |deriv a r| * ψ r ≤
          ∫ r in A..B, (|deriv a r| * |deriv w r| + δ * |deriv a r|) := by
        apply intervalIntegral.integral_mono_on hAB
          (Continuous.intervalIntegrable (by fun_prop) A B)
          (Continuous.intervalIntegrable (by fun_prop) A B)
        intro r _
        have := mul_le_mul_of_nonneg_left (hψ_le r) (abs_nonneg (deriv a r))
        linarith
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) A B)
        (Continuous.intervalIntegrable (by fun_prop) A B),
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hB_le : b B * ψ B ≤ b B * |deriv w B| + δ * b B := by
      have := mul_le_mul_of_nonneg_left (hψ_le B) (hbPos B).le
      linarith
    have hA_le : b A * ψ A ≤ b A * |deriv w A| + δ * b A := by
      have := mul_le_mul_of_nonneg_left (hψ_le A) (hbPos A).le
      linarith
    have hδ_err : 8 * (δ * ∫ r in A..B, |deriv a r|) + δ * b B + δ * b A ≤ ε := by
      have hM : 8 * (∫ r in A..B, |deriv a r|) + b B + b A ≤ M := by dsimp [M]; linarith
      have : 8 * (δ * ∫ r in A..B, |deriv a r|) + δ * b B + δ * b A =
          δ * (8 * (∫ r in A..B, |deriv a r|) + b B + b A) := by ring
      rw [this]
      calc δ * (8 * (∫ r in A..B, |deriv a r|) + b B + b A)
          ≤ δ * M := mul_le_mul_of_nonneg_left hM hδpos.le
        _ = ε := div_mul_cancel₀ ε hMpos.ne'
    linarith
  -- Multiply hmain by 100 / 81 (note 8 * 100 / 81 < 10 and 100 / 81 < 2)
  have hnn1 : 0 ≤ ∫ r in A..B, |deriv a r| * |deriv w r| :=
    intervalIntegral.integral_nonneg hAB (fun _ _ => by positivity)
  have hnn2 : 0 ≤ ∫ r in A..B, a r * |deriv (deriv w) r| :=
    intervalIntegral.integral_nonneg hAB (fun r _ => mul_nonneg (radius_pos hbPos r).le (abs_nonneg _))
  have hnn3 : 0 ≤ b B * |deriv w B| := mul_nonneg (hbPos B).le (abs_nonneg _)
  have hnn4 : 0 ≤ b A * |deriv w A| := mul_nonneg (hbPos A).le (abs_nonneg _)
  linarith

/-- Elementary 1-variable Bernoulli/Young inequality: p * y - (p - 1) ≤ y ^ p for y ≥ 0, p ≥ 1. -/
lemma linear_le_rpow {p y : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) :
    p * y - (p - 1) ≤ y ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) hp
  rw [show 1 + (y - 1) = y by ring] at h
  linarith

/-- Weighted Holder/Jensen inequality on ℝ with positive integrable weight a:
    ∫ a * g ≤ (∫ a)^(1 - 1/p) * (∫ a * g^p)^(1/p). -/
lemma weighted_holder {a g : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (haPos : ∀ r, 0 < a r) (haInt : Integrable a)
    (hgNonneg : ∀ r, 0 ≤ g r) (hgInt : Integrable (fun r => a r * g r))
    (hgpInt : Integrable (fun r => a r * (g r) ^ p)) :
    (∫ r, a r * g r) ^ p ≤ (∫ r, a r) ^ (p - 1) * (∫ r, a r * (g r) ^ p) := by
  have hApos : 0 < ∫ r, a r := by
    rw [integral_pos_iff_support_of_nonneg (fun r => (haPos r).le) haInt]
    have hEq : Function.support a = Set.univ := Set.eq_univ_of_forall (fun r => (haPos r).ne')
    rw [hEq]
    simp
  have hSnonneg : 0 ≤ ∫ r, a r * (g r) ^ p :=
    integral_nonneg (fun r => mul_nonneg (haPos r).le (Real.rpow_nonneg (hgNonneg r) p))
  rcases eq_or_lt_of_le hSnonneg with hS0 | hSpos
  · have hzero : (fun r => a r * (g r) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun r => mul_nonneg (haPos r).le (Real.rpow_nonneg (hgNonneg r) p))
        hgpInt).mp hS0.symm
    have hg0 : (fun r => a r * g r) =ᵐ[volume] 0 := by
      filter_upwards [hzero] with r hr
      simp only [Pi.zero_apply, mul_eq_zero] at hr ⊢
      rcases hr with ha0 | hgp0
      · exact Or.inl ha0
      · right
        by_contra hne
        have hpos : 0 < g r := lt_of_le_of_ne (hgNonneg r) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos p).ne' hgp0
    have e0 : ∫ r, a r * g r = 0 := (integral_congr_ae hg0).trans (by simp)
    rw [e0, Real.zero_rpow (lt_of_lt_of_le one_pos hp).ne', ← hS0, mul_zero]
  · let A := ∫ r, a r
    let S := ∫ r, a r * (g r) ^ p
    let t := (S / A) ^ p⁻¹
    have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos hSpos hApos) _
    have htp : t ^ p = S / A := by
      dsimp [t]
      rw [← Real.rpow_mul (div_pos hSpos hApos).le, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hpt : ∀ r, (p / t) * (a r * g r) - (p - 1) * a r ≤ (1 / t ^ p) * (a r * (g r) ^ p) := by
      intro r
      have h1 := linear_le_rpow hp (div_nonneg (hgNonneg r) htpos.le)
      rw [Real.div_rpow (hgNonneg r) htpos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (haPos r).le
      linarith [show a r * (p * (g r / t) - (p - 1)) = (p / t) * (a r * g r) - (p - 1) * a r by ring,
        show a r * (g r ^ p / t ^ p) = (1 / t ^ p) * (a r * (g r) ^ p) by ring]
    have hintL : Integrable (fun r => (p / t) * (a r * g r) - (p - 1) * a r) :=
      (hgInt.const_mul _).sub (haInt.const_mul _)
    have hintR : Integrable (fun r => (1 / t ^ p) * (a r * (g r) ^ p)) :=
      hgpInt.const_mul _
    have hint := integral_mono hintL hintR hpt
    rw [integral_sub (hgInt.const_mul _) (haInt.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hint
    have hint' : (p / t) * (∫ r, a r * g r) - (p - 1) * A ≤ (1 / t ^ p) * S := hint
    have h1 : (p / t) * (∫ r, a r * g r) ≤ p * A := by
      have : (1 / t ^ p) * S = A := by
        rw [htp, one_div, inv_div, div_mul_cancel₀ _ hSpos.ne']
      linarith
    have h2 : ∫ r, a r * g r ≤ A * t := by
      have hppos : 0 < p := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ htpos] at h1
      exact le_of_mul_le_mul_left (by linarith) hppos
    have hnn : 0 ≤ ∫ r, a r * g r :=
      integral_nonneg (fun r => mul_nonneg (haPos r).le (hgNonneg r))
    calc (∫ r, a r * g r) ^ p ≤ (A * t) ^ p := Real.rpow_le_rpow hnn h2 (by linarith)
      _ = A ^ p * t ^ p := Real.mul_rpow hApos.le htpos.le
      _ = A ^ p * (S / A) := by rw [htp]
      _ = A ^ (p - 1) * S := by
          have hA : A ^ (p - 1) = A ^ p / A := by
            have h := Real.rpow_sub hApos p 1
            rw [Real.rpow_one] at h
            exact h
          rw [hA]; ring

/-- Jensen inequality on [0, 2π] for |∫_0^{2π} f(θ) dθ|^p ≤ (2π)^{p-1} ∫_0^{2π} |f(θ)|^p dθ. -/
lemma interval_jensen_abs {f : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : Continuous f) :
    |∫ θ in (0 : ℝ)..(2 * Real.pi), f θ| ^ p ≤
      (2 * Real.pi) ^ (p - 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| ^ p := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hSnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| ^ p :=
    intervalIntegral.integral_nonneg h2pi.le (fun _ _ => Real.rpow_nonneg (abs_nonneg _) p)
  have hAbs : |∫ θ in (0 : ℝ)..(2 * Real.pi), f θ| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm h2pi.le (f := f)
  have hStep : (∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ|) ^ p ≤
      (2 * Real.pi) ^ (p - 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| ^ p := by
    rcases eq_or_lt_of_le hSnonneg with hS0 | hSpos
    · have hcontP : Continuous (fun x => |f x| ^ p) :=
        hf.abs.rpow_const (fun _ => Or.inr (by linarith))
      have hae0 : ∀ᵐ x ∂(volume.restrict (Ioc 0 (2 * Real.pi))), |f x| ^ p = 0 := by
        have h1 : ∫ x in Ioc (0 : ℝ) (2 * Real.pi), |f x| ^ p = 0 := by
          rw [← intervalIntegral.integral_of_le h2pi.le]; exact hS0.symm
        exact (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
          hcontP.integrableOn_Ioc).mp h1
      have hae_abs : ∀ᵐ x ∂(volume.restrict (Ioc 0 (2 * Real.pi))), |f x| = 0 := by
        filter_upwards [hae0] with x hx
        by_contra hne
        have hpos : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos p).ne' hx
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| = 0 := by
        rw [intervalIntegral.integral_of_le h2pi.le, integral_congr_ae hae_abs, integral_zero]
      rw [hzero, Real.zero_rpow (by linarith), ← hS0, mul_zero]
    · let A := 2 * Real.pi
      let S := ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| ^ p
      let t := (S / A) ^ p⁻¹
      have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos hSpos h2pi) _
      have htp : t ^ p = S / A := by
        dsimp [t]
        rw [← Real.rpow_mul (div_pos hSpos h2pi).le, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      have hpt : ∀ θ, (p / t) * |f θ| - (p - 1) ≤ (1 / t ^ p) * |f θ| ^ p := by
        intro θ
        have h1 := linear_le_rpow hp (div_nonneg (abs_nonneg (f θ)) htpos.le)
        rw [Real.div_rpow (abs_nonneg _) htpos.le] at h1
        linarith [show p * (|f θ| / t) = (p / t) * |f θ| by ring,
          show |f θ| ^ p / t ^ p = (1 / t ^ p) * |f θ| ^ p by ring]
      have hcontP : Continuous (fun θ => |f θ| ^ p) :=
        hf.abs.rpow_const (fun _ => Or.inr (by linarith))
      have k0 : Continuous (fun _ : ℝ => p - 1) := continuous_const
      have k1 : Continuous (fun θ : ℝ => (p / t) * |f θ|) := continuous_const.mul hf.abs
      have k2 : Continuous (fun θ : ℝ => (p / t) * |f θ| - (p - 1)) := k1.sub k0
      have k3 : Continuous (fun θ : ℝ => (1 / t ^ p) * |f θ| ^ p) := continuous_const.mul hcontP
      have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((p / t) * |f θ| - (p - 1)) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / t ^ p) * |f θ| ^ p :=
        intervalIntegral.integral_mono_on h2pi.le (k2.intervalIntegrable _ _)
          (k3.intervalIntegrable _ _) (fun θ _ => hpt θ)
      rw [intervalIntegral.integral_sub (k1.intervalIntegrable _ _) (k0.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at hint
      have hint' : (p / t) * (∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ|) - A * (p - 1) ≤
          (1 / t ^ p) * S := hint
      have h1 : (p / t) * (∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ|) ≤ p * A := by
        have : (1 / t ^ p) * S = A := by
          rw [htp, one_div, inv_div, div_mul_cancel₀ _ hSpos.ne']
        linarith
      have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| ≤ A * t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ htpos] at h1
        exact le_of_mul_le_mul_left (by linarith) (lt_of_lt_of_le one_pos hp)
      have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ| :=
        intervalIntegral.integral_nonneg h2pi.le (fun _ _ => abs_nonneg _)
      calc (∫ θ in (0 : ℝ)..(2 * Real.pi), |f θ|) ^ p ≤ (A * t) ^ p :=
            Real.rpow_le_rpow hnn h2 (by linarith)
        _ = A ^ p * t ^ p := Real.mul_rpow h2pi.le htpos.le
        _ = A ^ p * (S / A) := by rw [htp]
        _ = A ^ (p - 1) * S := by
            have hA : A ^ (p - 1) = A ^ p / A := by
              have h := Real.rpow_sub h2pi p 1
              rw [Real.rpow_one] at h
              exact h
            rw [hA]; ring
  exact le_trans (Real.rpow_le_rpow (abs_nonneg _) hAbs (by linarith)) hStep

/-! ### Section 6: Radial averaging of CompactCylinderTest functions -/

lemma hasDerivAt_fst_of_contDiff {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u)
    (r θ : ℝ) : HasDerivAt (fun x => u (x, θ)) (dr u (r, θ)) r := by
  have h1 : HasFDerivAt u (fderiv ℝ u (r, θ)) (r, θ) :=
    (hu.differentiable smooth_ne (r, θ)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x, θ)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  exact h1.comp_hasDerivAt r h2

lemma hasDerivAt_snd_of_contDiff {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u)
    (r θ : ℝ) : HasDerivAt (fun y => u (r, y)) (dtheta u (r, θ)) θ := by
  have h1 : HasFDerivAt u (fderiv ℝ u (r, θ)) (r, θ) :=
    (hu.differentiable smooth_ne (r, θ)).hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (r, y)) (0, 1) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  exact h1.comp_hasDerivAt θ h2

lemma contDiff_dr {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) :
    ContDiff ℝ smooth (dr u) := by
  unfold dr
  have hf : ContDiff ℝ smooth (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hu).2
  exact hf.clm_apply contDiff_const

lemma contDiff_dtheta {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) :
    ContDiff ℝ smooth (dtheta u) := by
  unfold dtheta
  have hf : ContDiff ℝ smooth (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hu).2
  exact hf.clm_apply contDiff_const

lemma dtheta_periodic {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u)
    (hper : ∀ r θ, u (r, θ + 2 * Real.pi) = u (r, θ)) (r θ : ℝ) :
    dtheta u (r, θ + 2 * Real.pi) = dtheta u (r, θ) := by
  have h1 : HasDerivAt (fun y => u (r, y + 2 * Real.pi)) (dtheta u (r, θ + 2 * Real.pi)) θ := by
    have ha := hasDerivAt_snd_of_contDiff hu r (θ + 2 * Real.pi)
    have hb : HasDerivAt (fun y : ℝ => y + 2 * Real.pi) 1 θ :=
      (hasDerivAt_id θ).add_const (2 * Real.pi)
    have h := ha.comp θ hb
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt (fun y => u (r, y)) (dtheta u (r, θ)) θ :=
    hasDerivAt_snd_of_contDiff hu r θ
  have hEq : (fun y => u (r, y + 2 * Real.pi)) = (fun y => u (r, y)) := by
    ext y; exact hper r y
  rw [hEq] at h1
  exact h1.unique h2

lemma integral_dtheta_dtheta_eq_zero {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u)
    (hper : ∀ r θ, u (r, θ + 2 * Real.pi) = u (r, θ)) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtheta (dtheta u) (r, θ) = 0 := by
  have hd := contDiff_dtheta hu
  have hdd := contDiff_dtheta hd
  have hcont : Continuous (fun θ => dtheta (dtheta u) (r, θ)) :=
    hdd.continuous.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_snd_of_contDiff hd r θ) (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have h := dtheta_periodic hu hper r 0
  rw [zero_add] at h
  linarith

noncomputable def radialAvg (u : CylinderCoordinates → ℝ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ)

lemma hasDerivAt_radialAvg {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) (r : ℝ) :
    HasDerivAt (radialAvg u) (radialAvg (dr u) r) r := by
  unfold radialAvg
  apply HasDerivAt.const_mul
  have hdr := contDiff_dr hu
  have hcomp : IsCompact (Icc (r - 1) (r + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hdr.continuous.continuousOn
  have hball : Metric.ball r 1 ∈ 𝓝 r := Metric.ball_mem_nhds r zero_lt_one
  have cF : ∀ x : ℝ, Continuous (fun θ : ℝ => u (x, θ)) := fun x =>
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  have cF' : ∀ x : ℝ, Continuous (fun θ : ℝ => dr u (x, θ)) := fun x =>
    hdr.continuous.comp (continuous_const.prodMk continuous_id)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball r 1) (x₀ := r) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := fun x θ => u (x, θ)) (F' := fun x θ => dr u (x, θ))
    (bound := fun _ => max C 0)
    hball
    (Eventually.of_forall fun x => (cF x).aestronglyMeasurable)
    ((cF r).intervalIntegrable 0 (2 * Real.pi))
    (cF' r).aestronglyMeasurable
    (by
      filter_upwards with θ hθ x hx
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hmem : (x, θ) ∈ Icc (r - 1) (r + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨⟨by linarith, by linarith⟩, ⟨hθ.1.le, hθ.2⟩⟩
      exact le_trans (hC (x, θ) hmem) (le_max_left C 0))
    (continuous_const.intervalIntegrable 0 (2 * Real.pi))
    (by
      filter_upwards with θ _ x _
      exact hasDerivAt_fst_of_contDiff hu x θ)
  exact hmain.2

lemma deriv_radialAvg {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) :
    deriv (radialAvg u) = radialAvg (dr u) :=
  funext (fun r => (hasDerivAt_radialAvg hu r).deriv)

lemma contDiff_radialAvg {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) :
    ContDiff ℝ smooth (radialAvg u) := by
  rw [contDiff_smooth_iff]
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun r => (hasDerivAt_radialAvg hu r).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hasDerivAt_radialAvg hu r).differentiableAt, by simp, ?_⟩
    rw [deriv_radialAvg hu]
    exact ih (contDiff_dr hu)

lemma radialAvg_angularHessian {a : ℝ → ℝ} {u : CylinderCoordinates → ℝ}
    (hu : ContDiff ℝ smooth u) (hper : ∀ r θ, u (r, θ + 2 * Real.pi) = u (r, θ)) (r : ℝ) :
    radialAvg (angularHessian a u) r = deriv a r / a r * deriv (radialAvg u) r := by
  rw [deriv_radialAvg hu]
  unfold radialAvg angularHessian
  have h1 : Continuous (fun θ => dtheta (dtheta u) (r, θ) / (a r) ^ 2) :=
    ((contDiff_dtheta (contDiff_dtheta hu)).continuous.comp
      (continuous_const.prodMk continuous_id)).div_const _
  have h2 : Continuous (fun θ => deriv a r / a r * dr u (r, θ)) :=
    continuous_const.mul ((contDiff_dr hu).continuous.comp
      (continuous_const.prodMk continuous_id))
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_div, integral_dtheta_dtheta_eq_zero hu hper r, zero_div, zero_add,
    intervalIntegral.integral_const_mul]
  ring

/-! ### Section 7: Clause A (Sobolev nondensity for all p ≥ 1) -/

lemma ang_cont {a : ℝ → ℝ} {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) (r : ℝ) :
    Continuous (fun θ => angularHessian a u (r, θ)) := by
  have g1 : Continuous (fun θ : ℝ => dtheta (dtheta u) (r, θ)) :=
    (contDiff_dtheta (contDiff_dtheta hu)).continuous.comp (continuous_const.prodMk continuous_id)
  have g2 : Continuous (fun θ : ℝ => dr u (r, θ)) :=
    (contDiff_dr hu).continuous.comp (continuous_const.prodMk continuous_id)
  change Continuous (fun θ => dtheta (dtheta u) (r, θ) / a r ^ 2 + deriv a r / a r * dr u (r, θ))
  exact (g1.div_const _).add (continuous_const.mul g2)

lemma mix_cont {a : ℝ → ℝ} {u : CylinderCoordinates → ℝ} (hu : ContDiff ℝ smooth u) (r : ℝ) :
    Continuous (fun θ => mixedHessian a u (r, θ)) := by
  have g1 : Continuous (fun θ : ℝ => dr (dtheta u) (r, θ)) :=
    (contDiff_dr (contDiff_dtheta hu)).continuous.comp (continuous_const.prodMk continuous_id)
  have g2 : Continuous (fun θ : ℝ => dtheta u (r, θ)) :=
    (contDiff_dtheta hu).continuous.comp (continuous_const.prodMk continuous_id)
  change Continuous (fun θ => dr (dtheta u) (r, θ) / a r - deriv a r / a r ^ 2 * dtheta u (r, θ))
  exact (g1.div_const _).sub (continuous_const.mul g2)

lemma energy_pt {a : ℝ → ℝ} {v : CylinderCoordinates → ℝ} {p : ℝ}
    (haSmooth : ContDiff ℝ smooth a) (haPos : ∀ r, 0 < a r)
    (hvSmooth : ContDiff ℝ smooth v) (hvPer : ∀ r θ, v (r, θ + 2 * Real.pi) = v (r, θ))
    (hp : 1 ≤ p) :
∀ r, (2 * Real.pi) * (a r * |radialAvg v r| ^ p + a r * |(deriv a r / a r) * deriv (radialAvg v) r| ^ p +
        a r * |deriv (deriv (radialAvg v)) r| ^ p) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
          (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
            |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
            |angularHessian a v (r, θ)| ^ p) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨w, hwd⟩ : ∃ w, w = radialAvg v := ⟨_, rfl⟩
  rw [← hwd]
  intro r
  have hJ_w : (2 * Real.pi) * |w r| ^ p ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |v (r, θ)| ^ p := by
    have hvc : Continuous (fun θ : ℝ => v (r, θ)) :=
      hvSmooth.continuous.comp (continuous_const.prodMk continuous_id)
    have hj := interval_jensen_abs hp hvc
    have hw_eq : |w r| ^ p = (2 * Real.pi)⁻¹ ^ p * |∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)| ^ p := by
      rw [hwd]; unfold radialAvg
      rw [abs_mul, abs_of_pos (inv_pos.mpr h2pi), Real.mul_rpow (inv_pos.mpr h2pi).le (abs_nonneg _)]
    rw [hw_eq, ← mul_assoc]
    calc (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p * |∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)| ^ p
        ≤ (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p *
            ((2 * Real.pi) ^ (p - 1) * ∫ θ in (0 : ℝ)..(2 * Real.pi), |v (r, θ)| ^ p) := by
          gcongr
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), |v (r, θ)| ^ p := by
          rw [Real.inv_rpow h2pi.le, Real.rpow_sub h2pi, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos h2pi p).ne', h2pi.ne']
  have hJ_ang : (2 * Real.pi) * |(deriv a r / a r) * deriv w r| ^ p ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian a v (r, θ)| ^ p := by
    have hang_cont : Continuous (fun θ => angularHessian a v (r, θ)) := ang_cont hvSmooth r
    have hj := interval_jensen_abs hp hang_cont
    have heq := radialAvg_angularHessian (a := a) hvSmooth hvPer r
    rw [← hwd] at heq
    have hEq2 : |(deriv a r / a r) * deriv w r| ^ p =
        (2 * Real.pi)⁻¹ ^ p * |∫ θ in (0 : ℝ)..(2 * Real.pi), angularHessian a v (r, θ)| ^ p := by
      rw [← heq]
      unfold radialAvg
      rw [abs_mul, abs_of_pos (inv_pos.mpr h2pi), Real.mul_rpow (inv_pos.mpr h2pi).le (abs_nonneg _)]
    rw [hEq2, ← mul_assoc]
    calc (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p *
            |∫ θ in (0 : ℝ)..(2 * Real.pi), angularHessian a v (r, θ)| ^ p
        ≤ (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p *
            ((2 * Real.pi) ^ (p - 1) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian a v (r, θ)| ^ p) := by
          gcongr
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian a v (r, θ)| ^ p := by
          rw [Real.inv_rpow h2pi.le, Real.rpow_sub h2pi, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos h2pi p).ne', h2pi.ne']
  have hJ_w2 : (2 * Real.pi) * |deriv (deriv w) r| ^ p ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |dr (dr v) (r, θ)| ^ p := by
    have hdr2 := contDiff_dr (contDiff_dr hvSmooth)
    have hvc : Continuous (fun θ : ℝ => dr (dr v) (r, θ)) :=
      hdr2.continuous.comp (continuous_const.prodMk continuous_id)
    have hj := interval_jensen_abs hp hvc
    have heq : deriv (deriv w) r = radialAvg (dr (dr v)) r := by
      rw [show deriv w = radialAvg (dr v) by rw [hwd]; exact deriv_radialAvg hvSmooth,
        deriv_radialAvg (contDiff_dr hvSmooth)]
    have hEq2 : |deriv (deriv w) r| ^ p =
        (2 * Real.pi)⁻¹ ^ p * |∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr v) (r, θ)| ^ p := by
      rw [heq]
      unfold radialAvg
      rw [abs_mul, abs_of_pos (inv_pos.mpr h2pi), Real.mul_rpow (inv_pos.mpr h2pi).le (abs_nonneg _)]
    rw [hEq2, ← mul_assoc]
    calc (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p *
            |∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr v) (r, θ)| ^ p
        ≤ (2 * Real.pi) * (2 * Real.pi)⁻¹ ^ p *
            ((2 * Real.pi) ^ (p - 1) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), |dr (dr v) (r, θ)| ^ p) := by
          gcongr
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), |dr (dr v) (r, θ)| ^ p := by
          rw [Real.inv_rpow h2pi.le, Real.rpow_sub h2pi, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos h2pi p).ne', h2pi.ne']
  -- Combine the 3 terms inside the θ-integral
  have hc1 : Continuous (fun θ => |v (r, θ)| ^ p) :=
    (hvSmooth.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const
      (fun _ => Or.inr (by linarith))
  have hc2 : Continuous (fun θ => |dr (dr v) (r, θ)| ^ p) :=
    ((contDiff_dr (contDiff_dr hvSmooth)).continuous.comp
      (continuous_const.prodMk continuous_id)).abs.rpow_const (fun _ => Or.inr (by linarith))
  have hc3 : Continuous (fun θ => |angularHessian a v (r, θ)| ^ p) :=
    (ang_cont hvSmooth r).abs.rpow_const (fun _ => Or.inr (by linarith))
  have hcAll : Continuous (fun θ =>
      |v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
        |angularHessian a v (r, θ)| ^ p) := by
    have h1 : Continuous (fun θ => |dr v (r, θ)| ^ p) :=
      ((contDiff_dr hvSmooth).continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const
        (fun _ => Or.inr (by linarith))
    have h2 : Continuous (fun θ => |dtheta v (r, θ) / a r| ^ p) :=
      (((contDiff_dtheta hvSmooth).continuous.comp (continuous_const.prodMk continuous_id)).div_const _).abs.rpow_const
        (fun _ => Or.inr (by linarith))
    have h3 : Continuous (fun θ => |mixedHessian a v (r, θ)| ^ p) :=
      (mix_cont hvSmooth r).abs.rpow_const (fun _ => Or.inr (by linarith))
    exact ((((hc1.add h1).add h2).add hc2).add (continuous_const.mul h3)).add hc3
  have hc13 : Continuous (fun θ => |v (r, θ)| ^ p + |angularHessian a v (r, θ)| ^ p) :=
    hc1.add hc3
  have hc132 : Continuous (fun θ => |v (r, θ)| ^ p + |angularHessian a v (r, θ)| ^ p +
      |dr (dr v) (r, θ)| ^ p) := hc13.add hc2
  have hmono_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (|v (r, θ)| ^ p + |angularHessian a v (r, θ)| ^ p + |dr (dr v) (r, θ)| ^ p) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p) := by
    apply intervalIntegral.integral_mono_on h2pi.le
      (hc132.intervalIntegrable _ _) (hcAll.intervalIntegrable _ _)
    intro θ _
    have hn1 : 0 ≤ |dr v (r, θ)| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hn2 : 0 ≤ |dtheta v (r, θ) / a r| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hn3 : 0 ≤ |mixedHessian a v (r, θ)| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    linarith
  rw [intervalIntegral.integral_const_mul]
  have hsum_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (|v (r, θ)| ^ p + |angularHessian a v (r, θ)| ^ p + |dr (dr v) (r, θ)| ^ p) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |v (r, θ)| ^ p) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |angularHessian a v (r, θ)| ^ p) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), |dr (dr v) (r, θ)| ^ p) := by
    rw [intervalIntegral.integral_add (hc13.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc3.intervalIntegrable _ _)]
  have h5 := le_trans (le_of_le_of_eq (add_le_add (add_le_add hJ_w hJ_ang) hJ_w2) hsum_θ.symm) hmono_θ
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (haPos r).le)
  ring

lemma dr_loc {u : CylinderCoordinates → ℝ} {c : ℝ} {q : CylinderCoordinates}
    (h : u =ᶠ[𝓝 q] fun _ => c) : dr u q = 0 := by
  unfold dr
  rw [h.fderiv_eq]
  simp

lemma dtheta_loc {u : CylinderCoordinates → ℝ} {c : ℝ} {q : CylinderCoordinates}
    (h : u =ᶠ[𝓝 q] fun _ => c) : dtheta u q = 0 := by
  unfold dtheta
  rw [h.fderiv_eq]
  simp

lemma flat_out {a : ℝ → ℝ} {v : CylinderCoordinates → ℝ} {R : ℝ}
    (hvOne : ∀ r θ, R < |r| → v (r, θ) = 1) {r : ℝ} (hgt : R < |r|) (θ : ℝ) :
    dr v (r, θ) = 0 ∧ dtheta v (r, θ) = 0 ∧ dr (dr v) (r, θ) = 0 ∧
      mixedHessian a v (r, θ) = 0 ∧ angularHessian a v (r, θ) = 0 := by
  have hopen : IsOpen {q : CylinderCoordinates | R < |q.1|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have h0 : ∀ q : CylinderCoordinates, R < |q.1| → v =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    intro q hq
    filter_upwards [hopen.mem_nhds hq] with x hx
    exact hvOne x.1 x.2 hx
  have h1 : ∀ q : CylinderCoordinates, R < |q.1| → dr v q = 0 := fun q hq => dr_loc (h0 q hq)
  have h2 : ∀ q : CylinderCoordinates, R < |q.1| → dtheta v q = 0 :=
    fun q hq => dtheta_loc (h0 q hq)
  have hn : {q : CylinderCoordinates | R < |q.1|} ∈ 𝓝 ((r, θ) : CylinderCoordinates) :=
    hopen.mem_nhds hgt
  have h3 : dr v =ᶠ[𝓝 ((r, θ) : CylinderCoordinates)] fun _ => (0 : ℝ) := by
    filter_upwards [hn] with x hx
    exact h1 x hx
  have h4 : dtheta v =ᶠ[𝓝 ((r, θ) : CylinderCoordinates)] fun _ => (0 : ℝ) := by
    filter_upwards [hn] with x hx
    exact h2 x hx
  refine ⟨h1 _ hgt, h2 _ hgt, dr_loc h3, ?_, ?_⟩
  · unfold mixedHessian
    rw [dr_loc h4, h2 _ hgt, zero_div, mul_zero, sub_zero]
  · unfold angularHessian
    rw [dtheta_loc h4, h1 _ hgt, zero_div, mul_zero, add_zero]

lemma energy_int {a : ℝ → ℝ} {v : CylinderCoordinates → ℝ} {p : ℝ}
    (haSmooth : ContDiff ℝ smooth a) (haPos : ∀ r, 0 < a r)
    (haInt : Integrable a) (hvSmooth : ContDiff ℝ smooth v) {R : ℝ}
    (hvOne : ∀ r θ, R < |r| → v (r, θ) = 1) (hp : 1 ≤ p) :
Integrable (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
        (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p)) := by
  have hcontF : Continuous (fun q : CylinderCoordinates => a q.1 *
      (|v q| ^ p + |dr v q| ^ p + |dtheta v q / a q.1| ^ p +
        |dr (dr v) q| ^ p + 2 * |mixedHessian a v q| ^ p +
        |angularHessian a v q| ^ p)) := by
    have ha1 : Continuous (fun q : CylinderCoordinates => a q.1) :=
      haSmooth.continuous.comp continuous_fst
    have ha1' : Continuous (fun q : CylinderCoordinates => deriv a q.1) :=
      (haSmooth.continuous_deriv one_le_smooth).comp continuous_fst
    have h1 : Continuous (fun q => |v q| ^ p) :=
      hvSmooth.continuous.abs.rpow_const (fun _ => Or.inr (by linarith))
    have h2 : Continuous (fun q => |dr v q| ^ p) :=
      (contDiff_dr hvSmooth).continuous.abs.rpow_const (fun _ => Or.inr (by linarith))
    have h3 : Continuous (fun q => |dtheta v q / a q.1| ^ p) :=
      ((contDiff_dtheta hvSmooth).continuous.div ha1 (fun q => (haPos q.1).ne')).abs.rpow_const
        (fun _ => Or.inr (by linarith))
    have h4 : Continuous (fun q => |dr (dr v) q| ^ p) :=
      (contDiff_dr (contDiff_dr hvSmooth)).continuous.abs.rpow_const (fun _ => Or.inr (by linarith))
    have h5 : Continuous (fun q => |mixedHessian a v q| ^ p) := by
      unfold mixedHessian
      exact (((contDiff_dr (contDiff_dtheta hvSmooth)).continuous.div ha1 (fun q => (haPos q.1).ne')).sub
        ((ha1'.div (ha1.pow 2) (fun q => pow_ne_zero 2 (haPos q.1).ne')).mul
          (contDiff_dtheta hvSmooth).continuous)).abs.rpow_const (fun _ => Or.inr (by linarith))
    have h6 : Continuous (fun q => |angularHessian a v q| ^ p) := by
      unfold angularHessian
      exact (((contDiff_dtheta (contDiff_dtheta hvSmooth)).continuous.div (ha1.pow 2)
        (fun q => pow_ne_zero 2 (haPos q.1).ne')).add
        ((ha1'.div ha1 (fun q => (haPos q.1).ne')).mul
          (contDiff_dr hvSmooth).continuous)).abs.rpow_const (fun _ => Or.inr (by linarith))
    exact ha1.mul (((((h1.add h2).add h3).add h4).add (continuous_const.mul h5)).add h6)
  have hcontInt : Continuous (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
      (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
        |angularHessian a v (r, θ)| ^ p)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun r θ => a r * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
        |angularHessian a v (r, θ)| ^ p)) hcontF 0 (2 * Real.pi)
  have hIcc := hcontInt.integrableOn_Icc (μ := volume) (a := -R) (b := R)
  have hCompl : IntegrableOn (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
      (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
        |angularHessian a v (r, θ)| ^ p)) (Icc (-R) R)ᶜ := by
    have hEq_on : EqOn (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
        (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p))
        (fun r => (2 * Real.pi) * a r) (Icc (-R) R)ᶜ := by
      intro r hr
      have hgt : R < |r| := by
        by_contra hle; rw [not_lt, abs_le] at hle; exact hr hle
      have hk : ∀ θ, a r * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p) = a r := by
        intro θ
        obtain ⟨e1, e2, e3, e4, e5⟩ := flat_out (a := a) hvOne hgt θ
        rw [hvOne r θ hgt, e1, e2, e3, e4, e5, zero_div, abs_zero, abs_one, Real.one_rpow,
          Real.zero_rpow (lt_of_lt_of_le one_pos hp).ne']
        ring
      dsimp only
      simp_rw [hk]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact ((haInt.const_mul (2 * Real.pi)).integrableOn).congr_fun hEq_on.symm
      isClosed_Icc.isOpen_compl.measurableSet
  rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R)]
  exact hIcc.union hCompl

end RadialInequality

/-! ### Section 8: weak derivatives on the line -/

section WeakDeriv

lemma ae_zero_of_test {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (horth : ∀ ρ : ℝ → ℝ, ContDiff ℝ smooth ρ → HasCompactSupport ρ → ∫ x, h x * ρ x = 0) :
    ∀ᵐ x, h x = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh (fun g hg hgs => ?_)
  rw [← horth g hg hgs]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])

lemma exists_radius {θ : ℝ → ℝ} (hs : HasCompactSupport θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → θ x = 0 := by
  obtain ⟨R0, hR0⟩ :=
    (IsCompact.isBounded (show IsCompact (tsupport θ) from hs)).subset_closedBall 0
  refine ⟨max R0 0 + 1, by linarith [le_max_right R0 0], fun x hx => ?_⟩
  by_contra hne
  have hmem := hR0 (subset_tsupport θ hne)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  linarith [le_max_left R0 0]

lemma hcs_of_radius {θ : ℝ → ℝ} {R : ℝ} (h : ∀ x, R ≤ |x| → θ x = 0) :
    HasCompactSupport θ := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) (fun x hx => h x ?_)
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact hx ⟨hlt.1.le, hlt.2.le⟩

lemma hcs_lin {f g : ℝ → ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) (c : ℝ) :
    HasCompactSupport (fun x => f x + c * g x) := by
  obtain ⟨R, _, h1⟩ := exists_radius hf
  obtain ⟨R', _, h2⟩ := exists_radius hg
  refine hcs_of_radius (R := max R R') (fun x hx => ?_)
  rw [h1 x (le_trans (le_max_left _ _) hx), h2 x (le_trans (le_max_right _ _) hx)]
  ring

lemma integral_eq_interval {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hz : ∀ x, R ≤ |x| → g x = 0) :
    ∫ x, g x = ∫ x in (-R)..R, g x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x ?_)
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact hx ⟨hlt.1, hlt.2.le⟩

lemma cc_int {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) : Integrable f :=
  hf.integrable_of_hasCompactSupport hs

lemma exists_primitive_cs {θ : ℝ → ℝ} (hθ : ContDiff ℝ smooth θ) (hs : HasCompactSupport θ)
    (h0 : ∫ x, θ x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ smooth ψ ∧ HasCompactSupport ψ ∧ deriv ψ = θ := by
  obtain ⟨R, hR, hz⟩ := exists_radius hs
  have hint : ∀ a b, IntervalIntegrable θ volume a b :=
    fun a b => hθ.continuous.intervalIntegrable a b
  have hG : ContDiff ℝ smooth (fun x => ∫ t in (0 : ℝ)..x, θ t) := contDiff_primitive hθ
  have hGd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, θ t) (θ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hint 0 x)
      (hθ.continuous.stronglyMeasurableAtFilter _ _) hθ.continuous.continuousAt
  have hdiff : ∀ a b, (∫ t in (0 : ℝ)..b, θ t) - (∫ t in (0 : ℝ)..a, θ t) = ∫ t in a..b, θ t :=
    fun a b => intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)
  have hzero : ∀ a b, (∀ x ∈ Set.uIcc a b, θ x = 0) → ∫ t in a..b, θ t = 0 := by
    intro a b h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => h x hx)]
    simp
  have hLR := hdiff (-R) R
  rw [← integral_eq_interval hR hz, h0] at hLR
  refine ⟨fun x => (∫ t in (0 : ℝ)..x, θ t) - ∫ t in (0 : ℝ)..R, θ t,
    hG.sub contDiff_const, hcs_of_radius (R := R) (fun x hx => ?_),
    funext fun x => ((hGd x).sub_const _).deriv⟩
  rcases le_abs.mp hx with h | h
  · change (∫ t in (0 : ℝ)..x, θ t) - (∫ t in (0 : ℝ)..R, θ t) = 0
    rw [hdiff R x]
    refine hzero _ _ (fun y hy => hz y ?_)
    rw [Set.uIcc_of_le h] at hy
    exact le_trans hy.1 (le_abs_self y)
  · have h1 := hdiff x (-R)
    have h2 : ∫ t in x..(-R), θ t = 0 := by
      refine hzero _ _ (fun y hy => hz y ?_)
      rw [Set.uIcc_of_le (by linarith)] at hy
      have := neg_abs_le y
      linarith [hy.2]
    change (∫ t in (0 : ℝ)..x, θ t) - (∫ t in (0 : ℝ)..R, θ t) = 0
    linarith

lemma locInt_interval {F : ℝ → ℝ} (hF : LocallyIntegrable F volume) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  intervalIntegrable_iff.mpr
    ((hF.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

lemma prim_ibp {F ψ : ℝ → ℝ} (hF : LocallyIntegrable F volume) (hψ : ContDiff ℝ smooth ψ)
    (hs : HasCompactSupport ψ) :
    ∫ x, (∫ t in (0 : ℝ)..x, F t) * deriv ψ x = -∫ x, F x * ψ x := by
  obtain ⟨R, hR, hz⟩ := exists_radius hs
  obtain ⟨R', _, hz'⟩ := exists_radius hs.deriv
  have hS : 0 < max R R' := lt_of_lt_of_le hR (le_max_left _ _)
  have z : ∀ x, max R R' ≤ |x| → ψ x = 0 := fun x hx => hz x (le_trans (le_max_left _ _) hx)
  have z' : ∀ x, max R R' ≤ |x| → deriv ψ x = 0 :=
    fun x hx => hz' x (le_trans (le_max_right _ _) hx)
  generalize max R R' = S at hS z z'
  have hAC := (locInt_interval hF (-S) S).absolutelyContinuousOnInterval_intervalIntegral (c := 0)
    (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
  have hACψ : AbsolutelyContinuousOnInterval ψ (-S) S :=
    (hψ.of_le one_le_smooth).contDiffOn.absolutelyContinuousOnInterval
  have h := hAC.integral_mul_deriv_eq_deriv_mul hACψ
  have e : ∫ x in (-S)..S, deriv (fun x => ∫ v in (0 : ℝ)..x, F v) x * ψ x =
      ∫ x in (-S)..S, F x * ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hF] with x hx _
    rw [(hx 0).deriv]
  rw [e, z S (le_abs_self S), z (-S) (by rw [abs_neg]; exact le_abs_self S)] at h
  rw [integral_eq_interval hS (fun x hx => by rw [z' x hx, mul_zero]),
    integral_eq_interval (g := fun x => F x * ψ x) hS (fun x hx => by rw [z x hx, mul_zero]), h]
  ring

lemma kernel_integrable : Integrable kernel :=
  cc_int contDiff_kernel.continuous hasCompactSupport_kernel

lemma weak_deriv {G F : ℝ → ℝ} (hG : LocallyIntegrable G volume)
    (hF : LocallyIntegrable F volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ∫ x, G x * deriv ψ x = -∫ x, F x * ψ x) :
    ∃ c : ℝ, ∀ᵐ x, G x = c + ∫ t in (0 : ℝ)..x, F t := by
  obtain ⟨P, hPe⟩ : ∃ P : ℝ → ℝ, ∀ x, P x = ∫ t in (0 : ℝ)..x, F t := ⟨_, fun _ => rfl⟩
  have hPc : Continuous P := by
    rw [show P = fun x => ∫ t in (0 : ℝ)..x, F t from funext hPe]
    exact intervalIntegral.continuous_primitive (locInt_interval hF) 0
  have hP : ∀ ψ : ℝ → ℝ, ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ∫ x, P x * deriv ψ x = -∫ x, F x * ψ x := by
    intro ψ h1 h2
    simp only [hPe]
    exact prim_ibp hF h1 h2
  have hHl : LocallyIntegrable (fun x => G x - P x) volume := hG.sub hPc.locallyIntegrable
  have hz := ae_zero_of_test
    (h := fun x => G x - P x - ∫ y, (G y - P y) * kernel y)
    (hHl.sub continuous_const.locallyIntegrable) ?_
  · exact ⟨∫ y, (G y - P y) * kernel y, hz.mono fun x hx => by rw [← hPe x]; linarith⟩
  intro ρ hρ hs
  have hρi : Integrable ρ := cc_int hρ.continuous hs
  have hθ : ContDiff ℝ smooth (fun x => ρ x + (-∫ y, ρ y) * kernel x) :=
    hρ.add (contDiff_const.mul contDiff_kernel)
  have hθs : HasCompactSupport (fun x => ρ x + (-∫ y, ρ y) * kernel x) :=
    hcs_lin hs hasCompactSupport_kernel _
  obtain ⟨ψ, hψ, hψs, hd⟩ := exists_primitive_cs hθ hθs (by
    rw [integral_add hρi (kernel_integrable.const_mul _), integral_const_mul, integral_kernel]
    ring)
  have h1 := h ψ hψ hψs
  have h2 := hP ψ hψ hψs
  rw [hd] at h1 h2
  have i1 := locallyIntegrable_mul_of_hasCompactSupport hG hθ.continuous hθs
  have i2 := locallyIntegrable_mul_of_hasCompactSupport hPc.locallyIntegrable hθ.continuous hθs
  have i3 := locallyIntegrable_mul_of_hasCompactSupport hHl hρ.continuous hs
  have i4 := locallyIntegrable_mul_of_hasCompactSupport hHl contDiff_kernel.continuous
    hasCompactSupport_kernel
  have h3 : ∫ x, (G x * (ρ x + (-∫ y, ρ y) * kernel x) -
      P x * (ρ x + (-∫ y, ρ y) * kernel x)) = 0 := by
    rw [integral_sub i1 i2, h1, h2]; ring
  have h4 : ∫ x, (G x * (ρ x + (-∫ y, ρ y) * kernel x) -
      P x * (ρ x + (-∫ y, ρ y) * kernel x)) =
      (∫ x, (G x - P x) * ρ x) + (-∫ y, ρ y) * ∫ x, (G x - P x) * kernel x := by
    rw [← integral_const_mul, ← integral_add i3 (i4.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h5 : ∫ x, (G x - P x - ∫ y, (G y - P y) * kernel y) * ρ x =
      (∫ x, (G x - P x) * ρ x) - (∫ y, (G y - P y) * kernel y) * ∫ x, ρ x := by
    rw [← integral_const_mul, ← integral_sub i3 (hρi.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [h5]
  rw [h3] at h4
  linarith

lemma weak_second {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
      ∫ x, h x * deriv (deriv φ) x = 0) :
    ∃ c₀ c₁ : ℝ, ∀ᵐ x, h x = c₀ + c₁ * x := by
  have hk' : ContDiff ℝ smooth (deriv kernel) := contDiff_deriv_smooth contDiff_kernel
  obtain ⟨c, hc⟩ := weak_deriv (F := fun _ => -∫ x, h x * deriv kernel x) hh
    continuous_const.locallyIntegrable (by
      intro ψ hψ hs
      have hψi : Integrable ψ := cc_int hψ.continuous hs
      have hθ : ContDiff ℝ smooth (fun x => ψ x + (-∫ y, ψ y) * kernel x) :=
        hψ.add (contDiff_const.mul contDiff_kernel)
      have hθs : HasCompactSupport (fun x => ψ x + (-∫ y, ψ y) * kernel x) :=
        hcs_lin hs hasCompactSupport_kernel _
      obtain ⟨φ, hφ, hφs, hd⟩ := exists_primitive_cs hθ hθs (by
        rw [integral_add hψi (kernel_integrable.const_mul _), integral_const_mul,
          integral_kernel]
        ring)
      have h1 := horth φ hφ hφs
      have hd2 : deriv (deriv φ) = fun x => deriv ψ x + (-∫ y, ψ y) * deriv kernel x := by
        rw [hd]
        funext x
        exact ((hψ.differentiable smooth_ne x).hasDerivAt.fun_add
          ((contDiff_kernel.differentiable smooth_ne x).hasDerivAt.const_mul _)).deriv
      rw [hd2] at h1
      have i1 := locallyIntegrable_mul_of_hasCompactSupport hh
        (contDiff_deriv_smooth hψ).continuous hs.deriv
      have i2 := locallyIntegrable_mul_of_hasCompactSupport hh hk'.continuous
        hasCompactSupport_kernel.deriv
      have h2 : ∫ x, h x * (deriv ψ x + (-∫ y, ψ y) * deriv kernel x) =
          (∫ x, h x * deriv ψ x) + (-∫ y, ψ y) * ∫ x, h x * deriv kernel x := by
        rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [integral_const_mul]
      rw [h2] at h1
      linarith)
  refine ⟨c, -∫ x, h x * deriv kernel x, hc.mono fun x hx => ?_⟩
  rw [hx, intervalIntegral.integral_const, smul_eq_mul]
  ring

end WeakDeriv
section RadialInequality

lemma sobolev_nondensity {b : ℝ → ℝ}
    (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100) (hbInt : Integrable b)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u →
        ε ≤ smoothEnergy (radius b) p (fun q => 1 - u q) := by
  let a := radius b
  have haSmooth : ContDiff ℝ smooth a := contDiff_radius hbSmooth hbPos
  have haPos : ∀ r, 0 < a r := radius_pos hbPos
  have haInt : Integrable a := by
    refine (hbInt.const_mul (9 / 4 : ℝ)).mono' haSmooth.continuous.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_pos (haPos r)]
    exact radius_upper hbPos r
  have hApos : 0 < ∫ r, a r := by
    rw [integral_pos_iff_support_of_nonneg (fun r => (haPos r).le) haInt]
    have hEq : Function.support a = Set.univ := Set.eq_univ_of_forall (fun r => (haPos r).ne')
    rw [hEq]
    simp
  let c0 : ℝ := ∫ r in (-1 : ℝ)..1, a r
  have hc0_pos : 0 < c0 :=
    intervalIntegral_pos_of_pos_on_Icc (by norm_num : (-1 : ℝ) < 1) haSmooth.continuous
      (fun r _ => haPos r)
  -- Lower bound constant
  let δ1 : ℝ := c0 / (1 + 10 * c0)
  have hδ1_pos : 0 < δ1 := div_pos hc0_pos (by positivity)
  let ε : ℝ := (2 * Real.pi) * (δ1 / 3) ^ p / (∫ r, a r) ^ (p - 1)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    exact div_pos (mul_pos h2pi (Real.rpow_pos_of_pos (by positivity) p))
      (Real.rpow_pos_of_pos hApos _)
  refine ⟨ε, hε_pos, fun u hu => ?_⟩
  rcases hu with ⟨huSmooth, huPer, R0, hR0, huSupp⟩
  let R := max R0 1
  have hR1 : 1 ≤ R := le_max_right _ _
  let v : CylinderCoordinates → ℝ := fun q => 1 - u q
  have hvSmooth : ContDiff ℝ smooth v := contDiff_const.sub huSmooth
  have hvPer : ∀ r θ, v (r, θ + 2 * Real.pi) = v (r, θ) := by
    intro r θ; simp [v, huPer r θ]
  have hvOne : ∀ r θ, R < |r| → v (r, θ) = 1 := by
    intro r θ hr
    have hr0 : R0 < |r| := lt_of_le_of_lt (le_max_left R0 1) hr
    simp [v, huSupp r θ hr0]
  let w := radialAvg v
  have hwSmooth : ContDiff ℝ smooth w := contDiff_radialAvg hvSmooth
  have hwOne : ∀ r, R < |r| → w r = 1 := by
    intro r hr
    unfold w radialAvg
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun θ _ => hvOne r θ hr)]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hw'Zero : ∀ r, R < |r| → deriv w r = 0 := by
    intro r hr
    have hEv : w =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with x hx
      exact hwOne x hx
    rw [hEv.deriv_eq, deriv_const]
  have hw''Zero : ∀ r, R < |r| → deriv (deriv w) r = 0 := by
    intro r hr
    have hEv : deriv w =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with x hx
      exact hw'Zero x hx
    rw [hEv.deriv_eq, deriv_const]
  -- Apply Key 1D inequality on [-(R+1), R+1]
  have hA_lt : -(R + 1) ≤ R + 1 := by linarith
  have hkey := radial_L1_deriv_bound hbSmooth hbPos hbDeriv (hwSmooth.of_le (by first | exact one_le_smooth | exact two_le_smooth)) hA_lt
  have hBzero : deriv w (R + 1) = 0 := hw'Zero (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hAzero : deriv w (-(R + 1)) = 0 :=
    hw'Zero (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hBzero, hAzero, abs_zero, mul_zero, mul_zero, add_zero, add_zero] at hkey
  -- For r ∈ [-1, 1], 1 - |w r| ≤ ∫_{-(R+1)}^{R+1} |w'|
  have hw_gap : ∀ r ∈ Icc (-1 : ℝ) 1, 1 ≤ |w r| + ∫ s in (-(R + 1))..(R + 1), |deriv w s| := by
    intro r hr
    have hrB : r ≤ R + 1 := by linarith [hr.2, hR1]
    have hAr : -(R + 1) ≤ r := by linarith [hr.1, hR1]
    have hftc : w (R + 1) - w r = ∫ s in r..(R + 1), deriv w s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hwSmooth.differentiable smooth_ne s).hasDerivAt)
        ((hwSmooth.continuous_deriv one_le_smooth).intervalIntegrable r (R + 1))).symm
    have hwR1 : w (R + 1) = 1 := hwOne (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [hwR1] at hftc
    have h1 : 1 - |w r| ≤ |1 - w r| := by linarith [abs_sub_abs_le_abs_sub (1 : ℝ) (w r), (abs_one : |(1 : ℝ)| = 1)]
    have h2 : |1 - w r| ≤ ∫ s in r..(R + 1), |deriv w s| := by
      rw [hftc]
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm hrB (f := deriv w)
    have h3 : ∫ s in r..(R + 1), |deriv w s| ≤ ∫ s in (-(R + 1))..(R + 1), |deriv w s| := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hwSmooth.continuous_deriv one_le_smooth).abs.intervalIntegrable (-(R + 1)) r)
        ((hwSmooth.continuous_deriv one_le_smooth).abs.intervalIntegrable r (R + 1))
      have hnn : 0 ≤ ∫ s in (-(R + 1))..r, |deriv w s| :=
        intervalIntegral.integral_nonneg hAr (fun _ _ => abs_nonneg _)
      linarith
    linarith
  -- Integrability of the radial L1 terms
  have hwInt1 : Integrable (fun r => a r * |w r|) := by
    have hcont : Continuous (fun r => a r * |w r|) := haSmooth.continuous.mul hwSmooth.continuous.abs
    have hIcc : IntegrableOn (fun r => a r * |w r|) (Icc (-R) R) := hcont.integrableOn_Icc
    have hCompl : IntegrableOn (fun r => a r * |w r|) (Icc (-R) R)ᶜ := by
      refine haInt.integrableOn.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with r hr
      have hgt : R < |r| := by
        by_contra hle
        rw [not_lt, abs_le] at hle
        exact hr hle
      rw [hwOne r hgt, abs_one, mul_one, Real.norm_eq_abs, abs_of_pos (haPos r)]
    rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R)]
    exact hIcc.union hCompl
  have hSupp_w' : HasCompactSupport (deriv w) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hnot hle
    exact hr (hw'Zero r hgt)
  have hSupp_w'' : HasCompactSupport (deriv (deriv w)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hnot hle
    exact hr (hw''Zero r hgt)
  have hw'Int1 : Integrable (fun r => |deriv a r| * |deriv w r|) :=
    ((haSmooth.continuous_deriv one_le_smooth).abs.mul
      (hwSmooth.continuous_deriv one_le_smooth).abs).integrable_of_hasCompactSupport
      (hSupp_w'.comp_left abs_zero |>.mul_left)
  have hw''Int1 : Integrable (fun r => a r * |deriv (deriv w) r|) := by
    have hw2Cont : Continuous (deriv (deriv w)) :=
      (contDiff_deriv_smooth hwSmooth).continuous_deriv one_le_smooth
    exact (haSmooth.continuous.mul hw2Cont.abs).integrable_of_hasCompactSupport
      (hSupp_w''.comp_left abs_zero |>.mul_left)
  -- Integrate hw_gap against a on [-1, 1]
  have hc0_le : c0 ≤ (∫ r, a r * |w r|) + c0 * (∫ s in (-(R + 1))..(R + 1), |deriv w s|) := by
    have h1 : c0 ≤ ∫ r in (-1 : ℝ)..1, (a r * |w r| + a r * ∫ s in (-(R + 1))..(R + 1), |deriv w s|) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (haSmooth.continuous.intervalIntegrable (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      intro r hr
      have := mul_le_mul_of_nonneg_left (hw_gap r hr) (haPos r).le
      linarith
    have hadd_eq : ∫ r in (-1 : ℝ)..1, (a r * |w r| + a r * ∫ s in (-(R + 1))..(R + 1), |deriv w s|) =
        (∫ r in (-1 : ℝ)..1, a r * |w r|) +
        (∫ r in (-1 : ℝ)..1, a r) * (∫ s in (-(R + 1))..(R + 1), |deriv w s|) := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        intervalIntegral.integral_mul_const]
    have h2 : ∫ r in (-1 : ℝ)..1, a r * |w r| ≤ ∫ r, a r * |w r| := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact setIntegral_le_integral hwInt1 (ae_of_all _ (fun r => mul_nonneg (haPos r).le (abs_nonneg _)))
    dsimp [c0] at h1 ⊢
    linarith
  have hI'_le : ∫ r in (-(R + 1))..(R + 1), |deriv a r| * |deriv w r| ≤
      ∫ r, |deriv a r| * |deriv w r| := by
    rw [intervalIntegral.integral_of_le hA_lt]
    exact setIntegral_le_integral hw'Int1 (ae_of_all _ (fun _ => by positivity))
  have hI''_le : ∫ r in (-(R + 1))..(R + 1), a r * |deriv (deriv w) r| ≤
      ∫ r, a r * |deriv (deriv w) r| := by
    rw [intervalIntegral.integral_of_le hA_lt]
    exact setIntegral_le_integral hw''Int1 (ae_of_all _ (fun r => mul_nonneg (haPos r).le (abs_nonneg _)))
  -- Therefore E1 := ∫ a |w| + ∫ |a'| |w'| + ∫ a |w''| ≥ δ1
  let I0 := ∫ r, a r * |w r|
  let I1 := ∫ r, a r * |(deriv a r / a r) * deriv w r|
  let I2 := ∫ r, a r * |deriv (deriv w) r|
  have hI1_eq : I1 = ∫ r, |deriv a r| * |deriv w r| := by
    dsimp [I1]
    congr 1; ext r
    rw [abs_mul, abs_div, abs_of_pos (haPos r)]
    field_simp [(haPos r).ne']
  have hE1_ge : δ1 ≤ I0 + I1 + I2 := by
    have hkey' : ∫ r in (-(R + 1))..(R + 1), |deriv w r| ≤ 10 * I1 + 2 * I2 := by
      change ∫ r in (-(R + 1))..(R + 1), |deriv w r| ≤
        10 * (∫ r in (-(R + 1))..(R + 1), |deriv a r| * |deriv w r|) +
        2 * (∫ r in (-(R + 1))..(R + 1), a r * |deriv (deriv w) r|) at hkey
      dsimp [I2]
      rw [hI1_eq]
      linarith
    have h1 : c0 ≤ I0 + c0 * (10 * I1 + 2 * I2) := by
      dsimp [I0]
      nlinarith [hc0_pos, hc0_le, hkey']
    have hI0_nn : 0 ≤ I0 := integral_nonneg (fun r => mul_nonneg (haPos r).le (abs_nonneg _))
    have hI1_nn : 0 ≤ I1 := integral_nonneg (fun r => mul_nonneg (haPos r).le (abs_nonneg _))
    have hI2_nn : 0 ≤ I2 := integral_nonneg (fun r => mul_nonneg (haPos r).le (abs_nonneg _))
    have h2 : c0 ≤ (1 + 10 * c0) * (I0 + I1 + I2) := by nlinarith
    dsimp [δ1]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Now relate I0, I1, I2 to the p-th powers via weighted_holder
  have hwIntP : Integrable (fun r => a r * |w r| ^ p) := by
    have hcont : Continuous (fun r => a r * |w r| ^ p) :=
      haSmooth.continuous.mul (hwSmooth.continuous.abs.rpow_const (fun _ => Or.inr (by linarith)))
    have hIcc : IntegrableOn (fun r => a r * |w r| ^ p) (Icc (-R) R) := hcont.integrableOn_Icc
    have hCompl : IntegrableOn (fun r => a r * |w r| ^ p) (Icc (-R) R)ᶜ := by
      refine haInt.integrableOn.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with r hr
      have hgt : R < |r| := by
        by_contra hle; rw [not_lt, abs_le] at hle; exact hr hle
      rw [hwOne r hgt, abs_one, Real.one_rpow, mul_one, Real.norm_eq_abs, abs_of_pos (haPos r)]
    rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R)]
    exact hIcc.union hCompl
  have hw'IntP : Integrable (fun r => a r * |(deriv a r / a r) * deriv w r| ^ p) := by
    have hcont : Continuous (fun r => a r * |(deriv a r / a r) * deriv w r| ^ p) :=
      haSmooth.continuous.mul ((((haSmooth.continuous_deriv one_le_smooth).div haSmooth.continuous
        (fun r => (haPos r).ne')).mul (hwSmooth.continuous_deriv one_le_smooth)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hnot hle
    have hz : deriv w r = 0 := hw'Zero r hgt
    exact hr (by simp [hz, Real.zero_rpow (lt_of_lt_of_le one_pos hp).ne'])
  have hw''IntP : Integrable (fun r => a r * |deriv (deriv w) r| ^ p) := by
    have hw2Cont : Continuous (deriv (deriv w)) :=
      (contDiff_deriv_smooth hwSmooth).continuous_deriv one_le_smooth
    have hcont : Continuous (fun r => a r * |deriv (deriv w) r| ^ p) :=
      haSmooth.continuous.mul (hw2Cont.abs.rpow_const (fun _ => Or.inr (by linarith)))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hnot hle
    have hz : deriv (deriv w) r = 0 := hw''Zero r hgt
    exact hr (by simp [hz, Real.zero_rpow (lt_of_lt_of_le one_pos hp).ne'])
  have hI1_int : Integrable (fun r => a r * |(deriv a r / a r) * deriv w r|) := by
    have hEq : (fun r => a r * |(deriv a r / a r) * deriv w r|) =
        fun r => |deriv a r| * |deriv w r| := by
      ext r; rw [abs_mul, abs_div, abs_of_pos (haPos r)]; field_simp [(haPos r).ne']
    rw [hEq]; exact hw'Int1
  have hH0 := weighted_holder hp haPos haInt (fun _ => abs_nonneg _) hwInt1 hwIntP
  have hH1 := weighted_holder hp haPos haInt (fun _ => abs_nonneg _) hI1_int hw'IntP
  have hH2 := weighted_holder hp haPos haInt (fun _ => abs_nonneg _) hw''Int1 hw''IntP
  -- At least one of I0, I1, I2 is ≥ δ1 / 3, so the sum of p-th powers is ≥ (δ1 / 3)^p
  let J0 := ∫ r, a r * |w r| ^ p
  let J1 := ∫ r, a r * |(deriv a r / a r) * deriv w r| ^ p
  let J2 := ∫ r, a r * |deriv (deriv w) r| ^ p
  have hJ_nn0 : 0 ≤ J0 := integral_nonneg (fun r => mul_nonneg (haPos r).le (Real.rpow_nonneg (abs_nonneg _) p))
  have hJ_nn1 : 0 ≤ J1 := integral_nonneg (fun r => mul_nonneg (haPos r).le (Real.rpow_nonneg (abs_nonneg _) p))
  have hJ_nn2 : 0 ≤ J2 := integral_nonneg (fun r => mul_nonneg (haPos r).le (Real.rpow_nonneg (abs_nonneg _) p))
  have hJsum : (δ1 / 3) ^ p ≤ (∫ r, a r) ^ (p - 1) * (J0 + J1 + J2) := by
    have hcases : δ1 / 3 ≤ I0 ∨ δ1 / 3 ≤ I1 ∨ δ1 / 3 ≤ I2 := by
      by_contra hnot
      push_neg at hnot
      linarith
    rcases hcases with h0 | h1 | h2
    · calc (δ1 / 3) ^ p ≤ I0 ^ p := Real.rpow_le_rpow (by positivity) h0 (by linarith)
        _ ≤ (∫ r, a r) ^ (p - 1) * J0 := hH0
        _ ≤ (∫ r, a r) ^ (p - 1) * (J0 + J1 + J2) := by
            gcongr; linarith
    · calc (δ1 / 3) ^ p ≤ I1 ^ p := Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ ≤ (∫ r, a r) ^ (p - 1) * J1 := hH1
        _ ≤ (∫ r, a r) ^ (p - 1) * (J0 + J1 + J2) := by
            gcongr; linarith
    · calc (δ1 / 3) ^ p ≤ I2 ^ p := Real.rpow_le_rpow (by positivity) h2 (by linarith)
        _ ≤ (∫ r, a r) ^ (p - 1) * J2 := hH2
        _ ≤ (∫ r, a r) ^ (p - 1) * (J0 + J1 + J2) := by
            gcongr; linarith
  -- Finally, bound 2π * (J0 + J1 + J2) ≤ smoothEnergy a p v
  have hSmoothE_ge : (2 * Real.pi) * (J0 + J1 + J2) ≤ smoothEnergy a p v := by
    unfold smoothEnergy
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    -- First show for each r, 2π * a r * (|w r|^p + |(a'/a) w'|^p + |w''|^p) ≤ inner θ-integral
    have hpt_r := energy_pt haSmooth haPos hvSmooth hvPer hp
    have hint_E := energy_int haSmooth haPos haInt hvSmooth hvOne hp
    have hint_L : Integrable (fun r => (2 * Real.pi) *
        (a r * |w r| ^ p + a r * |(deriv a r / a r) * deriv w r| ^ p +
          a r * |deriv (deriv w) r| ^ p)) :=
      ((hwIntP.add hw'IntP).add hw''IntP).const_mul _
    calc (2 * Real.pi) * (J0 + J1 + J2)
        = ∫ r, (2 * Real.pi) * (a r * |w r| ^ p + a r * |(deriv a r / a r) * deriv w r| ^ p +
            a r * |deriv (deriv w) r| ^ p) := by
          have h12 : Integrable (fun r => a r * |w r| ^ p +
              a r * |(deriv a r / a r) * deriv w r| ^ p) := hwIntP.add hw'IntP
          rw [integral_const_mul, integral_add h12 hw''IntP, integral_add hwIntP hw'IntP]
      _ ≤ ∫ r, ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
            (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
              |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
              |angularHessian a v (r, θ)| ^ p) :=
          integral_mono hint_L hint_E hpt_r
  dsimp [ε]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hApos _)]
  have h1 := mul_le_mul_of_nonneg_left hJsum (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have h2 := mul_le_mul_of_nonneg_left hSmoothE_ge (Real.rpow_pos_of_pos hApos (p - 1)).le
  linarith

end RadialInequality

/-! ### Section 9: the Hilbert space projection -/

section Hilbert

abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev HS := Lp E3 2 (volume : Measure ℝ)

noncomputable def vec (x y z : ℝ) : E3 := !₂[x, y, z]

lemma vec_zero : vec 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

lemma inner_vec (v : E3) (x y z : ℝ) : ⟪v, vec x y z⟫_ℝ = v 0 * x + v 1 * y + v 2 * z := by
  have h : ∀ s t : ℝ, ⟪s, t⟫_ℝ = s * t := fun s t => by simp [mul_comm]
  rw [PiLp.inner_apply, Fin.sum_univ_three, h, h, h]
  rfl

lemma vec_cont {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun r => vec (f r) (g r) (h r)) := by
  unfold vec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => ?_))
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma vec_memLp {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (sf : HasCompactSupport f) (sg : HasCompactSupport g) (sh : HasCompactSupport h) :
    MemLp (fun r => vec (f r) (g r) (h r)) 2 volume := by
  refine (vec_cont hf hg hh).memLp_of_hasCompactSupport ?_
  obtain ⟨R1, _, h1⟩ := exists_radius sf
  obtain ⟨R2, _, h2⟩ := exists_radius sg
  obtain ⟨R3, _, h3⟩ := exists_radius sh
  refine HasCompactSupport.intro
    (isCompact_Icc (a := -(max R1 (max R2 R3))) (b := max R1 (max R2 R3))) (fun x hx => ?_)
  have hle : max R1 (max R2 R3) ≤ |x| := by
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hx ⟨hlt.1.le, hlt.2.le⟩
  have e1 := h1 x (le_trans (le_max_left _ _) hle)
  have e2 := h2 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle)
  have e3 := h3 x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)
  change vec (f x) (g x) (h x) = 0
  rw [e1, e2, e3, vec_zero]

lemma inner_toLp_vec (v : HS) {f g h : ℝ → ℝ}
    (hm : MemLp (fun r => vec (f r) (g r) (h r)) 2 volume) :
    ⟪v, hm.toLp _⟫_ℝ = ∫ r, (v r 0 * f r + v r 1 * g r + v r 2 * h r) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with r hr
  rw [hr, inner_vec]

lemma comp_memLp (v : HS) (i : Fin 3) : MemLp (fun r => v r i) 2 volume := by
  have hc : Continuous (fun x : E3 => x i) := by fun_prop
  exact (Lp.memLp v).of_le (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun r => PiLp.norm_apply_le (v r) i)

lemma comp_loc (v : HS) (i : Fin 3) {w : ℝ → ℝ} (hw : Continuous w) :
    LocallyIntegrable (fun r => w r * v r i) volume := by
  have h1 : LocallyIntegrable (fun r => v r i) volume :=
    (comp_memLp v i).locallyIntegrable (by norm_num)
  rw [locallyIntegrable_iff]
  intro K hK
  exact (h1.integrableOn_isCompact hK).continuousOn_mul hw.continuousOn hK

lemma cs_sq {a g : ℝ → ℝ} (haPos : ∀ r, 0 < a r) (haInt : Integrable a)
    (hg : ∀ r, 0 ≤ g r) (h1 : Integrable (fun r => a r * g r))
    (h2 : Integrable (fun r => a r * (g r) ^ 2)) :
    ∫ r, a r * g r ≤ Real.sqrt ((∫ r, a r) * ∫ r, a r * (g r) ^ 2) := by
  have h := weighted_holder (p := 2) (by norm_num) haPos haInt hg h1
    (by simpa only [Real.rpow_two] using h2)
  rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] at h
  simp only [Real.rpow_two] at h
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

/-- The quadratic energy of a radial test. -/
noncomputable def qE (a : ℝ → ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  a r * φ r ^ 2 + (a r + deriv a r ^ 2 / a r) * deriv φ r ^ 2 + a r * deriv (deriv φ) r ^ 2

lemma qE_int {a φ : ℝ → ℝ} (haS : ContDiff ℝ smooth a) (haPos : ∀ r, 0 < a r)
    (hφ : ContDiff ℝ smooth φ) (hs : HasCompactSupport φ) : Integrable (qE a φ) := by
  have h0 := haS.continuous
  have h1 := (contDiff_deriv_smooth haS).continuous
  have h2 := (contDiff_deriv_smooth hφ).continuous
  have h3 := (contDiff_deriv_smooth (contDiff_deriv_smooth hφ)).continuous
  have h4 := hφ.continuous
  have hne : ∀ r, a r ≠ 0 := fun r => (haPos r).ne'
  have hc : Continuous (qE a φ) := by
    unfold qE
    exact ((h0.mul (h4.pow 2)).add ((h0.add ((h1.pow 2).div h0 hne)).mul (h2.pow 2))).add
      (h0.mul (h3.pow 2))
  refine cc_int hc ?_
  obtain ⟨R1, _, z1⟩ := exists_radius hs
  obtain ⟨R2, _, z2⟩ := exists_radius hs.deriv
  obtain ⟨R3, _, z3⟩ := exists_radius hs.deriv.deriv
  refine hcs_of_radius (R := max R1 (max R2 R3)) (fun x hle => ?_)
  unfold qE
  rw [z1 x (le_trans (le_max_left _ _) hle),
    z2 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle),
    z3 x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle)]
  ring

lemma sup_bound {b : ℝ → ℝ} (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100) (haInt : Integrable (radius b))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ smooth φ) (hs : HasCompactSupport φ) (x : ℝ) :
    |φ x| ≤ 12 * Real.sqrt ((∫ r, radius b r) * ∫ r, qE (radius b) φ r) := by
  have haS : ContDiff ℝ smooth (radius b) := contDiff_radius hbSmooth hbPos
  have haPos : ∀ r, 0 < radius b r := radius_pos hbPos
  have hkey := fun (S : ℝ) (hS : -S ≤ S) =>
    radial_L1_deriv_bound hbSmooth hbPos hbDeriv (hφ.of_le two_le_smooth) hS
  generalize radius b = a at *
  have ha0 := haS.continuous
  have ha1 := (contDiff_deriv_smooth haS).continuous
  have hφ1 := contDiff_deriv_smooth hφ
  have hφ2 := (contDiff_deriv_smooth hφ1).continuous
  have hne : ∀ r, a r ≠ 0 := fun r => (haPos r).ne'
  have hQi := qE_int haS haPos hφ hs
  have hA0 : 0 ≤ ∫ r, a r := integral_nonneg (fun r => (haPos r).le)
  have hquot : ∀ r, 0 ≤ deriv a r ^ 2 / a r := fun r => div_nonneg (sq_nonneg _) (haPos r).le
  -- the two Cauchy-Schwarz bounds
  have i1 : Integrable (fun r => a r * (|deriv a r / a r| * |deriv φ r|)) :=
    cc_int (ha0.mul ((ha1.div ha0 hne).abs.mul hφ1.continuous.abs))
      (hcs_mul (hcs_mul (hs.deriv.comp_left abs_zero)))
  have i2 : Integrable (fun r => a r * (|deriv a r / a r| * |deriv φ r|) ^ 2) := by
    refine cc_int (ha0.mul (((ha1.div ha0 hne).abs.mul hφ1.continuous.abs).pow 2)) ?_
    obtain ⟨R, _, z⟩ := exists_radius hs.deriv
    exact hcs_of_radius (R := R) (fun y hy => by simp [z y hy])
  have i3 : Integrable (fun r => a r * |deriv (deriv φ) r|) :=
    cc_int (ha0.mul hφ2.abs) (hcs_mul (hs.deriv.deriv.comp_left abs_zero))
  have i4 : Integrable (fun r => a r * |deriv (deriv φ) r| ^ 2) := by
    refine cc_int (ha0.mul (hφ2.abs.pow 2)) ?_
    obtain ⟨R, _, z⟩ := exists_radius hs.deriv.deriv
    exact hcs_of_radius (R := R) (fun y hy => by simp [z y hy])
  have c1 := cs_sq haPos haInt (fun r => mul_nonneg (abs_nonneg _) (abs_nonneg _)) i1 i2
  have c2 := cs_sq haPos haInt (fun r => abs_nonneg _) i3 i4
  have d1 : ∫ r, a r * (|deriv a r / a r| * |deriv φ r|) ^ 2 ≤ ∫ r, qE a φ r := by
    refine integral_mono i2 hQi (fun r => ?_)
    have e : a r * (|deriv a r / a r| * |deriv φ r|) ^ 2 =
        deriv a r ^ 2 / a r * deriv φ r ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
      have := hne r
      field_simp
    have p1 : 0 ≤ a r * φ r ^ 2 := mul_nonneg (haPos r).le (sq_nonneg _)
    have p2 : 0 ≤ a r * deriv φ r ^ 2 := mul_nonneg (haPos r).le (sq_nonneg _)
    have p3 : 0 ≤ a r * deriv (deriv φ) r ^ 2 := mul_nonneg (haPos r).le (sq_nonneg _)
    change a r * (|deriv a r / a r| * |deriv φ r|) ^ 2 ≤ qE a φ r
    rw [e]
    unfold qE
    linarith
  have d2 : ∫ r, a r * |deriv (deriv φ) r| ^ 2 ≤ ∫ r, qE a φ r := by
    refine integral_mono i4 hQi (fun r => ?_)
    have p1 : 0 ≤ a r * φ r ^ 2 := mul_nonneg (haPos r).le (sq_nonneg _)
    have p2 : 0 ≤ (a r + deriv a r ^ 2 / a r) * deriv φ r ^ 2 :=
      mul_nonneg (add_nonneg (haPos r).le (hquot r)) (sq_nonneg _)
    change a r * |deriv (deriv φ) r| ^ 2 ≤ qE a φ r
    rw [sq_abs]
    unfold qE
    linarith
  have c1' := le_trans c1 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left d1 hA0))
  have c2' := le_trans c2 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left d2 hA0))
  -- choose a large interval
  obtain ⟨R1, hR1, z1⟩ := exists_radius hs
  obtain ⟨R2, _, z2⟩ := exists_radius hs.deriv
  obtain ⟨R3, _, z3⟩ := exists_radius hs.deriv.deriv
  obtain ⟨S, hS1, hS2, hS3, hSx⟩ : ∃ S, R1 ≤ S ∧ R2 ≤ S ∧ R3 ≤ S ∧ |x| ≤ S :=
    ⟨max (max R1 R2) (max R3 |x|), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hS : 0 < S := lt_of_lt_of_le hR1 hS1
  have aS : S ≤ |S| := le_abs_self S
  have aS' : S ≤ |-S| := by rw [abs_neg]; exact aS
  have hk := hkey S (by linarith)
  rw [z2 S (hS2.trans aS), z2 (-S) (hS2.trans aS'), abs_zero, mul_zero, mul_zero, add_zero,
    add_zero] at hk
  have f1 : ∫ r, a r * (|deriv a r / a r| * |deriv φ r|) =
      ∫ r in (-S)..S, |deriv a r| * |deriv φ r| := by
    rw [integral_eq_interval hS (fun y hy => by simp [z2 y (hS2.trans hy)])]
    refine intervalIntegral.integral_congr (fun r _ => ?_)
    change a r * (|deriv a r / a r| * |deriv φ r|) = |deriv a r| * |deriv φ r|
    rw [abs_div, abs_of_pos (haPos r)]
    have := hne r
    field_simp
  have f2 : ∫ r, a r * |deriv (deriv φ) r| = ∫ r in (-S)..S, a r * |deriv (deriv φ) r| :=
    integral_eq_interval hS (fun y hy => by simp [z3 y (hS3.trans hy)])
  rw [← f1, ← f2] at hk
  have hxS := abs_le.mp hSx
  have hii : ∀ u v, IntervalIntegrable (fun r => |deriv φ r|) volume u v :=
    fun u v => hφ1.continuous.abs.intervalIntegrable u v
  have g1 : ∫ r in (-S)..x, deriv φ r = φ x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (hφ.differentiable smooth_ne r).hasDerivAt)
      (hφ1.continuous.intervalIntegrable _ _), z1 (-S) (hS1.trans aS'), sub_zero]
  have g2 : |φ x| ≤ ∫ r in (-S)..x, |deriv φ r| := by
    rw [← g1]
    exact intervalIntegral.abs_integral_le_integral_abs hxS.1
  have g3 := intervalIntegral.integral_add_adjacent_intervals (hii (-S) x) (hii x S)
  have g4 : 0 ≤ ∫ r in x..S, |deriv φ r| :=
    intervalIntegral.integral_nonneg hxS.2 (fun _ _ => abs_nonneg _)
  linarith

lemma ibp_cs {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ smooth φ) (hψ : ContDiff ℝ smooth ψ)
    (hs : HasCompactSupport ψ) : ∫ x, (φ x * deriv ψ x + deriv φ x * ψ x) = 0 := by
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => φ x * ψ x)
    (fun x => ?_) ?_ ?_
  · refine ((hφ.differentiable smooth_ne x).hasDerivAt.fun_mul
      (hψ.differentiable smooth_ne x).hasDerivAt).congr_deriv ?_
    ring
  · exact (cc_int (hφ.continuous.mul (contDiff_deriv_smooth hψ).continuous)
      (hcs_mul hs.deriv)).add
      (cc_int ((contDiff_deriv_smooth hφ).continuous.mul hψ.continuous) (hcs_mul hs))
  · exact cc_int (hφ.continuous.mul hψ.continuous) (hcs_mul hs)

lemma cd_succ {n : ℕ} {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ContDiff ℝ n f') : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f := by
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
  rw [show deriv f = f' from funext fun x => (h x).deriv]
  exact hf'

lemma prim_hasDeriv {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, F t) (F x) x :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 x)
    (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt

/-- Regularity: a `C¹` weak solution of the radial fourth order equation is smooth. -/
lemma regularity {a m g0 g1 G2 : ℝ → ℝ} (haS : ContDiff ℝ smooth a) (haPos : ∀ r, 0 < a r)
    (hmS : ContDiff ℝ smooth m) (hg1c : Continuous g1)
    (hg0 : ∀ x, HasDerivAt g0 (g1 x) x)
    (hG2 : LocallyIntegrable G2 volume)
    (haG2 : LocallyIntegrable (fun x => a x * G2 x) volume)
    {c1 : ℝ} (hg1 : ∀ x, g1 x = c1 + ∫ t in (0 : ℝ)..x, G2 t)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
      (∫ x, a x * G2 x * deriv (deriv φ) x) =
        (∫ x, a x * (1 - g0 x) * φ x) - ∫ x, m x * g1 x * deriv φ x) :
    ∃ g2 : ℝ → ℝ, (∀ᵐ x, G2 x = g2 x) ∧ (∀ x, HasDerivAt g1 (g2 x) x) ∧
      ContDiff ℝ smooth (fun x => 1 - g0 x) := by
  have hg0c : Continuous g0 := continuous_iff_continuousAt.mpr fun x => (hg0 x).continuousAt
  have hc1 : Continuous (fun x => a x * (1 - g0 x)) :=
    haS.continuous.mul (continuous_const.sub hg0c)
  obtain ⟨F1, hF1⟩ : ∃ F1 : ℝ → ℝ, F1 = fun x => ∫ t in (0 : ℝ)..x, a t * (1 - g0 t) := ⟨_, rfl⟩
  have hF1d : ∀ x, HasDerivAt F1 (a x * (1 - g0 x)) x := fun x => by
    rw [hF1]; exact prim_hasDeriv hc1 x
  have hF1c : Continuous F1 := continuous_iff_continuousAt.mpr fun x => (hF1d x).continuousAt
  have hc2 : Continuous (fun x => F1 x + m x * g1 x) := hF1c.add (hmS.continuous.mul hg1c)
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℝ → ℝ, F2 = fun x => ∫ t in (0 : ℝ)..x, (F1 t + m t * g1 t) :=
    ⟨_, rfl⟩
  have hF2d : ∀ x, HasDerivAt F2 (F1 x + m x * g1 x) x := fun x => by
    rw [hF2]; exact prim_hasDeriv hc2 x
  have hF2c : Continuous F2 := continuous_iff_continuousAt.mpr fun x => (hF2d x).continuousAt
  obtain ⟨c, d, hcd⟩ := weak_second (h := fun x => a x * G2 x + (-1) * F2 x)
    (haG2.add (continuous_const.mul hF2c).locallyIntegrable) (by
      intro φ hφ hs
      have hφ1 := contDiff_deriv_smooth hφ
      have hφ2 := contDiff_deriv_smooth hφ1
      have j1 := prim_ibp hc1.locallyIntegrable hφ hs
      have j2 := prim_ibp hc2.locallyIntegrable hφ1 hs.deriv
      have hF1' : ∀ x, ∫ t in (0 : ℝ)..x, a t * (1 - g0 t) = F1 x := fun x => by rw [hF1]
      have hF2' : ∀ x, ∫ t in (0 : ℝ)..x, (F1 t + m t * g1 t) = F2 x := fun x => by rw [hF2]
      simp only [hF1'] at j1
      simp only [hF2'] at j2
      have k1 := locallyIntegrable_mul_of_hasCompactSupport haG2 hφ2.continuous hs.deriv.deriv
      have k2 : Integrable (fun x => F2 x * deriv (deriv φ) x) :=
        cc_int (hF2c.mul hφ2.continuous) (hcs_mul hs.deriv.deriv)
      have k3 : Integrable (fun x => F1 x * deriv φ x) :=
        cc_int (hF1c.mul hφ1.continuous) (hcs_mul hs.deriv)
      have k4 : Integrable (fun x => m x * g1 x * deriv φ x) :=
        cc_int ((hmS.continuous.mul hg1c).mul hφ1.continuous) (hcs_mul hs.deriv)
      have l1 : ∫ x, (a x * G2 x + (-1) * F2 x) * deriv (deriv φ) x =
          (∫ x, a x * G2 x * deriv (deriv φ) x) - ∫ x, F2 x * deriv (deriv φ) x := by
        rw [← integral_sub k1 k2]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      have l2 : ∫ x, (F1 x + m x * g1 x) * deriv φ x =
          (∫ x, F1 x * deriv φ x) + ∫ x, m x * g1 x * deriv φ x := by
        rw [← integral_add k3 k4]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [l1, hw φ hφ hs, j2, l2, j1]
      ring)
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ → ℝ, g2 = fun x => (F2 x + (c + d * x)) / a x := ⟨_, rfl⟩
  have hg2c : Continuous g2 := by
    rw [hg2]
    exact (hF2c.add (continuous_const.add (continuous_const.mul continuous_id))).div
      haS.continuous (fun r => (haPos r).ne')
  have hae : ∀ᵐ x, G2 x = g2 x := by
    filter_upwards [hcd] with x hx
    rw [hg2]
    change G2 x = (F2 x + (c + d * x)) / a x
    rw [eq_div_iff (haPos x).ne']
    linarith
  have hg1d : ∀ x, HasDerivAt g1 (g2 x) x := by
    intro x
    have e : g1 = fun x => c1 + ∫ t in (0 : ℝ)..x, g2 t := by
      funext y
      rw [hg1 y]
      congr 1
      exact intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ht)
    rw [e]
    exact (prim_hasDeriv hg2c x).const_add c1
  refine ⟨g2, hae, hg1d, ?_⟩
  have hInd : ∀ n : ℕ, ContDiff ℝ n g1 ∧ ContDiff ℝ n g0 := by
    intro n
    induction n with
    | zero => exact ⟨contDiff_zero.mpr hg1c, contDiff_zero.mpr hg0c⟩
    | succ n ih =>
      have ha : ContDiff ℝ n a := contDiff_infty.mp haS n
      have hm : ContDiff ℝ n m := contDiff_infty.mp hmS n
      have hle : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ n
      have q1 : ContDiff ℝ n F1 := (cd_succ hF1d (ha.mul (contDiff_const.sub ih.2))).of_le hle
      have q2 : ContDiff ℝ n F2 := (cd_succ hF2d (q1.add (hm.mul ih.1))).of_le hle
      have q3 : ContDiff ℝ n g2 := by
        rw [hg2]
        exact (q2.add (contDiff_const.add (contDiff_const.mul contDiff_id))).div ha
          (fun r => (haPos r).ne')
      exact ⟨cd_succ hg1d q3, cd_succ hg0 ih.1⟩
  exact contDiff_const.sub (contDiff_infty.mpr fun n => (hInd n).2)

end Hilbert

section Harmonic

/-- a.e. description of the test subspace. -/
noncomputable def tv (w0 w1 φ : ℝ → ℝ) (r : ℝ) : E3 :=
  vec (w0 r * φ r) (w1 r * deriv φ r) (w0 r * deriv (deriv φ) r)

lemma tv_memLp {w0 w1 φ : ℝ → ℝ} (h0 : Continuous w0) (h1 : Continuous w1)
    (hφ : ContDiff ℝ smooth φ) (hs : HasCompactSupport φ) : MemLp (tv w0 w1 φ) 2 volume :=
  vec_memLp (h0.mul hφ.continuous) (h1.mul (contDiff_deriv_smooth hφ).continuous)
    (h0.mul (contDiff_deriv_smooth (contDiff_deriv_smooth hφ)).continuous)
    (hcs_mul hs) (hcs_mul hs.deriv) (hcs_mul hs.deriv.deriv)

lemma vec_add (x y z x' y' z' : ℝ) :
    vec x y z + vec x' y' z' = vec (x + x') (y + y') (z + z') := by
  ext i
  fin_cases i <;> rfl

lemma vec_smul (c x y z : ℝ) : c • vec x y z = vec (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> rfl

lemma tv_add {w0 w1 φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ smooth φ) (hψ : ContDiff ℝ smooth ψ) (r : ℝ) :
    tv w0 w1 φ r + tv w0 w1 ψ r = tv w0 w1 (fun x => φ x + ψ x) r := by
  have d1 : deriv (fun x => φ x + ψ x) = fun x => deriv φ x + deriv ψ x := funext fun x =>
    ((hφ.differentiable smooth_ne x).hasDerivAt.fun_add
      (hψ.differentiable smooth_ne x).hasDerivAt).deriv
  have d2 : deriv (fun x => deriv φ x + deriv ψ x) = fun x =>
      deriv (deriv φ) x + deriv (deriv ψ) x := funext fun x =>
    (((contDiff_deriv_smooth hφ).differentiable smooth_ne x).hasDerivAt.fun_add
      ((contDiff_deriv_smooth hψ).differentiable smooth_ne x).hasDerivAt).deriv
  unfold tv
  rw [d1, d2, vec_add]
  simp only [mul_add]

lemma tv_smul {w0 w1 φ : ℝ → ℝ} (hφ : ContDiff ℝ smooth φ) (c r : ℝ) :
    c • tv w0 w1 φ r = tv w0 w1 (fun x => c * φ x) r := by
  have d1 : deriv (fun x => c * φ x) = fun x => c * deriv φ x := funext fun x =>
    ((hφ.differentiable smooth_ne x).hasDerivAt.const_mul c).deriv
  have d2 : deriv (fun x => c * deriv φ x) = fun x => c * deriv (deriv φ) x := funext fun x =>
    (((contDiff_deriv_smooth hφ).differentiable smooth_ne x).hasDerivAt.const_mul c).deriv
  unfold tv
  rw [d1, d2, vec_smul]
  simp only [mul_left_comm]

/-- The space of radial tests inside the Hilbert space. -/
def K0 (w0 w1 : ℝ → ℝ) : Submodule ℝ HS where
  carrier := {v | ∃ φ : ℝ → ℝ, ContDiff ℝ smooth φ ∧ HasCompactSupport φ ∧
    ∀ᵐ r, v r = tv w0 w1 φ r}
  add_mem' := by
    rintro v v' ⟨φ, h1, h2, h3⟩ ⟨ψ, k1, k2, k3⟩
    refine ⟨fun x => φ x + ψ x, h1.add k1, ?_, ?_⟩
    · simpa using hcs_lin h2 k2 1
    · filter_upwards [h3, k3, Lp.coeFn_add v v'] with r e1 e2 e3
      rw [e3, Pi.add_apply, e1, e2, tv_add h1 k1]
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
    filter_upwards [Lp.coeFn_zero E3 2 (volume : Measure ℝ)] with r e
    rw [e, Pi.zero_apply]
    simp [tv, vec_zero]
  smul_mem' := by
    rintro c v ⟨φ, h1, h2, h3⟩
    refine ⟨fun x => c * φ x, contDiff_const.mul h1, hcs_mul (f := fun _ => c) h2, ?_⟩
    filter_upwards [h3, Lp.coeFn_smul c v] with r e1 e3
    rw [e3, Pi.smul_apply, e1, tv_smul h1]

lemma tv_mem {w0 w1 φ : ℝ → ℝ} (h0 : Continuous w0) (h1 : Continuous w1)
    (hφ : ContDiff ℝ smooth φ) (hs : HasCompactSupport φ) :
    (tv_memLp h0 h1 hφ hs).toLp _ ∈ K0 w0 w1 :=
  ⟨φ, hφ, hs, (tv_memLp h0 h1 hφ hs).coeFn_toLp⟩

lemma tv_coord (w0 w1 φ : ℝ → ℝ) (r : ℝ) : tv w0 w1 φ r 0 = w0 r * φ r ∧
    tv w0 w1 φ r 1 = w1 r * deriv φ r ∧ tv w0 w1 φ r 2 = w0 r * deriv (deriv φ) r :=
  ⟨rfl, rfl, rfl⟩

/-- Weak derivative relations pass to the closure. -/
lemma closure_weak {w0 w1 : ℝ → ℝ} (h0 : Continuous w0) (h1 : Continuous w1)
    (p0 : ∀ r, 0 < w0 r) (p1 : ∀ r, 0 < w1 r) {p : HS}
    (hp : p ∈ (K0 w0 w1).topologicalClosure) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ smooth ψ)
    (hs : HasCompactSupport ψ) :
    (∫ x, (w0 x)⁻¹ * p x 0 * deriv ψ x = -∫ x, (w1 x)⁻¹ * p x 1 * ψ x) ∧
    (∫ x, (w1 x)⁻¹ * p x 1 * deriv ψ x = -∫ x, (w0 x)⁻¹ * p x 2 * ψ x) := by
  have i0 : Continuous (fun x => (w0 x)⁻¹) := h0.inv₀ fun x => (p0 x).ne'
  have i1 : Continuous (fun x => (w1 x)⁻¹) := h1.inv₀ fun x => (p1 x).ne'
  have hψ1 := contDiff_deriv_smooth hψ
  have key : ∀ {f g h : ℝ → ℝ} (hm : MemLp (fun r => vec (f r) (g r) (h r)) 2 volume),
      (∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
        ∫ r, (w0 r * φ r * f r + w1 r * deriv φ r * g r + w0 r * deriv (deriv φ) r * h r) = 0) →
      ∫ r, (p r 0 * f r + p r 1 * g r + p r 2 * h r) = 0 := by
    intro f g h hm hz
    have hle : K0 w0 w1 ≤ (Submodule.span ℝ {hm.toLp _})ᗮ := by
      rintro v ⟨φ, hφ, hφs, hv⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_toLp_vec, ← hz φ hφ hφs]
      refine integral_congr_ae ?_
      filter_upwards [hv] with r hr
      rw [hr, (tv_coord w0 w1 φ r).1, (tv_coord w0 w1 φ r).2.1, (tv_coord w0 w1 φ r).2.2]
    have h2 := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _) hp
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_toLp_vec] at h2
    exact h2
  have czero : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have l0 := comp_loc p 0 i0
  have l1 := comp_loc p 1 i1
  have l2 := comp_loc p 2 i0
  constructor
  · have hz := key (vec_memLp (i0.mul hψ1.continuous) (i1.mul hψ.continuous) czero
      (hcs_mul hs.deriv) (hcs_mul hs) HasCompactSupport.zero) (by
        intro φ hφ _
        refine Eq.trans ?_ (ibp_cs hφ hψ hs)
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have := (p0 x).ne'
        have := (p1 x).ne'
        change w0 x * φ x * ((w0 x)⁻¹ * deriv ψ x) + w1 x * deriv φ x * ((w1 x)⁻¹ * ψ x) +
          w0 x * deriv (deriv φ) x * 0 = φ x * deriv ψ x + deriv φ x * ψ x
        field_simp
        ring)
    have e : ∫ r, (p r 0 * ((w0 r)⁻¹ * deriv ψ r) + p r 1 * ((w1 r)⁻¹ * ψ r) + p r 2 * 0) =
        (∫ x, (w0 x)⁻¹ * p x 0 * deriv ψ x) + ∫ x, (w1 x)⁻¹ * p x 1 * ψ x := by
      rw [← integral_add (locallyIntegrable_mul_of_hasCompactSupport l0 hψ1.continuous hs.deriv)
        (locallyIntegrable_mul_of_hasCompactSupport l1 hψ.continuous hs)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hz' := e.symm.trans hz
    linarith
  · have hz := key (vec_memLp czero (i1.mul hψ1.continuous) (i0.mul hψ.continuous)
      HasCompactSupport.zero (hcs_mul hs.deriv) (hcs_mul hs)) (by
        intro φ hφ _
        refine Eq.trans ?_ (ibp_cs (contDiff_deriv_smooth hφ) hψ hs)
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have := (p0 x).ne'
        have := (p1 x).ne'
        change w0 x * φ x * 0 + w1 x * deriv φ x * ((w1 x)⁻¹ * deriv ψ x) +
          w0 x * deriv (deriv φ) x * ((w0 x)⁻¹ * ψ x) =
          deriv φ x * deriv ψ x + deriv (deriv φ) x * ψ x
        field_simp
        ring)
    have e : ∫ r, (p r 0 * 0 + p r 1 * ((w1 r)⁻¹ * deriv ψ r) + p r 2 * ((w0 r)⁻¹ * ψ r)) =
        (∫ x, (w1 x)⁻¹ * p x 1 * deriv ψ x) + ∫ x, (w0 x)⁻¹ * p x 2 * ψ x := by
      rw [← integral_add (locallyIntegrable_mul_of_hasCompactSupport l1 hψ1.continuous hs.deriv)
        (locallyIntegrable_mul_of_hasCompactSupport l2 hψ.continuous hs)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hz' := e.symm.trans hz
    linarith

/-- Decay at infinity passes to the closure. -/
lemma closure_decay {w0 w1 : ℝ → ℝ} (p0 : ∀ r, 0 < w0 r) {C : ℝ} (hC : 0 ≤ C)
    (hsup : ∀ v ∈ K0 w0 w1, ∀ᵐ x, |v x 0| ≤ w0 x * (C * ‖v‖))
    {p : HS} (hp : p ∈ (K0 w0 w1).topologicalClosure) {g : ℝ → ℝ} (hg : Continuous g)
    (hpg : ∀ᵐ x, p x 0 = w0 x * g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → |g x| ≤ ε := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (K0 w0 w1 : Set HS) from hp)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (ε / (C + 1)) (by positivity)
  obtain ⟨φ, hφ, hφs, hvN⟩ := hv N
  have h1 : ∀ᵐ x, ∀ n, N ≤ n → |v n x 0 - v N x 0| ≤ w0 x * ε := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hsup _ ((K0 w0 w1).sub_mem (hv n) (hv N)), Lp.coeFn_sub (v n) (v N)]
      with x hx hsub hn
    rw [hsub] at hx
    refine le_trans hx (mul_le_mul_of_nonneg_left ?_ (p0 x).le)
    have h2 := hN n hn
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg (v n - v N)]
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have h3 : ∀ᵐ x, |g x - φ x| ≤ ε := by
    filter_upwards [h1, hsub, hpg, hvN] with x e1 e2 e3 e4
    have hc : Continuous (fun y : E3 => y 0) := by fun_prop
    have t1 : Tendsto (fun i => v (ns i) x 0) atTop (𝓝 (p x 0)) :=
      (hc.tendsto (p x)).comp e2
    have t2 : Tendsto (fun i => |v (ns i) x 0 - v N x 0|) atTop (𝓝 |p x 0 - v N x 0|) :=
      (t1.sub_const _).abs
    have t3 : |p x 0 - v N x 0| ≤ w0 x * ε := by
      refine le_of_tendsto t2 ?_
      filter_upwards [hns.tendsto_atTop.eventually_ge_atTop N] with i hi
      exact e1 (ns i) hi
    rw [e3, e4, (tv_coord w0 w1 φ x).1, ← mul_sub, abs_mul, abs_of_pos (p0 x)] at t3
    exact le_of_mul_le_mul_left t3 (p0 x)
  have h4 : (fun x => max (|g x - φ x| - ε) 0) = fun _ => (0 : ℝ) := by
    refine (Continuous.ae_eq_iff_eq volume
      (((hg.sub hφ.continuous).abs.sub continuous_const).max continuous_const)
      continuous_const).mp ?_
    filter_upwards [h3] with x hx
    have hx' : |g x - φ x| - ε ≤ 0 := by linarith
    exact max_eq_right hx'
  obtain ⟨R, hR, hz⟩ := exists_radius hφs
  refine ⟨R, hR, fun x hx => ?_⟩
  have h5 := congrFun h4 x
  have h6 := le_max_left (|g x - φ x| - ε) 0
  have h5' : max (|g x - φ x| - ε) 0 = 0 := h5
  rw [h5', hz x hx, sub_zero] at h6
  linarith

lemma decay_tendsto {g : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → |g x| ≤ ε) :
    Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, _, hR⟩ := h (ε / 2) (by linarith)
    filter_upwards [eventually_ge_atTop R] with x hx
    rw [Real.dist_eq, sub_zero]
    linarith [hR x (le_trans hx (le_abs_self x))]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, _, hR⟩ := h (ε / 2) (by linarith)
    filter_upwards [eventually_le_atBot (-R)] with x hx
    rw [Real.dist_eq, sub_zero]
    linarith [hR x (by linarith [neg_abs_le x])]

lemma radial_part {b : ℝ → ℝ} (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100) (haInt : Integrable (radius b)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ smooth f ∧ FiniteRadialEnergy (radius b) f ∧
      Tendsto f atTop (𝓝 1) ∧ Tendsto f atBot (𝓝 1) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
        ∫ r, (radius b r * f r * φ r +
          (radius b r + deriv (radius b) r ^ 2 / radius b r) * deriv f r * deriv φ r +
          radius b r * deriv (deriv f) r * deriv (deriv φ) r) = 0 := by
  have haS : ContDiff ℝ smooth (radius b) := contDiff_radius hbSmooth hbPos
  have haPos : ∀ r, 0 < radius b r := radius_pos hbPos
  have hsb := fun (φ : ℝ → ℝ) (hφ : ContDiff ℝ smooth φ) (hs : HasCompactSupport φ) (x : ℝ) =>
    sup_bound hbSmooth hbPos hbDeriv haInt hφ hs x
  generalize radius b = a at *
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun r => a r + deriv a r ^ 2 / a r := ⟨_, rfl⟩
  have hmr : ∀ r, a r + deriv a r ^ 2 / a r = m r := fun r => by rw [hm]
  have hmPos : ∀ r, 0 < m r := fun r => by
    rw [← hmr r]
    exact add_pos_of_pos_of_nonneg (haPos r) (div_nonneg (sq_nonneg _) (haPos r).le)
  have hmS : ContDiff ℝ smooth m := by
    rw [hm]
    exact haS.add (((contDiff_deriv_smooth haS).pow 2).div haS fun r => (haPos r).ne')
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℝ → ℝ, w0 = fun r => Real.sqrt (a r) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ → ℝ, w1 = fun r => Real.sqrt (m r) := ⟨_, rfl⟩
  have c0 : Continuous w0 := by rw [hw0]; exact haS.continuous.sqrt
  have c1 : Continuous w1 := by rw [hw1]; exact hmS.continuous.sqrt
  have p0 : ∀ r, 0 < w0 r := fun r => by rw [hw0]; exact Real.sqrt_pos.mpr (haPos r)
  have p1 : ∀ r, 0 < w1 r := fun r => by rw [hw1]; exact Real.sqrt_pos.mpr (hmPos r)
  have s0 : ∀ r, w0 r * w0 r = a r := fun r => by rw [hw0]; exact Real.mul_self_sqrt (haPos r).le
  have s1 : ∀ r, w1 r * w1 r = m r := fun r => by rw [hw1]; exact Real.mul_self_sqrt (hmPos r).le
  have hA0 : 0 ≤ ∫ r, a r := integral_nonneg (fun r => (haPos r).le)
  -- the sup bound on the test space
  have hsup : ∀ v ∈ K0 w0 w1, ∀ᵐ x, |v x 0| ≤ w0 x * ((12 * Real.sqrt (∫ r, a r)) * ‖v‖) := by
    rintro v ⟨φ, hφ, hs, hv⟩
    have hQ : ∫ r, qE a φ r = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv] with r hr
      rw [hr]
      change qE a φ r = ⟪tv w0 w1 φ r, vec (w0 r * φ r) (w1 r * deriv φ r)
        (w0 r * deriv (deriv φ) r)⟫_ℝ
      rw [inner_vec, (tv_coord w0 w1 φ r).1, (tv_coord w0 w1 φ r).2.1, (tv_coord w0 w1 φ r).2.2]
      unfold qE
      rw [hmr r, ← s0 r, ← s1 r]
      ring
    filter_upwards [hv] with x hx
    rw [hx, (tv_coord w0 w1 φ x).1, abs_mul, abs_of_pos (p0 x)]
    refine mul_le_mul_of_nonneg_left ?_ (p0 x).le
    have h1 := hsb φ hφ hs x
    rw [hQ, Real.sqrt_mul hA0, Real.sqrt_sq (norm_nonneg _)] at h1
    linarith
  -- the projection
  have czero : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hem : MemLp (fun r => vec (w0 r) 0 0) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (vec_cont c0 czero czero).aestronglyMeasurable]
    refine haInt.congr (ae_of_all _ fun r => ?_)
    change a r = ‖vec (w0 r) 0 0‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_vec, ← s0 r]
    change _ = w0 r * w0 r + 0 * 0 + 0 * 0
    ring
  haveI : CompleteSpace (K0 w0 w1).topologicalClosure :=
    (K0 w0 w1).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨p, hpK, hq⟩ : ∃ p ∈ (K0 w0 w1).topologicalClosure,
      hem.toLp _ - p ∈ (K0 w0 w1).topologicalClosureᗮ :=
    ⟨_, Submodule.starProjection_apply_mem _ _, Submodule.sub_starProjection_mem_orthogonal _⟩
  obtain ⟨q, hqd⟩ : ∃ q : HS, q = hem.toLp _ - p := ⟨_, rfl⟩
  rw [← hqd] at hq
  have i0 : Continuous (fun x => (w0 x)⁻¹) := c0.inv₀ fun x => (p0 x).ne'
  have i1 : Continuous (fun x => (w1 x)⁻¹) := c1.inv₀ fun x => (p1 x).ne'
  have l0 := comp_loc p 0 i0
  have l1 := comp_loc p 1 i1
  have l2 := comp_loc p 2 i0
  obtain ⟨k1, hk1⟩ := weak_deriv l1 l2 (fun ψ hψ hs => (closure_weak c0 c1 p0 p1 hpK hψ hs).2)
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℝ → ℝ, ∀ x, g1 x = k1 + ∫ t in (0 : ℝ)..x, (w0 t)⁻¹ * p t 2 :=
    ⟨_, fun _ => rfl⟩
  have hg1c : Continuous g1 := by
    rw [show g1 = fun x => k1 + ∫ t in (0 : ℝ)..x, (w0 t)⁻¹ * p t 2 from funext hg1]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (locInt_interval l2) 0)
  have hP1 : ∀ᵐ x, (w1 x)⁻¹ * p x 1 = g1 x := hk1.mono fun x hx => by rw [hx, hg1 x]
  obtain ⟨k0, hk0⟩ := weak_deriv l0 hg1c.locallyIntegrable (fun ψ hψ hs => by
    rw [(closure_weak c0 c1 p0 p1 hpK hψ hs).1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hP1] with x hx
    rw [hx])
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℝ → ℝ, g0 = fun x => k0 + ∫ t in (0 : ℝ)..x, g1 t := ⟨_, rfl⟩
  have hg0d : ∀ x, HasDerivAt g0 (g1 x) x := fun x => by
    rw [hg0]; exact (prim_hasDeriv hg1c x).const_add k0
  have hg0c : Continuous g0 := continuous_iff_continuousAt.mpr fun x => (hg0d x).continuousAt
  have hp0 : ∀ᵐ x, p x 0 = w0 x * g0 x := by
    filter_upwards [hk0] with x hx
    have h := (p0 x).ne'
    have hx' : (w0 x)⁻¹ * p x 0 = g0 x := by rw [hx, hg0]
    rw [← hx']
    field_simp
  have hp1 : ∀ᵐ x, p x 1 = w1 x * g1 x := by
    filter_upwards [hP1] with x hx
    have h := (p1 x).ne'
    rw [← hx]
    field_simp
  -- coordinates of the residual
  have hqc : ∀ᵐ x, q x 0 = w0 x * (1 - g0 x) ∧ q x 1 = -(w1 x * g1 x) ∧ q x 2 = -p x 2 := by
    rw [hqd]
    filter_upwards [hp0, hp1, Lp.coeFn_sub (hem.toLp _) p, hem.coeFn_toLp] with x e0 e1 e2 e3
    rw [e2, Pi.sub_apply, e3]
    refine ⟨?_, ?_, ?_⟩
    · change w0 x - p x 0 = _
      rw [e0]; ring
    · change 0 - p x 1 = _
      rw [e1]; ring
    · change 0 - p x 2 = _
      ring
  have haG : LocallyIntegrable (fun x => a x * ((w0 x)⁻¹ * p x 2)) volume := by
    have h := comp_loc p 2 (haS.continuous.mul i0)
    refine h.congr (ae_of_all _ fun x => ?_)
    change a x * (w0 x)⁻¹ * p x 2 = _
    ring
  have hf0 : Continuous (fun x => a x * (1 - g0 x)) :=
    haS.continuous.mul (continuous_const.sub hg0c)
  have hf1 : Continuous (fun x => m x * g1 x) := hmS.continuous.mul hg1c
  have hw : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
      (∫ x, a x * ((w0 x)⁻¹ * p x 2) * deriv (deriv φ) x) =
        (∫ x, a x * (1 - g0 x) * φ x) - ∫ x, m x * g1 x * deriv φ x := by
    intro φ hφ hs
    have hφ1 := contDiff_deriv_smooth hφ
    have hφ2 := contDiff_deriv_smooth hφ1
    have h1 := (Submodule.mem_orthogonal' _ q).mp hq _
      (Submodule.le_topologicalClosure _ (tv_mem c0 c1 hφ hs))
    have h2 : ∫ r, (q r 0 * (w0 r * φ r) + q r 1 * (w1 r * deriv φ r) +
        q r 2 * (w0 r * deriv (deriv φ) r)) = 0 := by
      rw [← h1]
      exact (inner_toLp_vec q (tv_memLp c0 c1 hφ hs)).symm
    have j0 : Integrable (fun x => a x * (1 - g0 x) * φ x) :=
      cc_int (hf0.mul hφ.continuous) (hcs_mul hs)
    have j1 : Integrable (fun x => m x * g1 x * deriv φ x) :=
      cc_int (hf1.mul hφ1.continuous) (hcs_mul hs.deriv)
    have j2 := locallyIntegrable_mul_of_hasCompactSupport haG hφ2.continuous hs.deriv.deriv
    have h3 : ∫ r, (q r 0 * (w0 r * φ r) + q r 1 * (w1 r * deriv φ r) +
        q r 2 * (w0 r * deriv (deriv φ) r)) =
        ((∫ x, a x * (1 - g0 x) * φ x) - ∫ x, m x * g1 x * deriv φ x) -
          ∫ x, a x * ((w0 x)⁻¹ * p x 2) * deriv (deriv φ) x := by
      have j01 : Integrable (fun x => a x * (1 - g0 x) * φ x - m x * g1 x * deriv φ x) :=
        j0.sub j1
      rw [← integral_sub j0 j1, ← integral_sub j01 j2]
      refine integral_congr_ae ?_
      filter_upwards [hqc] with x hx
      rw [hx.1, hx.2.1, hx.2.2]
      change _ = (a x * (1 - g0 x) * φ x - m x * g1 x * deriv φ x) -
        a x * ((w0 x)⁻¹ * p x 2) * deriv (deriv φ) x
      rw [← s0 x, ← s1 x]
      have := (p0 x).ne'
      field_simp
      ring
    rw [h3] at h2
    linarith
  obtain ⟨g2, hG2, hg1d, hfS⟩ := regularity haS haPos hmS hg1c hg0d l2 haG hg1 hw
  have hfd : deriv (fun x => 1 - g0 x) = fun x => -g1 x :=
    funext fun x => ((hg0d x).const_sub 1).deriv
  have hfdd : deriv (deriv (fun x => 1 - g0 x)) = fun x => -g2 x := by
    rw [hfd]
    exact funext fun x => (hg1d x).fun_neg.deriv
  have hg2c : Continuous g2 := by
    have h := (contDiff_deriv_smooth (contDiff_deriv_smooth hfS)).continuous
    rw [hfdd] at h
    exact h.neg.congr fun x => neg_neg (g2 x)
  have hdec := decay_tendsto (g := g0) (fun ε hε =>
    closure_decay p0 (C := 12 * Real.sqrt (∫ r, a r)) (by positivity) hsup hpK hg0c hp0 hε)
  refine ⟨fun x => 1 - g0 x, hfS, ?_, ?_, ?_, ?_⟩
  · unfold FiniteRadialEnergy
    rw [hfdd, hfd]
    refine (((comp_memLp q 0).integrable_sq.add (comp_memLp q 1).integrable_sq).add
      (comp_memLp q 2).integrable_sq).congr ?_
    filter_upwards [hqc, hG2] with x hx hx2
    have h := (p0 x).ne'
    have h2 : p x 2 = w0 x * g2 x := by
      rw [← hx2]
      field_simp
    change q x 0 ^ 2 + q x 1 ^ 2 + q x 2 ^ 2 = _
    rw [hx.1, hx.2.1, hx.2.2, h2]
    have e1 : a x * ((1 - g0 x) ^ 2 + (-g1 x) ^ 2 + (-g2 x) ^ 2 +
        (deriv a x / a x * -g1 x) ^ 2) =
        a x * (1 - g0 x) ^ 2 + (a x + deriv a x ^ 2 / a x) * g1 x ^ 2 + a x * g2 x ^ 2 := by
      have := (haPos x).ne'
      field_simp
      ring
    rw [e1, hmr x, ← s0 x, ← s1 x]
    ring
  · simpa using hdec.1.const_sub 1
  · simpa using hdec.2.const_sub 1
  · intro φ hφ hs
    rw [hfdd, hfd]
    have hφ1 := contDiff_deriv_smooth hφ
    have hφ2 := contDiff_deriv_smooth hφ1
    have j0 : Integrable (fun x => a x * (1 - g0 x) * φ x) :=
      cc_int (hf0.mul hφ.continuous) (hcs_mul hs)
    have j1 : Integrable (fun x => m x * g1 x * deriv φ x) :=
      cc_int (hf1.mul hφ1.continuous) (hcs_mul hs.deriv)
    have j2 := locallyIntegrable_mul_of_hasCompactSupport haG hφ2.continuous hs.deriv.deriv
    have h := hw φ hφ hs
    have e : ∫ r, (a r * (1 - g0 r) * φ r + (a r + deriv a r ^ 2 / a r) * -g1 r * deriv φ r +
        a r * -g2 r * deriv (deriv φ) r) =
        ((∫ x, a x * (1 - g0 x) * φ x) - ∫ x, m x * g1 x * deriv φ x) -
          ∫ x, a x * ((w0 x)⁻¹ * p x 2) * deriv (deriv φ) x := by
      have j01 : Integrable (fun x => a x * (1 - g0 x) * φ x - m x * g1 x * deriv φ x) :=
        j0.sub j1
      rw [← integral_sub j0 j1, ← integral_sub j01 j2]
      refine integral_congr_ae ?_
      filter_upwards [hG2] with x hx
      change _ = (a x * (1 - g0 x) * φ x - m x * g1 x * deriv φ x) -
        a x * ((w0 x)⁻¹ * p x 2) * deriv (deriv φ) x
      rw [hx, hmr x]
      ring
    rw [e, h]
    ring

end Harmonic

section Final

lemma pairing_zero {a f : ℝ → ℝ} (haPos : ∀ r, 0 < a r)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
        ∫ r, (a r * f r * φ r + (a r + deriv a r ^ 2 / a r) * deriv f r * deriv φ r +
          a r * deriv (deriv f) r * deriv (deriv φ) r) = 0)
    {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) : testPairing a f u = 0 := by
  rcases hu with ⟨huS, huPer, R, hR, huSupp⟩
  obtain ⟨φ, hφd⟩ : ∃ φ, φ = radialAvg u := ⟨_, rfl⟩
  have hφS : ContDiff ℝ smooth φ := by rw [hφd]; exact contDiff_radialAvg huS
  have hφC : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) (fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      by_contra hle; rw [not_lt, abs_le] at hle; exact hnot hle
    apply hr
    rw [hφd]; unfold radialAvg
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun θ _ => huSupp r θ hgt)]
    simp
  unfold testPairing
  -- Evaluate the inner θ-integral at each r
  have hinner : ∀ r, ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
      (f r * u (r, θ) + deriv f r * dr u (r, θ) +
        deriv (deriv f) r * dr (dr u) (r, θ) +
        (deriv a r / a r * deriv f r) * angularHessian a u (r, θ)) =
      (2 * Real.pi) * (a r * f r * φ r +
        (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv φ r +
        a r * deriv (deriv f) r * deriv (deriv φ) r) := by
    intro r
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hc1 : Continuous (fun θ => f r * u (r, θ)) :=
      continuous_const.mul (huS.continuous.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun θ => deriv f r * dr u (r, θ)) :=
      continuous_const.mul ((contDiff_dr huS).continuous.comp (continuous_const.prodMk continuous_id))
    have hc3 : Continuous (fun θ => deriv (deriv f) r * dr (dr u) (r, θ)) :=
      continuous_const.mul ((contDiff_dr (contDiff_dr huS)).continuous.comp
        (continuous_const.prodMk continuous_id))
    have hang : Continuous (fun θ => angularHessian a u (r, θ)) := ang_cont huS r
    have hc4 : Continuous (fun θ => (deriv a r / a r * deriv f r) * angularHessian a u (r, θ)) :=
      continuous_const.mul hang
    have hc12 : Continuous (fun θ => f r * u (r, θ) + deriv f r * dr u (r, θ)) := hc1.add hc2
    have hc123 : Continuous (fun θ => f r * u (r, θ) + deriv f r * dr u (r, θ) +
        deriv (deriv f) r * dr (dr u) (r, θ)) := hc12.add hc3
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc123.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI_u : ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ) = (2 * Real.pi) * φ r := by
      rw [hφd]; unfold radialAvg; field_simp [h2pi_ne]
    have hI_dr : ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (r, θ) = (2 * Real.pi) * deriv φ r := by
      have h := congrFun (deriv_radialAvg huS) r
      rw [hφd, h]; unfold radialAvg; field_simp [h2pi_ne]
    have hI_dr2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ) = (2 * Real.pi) * deriv (deriv φ) r := by
      have h1 : deriv φ = radialAvg (dr u) := by rw [hφd]; exact deriv_radialAvg huS
      have h2 := congrFun (deriv_radialAvg (contDiff_dr huS)) r
      rw [h1, h2]; unfold radialAvg; field_simp [h2pi_ne]
    have hI_ang : ∫ θ in (0 : ℝ)..(2 * Real.pi), angularHessian a u (r, θ) =
        (2 * Real.pi) * (deriv a r / a r * deriv φ r) := by
      have h := radialAvg_angularHessian (a := a) huS huPer r
      rw [← hφd] at h
      unfold radialAvg at h
      have : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), angularHessian a u (r, θ)) =
          (2 * Real.pi) * (deriv a r / a r * deriv φ r) := congrArg ((2 * Real.pi) * ·) h
      rwa [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at this
    rw [hI_u, hI_dr, hI_dr2, hI_ang]
    have hne : a r ≠ 0 := (haPos r).ne'
    field_simp [hne]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  rw [hweak φ hφS hφC, mul_zero]

lemma exists_harmonic_radial {b : ℝ → ℝ}
    (hbSmooth : ContDiff ℝ smooth b) (hbPos : ∀ r, 0 < b r)
    (hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100) (hbInt : Integrable b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ smooth f ∧ FiniteRadialEnergy (radius b) f ∧
      Tendsto f atTop (𝓝 1) ∧ Tendsto f atBot (𝓝 1) ∧
      ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u →
        testPairing (radius b) f u = 0 := by
  let a := radius b
  have haSmooth : ContDiff ℝ smooth a := contDiff_radius hbSmooth hbPos
  have haPos : ∀ r, 0 < a r := radius_pos hbPos
  have haInt : Integrable a := by
    refine (hbInt.const_mul (9 / 4 : ℝ)).mono' haSmooth.continuous.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_pos (haPos r)]
    exact radius_upper hbPos r
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := radial_part hbSmooth hbPos hbDeriv haInt
  exact ⟨f, h1, h2, h3, h4, fun u hu => pairing_zero haPos h5 hu⟩

end Final

end OMA.P_mo_191706

theorem OMA.solution : type_of% @OMA.S_mo_191706.main := by
  intro H hHmono hHge hHint
  dsimp only
  let b := scale H
  let a := radius b
  have hbSmooth : ContDiff ℝ smooth b := OMA.P_mo_191706.contDiff_scale hHmono hHge
  have hbPos : ∀ r, 0 < b r := OMA.P_mo_191706.scale_pos hHmono hHge
  have hbLower : ∀ r, (H |r|)⁻¹ ≤ b r := OMA.P_mo_191706.scale_lower_bound hHmono hHge
  have hbLe : ∀ r, b r ≤ 1 := OMA.P_mo_191706.scale_le_one hHmono hHge
  have hbDeriv : ∀ r, |deriv b r| ≤ 1 / 100 := OMA.P_mo_191706.abs_deriv_scale_le hHmono hHge
  have hbDeriv2 : ∀ r, |deriv (deriv b) r| ≤ 1 / 100 :=
    OMA.P_mo_191706.abs_deriv_deriv_scale_le hHmono hHge
  have hbInt : Integrable b := OMA.P_mo_191706.integrable_scale hHmono hHge hHint
  have haSmooth : ContDiff ℝ smooth a := OMA.P_mo_191706.contDiff_radius hbSmooth hbPos
  have haPos : ∀ r, 0 < a r := OMA.P_mo_191706.radius_pos hbPos
  have haDeriv : ∀ r, |deriv a r| < 1 / 2 := OMA.P_mo_191706.abs_deriv_radius_lt hbSmooth hbPos hbDeriv
  have haInt : Integrable a := by
    refine (hbInt.const_mul (9 / 4 : ℝ)).mono' haSmooth.continuous.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_pos (haPos r)]
    exact OMA.P_mo_191706.radius_upper hbPos r
  refine ⟨hbSmooth, haSmooth, OMA.P_mo_191706.contDiff_height haSmooth haDeriv, ?_, hbInt, ?_,
    haInt, OMA.P_mo_191706.isClosedEmbedding_surface haSmooth haPos haDeriv, ?_, ?_⟩
  · intro r
    exact ⟨hbPos r, hbLower r, hbLe r, hbDeriv r, hbDeriv2 r⟩
  · intro r
    refine ⟨haPos r, haDeriv r,
      OMA.P_mo_191706.deriv_radius_sq_add_deriv_height_sq haSmooth haDeriv r, ?_⟩
    calc |gaussianCurvature a r| ≤ (b r)⁻¹ ^ 2 :=
          OMA.P_mo_191706.abs_gaussianCurvature_le hbSmooth hbPos hbLe hbDeriv hbDeriv2 r
      _ ≤ (H |r|) ^ 2 := by
          have h1 : (b r)⁻¹ ≤ H |r| := by
            have hHpos : 0 < H |r| := lt_of_lt_of_le zero_lt_one (hHge |r| (abs_nonneg r))
            have := inv_anti₀ (inv_pos.mpr hHpos) (hbLower r)
            simpa using this
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hbPos r).le) h1 2
  · intro p hp
    exact OMA.P_mo_191706.sobolev_nondensity hbSmooth hbPos hbDeriv hbInt hp
  · exact OMA.P_mo_191706.exists_harmonic_radial hbSmooth hbPos hbDeriv hbInt
