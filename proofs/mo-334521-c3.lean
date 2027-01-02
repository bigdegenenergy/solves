import OMAStatements.S_mo_334521_c3

/-!
Proof of the sharp L^1 growth rate Theta((1 + |lambda|)^(n/2)) and uniform L^infinity decay
O((1 + |lambda|)^(-n/2)) for oscillatory integrals with smooth real phase.

Original source: https://mathoverflow.net/questions/334521
General smooth-phase estimates build on the formulation of mo-334521-c2.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace FourierTransform SchwartzMap Topology

namespace OMA.P_mo_334521_c3

open OMA.S_mo_334521_c3

/-! Section 1: Basic Schwartz, Fourier, and coordinate-derivative machinery -/

noncomputable def phaseMul {n : ℕ} (f : Space n → ℂ) (φ : Space n → ℝ)
    (l : ℝ) (y : Space n) : ℂ :=
  Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I) * f y

lemma contDiff_exp_phase {n : ℕ} {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    ContDiff ℝ ∞ (fun y => Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I)) := by
  have h1 : ContDiff ℝ ∞ (fun y => ((l * φ y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)
  exact Complex.contDiff_exp.comp (h1.mul contDiff_const)

lemma contDiff_phaseMul {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    ContDiff ℝ ∞ (phaseMul f φ l) :=
  (contDiff_exp_phase hφ l).mul hf

lemma hasCompactSupport_phaseMul {n : ℕ} {f : Space n → ℂ} (hf_supp : HasCompactSupport f)
    (φ : Space n → ℝ) (l : ℝ) :
    HasCompactSupport (phaseMul f φ l) :=
  hf_supp.mul_left

noncomputable def phaseMulS {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    𝓢(Space n, ℂ) :=
  (hasCompactSupport_phaseMul hf_supp φ l).toSchwartzMap (contDiff_phaseMul hf hφ l)

lemma phaseMulS_apply {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ)
    (y : Space n) :
    phaseMulS hf hf_supp hφ l y = phaseMul f φ l y := rfl

lemma norm_phaseMul {n : ℕ} (f : Space n → ℂ) (φ : Space n → ℝ) (l : ℝ) (y : Space n) :
    ‖phaseMul f φ l y‖ = ‖f y‖ := by
  rw [phaseMul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma osc_eq_fourierInv {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ)
    (l : ℝ) (x : Space n) :
    osc f φ l x = 𝓕⁻ (phaseMulS hf hf_supp hφ l) ((2 * π)⁻¹ • x) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  unfold osc
  congr 1 with y
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [phaseMulS_apply, phaseMul, smul_eq_mul, inner_smul_right]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hr : 2 * π * ((2 * π)⁻¹ * ⟪y, x⟫) = ⟪y, x⟫ := by field_simp
  rw [hr]
  push_cast
  ring

lemma finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n := by
  simp [Space]

lemma integrable_osc {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    Integrable (osc f φ l) := by
  have hfun : osc f φ l = fun x => 𝓕⁻ (phaseMulS hf hf_supp hφ l) ((2 * π)⁻¹ • x) := by
    ext x; exact osc_eq_fourierInv hf hf_supp hφ l x
  rw [hfun]
  have hinv : ((2 * π)⁻¹ : ℝ) ≠ 0 := by positivity
  exact (SchwartzMap.integrable (𝓕⁻ (phaseMulS hf hf_supp hφ l))).comp_smul hinv

lemma integral_norm_osc {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    ∫ x, ‖osc f φ l x‖ = (2 * π) ^ n * ∫ ξ, ‖𝓕⁻ (phaseMulS hf hf_supp hφ l) ξ‖ := by
  have hfun : (fun x => ‖osc f φ l x‖) =
      fun x => ‖𝓕⁻ (phaseMulS hf hf_supp hφ l) ((2 * π)⁻¹ • x)‖ := by
    ext x; rw [osc_eq_fourierInv hf hf_supp hφ l x]
  rw [hfun, Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (f := fun ξ => ‖𝓕⁻ (phaseMulS hf hf_supp hφ l) ξ‖) (hR := by positivity), finrank_space]
  simp [smul_eq_mul]

lemma integrable_schwartz_norm_sq {n : ℕ} (u : 𝓢(Space n, ℂ)) :
    Integrable (fun ξ => ‖u ξ‖ ^ 2) := by
  have hb : ∀ ξ, ‖u ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 u := fun ξ => by
    simpa using u.le_seminorm ℝ 0 0 ξ
  exact ((SchwartzMap.integrable u).norm.const_mul (SchwartzMap.seminorm ℝ 0 0 u)).mono'
    (u.continuous.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

lemma plancherel_schwartz_norm_sq {n : ℕ} (u : 𝓢(Space n, ℂ)) :
    ∫ ξ, ‖𝓕⁻ u ξ‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 := by
  have hpl := SchwartzMap.integral_inner_fourier_fourier (𝓕⁻ u) (𝓕⁻ u)
  rw [FourierTransform.fourier_fourierInv_eq] at hpl
  have hint_u : Integrable (fun y => inner ℂ (u y) (u y)) := by
    refine (integrable_schwartz_norm_sq u).mono'
      (u.continuous.inner u.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hint_fu : Integrable (fun ξ => inner ℂ (𝓕⁻ u ξ) (𝓕⁻ u ξ)) := by
    refine (integrable_schwartz_norm_sq (𝓕⁻ u)).mono'
      ((𝓕⁻ u).continuous.inner (𝓕⁻ u).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hre := congrArg (RCLike.re (K := ℂ)) hpl
  rw [← integral_re hint_u, ← integral_re hint_fu] at hre
  have hl : (fun ξ => RCLike.re (inner ℂ (𝓕⁻ u ξ) (𝓕⁻ u ξ))) = fun ξ => ‖𝓕⁻ u ξ‖ ^ 2 := by
    ext ξ; exact inner_self_eq_norm_sq (𝓕⁻ u ξ)
  have hr : (fun y => RCLike.re (inner ℂ (u y) (u y))) = fun y => ‖u y‖ ^ 2 := by
    ext y; exact inner_self_eq_norm_sq (u y)
  rw [hl, hr] at hre
  exact hre.symm

lemma integral_norm_sq_osc {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    ∫ x, ‖osc f φ l x‖ ^ 2 = (2 * π) ^ n * ∫ y, ‖f y‖ ^ 2 := by
  set g := phaseMulS hf hf_supp hφ l
  have hfun : (fun x => ‖osc f φ l x‖ ^ 2) = fun x => ‖𝓕⁻ g ((2 * π)⁻¹ • x)‖ ^ 2 := by
    ext x; rw [osc_eq_fourierInv hf hf_supp hφ l x]
  rw [hfun, Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (f := fun ξ => ‖𝓕⁻ g ξ‖ ^ 2) (hR := by positivity), finrank_space,
    smul_eq_mul, plancherel_schwartz_norm_sq]
  congr 1
  congr 1 with y
  simp [g, phaseMulS_apply, norm_phaseMul]

lemma norm_f_le_integral_osc {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ)
    (l : ℝ) (y : Space n) :
    (2 * π) ^ n * ‖f y‖ ≤ ∫ x, ‖osc f φ l x‖ := by
  set g := phaseMulS hf hf_supp hφ l
  rw [integral_norm_osc hf hf_supp hφ l]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hinv : 𝓕 (𝓕⁻ g) y = g y := by
    rw [FourierTransform.fourier_fourierInv_eq]
  have hnorm : ‖f y‖ = ‖𝓕 (𝓕⁻ g) y‖ := by
    rw [hinv, phaseMulS_apply, norm_phaseMul]
  rw [hnorm, SchwartzMap.fourier_coe, Real.fourier_eq']
  calc ‖∫ ξ, Complex.exp ((↑(-2 * π * ⟪ξ, y⟫) * Complex.I)) • 𝓕⁻ g ξ‖
      ≤ ∫ ξ, ‖Complex.exp ((↑(-2 * π * ⟪ξ, y⟫) * Complex.I)) • 𝓕⁻ g ξ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖𝓕⁻ g ξ‖ := by
        congr 1 with ξ
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma plancherel_Linfty_L1 {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ)
    (l M : ℝ) (hM : ∀ x, ‖osc f φ l x‖ ≤ M) :
    (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) ≤ M * ∫ x, ‖osc f φ l x‖ := by
  rw [← integral_norm_sq_osc hf hf_supp hφ l, ← integral_const_mul]
  have h1 : Integrable (fun x => ‖osc f φ l x‖ ^ 2) := by
    have hfun : (fun x => ‖osc f φ l x‖ ^ 2) =
        fun x => ‖𝓕⁻ (phaseMulS hf hf_supp hφ l) ((2 * π)⁻¹ • x)‖ ^ 2 := by
      ext x; rw [osc_eq_fourierInv hf hf_supp hφ l x]
    rw [hfun]
    exact (integrable_schwartz_norm_sq _).comp_smul (by positivity)
  have h2 : Integrable (fun x => M * ‖osc f φ l x‖) :=
    (integrable_osc hf hf_supp hφ l).norm.const_mul M
  refine integral_mono h1 h2 fun x => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

/-! Section 2: Coordinate derivatives and universal O((1 + |l|)^(n/2)) upper bound -/

noncomputable def pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) (g : Space n → F) (y : Space n) : F :=
  fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))

noncomputable def pderivList {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    List (Fin n) → (Space n → F) → (Space n → F)
  | [], g => g
  | j :: L, g => pderivList L (pderiv j g)

lemma contDiff_pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) {g : Space n → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pderiv j g) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

lemma contDiffAt_pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) {g : Space n → F} {y : Space n} (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (pderiv j g) y := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

lemma hasCompactSupport_pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) {g : Space n → F} (hg : HasCompactSupport g) :
    HasCompactSupport (pderiv j g) := by
  refine HasCompactSupport.of_support_subset_isCompact hg.isCompact ?_
  intro y hy
  by_contra hnot
  have hopen : IsOpen (tsupport g)ᶜ := isClosed_tsupport g |>.isOpen_compl
  have hzero : fderiv ℝ g y = 0 := by
    have hloc : g =ᶠ[nhds y] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [hloc.fderiv_eq]
    simp
  exact hy (by simp [pderiv, hzero])

lemma pderiv_add {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) {g₁ g₂ : Space n → F}
    (h₁ : Differentiable ℝ g₁) (h₂ : Differentiable ℝ g₂) :
    pderiv j (fun y => g₁ y + g₂ y) = fun y => pderiv j g₁ y + pderiv j g₂ y := by
  ext y
  simp [pderiv, fderiv_fun_add (h₁ y) (h₂ y)]

lemma pderiv_const_mul {n : ℕ} (j : Fin n) (c : ℂ) {g : Space n → ℂ} (hg : Differentiable ℝ g) :
    pderiv j (fun y => c * g y) = fun y => c * pderiv j g y := by
  ext y
  simp only [pderiv]
  have h := (hg y).hasFDerivAt.const_mul c
  rw [h.fderiv]
  simp

lemma pderiv_mul {n : ℕ} (j : Fin n) {g₁ g₂ : Space n → ℂ}
    (h₁ : Differentiable ℝ g₁) (h₂ : Differentiable ℝ g₂) :
    pderiv j (fun y => g₁ y * g₂ y) = fun y => pderiv j g₁ y * g₂ y + g₁ y * pderiv j g₂ y := by
  ext y
  simp only [pderiv]
  have h : HasFDerivAt (fun z => g₁ z * g₂ z) _ y := (h₁ y).hasFDerivAt.mul (h₂ y).hasFDerivAt
  rw [h.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pderiv_phaseMul {n : ℕ} (j : Fin n) {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (l : ℝ) :
    pderiv j (phaseMul f φ l) = fun y =>
      (Complex.I * (l : ℂ)) * phaseMul (fun z => Complex.ofReal (pderiv j φ z) * f z) φ l y +
      phaseMul (pderiv j f) φ l y := by
  have he : Differentiable ℝ (fun y => Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I)) :=
    (contDiff_exp_phase hφ l).differentiable (by simp)
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  ext y
  change pderiv j (fun y => Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I) * f y) y = _
  rw [pderiv_mul j he hdf]
  dsimp only
  have hexp : pderiv j (fun y => Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I)) y =
      Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I) *
      (((l * pderiv j φ y : ℝ) : ℂ) * Complex.I) := by
    simp only [pderiv]
    have h1 : HasFDerivAt (fun y => l * φ y) (l • fderiv ℝ φ y) y :=
      (hdφ y).hasFDerivAt.const_mul l
    have h2 : HasFDerivAt (fun y => ((l * φ y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (l • fderiv ℝ φ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y h1
    have h3 : HasFDerivAt (fun y => ((l * φ y : ℝ) : ℂ) * Complex.I) _ y :=
      h2.mul_const Complex.I
    have h4 : HasFDerivAt (fun y => Complex.exp (((l * φ y : ℝ) : ℂ) * Complex.I)) _ y := h3.cexp
    rw [h4.fderiv]
    simp [mul_comm]
  rw [hexp]
  simp only [phaseMul]
  push_cast
  ring

lemma pderivList_add {n : ℕ} (L : List (Fin n)) {g₁ g₂ : Space n → ℂ}
    (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) :
    pderivList L (fun y => g₁ y + g₂ y) = fun y => pderivList L g₁ y + pderivList L g₂ y := by
  induction L generalizing g₁ g₂ with
  | nil => rfl
  | cons j L ih =>
    simp only [pderivList]
    rw [pderiv_add j (h₁.differentiable (by simp)) (h₂.differentiable (by simp))]
    exact ih (contDiff_pderiv j h₁) (contDiff_pderiv j h₂)

lemma pderivList_const_mul {n : ℕ} (L : List (Fin n)) (c : ℂ) {g : Space n → ℂ}
    (hg : ContDiff ℝ ∞ g) :
    pderivList L (fun y => c * g y) = fun y => c * pderivList L g y := by
  induction L generalizing g with
  | nil => rfl
  | cons j L ih =>
    simp only [pderivList]
    rw [pderiv_const_mul j c (hg.differentiable (by simp))]
    exact ih (contDiff_pderiv j hg)

lemma exists_bound_pderivList_phaseMul {n : ℕ} (L : List (Fin n))
    {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ) (y : Space n),
      ‖pderivList L (phaseMul f φ l) y‖ ≤ C * (1 + |l|) ^ L.length := by
  induction L generalizing f with
  | nil =>
    obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hf_supp
    refine ⟨max C 0, le_max_right _ _, fun l y => ?_⟩
    simp only [pderivList, List.length_nil, pow_zero, mul_one, norm_phaseMul]
    exact (hC y).trans (le_max_left _ _)
  | cons j L ih =>
    have hf1 : ContDiff ℝ ∞ (fun z => Complex.ofReal (pderiv j φ z) * f z) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_pderiv j hφ)).mul hf
    have hsupp1 : HasCompactSupport (fun z => Complex.ofReal (pderiv j φ z) * f z) := hf_supp.mul_left
    have hf2 : ContDiff ℝ ∞ (pderiv j f) := contDiff_pderiv j hf
    have hsupp2 : HasCompactSupport (pderiv j f) := hasCompactSupport_pderiv j hf_supp
    obtain ⟨C₁, hC₁, hb₁⟩ := ih hf1 hsupp1
    obtain ⟨C₂, hC₂, hb₂⟩ := ih hf2 hsupp2
    refine ⟨C₁ + C₂, by linarith, fun l y => ?_⟩
    simp only [pderivList, List.length_cons]
    rw [pderiv_phaseMul j hf hφ l]
    have hcd1 : ContDiff ℝ ∞ (fun y => (Complex.I * ↑l) * phaseMul (fun z => Complex.ofReal (pderiv j φ z) * f z) φ l y) :=
      contDiff_const.mul (contDiff_phaseMul hf1 hφ l)
    have hcd2 : ContDiff ℝ ∞ (phaseMul (pderiv j f) φ l) := contDiff_phaseMul hf2 hφ l
    rw [pderivList_add L hcd1 hcd2, pderivList_const_mul L (Complex.I * ↑l) (contDiff_phaseMul hf1 hφ l)]
    have h1 := hb₁ l y
    have h2 := hb₂ l y
    have hR : 1 ≤ 1 + |l| := by linarith [abs_nonneg l]
    have hR_pos : 0 ≤ 1 + |l| := by linarith
    have hl_le : |l| ≤ 1 + |l| := by linarith
    calc ‖Complex.I * ↑l * pderivList L (phaseMul (fun z => Complex.ofReal (pderiv j φ z) * f z) φ l) y +
            pderivList L (phaseMul (pderiv j f) φ l) y‖
        ≤ ‖Complex.I * ↑l * pderivList L (phaseMul (fun z => Complex.ofReal (pderiv j φ z) * f z) φ l) y‖ +
            ‖pderivList L (phaseMul (pderiv j f) φ l) y‖ := norm_add_le _ _
      _ = |l| * ‖pderivList L (phaseMul (fun z => Complex.ofReal (pderiv j φ z) * f z) φ l) y‖ +
            ‖pderivList L (phaseMul (pderiv j f) φ l) y‖ := by
          simp [Complex.norm_real]
      _ ≤ (1 + |l|) * (C₁ * (1 + |l|) ^ L.length) + 1 * (C₂ * (1 + |l|) ^ L.length) := by
          exact add_le_add (mul_le_mul hl_le h1 (norm_nonneg _) hR_pos) (by simpa using h2)
      _ ≤ (1 + |l|) * (C₁ * (1 + |l|) ^ L.length) + (1 + |l|) * (C₂ * (1 + |l|) ^ L.length) := by
          gcongr
      _ = (C₁ + C₂) * (1 + |l|) ^ (L.length + 1) := by ring

noncomputable def pderivS {n : ℕ} (j : Fin n) (g : 𝓢(Space n, ℂ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.evalCLM ℂ (Space n) ℂ (EuclideanSpace.single j (1 : ℝ))
    (SchwartzMap.fderivCLM ℂ (Space n) ℂ g)

lemma pderivS_apply {n : ℕ} (j : Fin n) (g : 𝓢(Space n, ℂ)) (y : Space n) :
    pderivS j g y = pderiv j g y := by
  simp [pderivS, pderiv]

noncomputable def pderivListS {n : ℕ} : List (Fin n) → 𝓢(Space n, ℂ) → 𝓢(Space n, ℂ)
  | [], g => g
  | j :: L, g => pderivListS L (pderivS j g)

lemma pderivListS_apply {n : ℕ} (L : List (Fin n)) (g : 𝓢(Space n, ℂ)) (y : Space n) :
    pderivListS L g y = pderivList L g y := by
  induction L generalizing g with
  | nil => rfl
  | cons j L ih =>
    simp only [pderivListS, pderivList]
    rw [ih (pderivS j g)]
    have hfun : (pderivS j g : Space n → ℂ) = pderiv j g := by
      ext z; exact pderivS_apply j g z
    rw [hfun]

lemma norm_fourierInv_pderivS {n : ℕ} (j : Fin n) (g : 𝓢(Space n, ℂ)) (ξ : Space n) :
    ‖𝓕⁻ (pderivS j g) ξ‖ = 2 * π * |ξ j| * ‖𝓕⁻ g ξ‖ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  unfold pderivS
  rw [SchwartzMap.fourier_evalCLM_eq, SchwartzMap.fourier_fderivCLM_eq]
  rw [SchwartzMap.evalCLM_apply_apply, SchwartzMap.smul_apply,
    SchwartzMap.smulRightCLM_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_neg_left, EuclideanSpace.inner_single_right]
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  simp only [one_mul, smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, mul_one, Complex.norm_ofNat, starRingEnd_apply, star_trivial,
    neg_smul, norm_neg, norm_smul, abs_of_pos Real.pi_pos]
  ring

lemma norm_fourierInv_pderivListS {n : ℕ} (L : List (Fin n)) (g : 𝓢(Space n, ℂ)) (ξ : Space n) :
    ‖𝓕⁻ (pderivListS L g) ξ‖ = (L.map (fun j => 2 * π * |ξ j|)).prod * ‖𝓕⁻ g ξ‖ := by
  induction L generalizing g with
  | nil => simp [pderivListS]
  | cons j L ih =>
    simp only [pderivListS, List.map_cons, List.prod_cons]
    rw [ih (pderivS j g), norm_fourierInv_pderivS]
    ring

lemma integral_inv_prod_weight (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Integrable (fun ξ : Space n => (∏ j : Fin n, (1 + (2 * π * ξ j / R) ^ 2))⁻¹) ∧
    ∫ ξ : Space n, (∏ j : Fin n, (1 + (2 * π * ξ j / R) ^ 2))⁻¹ = (R / 2) ^ n := by
  have ha : (2 * π / R : ℝ) ≠ 0 := by positivity
  have h1d_int : Integrable (fun t : ℝ => (1 + (2 * π * t / R) ^ 2)⁻¹) := by
    have : (fun t : ℝ => (1 + (2 * π * t / R) ^ 2)⁻¹) =
        fun t => (1 + ((2 * π / R) * t) ^ 2)⁻¹ := by ext t; ring_nf
    rw [this]
    exact integrable_inv_one_add_sq.comp_mul_left' ha
  have h1d_val : ∫ t : ℝ, (1 + (2 * π * t / R) ^ 2)⁻¹ = R / 2 := by
    have : (fun t : ℝ => (1 + (2 * π * t / R) ^ 2)⁻¹) =
        fun t => (1 + ((2 * π / R) * t) ^ 2)⁻¹ := by ext t; ring_nf
    rw [this, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) (2 * π / R),
      integral_univ_inv_one_add_sq]
    have hpos : 0 < (2 * π / R)⁻¹ := by positivity
    rw [abs_of_pos hpos, smul_eq_mul]
    field_simp
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hfun : ∀ ξ : Space n, (∏ j : Fin n, (1 + (2 * π * ξ j / R) ^ 2))⁻¹ =
      (fun x : Fin n → ℝ => ∏ j : Fin n, (1 + (2 * π * x j / R) ^ 2)⁻¹)
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ξ) := by
    intro ξ; simp [Finset.prod_inv_distrib]
  constructor
  · have hpi : Integrable (fun x : Fin n → ℝ => ∏ j : Fin n, (1 + (2 * π * x j / R) ^ 2)⁻¹) :=
      Integrable.fintype_prod (fun _ => h1d_int)
    have hcomp := hmp.integrable_comp_of_integrable hpi
    simpa only [Function.comp_def, ← hfun] using hcomp
  · simp_rw [hfun]
    rw [hmp.integral_comp' (g := fun x : Fin n → ℝ => ∏ j : Fin n, (1 + (2 * π * x j / R) ^ 2)⁻¹),
      MeasureTheory.integral_fintype_prod_volume_eq_pow (f := fun t : ℝ => (1 + (2 * π * t / R) ^ 2)⁻¹),
      h1d_val]
    simp

lemma universal_upper_bound {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, ∫ x, ‖osc f φ l x‖ ≤ C * √((1 + |l|) ^ n) := by
  have hS : ∀ S : Finset (Fin n), ∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ l : ℝ,
      ∫ ξ, (∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ (phaseMulS hf hf_supp hφ l) ξ‖ ^ 2 ≤
        C_S * (1 + |l|) ^ (2 * S.card) := by
    intro S
    obtain ⟨B, hB0, hB⟩ := exists_bound_pderivList_phaseMul S.toList hf hf_supp hφ
    have hK_meas : volume (tsupport f) < ⊤ := hf_supp.isCompact.measure_lt_top
    set V := (volume (tsupport f)).toReal
    refine ⟨B ^ 2 * V, by positivity, fun l => ?_⟩
    set g := phaseMulS hf hf_supp hφ l
    have hpl := plancherel_schwartz_norm_sq (pderivListS S.toList g)
    have hlhs : (fun ξ => ‖𝓕⁻ (pderivListS S.toList g) ξ‖ ^ 2) =
        fun ξ => (∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ g ξ‖ ^ 2 := by
      ext ξ
      rw [norm_fourierInv_pderivListS, mul_pow]
      congr 1
      have hprod : (S.toList.map (fun j => 2 * π * |ξ j|)).prod =
          ∏ j ∈ S, (2 * π * |ξ j|) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [mul_pow, sq_abs]
    rw [← hlhs, hpl]
    have hsupp_list : ∀ y, y ∉ tsupport f → pderivListS S.toList g y = 0 := by
      intro y hy
      rw [pderivListS_apply]
      have hrec : ∀ (L : List (Fin n)) (u : Space n → ℂ),
          (∀ z, z ∉ tsupport f → u z = 0) → ∀ z, z ∉ tsupport f → pderivList L u z = 0 := by
        intro L
        induction L with
        | nil => intro u hu z hz; exact hu z hz
        | cons j L ih =>
          intro u hu
          refine ih (pderiv j u) fun z hz => ?_
          have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
          have hloc : u =ᶠ[nhds z] 0 := by
            filter_upwards [hopen.mem_nhds hz] with w hw
            exact hu w hw
          simp [pderiv, hloc.fderiv_eq]
      exact hrec S.toList g (fun z hz => by
        simp [g, phaseMulS_apply, phaseMul, image_eq_zero_of_notMem_tsupport hz]) y hy
    have hbound_pt : ∀ y, ‖pderivListS S.toList g y‖ ^ 2 ≤
        Set.indicator (tsupport f) (fun _ => B ^ 2 * (1 + |l|) ^ (2 * S.card)) y := by
      intro y
      by_cases hy : y ∈ tsupport f
      · rw [Set.indicator_of_mem hy, pderivListS_apply]
        have hlen : S.toList.length = S.card := Finset.length_toList S
        have h1 := hB l y
        rw [hlen] at h1
        have hR : 0 ≤ (1 + |l|) ^ S.card := by positivity
        calc ‖pderivList S.toList (phaseMul f φ l) y‖ ^ 2
            ≤ (B * (1 + |l|) ^ S.card) ^ 2 := by
              nlinarith [norm_nonneg (pderivList S.toList (phaseMul f φ l) y)]
          _ = B ^ 2 * (1 + |l|) ^ (2 * S.card) := by ring
      · rw [Set.indicator_of_notMem hy, hsupp_list y hy]
        simp
    have hint_ind : Integrable (Set.indicator (tsupport f) (fun _ : Space n => B ^ 2 * (1 + |l|) ^ (2 * S.card))) :=
      integrable_indicator_iff (isClosed_tsupport f).measurableSet |>.mpr
        (integrableOn_const (hs := hK_meas.ne))
    calc ∫ y, ‖pderivListS S.toList g y‖ ^ 2
        ≤ ∫ y, Set.indicator (tsupport f) (fun _ => B ^ 2 * (1 + |l|) ^ (2 * S.card)) y :=
          integral_mono (integrable_schwartz_norm_sq _) hint_ind hbound_pt
      _ = B ^ 2 * (1 + |l|) ^ (2 * S.card) * V := by
          rw [integral_indicator (isClosed_tsupport f).measurableSet, setIntegral_const,
            Measure.real_def, smul_eq_mul, mul_comm]
      _ = B ^ 2 * V * (1 + |l|) ^ (2 * S.card) := by ring
  choose C_S hC_S0 hC_S using hS
  set C0 := ∑ S : Finset (Fin n), C_S S
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun S _ => hC_S0 S
  refine ⟨(2 * π) ^ n * ((1 / 2) ^ n / 2 + C0 / 2 + 1), by positivity, fun l => ?_⟩
  rw [integral_norm_osc hf hf_supp hφ l]
  set g := phaseMulS hf hf_supp hφ l
  set R := 1 + |l|
  have hR_pos : 0 < R := by positivity
  set w : Space n → ℝ := fun ξ => ∏ j : Fin n, (1 + (2 * π * ξ j / R) ^ 2)
  have hw_pos : ∀ ξ, 0 < w ξ := fun ξ =>
    Finset.prod_pos fun j _ => by positivity
  set a := √(R ^ n)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (pow_pos hR_pos n)
  have ha_sq : a ^ 2 = R ^ n := Real.sq_sqrt (pow_nonneg hR_pos.le n)
  have hw_expand : ∀ ξ, w ξ * ‖𝓕⁻ g ξ‖ ^ 2 =
      ∑ S : Finset (Fin n), R ^ (- (2 * S.card : ℤ)) *
        ((∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ g ξ‖ ^ 2) := by
    intro ξ
    have hprod : w ξ = ∑ S : Finset (Fin n), ∏ j ∈ S, (2 * π * ξ j / R) ^ 2 := by
      have hcomm : w ξ = ∏ j : Fin n, ((2 * π * ξ j / R) ^ 2 + 1) :=
        Finset.prod_congr rfl fun j _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      simp
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hdiv : ∏ j ∈ S, (2 * π * ξ j / R) ^ 2 =
        R ^ (-(2 * S.card : ℤ)) * ∏ j ∈ S, (2 * π * ξ j) ^ 2 := by
      have : ∀ j, (2 * π * ξ j / R) ^ 2 = R ^ (-(2 : ℤ)) * (2 * π * ξ j) ^ 2 := by
        intro j; rw [zpow_neg, zpow_two, div_pow, div_eq_inv_mul, sq]
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
    rw [hdiv, mul_assoc]
  have hint_term : ∀ S : Finset (Fin n),
      Integrable (fun ξ => (∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ g ξ‖ ^ 2) := by
    intro S
    have hlhs : (fun ξ => (∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ g ξ‖ ^ 2) =
        fun ξ => ‖𝓕⁻ (pderivListS S.toList g) ξ‖ ^ 2 := by
      ext ξ
      rw [norm_fourierInv_pderivListS, mul_pow]
      congr 1
      have hprod : (S.toList.map (fun j => 2 * π * |ξ j|)).prod =
          ∏ j ∈ S, (2 * π * |ξ j|) := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hprod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [mul_pow, sq_abs]
    rw [hlhs]
    exact integrable_schwartz_norm_sq _
  have hint_w : Integrable (fun ξ => w ξ * ‖𝓕⁻ g ξ‖ ^ 2) := by
    simp_rw [hw_expand]
    exact integrable_finset_sum _ fun S _ => (hint_term S).const_mul _
  have hbound_w : ∫ ξ, w ξ * ‖𝓕⁻ g ξ‖ ^ 2 ≤ C0 := by
    simp_rw [hw_expand]
    rw [integral_finset_sum _ fun S _ => (hint_term S).const_mul _]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [integral_const_mul]
    have h1 := hC_S S l
    have hinv_pos : 0 ≤ R ^ (-(2 * S.card : ℤ)) := zpow_nonneg hR_pos.le _
    calc R ^ (-(2 * S.card : ℤ)) * ∫ ξ, (∏ j ∈ S, (2 * π * ξ j) ^ 2) * ‖𝓕⁻ g ξ‖ ^ 2
        ≤ R ^ (-(2 * S.card : ℤ)) * (C_S S * R ^ (2 * S.card)) :=
          mul_le_mul_of_nonneg_left h1 hinv_pos
      _ = C_S S * (R ^ (-(2 * S.card : ℤ)) * R ^ ((2 * S.card : ℕ) : ℤ)) := by
          rw [zpow_natCast]; ring
      _ = C_S S := by rw [← zpow_add₀ hR_pos.ne']; simp
  obtain ⟨hint_winv, hval_winv⟩ := integral_inv_prod_weight n hR_pos
  have hamgm : ∀ ξ, ‖𝓕⁻ g ξ‖ ≤
      (2 * a)⁻¹ * (w ξ)⁻¹ + (a / 2) * (w ξ * ‖𝓕⁻ g ξ‖ ^ 2) := by
    intro ξ
    have hw := hw_pos ξ
    have hsq : 0 ≤ (1 - a * w ξ * ‖𝓕⁻ g ξ‖) ^ 2 := sq_nonneg _
    have hden : 0 < 2 * a * w ξ := by positivity
    rw [← mul_le_mul_iff_right₀ hden]
    have h1 : (2 * a)⁻¹ * (w ξ)⁻¹ * (2 * a * w ξ) = 1 := by field_simp
    have h2 : (a / 2) * (w ξ * ‖𝓕⁻ g ξ‖ ^ 2) * (2 * a * w ξ) = (a * w ξ * ‖𝓕⁻ g ξ‖) ^ 2 := by ring
    nlinarith
  have hint_g : Integrable (fun ξ => ‖𝓕⁻ g ξ‖) := (SchwartzMap.integrable (𝓕⁻ g)).norm
  have hint_rhs : Integrable (fun ξ => (2 * a)⁻¹ * (w ξ)⁻¹ + (a / 2) * (w ξ * ‖𝓕⁻ g ξ‖ ^ 2)) :=
    (hint_winv.const_mul _).add (hint_w.const_mul _)
  have hmain_xi : ∫ ξ, ‖𝓕⁻ g ξ‖ ≤ ((1 / 2) ^ n / 2 + C0 / 2 + 1) * a := by
    calc ∫ ξ, ‖𝓕⁻ g ξ‖
        ≤ ∫ ξ, ((2 * a)⁻¹ * (w ξ)⁻¹ + (a / 2) * (w ξ * ‖𝓕⁻ g ξ‖ ^ 2)) :=
          integral_mono hint_g hint_rhs hamgm
      _ = (2 * a)⁻¹ * (∫ ξ, (w ξ)⁻¹) + (a / 2) * (∫ ξ, w ξ * ‖𝓕⁻ g ξ‖ ^ 2) := by
          rw [integral_add (hint_winv.const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (2 * a)⁻¹ * (R / 2) ^ n + (a / 2) * C0 := by
          rw [hval_winv]
          gcongr
      _ = (1 / 2) ^ n / 2 * a + (C0 / 2) * a := by
          have hpow2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
          have : (2 * a)⁻¹ * (R / 2) ^ n = (1 / 2) ^ n / 2 * a := by
            rw [div_pow, ← ha_sq]
            field_simp
            linarith [hpow2]
          rw [this]; ring
      _ ≤ ((1 / 2) ^ n / 2 + C0 / 2 + 1) * a := by nlinarith
  calc (2 * π) ^ n * ∫ ξ, ‖𝓕⁻ g ξ‖
      ≤ (2 * π) ^ n * (((1 / 2) ^ n / 2 + C0 / 2 + 1) * a) :=
        mul_le_mul_of_nonneg_left hmain_xi (by positivity)
    _ = (2 * π) ^ n * ((1 / 2) ^ n / 2 + C0 / 2 + 1) * a := by ring

/-! Section 3: Unconditional L^∞ decay and sharp L^1 lower bound for non-degenerate phases -/

lemma integral_pderiv_eq_zero {n : ℕ} (j : Fin n) {g : Space n → ℂ}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∫ y, pderiv j g y = 0 := by
  let gS : 𝓢(Space n, ℂ) := hg_supp.toSchwartzMap hg
  have h1 : ‖𝓕⁻ (pderivS j gS) 0‖ = 0 := by
    rw [norm_fourierInv_pderivS]; simp
  have h2 : 𝓕⁻ (pderivS j gS) 0 = 0 := norm_eq_zero.mp h1
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h2
  have hgS : (gS : Space n → ℂ) = g := rfl
  simpa [pderivS_apply, hgS] using h2

lemma integral_pderiv_mul_eq_neg {n : ℕ} (j : Fin n) {g h : Space n → ℂ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h) :
    ∫ y, pderiv j g y * h y = - ∫ y, g y * pderiv j h y := by
  have h0 := integral_pderiv_eq_zero j (hg.mul hh) hh_supp.mul_left
  rw [pderiv_mul j (hg.differentiable (by simp)) (hh.differentiable (by simp))] at h0
  have hint1 : Integrable (fun y => pderiv j g y * h y) :=
    ((contDiff_pderiv j hg).continuous.mul hh.continuous).integrable_of_hasCompactSupport
      hh_supp.mul_left
  have hint2 : Integrable (fun y => g y * pderiv j h y) :=
    (hg.continuous.mul (contDiff_pderiv j hh).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv j hh_supp).mul_left
  rw [integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma contDiff_mul_of_contDiffAt_on_tsupport {n : ℕ} {a h : Space n → ℂ}
    (ha : ∀ y ∈ tsupport h, ContDiffAt ℝ ∞ a y) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun y => a y * h y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport h
  · exact (ha y hy).mul hh.contDiffAt
  · have hloc : (fun z => a z * h z) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact contDiffAt_const.congr_of_eventuallyEq hloc

lemma tsupport_pderiv_subset {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) (g : Space n → F) :
    tsupport (pderiv j g) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro y hy
  by_contra hnot
  have hloc : g =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  exact hy (by simp [pderiv, hloc.fderiv_eq])

lemma tsupport_mul_subset_right {n : ℕ} (a h : Space n → ℂ) :
    tsupport (fun y => a y * h y) ⊆ tsupport h := by
  refine closure_minimal ?_ (isClosed_tsupport h)
  intro y hy
  exact subset_tsupport h (fun hz => hy (by simp [hz]))

noncomputable def gradSq {n : ℕ} (ψ : Space n → ℝ) (y : Space n) : ℝ :=
  ∑ j : Fin n, (pderiv j ψ y) ^ 2

lemma contDiff_gradSq {n : ℕ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (gradSq ψ) :=
  ContDiff.sum fun j _ => (contDiff_pderiv j hψ).pow 2

lemma norm_fderiv_sq_eq_gradSq {n : ℕ} (ψ : Space n → ℝ) (y : Space n) :
    ‖fderiv ℝ ψ y‖ ^ 2 = gradSq ψ y := by
  set L := fderiv ℝ ψ y
  set v := (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hnorm : ‖L‖ = ‖v‖ := by
    have hv : InnerProductSpace.toDual ℝ (Space n) v = L :=
      (InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply L
    rw [← hv, LinearIsometryEquiv.norm_map]
  rw [hnorm, EuclideanSpace.real_norm_sq_eq]
  unfold gradSq pderiv
  refine Finset.sum_congr rfl fun j _ => ?_
  have hvj : L (EuclideanSpace.single j (1 : ℝ)) = v j := by
    have hv : InnerProductSpace.toDual ℝ (Space n) v = L :=
      (InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply L
    rw [← hv, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [hvj]

noncomputable def uVec {n : ℕ} (ψ : Space n → ℝ) (j : Fin n) (y : Space n) : ℂ :=
  ((pderiv j ψ y / gradSq ψ y : ℝ) : ℂ)

noncomputable def wInv {n : ℕ} (ψ : Space n → ℝ) (y : Space n) : ℂ :=
  (((gradSq ψ y)⁻¹ : ℝ) : ℂ)

noncomputable def ibpStep {n : ℕ} (ψ : Space n → ℝ) (h : Space n → ℂ) (y : Space n) : ℂ :=
  ∑ j : Fin n, pderiv j (fun z => uVec ψ j z * h z) y

lemma contDiffAt_uVec {n : ℕ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y : Space n}
    (hy : gradSq ψ y ≠ 0) (j : Fin n) :
    ContDiffAt ℝ ∞ (uVec ψ j) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => pderiv j ψ z / gradSq ψ z) y :=
    (contDiff_pderiv j hψ).contDiffAt.div (contDiff_gradSq hψ).contDiffAt hy
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp y h1

lemma contDiffAt_wInv {n : ℕ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y : Space n}
    (hy : gradSq ψ y ≠ 0) :
    ContDiffAt ℝ ∞ (wInv ψ) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => (gradSq ψ z)⁻¹) y :=
    (contDiff_gradSq hψ).contDiffAt.inv hy
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp y h1

lemma contDiff_ibpStep {n : ℕ} {ψ : Space n → ℝ} {h : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hh : ContDiff ℝ ∞ h) (hG : ∀ y ∈ tsupport h, gradSq ψ y ≠ 0) :
    ContDiff ℝ ∞ (ibpStep ψ h) := by
  refine ContDiff.sum fun j _ => contDiff_pderiv j ?_
  exact contDiff_mul_of_contDiffAt_on_tsupport (fun y hy => contDiffAt_uVec hψ (hG y hy) j) hh

lemma tsupport_ibpStep_subset {n : ℕ} (ψ : Space n → ℝ) (h : Space n → ℂ) :
    tsupport (ibpStep ψ h) ⊆ tsupport h := by
  refine closure_minimal ?_ (isClosed_tsupport h)
  intro y hy
  by_contra hnot
  have h0 : ∀ j : Fin n, pderiv j (fun z => uVec ψ j z * h z) y = 0 := fun j =>
    image_eq_zero_of_notMem_tsupport (fun hm =>
      hnot (tsupport_mul_subset_right (uVec ψ j) h (tsupport_pderiv_subset j _ hm)))
  exact hy (by simp [ibpStep, h0])

lemma norm_integral_exp_phase_mul_ibpStep {n : ℕ} {ψ : Space n → ℝ} {h : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hh : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h)
    (hG : ∀ y ∈ tsupport h, gradSq ψ y ≠ 0) {l : ℝ} (hl : l ≠ 0) :
    ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y‖ =
      |l|⁻¹ * ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * ibpStep ψ h y‖ := by
  have he : ContDiff ℝ ∞ (fun y => Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I)) :=
    contDiff_exp_phase hψ l
  have hterm_cd : ∀ j : Fin n, ContDiff ℝ ∞ (fun z => uVec ψ j z * h z) := fun j =>
    contDiff_mul_of_contDiffAt_on_tsupport (fun y hy => contDiffAt_uVec hψ (hG y hy) j) hh
  have hterm_supp : ∀ j : Fin n, HasCompactSupport (fun z => uVec ψ j z * h z) := fun j =>
    hh_supp.mul_left
  have hexp_pderiv : ∀ (j : Fin n) (y : Space n),
      pderiv j (fun z => Complex.exp (((l * ψ z : ℝ) : ℂ) * Complex.I)) y =
        (Complex.I * (l : ℂ)) * Complex.ofReal (pderiv j ψ y) *
          Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) := by
    intro j y
    have h1 := pderiv_phaseMul j (f := fun _ => (1 : ℂ)) contDiff_const hψ l
    have hpm : phaseMul (fun _ => (1 : ℂ)) ψ l =
        fun z => Complex.exp (((l * ψ z : ℝ) : ℂ) * Complex.I) := by
      ext z; simp [phaseMul]
    rw [hpm] at h1
    have h1y := congrFun h1 y
    have hp1 : pderiv j (fun _ : Space n => (1 : ℂ)) y = 0 := by simp [pderiv]
    simp only [phaseMul, mul_one, hp1, mul_zero, add_zero] at h1y
    rw [h1y]
    ring
  have hpt : ∀ y, (Complex.I * (l : ℂ)) * (Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y) =
      ∑ j : Fin n, pderiv j (fun z => Complex.exp (((l * ψ z : ℝ) : ℂ) * Complex.I)) y *
        (uVec ψ j y * h y) := by
    intro y
    by_cases hy : y ∈ tsupport h
    · have hGy : gradSq ψ y ≠ 0 := hG y hy
      simp_rw [hexp_pderiv, uVec]
      have hfactor : ∀ j : Fin n,
          Complex.I * (l : ℂ) * Complex.ofReal (pderiv j ψ y) * Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) *
            (((pderiv j ψ y / gradSq ψ y : ℝ) : ℂ) * h y) =
          (((pderiv j ψ y) ^ 2 / gradSq ψ y : ℝ) : ℂ) *
            ((Complex.I * (l : ℂ)) * (Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y)) := by
        intro j; push_cast; ring
      simp_rw [hfactor, ← Finset.sum_mul]
      have hsum : (∑ j : Fin n, (((pderiv j ψ y) ^ 2 / gradSq ψ y : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, ← Finset.sum_div]
        change ((gradSq ψ y / gradSq ψ y : ℝ) : ℂ) = 1
        rw [div_self hGy, Complex.ofReal_one]
      rw [hsum, one_mul]
    · have h0 : h y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [h0]
  have hint_lhs : ∀ j : Fin n, Integrable (fun y =>
      pderiv j (fun z => Complex.exp (((l * ψ z : ℝ) : ℂ) * Complex.I)) y * (uVec ψ j y * h y)) :=
    fun j => ((contDiff_pderiv j he).continuous.mul (hterm_cd j).continuous).integrable_of_hasCompactSupport
      (hterm_supp j).mul_left
  have hint_rhs : ∀ j : Fin n, Integrable (fun y =>
      Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * pderiv j (fun z => uVec ψ j z * h z) y) :=
    fun j => (he.continuous.mul (contDiff_pderiv j (hterm_cd j)).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_pderiv j (hterm_supp j)).mul_left
  have hid : (Complex.I * (l : ℂ)) * ∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y =
      - ∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * ibpStep ψ h y := by
    rw [← integral_const_mul]
    simp_rw [hpt]
    rw [integral_finset_sum _ (fun j _ => hint_lhs j)]
    simp_rw [fun j => integral_pderiv_mul_eq_neg j he (hterm_cd j) (hterm_supp j)]
    rw [Finset.sum_neg_distrib, ← integral_finset_sum _ (fun j _ => hint_rhs j)]
    congr 2; ext y; simp [ibpStep, Finset.mul_sum]
  have hnorm := congrArg norm hid
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
  have hl_pos : 0 < |l| := abs_pos.mpr hl
  rw [← mul_right_inj' hl_pos.ne']
  rw [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul]
  exact hnorm

lemma norm_integral_exp_phase_mul_iter_ibpStep {n : ℕ} (m : ℕ) {ψ : Space n → ℝ} {h : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hh : ContDiff ℝ ∞ h) (hh_supp : HasCompactSupport h)
    (hG : ∀ y ∈ tsupport h, gradSq ψ y ≠ 0) {l : ℝ} (hl : l ≠ 0) :
    ContDiff ℝ ∞ ((ibpStep ψ)^[m] h) ∧
    tsupport ((ibpStep ψ)^[m] h) ⊆ tsupport h ∧
    ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y‖ ≤
      |l|⁻¹ ^ m * ∫ y, ‖(ibpStep ψ)^[m] h y‖ := by
  induction m generalizing h with
  | zero =>
    refine ⟨hh, subset_rfl, ?_⟩
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    calc ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y‖
        ≤ ∫ y, ‖Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * h y‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y, ‖h y‖ := by
          congr 1 with y
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  | succ m ih =>
    have h1_cd := contDiff_ibpStep hψ hh hG
    have h1_sub := tsupport_ibpStep_subset ψ h
    have h1_supp : HasCompactSupport (ibpStep ψ h) :=
      HasCompactSupport.of_support_subset_isCompact hh_supp.isCompact
        ((subset_tsupport _).trans h1_sub)
    have h1_G : ∀ y ∈ tsupport (ibpStep ψ h), gradSq ψ y ≠ 0 := fun y hy => hG y (h1_sub hy)
    obtain ⟨hm_cd, hm_sub, hm_le⟩ := ih h1_cd h1_supp h1_G
    refine ⟨by simpa [Function.iterate_succ_apply] using hm_cd,
      by simpa [Function.iterate_succ_apply] using hm_sub.trans h1_sub, ?_⟩
    rw [norm_integral_exp_phase_mul_ibpStep hψ hh hh_supp hG hl, pow_succ', mul_assoc,
      Function.iterate_succ_apply]
    exact mul_le_mul_of_nonneg_left hm_le (by positivity)

/-! Monotone symbol bounds on an open set U containing S -/

def HasSymBoundUpTo {n : ℕ} (N : ℕ) (U S : Set (Space n)) (y₀ : Space n)
    (h : Space n → ℂ) (w : ℕ) (B : ℕ → ℝ) : Prop :=
  (∀ y ∈ U, ContDiffAt ℝ ∞ h y) ∧
  (∀ k, 0 ≤ B k) ∧
  Monotone B ∧
  ∀ (L : List (Fin n)) (y : Space n), L.length ≤ N → y ∈ S →
    ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h y‖ ≤ B L.length

lemma pderivList_congr_on_open {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (L : List (Fin n)) {g₁ g₂ : Space n → ℂ} (hEq : ∀ y ∈ U, g₁ y = g₂ y) :
    ∀ y ∈ U, pderivList L g₁ y = pderivList L g₂ y := by
  induction L generalizing g₁ g₂ with
  | nil => exact hEq
  | cons j L ih =>
    refine ih fun y hy => ?_
    have hloc : g₁ =ᶠ[𝓝 y] g₂ := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hEq z hz
    simp [pderiv, hloc.fderiv_eq]

lemma pderivList_add_on_open {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (L : List (Fin n)) {g₁ g₂ : Space n → ℂ}
    (h₁ : ∀ y ∈ U, ContDiffAt ℝ ∞ g₁ y) (h₂ : ∀ y ∈ U, ContDiffAt ℝ ∞ g₂ y) :
    ∀ y ∈ U, pderivList L (fun z => g₁ z + g₂ z) y = pderivList L g₁ y + pderivList L g₂ y := by
  induction L generalizing g₁ g₂ with
  | nil => intro y _; rfl
  | cons j L ih =>
    intro y hy
    simp only [pderivList]
    have hEq : ∀ z ∈ U, pderiv j (fun w => g₁ w + g₂ w) z = pderiv j g₁ z + pderiv j g₂ z := by
      intro z hz
      simp only [pderiv]
      rw [fderiv_fun_add ((h₁ z hz).differentiableAt (by simp)) ((h₂ z hz).differentiableAt (by simp))]
      simp
    rw [pderivList_congr_on_open hU L hEq y hy]
    exact ih (fun z hz => contDiffAt_pderiv j (h₁ z hz)) (fun z hz => contDiffAt_pderiv j (h₂ z hz)) y hy

lemma pderivList_sub_on_open {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (L : List (Fin n)) {g₁ g₂ : Space n → ℂ}
    (h₁ : ∀ y ∈ U, ContDiffAt ℝ ∞ g₁ y) (h₂ : ∀ y ∈ U, ContDiffAt ℝ ∞ g₂ y) :
    ∀ y ∈ U, pderivList L (fun z => g₁ z - g₂ z) y = pderivList L g₁ y - pderivList L g₂ y := by
  induction L generalizing g₁ g₂ with
  | nil => intro y _; rfl
  | cons j L ih =>
    intro y hy
    simp only [pderivList]
    have hEq : ∀ z ∈ U, pderiv j (fun w => g₁ w - g₂ w) z = pderiv j g₁ z - pderiv j g₂ z := by
      intro z hz
      simp only [pderiv]
      rw [fderiv_fun_sub ((h₁ z hz).differentiableAt (by simp)) ((h₂ z hz).differentiableAt (by simp))]
      simp
    rw [pderivList_congr_on_open hU L hEq y hy]
    exact ih (fun z hz => contDiffAt_pderiv j (h₁ z hz)) (fun z hz => contDiffAt_pderiv j (h₂ z hz)) y hy

lemma pderivList_const_mul_on_open {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (L : List (Fin n)) (c : ℂ) {g : Space n → ℂ} (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y) :
    ∀ y ∈ U, pderivList L (fun z => c * g z) y = c * pderivList L g y := by
  induction L generalizing g with
  | nil => intro y _; rfl
  | cons j L ih =>
    intro y hy
    simp only [pderivList]
    have hEq : ∀ z ∈ U, pderiv j (fun w => c * g w) z = c * pderiv j g z := by
      intro z hz
      simp only [pderiv]
      have hd := ((hg z hz).differentiableAt (by simp)).hasFDerivAt.const_mul c
      rw [hd.fderiv]
      simp
    rw [pderivList_congr_on_open hU L hEq y hy]
    exact ih (fun z hz => contDiffAt_pderiv j (hg z hz)) y hy

lemma pderivList_finset_sum_on_open {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Space n)} (hU : IsOpen U) (L : List (Fin n)) {g : ι → Space n → ℂ}
    (hg : ∀ i ∈ s, ∀ y ∈ U, ContDiffAt ℝ ∞ (g i) y) :
    ∀ y ∈ U, pderivList L (fun z => ∑ i ∈ s, g i z) y = ∑ i ∈ s, pderivList L (g i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy
    have h0 : ∀ L : List (Fin n), ∀ z ∈ U, pderivList L (fun _ => (0 : ℂ)) z = 0 := by
      intro L'
      induction L' with
      | nil => intro _ _; rfl
      | cons j L' ih =>
        intro z hz
        simp only [pderivList]
        have hEq : ∀ w ∈ U, pderiv j (fun _ => (0 : ℂ)) w = 0 := fun w _ => by
          simp [pderiv]
        rw [pderivList_congr_on_open hU L' hEq z hz]
        exact ih z hz
    simpa using h0 L y hy
  | insert a s ha ih =>
    intro y hy
    have hfun : ∀ z ∈ U, (∑ i ∈ insert a s, g i z) = g a z + ∑ i ∈ s, g i z := fun z _ =>
      Finset.sum_insert ha
    rw [pderivList_congr_on_open hU L hfun y hy]
    have ha_cd : ∀ z ∈ U, ContDiffAt ℝ ∞ (g a) z := hg a (Finset.mem_insert_self a s)
    have hs_cd : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w => ∑ i ∈ s, g i w) z := fun z hz =>
      ContDiffAt.sum fun i hi => hg i (Finset.mem_insert_of_mem hi) z hz
    rw [pderivList_add_on_open hU L ha_cd hs_cd y hy,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) y hy, Finset.sum_insert ha]

lemma hasSymBoundUpTo_mono_N {n : ℕ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {U S : Set (Space n)}
    {y₀ : Space n} {h : Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (H : HasSymBoundUpTo N₂ U S y₀ h w B) :
    HasSymBoundUpTo N₁ U S y₀ h w B :=
  ⟨H.1, H.2.1, H.2.2.1, fun L y hL hy => H.2.2.2 L y (hL.trans hN) hy⟩

lemma hasSymBoundUpTo_congr {n : ℕ} {N : ℕ} {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {h₁ h₂ : Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (hEq : ∀ y ∈ U, h₁ y = h₂ y) (H : HasSymBoundUpTo N U S y₀ h₁ w B) :
    HasSymBoundUpTo N U S y₀ h₂ w B := by
  refine ⟨fun y hy => (H.1 y hy).congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hy] with z hz; exact (hEq z hz).symm),
    H.2.1, H.2.2.1, fun L y hL hy => ?_⟩
  rw [← pderivList_congr_on_open hU L hEq y (hSU hy)]
  exact H.2.2.2 L y hL hy

lemma hasSymBoundUpTo_add {n : ℕ} {N : ℕ} {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {h₁ h₂ : Space n → ℂ} {w : ℕ} {B₁ B₂ : ℕ → ℝ}
    (H₁ : HasSymBoundUpTo N U S y₀ h₁ w B₁) (H₂ : HasSymBoundUpTo N U S y₀ h₂ w B₂) :
    HasSymBoundUpTo N U S y₀ (fun y => h₁ y + h₂ y) w (fun k => B₁ k + B₂ k) := by
  refine ⟨fun y hy => (H₁.1 y hy).add (H₂.1 y hy),
    fun k => add_nonneg (H₁.2.1 k) (H₂.2.1 k),
    H₁.2.2.1.add H₂.2.2.1, fun L y hL hy => ?_⟩
  rw [pderivList_add_on_open hU L H₁.1 H₂.1 y (hSU hy)]
  have h1 := H₁.2.2.2 L y hL hy
  have h2 := H₂.2.2.2 L y hL hy
  have hpow : 0 ≤ ‖y - y₀‖ ^ (w + L.length) := by positivity
  calc ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₁ y + pderivList L h₂ y‖
      ≤ ‖y - y₀‖ ^ (w + L.length) * (‖pderivList L h₁ y‖ + ‖pderivList L h₂ y‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hpow
    _ = ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₁ y‖ +
          ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₂ y‖ := by ring
    _ ≤ B₁ L.length + B₂ L.length := add_le_add h1 h2

lemma hasSymBoundUpTo_sub {n : ℕ} {N : ℕ} {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {h₁ h₂ : Space n → ℂ} {w : ℕ} {B₁ B₂ : ℕ → ℝ}
    (H₁ : HasSymBoundUpTo N U S y₀ h₁ w B₁) (H₂ : HasSymBoundUpTo N U S y₀ h₂ w B₂) :
    HasSymBoundUpTo N U S y₀ (fun y => h₁ y - h₂ y) w (fun k => B₁ k + B₂ k) := by
  refine ⟨fun y hy => (H₁.1 y hy).sub (H₂.1 y hy),
    fun k => add_nonneg (H₁.2.1 k) (H₂.2.1 k),
    H₁.2.2.1.add H₂.2.2.1, fun L y hL hy => ?_⟩
  rw [pderivList_sub_on_open hU L H₁.1 H₂.1 y (hSU hy)]
  have h1 := H₁.2.2.2 L y hL hy
  have h2 := H₂.2.2.2 L y hL hy
  have hpow : 0 ≤ ‖y - y₀‖ ^ (w + L.length) := by positivity
  calc ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₁ y - pderivList L h₂ y‖
      ≤ ‖y - y₀‖ ^ (w + L.length) * (‖pderivList L h₁ y‖ + ‖pderivList L h₂ y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hpow
    _ = ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₁ y‖ +
          ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h₂ y‖ := by ring
    _ ≤ B₁ L.length + B₂ L.length := add_le_add h1 h2

lemma hasSymBoundUpTo_const_mul {n : ℕ} {N : ℕ} {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} (c : ℂ) {h : Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (H : HasSymBoundUpTo N U S y₀ h w B) :
    HasSymBoundUpTo N U S y₀ (fun y => c * h y) w (fun k => ‖c‖ * B k) := by
  refine ⟨fun y hy => contDiffAt_const.mul (H.1 y hy),
    fun k => mul_nonneg (norm_nonneg c) (H.2.1 k),
    fun a b hab => mul_le_mul_of_nonneg_left (H.2.2.1 hab) (norm_nonneg c),
    fun L y hL hy => ?_⟩
  rw [pderivList_const_mul_on_open hU L c H.1 y (hSU hy), norm_mul]
  calc ‖y - y₀‖ ^ (w + L.length) * (‖c‖ * ‖pderivList L h y‖)
      = ‖c‖ * (‖y - y₀‖ ^ (w + L.length) * ‖pderivList L h y‖) := by ring
    _ ≤ ‖c‖ * B L.length := mul_le_mul_of_nonneg_left (H.2.2.2 L y hL hy) (norm_nonneg c)

lemma hasSymBoundUpTo_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {N : ℕ} {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {g : ι → Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (hB0 : ∀ k, 0 ≤ B k) (hBm : Monotone B)
    (Hg : ∀ i ∈ s, HasSymBoundUpTo N U S y₀ (g i) w B) :
    HasSymBoundUpTo N U S y₀ (fun y => ∑ i ∈ s, g i y) w (fun k => (s.card : ℝ) * B k) := by
  refine ⟨fun y hy => ContDiffAt.sum fun i hi => (Hg i hi).1 y hy,
    fun k => mul_nonneg (Nat.cast_nonneg _) (hB0 k),
    fun a b hab => mul_le_mul_of_nonneg_left (hBm hab) (Nat.cast_nonneg _),
    fun L y hL hy => ?_⟩
  rw [pderivList_finset_sum_on_open s hU L (fun i hi => (Hg i hi).1) y (hSU hy)]
  have hpow : 0 ≤ ‖y - y₀‖ ^ (w + L.length) := by positivity
  calc ‖y - y₀‖ ^ (w + L.length) * ‖∑ i ∈ s, pderivList L (g i) y‖
      ≤ ‖y - y₀‖ ^ (w + L.length) * ∑ i ∈ s, ‖pderivList L (g i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hpow
    _ = ∑ i ∈ s, ‖y - y₀‖ ^ (w + L.length) * ‖pderivList L (g i) y‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ s, B L.length := Finset.sum_le_sum fun i hi => (Hg i hi).2.2.2 L y hL hy
    _ = (s.card : ℝ) * B L.length := by simp

lemma hasSymBoundUpTo_pderiv {n : ℕ} {N : ℕ} {U S : Set (Space n)}
    {y₀ : Space n} (j : Fin n) {h : Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (H : HasSymBoundUpTo (N + 1) U S y₀ h w B) :
    HasSymBoundUpTo N U S y₀ (pderiv j h) (w + 1) (fun k => B (k + 1)) := by
  refine ⟨fun y hy => contDiffAt_pderiv j (H.1 y hy),
    fun k => H.2.1 (k + 1),
    fun a b hab => H.2.2.1 (Nat.add_le_add_right hab 1),
    fun L y hL hy => ?_⟩
  have h1 := H.2.2.2 (j :: L) y (by simp; omega) hy
  simpa [pderivList, Nat.add_assoc, Nat.add_comm 1 L.length] using h1

lemma hasSymBoundUpTo_mul {n : ℕ} (N : ℕ) {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {h₁ h₂ : Space n → ℂ} {w₁ w₂ : ℕ} {B₁ B₂ : ℕ → ℝ}
    (H₁ : HasSymBoundUpTo N U S y₀ h₁ w₁ B₁) (H₂ : HasSymBoundUpTo N U S y₀ h₂ w₂ B₂) :
    HasSymBoundUpTo N U S y₀ (fun y => h₁ y * h₂ y) (w₁ + w₂)
      (fun k => (2 : ℝ) ^ k * B₁ k * B₂ k) := by
  induction N generalizing h₁ h₂ w₁ w₂ B₁ B₂ with
  | zero =>
    refine ⟨fun y hy => (H₁.1 y hy).mul (H₂.1 y hy),
      fun k => by have := H₁.2.1 k; have := H₂.2.1 k; positivity,
      fun a b hab => by
        have h1 := H₁.2.2.1 hab; have h2 := H₂.2.2.1 hab
        have h10 := H₁.2.1 a; have h20 := H₂.2.1 a
        have hpow : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
        exact mul_le_mul (mul_le_mul hpow h1 h10 (by positivity)) h2 h20
          (mul_nonneg (by positivity) (h10.trans h1)),
      fun L y hL hy => ?_⟩
    cases L with
    | nil =>
      simp only [pderivList, List.length_nil, add_zero, pow_zero, one_mul, norm_mul]
      have h1 := H₁.2.2.2 [] y (by simp) hy
      have h2 := H₂.2.2.2 [] y (by simp) hy
      simp only [pderivList, List.length_nil, add_zero] at h1 h2
      rw [pow_add]
      calc ‖y - y₀‖ ^ w₁ * ‖y - y₀‖ ^ w₂ * (‖h₁ y‖ * ‖h₂ y‖)
          = (‖y - y₀‖ ^ w₁ * ‖h₁ y‖) * (‖y - y₀‖ ^ w₂ * ‖h₂ y‖) := by ring
        _ ≤ B₁ 0 * B₂ 0 := mul_le_mul h1 h2 (by positivity) (H₁.2.1 0)
    | cons j L => simp at hL
  | succ N ih =>
    refine ⟨fun y hy => (H₁.1 y hy).mul (H₂.1 y hy),
      fun k => by have := H₁.2.1 k; have := H₂.2.1 k; positivity,
      fun a b hab => by
        have h1 := H₁.2.2.1 hab; have h2 := H₂.2.2.1 hab
        have h10 := H₁.2.1 a; have h20 := H₂.2.1 a
        have hpow : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
        exact mul_le_mul (mul_le_mul hpow h1 h10 (by positivity)) h2 h20
          (mul_nonneg (by positivity) (h10.trans h1)),
      fun L y hL hy => ?_⟩
    cases L with
    | nil =>
      simp only [pderivList, List.length_nil, add_zero, pow_zero, one_mul, norm_mul]
      have h1 := H₁.2.2.2 [] y (by simp) hy
      have h2 := H₂.2.2.2 [] y (by simp) hy
      simp only [pderivList, List.length_nil, add_zero] at h1 h2
      rw [pow_add]
      calc ‖y - y₀‖ ^ w₁ * ‖y - y₀‖ ^ w₂ * (‖h₁ y‖ * ‖h₂ y‖)
          = (‖y - y₀‖ ^ w₁ * ‖h₁ y‖) * (‖y - y₀‖ ^ w₂ * ‖h₂ y‖) := by ring
        _ ≤ B₁ 0 * B₂ 0 := mul_le_mul h1 h2 (by positivity) (H₁.2.1 0)
    | cons j L' =>
      simp only [List.length_cons] at hL ⊢
      have hL' : L'.length ≤ N := Nat.le_of_succ_le_succ hL
      have hp_eq : ∀ z ∈ U, pderiv j (fun w => h₁ w * h₂ w) z =
          pderiv j h₁ z * h₂ z + h₁ z * pderiv j h₂ z := by
        intro z hz
        simp only [pderiv]
        have hd : HasFDerivAt (fun w => h₁ w * h₂ w) _ z :=
          ((H₁.1 z hz).differentiableAt (by simp)).hasFDerivAt.mul
            ((H₂.1 z hz).differentiableAt (by simp)).hasFDerivAt
        rw [hd.fderiv]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [pderivList]
      rw [pderivList_congr_on_open hU L' hp_eq y (hSU hy)]
      have hcd1 : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w => pderiv j h₁ w * h₂ w) z := fun z hz =>
        (contDiffAt_pderiv j (H₁.1 z hz)).mul (H₂.1 z hz)
      have hcd2 : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w => h₁ w * pderiv j h₂ w) z := fun z hz =>
        (H₁.1 z hz).mul (contDiffAt_pderiv j (H₂.1 z hz))
      rw [pderivList_add_on_open hU L' hcd1 hcd2 y (hSU hy)]
      have hIH1 := (ih (hasSymBoundUpTo_pderiv j H₁) (hasSymBoundUpTo_mono_N (Nat.le_succ N) H₂)).2.2.2
        L' y hL' hy
      have hIH2 := (ih (hasSymBoundUpTo_mono_N (Nat.le_succ N) H₁) (hasSymBoundUpTo_pderiv j H₂)).2.2.2
        L' y hL' hy
      have hexp1 : w₁ + 1 + w₂ + L'.length = w₁ + w₂ + (L'.length + 1) := by omega
      have hexp2 : w₁ + (w₂ + 1) + L'.length = w₁ + w₂ + (L'.length + 1) := by omega
      rw [hexp1] at hIH1
      rw [hexp2] at hIH2
      have hpow : 0 ≤ ‖y - y₀‖ ^ (w₁ + w₂ + (L'.length + 1)) := by positivity
      have hm1 : B₁ L'.length ≤ B₁ (L'.length + 1) := H₁.2.2.1 (Nat.le_succ _)
      have hm2 : B₂ L'.length ≤ B₂ (L'.length + 1) := H₂.2.2.1 (Nat.le_succ _)
      have h10 := H₁.2.1 (L'.length + 1)
      have h20 := H₂.2.1 (L'.length + 1)
      have h2_0 := H₂.2.1 L'.length
      have h1_0 := H₁.2.1 L'.length
      calc ‖y - y₀‖ ^ (w₁ + w₂ + (L'.length + 1)) *
            ‖pderivList L' (fun w => pderiv j h₁ w * h₂ w) y +
              pderivList L' (fun w => h₁ w * pderiv j h₂ w) y‖
          ≤ ‖y - y₀‖ ^ (w₁ + w₂ + (L'.length + 1)) *
            (‖pderivList L' (fun w => pderiv j h₁ w * h₂ w) y‖ +
              ‖pderivList L' (fun w => h₁ w * pderiv j h₂ w) y‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hpow
        _ = ‖y - y₀‖ ^ (w₁ + w₂ + (L'.length + 1)) *
              ‖pderivList L' (fun w => pderiv j h₁ w * h₂ w) y‖ +
            ‖y - y₀‖ ^ (w₁ + w₂ + (L'.length + 1)) *
              ‖pderivList L' (fun w => h₁ w * pderiv j h₂ w) y‖ := by ring
        _ ≤ 2 ^ L'.length * B₁ (L'.length + 1) * B₂ L'.length +
            2 ^ L'.length * B₁ L'.length * B₂ (L'.length + 1) := add_le_add hIH1 hIH2
        _ ≤ 2 ^ L'.length * B₁ (L'.length + 1) * B₂ (L'.length + 1) +
            2 ^ L'.length * B₁ (L'.length + 1) * B₂ (L'.length + 1) := by gcongr
        _ = 2 ^ (L'.length + 1) * B₁ (L'.length + 1) * B₂ (L'.length + 1) := by ring

lemma contDiff_pderivList {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : List (Fin n)) {g : Space n → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pderivList L g) := by
  induction L generalizing g with
  | nil => exact hg
  | cons j L ih => exact ih (contDiff_pderiv j hg)

lemma exists_uniform_compact_symBound {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    {diamK : ℝ} (hdiam0 : 0 ≤ diamK) (hdiam : ∀ y ∈ K, ∀ z ∈ K, ‖y - z‖ ≤ diamK)
    {g : Space n → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ Monotone B ∧
      ∀ (N : ℕ) (U S : Set (Space n)) (y₀ : Space n),
        S ⊆ K → y₀ ∈ K → HasSymBoundUpTo N U S y₀ g 0 B := by
  have hraw : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : List (Fin n)) (y : Space n),
      L.length = k → y ∈ K → ‖pderivList L g y‖ ≤ M := by
    intro k
    have hfin : ∀ fL : Fin k → Fin n, ∃ m : ℝ, 0 ≤ m ∧ ∀ y ∈ K, ‖pderivList (List.ofFn fL) g y‖ ≤ m := by
      intro fL
      by_cases hne : K.Nonempty
      · obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn hne
          (contDiff_pderivList (List.ofFn fL) hg).continuous.norm.continuousOn
        exact ⟨‖pderivList (List.ofFn fL) g y‖, norm_nonneg _, fun z hz => hy hz⟩
      · exact ⟨0, le_rfl, fun z hz => absurd ⟨z, hz⟩ hne⟩
    choose m hm0 hm using hfin
    refine ⟨∑ fL : Fin k → Fin n, m fL, Finset.sum_nonneg fun fL _ => hm0 fL, fun L y hlen hy => ?_⟩
    set fL : Fin k → Fin n := fun i => L.get (i.cast hlen.symm)
    have hL_eq : List.ofFn fL = L := by
      refine List.ext_get (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [fL]
    rw [← hL_eq]
    calc ‖pderivList (List.ofFn fL) g y‖ ≤ m fL := hm fL y hy
      _ ≤ ∑ fL' : Fin k → Fin n, m fL' :=
        Finset.single_le_sum (fun f _ => hm0 f) (Finset.mem_univ fL)
  choose M hM0 hM using hraw
  let B : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), diamK ^ i * M i
  refine ⟨B, fun k => Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hdiam0 i) (hM0 i),
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hab 1))
      (fun i _ _ => mul_nonneg (pow_nonneg hdiam0 i) (hM0 i)),
    fun N U S y₀ hSK hy₀ => ⟨fun y _ => hg.contDiffAt,
      fun k => Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hdiam0 i) (hM0 i),
      fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hab 1))
        (fun i _ _ => mul_nonneg (pow_nonneg hdiam0 i) (hM0 i)),
      fun L y _ hy => ?_⟩⟩
  simp only [zero_add]
  have h1 : ‖y - y₀‖ ≤ diamK := hdiam y (hSK hy) y₀ hy₀
  have h2 : ‖pderivList L g y‖ ≤ M L.length := hM L.length L y rfl (hSK hy)
  calc ‖y - y₀‖ ^ L.length * ‖pderivList L g y‖
      ≤ diamK ^ L.length * M L.length :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (norm_nonneg _) (pow_nonneg hdiam0 _)
    _ ≤ B L.length :=
        Finset.single_le_sum (fun i _ => mul_nonneg (pow_nonneg hdiam0 i) (hM0 i))
          (Finset.mem_range.mpr (Nat.lt_succ_self _))

/-! Differential algebra bounds for uVec and wInv -/

lemma pderiv_gradSq {n : ℕ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : Fin n) (y : Space n) :
    pderiv k (gradSq ψ) y = 2 * ∑ m : Fin n, pderiv m ψ y * pderiv k (pderiv m ψ) y := by
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z => (pderiv m ψ z) ^ 2)
        ((2 * pderiv m ψ y) • fderiv ℝ (pderiv m ψ) y) y := fun m _ => by
    have h1 := ((contDiff_pderiv m hψ).differentiable (by simp) y).hasFDerivAt
    have hmul := h1.mul h1
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [Pi.mul_apply, sq])).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hsum : HasFDerivAt (gradSq ψ)
      (∑ m : Fin n, (2 * pderiv m ψ y) • fderiv ℝ (pderiv m ψ) y) y :=
    HasFDerivAt.fun_sum hterm
  simp only [pderiv]
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [pderiv]; ring

lemma pderiv_uVec_eq {n : ℕ} {ψ φ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h2 : ∀ j k z, pderiv k (pderiv j ψ) z = pderiv k (pderiv j φ) z)
    {y : Space n} (hy : gradSq ψ y ≠ 0) (j k : Fin n) :
    pderiv k (uVec ψ j) y =
      wInv ψ y * Complex.ofReal (pderiv k (pderiv j φ) y) -
      2 * uVec ψ j y * ∑ m : Fin n, uVec ψ m y * Complex.ofReal (pderiv k (pderiv m φ) y) := by
  have hnum : HasFDerivAt (pderiv j ψ) (fderiv ℝ (pderiv j ψ) y) y :=
    ((contDiff_pderiv j hψ).differentiable (by simp) y).hasFDerivAt
  have hden : HasFDerivAt (gradSq ψ) (fderiv ℝ (gradSq ψ) y) y :=
    ((contDiff_gradSq hψ).differentiable (by simp) y).hasFDerivAt
  have hinv : HasFDerivAt (fun z => (gradSq ψ z)⁻¹)
      (-((gradSq ψ y) ^ 2)⁻¹ • fderiv ℝ (gradSq ψ) y) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y hden
  have hmul := hnum.mul hinv
  have hdiv := hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
  have hc0 := Complex.ofRealCLM.hasFDerivAt.comp y hdiv
  have hc : HasFDerivAt (uVec ψ j) _ y := hc0
  change fderiv ℝ (uVec ψ j) y (EuclideanSpace.single k (1 : ℝ)) = _
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul', Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hG' : fderiv ℝ (gradSq ψ) y (EuclideanSpace.single k (1 : ℝ)) =
      2 * ∑ m : Fin n, pderiv m ψ y * pderiv k (pderiv m φ) y := by
    have := pderiv_gradSq hψ k y
    change fderiv ℝ (gradSq ψ) y (EuclideanSpace.single k (1 : ℝ)) = _ at this
    rw [this]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [h2 m k y]
  have hpj' : fderiv ℝ (pderiv j ψ) y (EuclideanSpace.single k (1 : ℝ)) = pderiv k (pderiv j φ) y :=
    h2 j k y
  rw [hG', hpj']
  simp only [uVec, wInv]
  have hyC : (gradSq ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hsum_eq :
      2 * ((pderiv j ψ y / gradSq ψ y : ℝ) : ℂ) *
        ∑ m : Fin n, ((pderiv m ψ y / gradSq ψ y : ℝ) : ℂ) * Complex.ofReal (pderiv k (pderiv m φ) y) =
      ((pderiv j ψ y : ℝ) : ℂ) *
        ((2 * ∑ m : Fin n, pderiv m ψ y * pderiv k (pderiv m φ) y : ℝ) : ℂ) / (gradSq ψ y : ℂ) ^ 2 := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp [hyC]
  rw [hsum_eq]
  push_cast
  field_simp [hyC]
  ring

lemma pderiv_wInv_eq {n : ℕ} {ψ φ : Space n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h2 : ∀ j k z, pderiv k (pderiv j ψ) z = pderiv k (pderiv j φ) z)
    {y : Space n} (hy : gradSq ψ y ≠ 0) (k : Fin n) :
    pderiv k (wInv ψ) y =
      -(2 : ℂ) * wInv ψ y * ∑ m : Fin n, uVec ψ m y * Complex.ofReal (pderiv k (pderiv m φ) y) := by
  have hden : HasFDerivAt (gradSq ψ) (fderiv ℝ (gradSq ψ) y) y :=
    ((contDiff_gradSq hψ).differentiable (by simp) y).hasFDerivAt
  have hinv := (hasDerivAt_inv hy).comp_hasFDerivAt y hden
  have hc : HasFDerivAt (wInv ψ) _ y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hinv
  change fderiv ℝ (wInv ψ) y (EuclideanSpace.single k (1 : ℝ)) = _
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  have hG' : fderiv ℝ (gradSq ψ) y (EuclideanSpace.single k (1 : ℝ)) =
      2 * ∑ m : Fin n, pderiv m ψ y * pderiv k (pderiv m φ) y := by
    have := pderiv_gradSq hψ k y
    change fderiv ℝ (gradSq ψ) y (EuclideanSpace.single k (1 : ℝ)) = _ at this
    rw [this]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [h2 m k y]
  rw [hG']
  simp only [uVec, wInv]
  have hyC : (gradSq ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp [hyC]

noncomputable def BuBwRec (n : ℕ) (c₁ : ℝ) (Bφ : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (c₁⁻¹, c₁⁻¹ ^ 2)
  | k + 1 =>
    let (bu, bw) := BuBwRec n c₁ Bφ k
    (max bu (2 ^ k * bw * Bφ k + 2 * (n : ℝ) * (2 ^ k * bu * (2 ^ k * bu * Bφ k))),
     max bw (2 * (n : ℝ) * (2 ^ k * bw * (2 ^ k * bu * Bφ k))))

noncomputable def BuFn (n : ℕ) (c₁ : ℝ) (Bφ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (BuBwRec n c₁ Bφ k).1

noncomputable def BwFn (n : ℕ) (c₁ : ℝ) (Bφ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (BuBwRec n c₁ Bφ k).2

lemma BuBw_nonneg_mono (n : ℕ) {c₁ : ℝ} (hc₁ : 0 < c₁) {Bφ : ℕ → ℝ} (hBφ0 : ∀ k, 0 ≤ Bφ k) :
    (∀ k, 0 ≤ BuFn n c₁ Bφ k) ∧ Monotone (BuFn n c₁ Bφ) ∧
    (∀ k, 0 ≤ BwFn n c₁ Bφ k) ∧ Monotone (BwFn n c₁ Bφ) := by
  have hstep : ∀ k, BuFn n c₁ Bφ k ≤ BuFn n c₁ Bφ (k + 1) ∧
      BwFn n c₁ Bφ k ≤ BwFn n c₁ Bφ (k + 1) := fun k => by
    simp only [BuFn, BwFn, BuBwRec]
    exact ⟨le_max_left _ _, le_max_left _ _⟩
  have hmu : Monotone (BuFn n c₁ Bφ) := monotone_nat_of_le_succ fun k => (hstep k).1
  have hmw : Monotone (BwFn n c₁ Bφ) := monotone_nat_of_le_succ fun k => (hstep k).2
  refine ⟨fun k => le_trans (by simp [BuFn, BuBwRec]; positivity) (hmu (Nat.zero_le k)), hmu,
    fun k => le_trans (by simp [BwFn, BuBwRec]; positivity) (hmw (Nat.zero_le k)), hmw⟩

lemma hasSymBoundUpTo_uVec_wInv {n : ℕ} (N : ℕ) {φ ψ : Space n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (h2 : ∀ j k z, pderiv k (pderiv j ψ) z = pderiv k (pderiv j φ) z)
    {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    (hUG : ∀ y ∈ U, gradSq ψ y ≠ 0)
    {y₀ : Space n} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hgrad : ∀ y ∈ S, c₁ * ‖y - y₀‖ ≤ ‖fderiv ℝ ψ y‖)
    {Bφ : ℕ → ℝ} (hBφ0 : ∀ k, 0 ≤ Bφ k) (hBφm : Monotone Bφ)
    (hH2 : ∀ j k : Fin n, HasSymBoundUpTo N U S y₀ (fun y => Complex.ofReal (pderiv k (pderiv j φ) y)) 0 Bφ) :
    (∀ j : Fin n, HasSymBoundUpTo N U S y₀ (uVec ψ j) 1 (BuFn n c₁ Bφ)) ∧
    HasSymBoundUpTo N U S y₀ (wInv ψ) 2 (BwFn n c₁ Bφ) := by
  obtain ⟨hBu0, hBum, hBw0, hBwm⟩ := BuBw_nonneg_mono n hc₁ hBφ0
  have hu_cd : ∀ j : Fin n, ∀ y ∈ U, ContDiffAt ℝ ∞ (uVec ψ j) y := fun j y hy =>
    contDiffAt_uVec hψ (hUG y hy) j
  have hw_cd : ∀ y ∈ U, ContDiffAt ℝ ∞ (wInv ψ) y := fun y hy =>
    contDiffAt_wInv hψ (hUG y hy)
  have hbase_u : ∀ (j : Fin n) (y : Space n), y ∈ S → ‖y - y₀‖ ^ 1 * ‖uVec ψ j y‖ ≤ BuFn n c₁ Bφ 0 := by
    intro j y hy
    have hG_pos : 0 < gradSq ψ y := by
      have hne := hUG y (hSU hy)
      have hnn : 0 ≤ gradSq ψ y := Finset.sum_nonneg fun m _ => sq_nonneg _
      exact lt_of_le_of_ne hnn hne.symm
    have hsqrt_G : √(gradSq ψ y) = ‖fderiv ℝ ψ y‖ := by
      rw [← norm_fderiv_sq_eq_gradSq, Real.sqrt_sq (norm_nonneg _)]
    have hpj : |pderiv j ψ y| ≤ √(gradSq ψ y) := by
      have hsq : (pderiv j ψ y) ^ 2 ≤ gradSq ψ y :=
        Finset.single_le_sum (fun m _ => sq_nonneg (pderiv m ψ y)) (Finset.mem_univ j)
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hgrad_y := hgrad y hy
    simp only [BuFn, BuBwRec, pow_one, uVec, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hG_pos]
    have hG_eq : gradSq ψ y = √(gradSq ψ y) * √(gradSq ψ y) := (Real.mul_self_sqrt hG_pos.le).symm
    have hsqrt_pos : 0 < √(gradSq ψ y) := Real.sqrt_pos.mpr hG_pos
    calc ‖y - y₀‖ * (|pderiv j ψ y| / gradSq ψ y)
        ≤ ‖y - y₀‖ * (√(gradSq ψ y) / (√(gradSq ψ y) * √(gradSq ψ y))) := by
          rw [← hG_eq]; gcongr
      _ = ‖y - y₀‖ / ‖fderiv ℝ ψ y‖ := by
          rw [div_mul_cancel_left₀ hsqrt_pos.ne', hsqrt_G, div_eq_mul_inv]
      _ ≤ c₁⁻¹ := by
          have hf_pos : 0 < ‖fderiv ℝ ψ y‖ := hsqrt_G ▸ hsqrt_pos
          rw [div_le_iff₀ hf_pos]
          calc ‖y - y₀‖ = c₁⁻¹ * (c₁ * ‖y - y₀‖) := by field_simp
            _ ≤ c₁⁻¹ * ‖fderiv ℝ ψ y‖ := mul_le_mul_of_nonneg_left hgrad_y (by positivity)
  have hbase_w : ∀ y : Space n, y ∈ S → ‖y - y₀‖ ^ 2 * ‖wInv ψ y‖ ≤ BwFn n c₁ Bφ 0 := by
    intro y hy
    have hG_pos : 0 < gradSq ψ y := by
      have hne := hUG y (hSU hy)
      have hnn : 0 ≤ gradSq ψ y := Finset.sum_nonneg fun m _ => sq_nonneg _
      exact lt_of_le_of_ne hnn hne.symm
    have hgrad_y := hgrad y hy
    have hsq : c₁ ^ 2 * ‖y - y₀‖ ^ 2 ≤ gradSq ψ y := by
      rw [← norm_fderiv_sq_eq_gradSq]
      have : (c₁ * ‖y - y₀‖) ^ 2 ≤ ‖fderiv ℝ ψ y‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc₁.le (norm_nonneg _)) hgrad_y 2
      linarith [mul_pow c₁ ‖y - y₀‖ 2]
    simp only [BwFn, BuBwRec, wInv, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hG_pos]
    rw [← div_eq_mul_inv, div_le_iff₀ hG_pos]
    calc ‖y - y₀‖ ^ 2 = c₁⁻¹ ^ 2 * (c₁ ^ 2 * ‖y - y₀‖ ^ 2) := by field_simp
      _ ≤ c₁⁻¹ ^ 2 * gradSq ψ y := mul_le_mul_of_nonneg_left hsq (by positivity)
  induction N with
  | zero =>
    refine ⟨fun j => ⟨hu_cd j, hBu0, hBum, fun L y hL hy => ?_⟩,
      ⟨hw_cd, hBw0, hBwm, fun L y hL hy => ?_⟩⟩
    · cases L with
      | nil => simpa [pderivList] using hbase_u j y hy
      | cons _ _ => simp at hL
    · cases L with
      | nil => simpa [pderivList] using hbase_w y hy
      | cons _ _ => simp at hL
  | succ N ih =>
    have hH2N : ∀ j k : Fin n, HasSymBoundUpTo N U S y₀ (fun y => Complex.ofReal (pderiv k (pderiv j φ) y)) 0 Bφ :=
      fun j k => hasSymBoundUpTo_mono_N (Nat.le_succ N) (hH2 j k)
    obtain ⟨ih_u, ih_w⟩ := ih hH2N
    have hsum_bound : ∀ k : Fin n,
        HasSymBoundUpTo N U S y₀
          (fun y => ∑ m : Fin n, uVec ψ m y * Complex.ofReal (pderiv k (pderiv m φ) y))
          1 (fun t => (n : ℝ) * (2 ^ t * BuFn n c₁ Bφ t * Bφ t)) := by
      intro k
      have hterm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
          HasSymBoundUpTo N U S y₀ (fun y => uVec ψ m y * Complex.ofReal (pderiv k (pderiv m φ) y))
            1 (fun t => 2 ^ t * BuFn n c₁ Bφ t * Bφ t) := fun m _ => by
        simpa using hasSymBoundUpTo_mul N hU hSU (ih_u m) (hH2N m k)
      have hB0' : ∀ t, 0 ≤ 2 ^ t * BuFn n c₁ Bφ t * Bφ t := fun t => by
        have := hBu0 t; have := hBφ0 t; positivity
      have hBm' : Monotone (fun t => 2 ^ t * BuFn n c₁ Bφ t * Bφ t) := fun a b hab => by
        have h1 := hBum hab; have h2 := hBφm hab
        have h10 := hBu0 a; have h20 := hBφ0 a
        have hp : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
        exact mul_le_mul (mul_le_mul hp h1 h10 (by positivity)) h2 h20
          (mul_nonneg (by positivity) (h10.trans h1))
      simpa [Finset.card_univ, Fintype.card_fin] using
        hasSymBoundUpTo_finset_sum Finset.univ hU hSU hB0' hBm' hterm
    refine ⟨fun j => ⟨hu_cd j, hBu0, hBum, fun L y hL hy => ?_⟩,
      ⟨hw_cd, hBw0, hBwm, fun L y hL hy => ?_⟩⟩
    · cases L with
      | nil => simpa [pderivList] using hbase_u j y hy
      | cons k L' =>
        have hL' : L'.length ≤ N := Nat.le_of_succ_le_succ (by simpa using hL)
        have heq : ∀ z ∈ U, pderiv k (uVec ψ j) z =
            wInv ψ z * Complex.ofReal (pderiv k (pderiv j φ) z) -
            (2 : ℂ) * (uVec ψ j z * ∑ m : Fin n, uVec ψ m z * Complex.ofReal (pderiv k (pderiv m φ) z)) := by
          intro z hz
          rw [pderiv_uVec_eq hψ h2 (hUG z hz) j k]
          ring
        have h1 : HasSymBoundUpTo N U S y₀ (fun z => wInv ψ z * Complex.ofReal (pderiv k (pderiv j φ) z))
            2 (fun t => 2 ^ t * BwFn n c₁ Bφ t * Bφ t) := by
          simpa using hasSymBoundUpTo_mul N hU hSU ih_w (hH2N j k)
        have h2a := hasSymBoundUpTo_mul N hU hSU (ih_u j) (hsum_bound k)
        have h2b := hasSymBoundUpTo_const_mul hU hSU (2 : ℂ) h2a
        have hsub := hasSymBoundUpTo_sub hU hSU h1 h2b
        have hcongr := hasSymBoundUpTo_congr hU hSU (fun z hz => (heq z hz).symm) hsub
        have hb := hcongr.2.2.2 L' y hL' hy
        simp only [pderivList, List.length_cons]
        have hexp : 1 + (L'.length + 1) = 2 + L'.length := by omega
        rw [hexp]
        calc ‖y - y₀‖ ^ (2 + L'.length) * ‖pderivList L' (pderiv k (uVec ψ j)) y‖
            ≤ 2 ^ L'.length * BwFn n c₁ Bφ L'.length * Bφ L'.length +
                ‖(2 : ℂ)‖ * (2 ^ L'.length * BuFn n c₁ Bφ L'.length *
                  ((n : ℝ) * (2 ^ L'.length * BuFn n c₁ Bφ L'.length * Bφ L'.length))) := hb
          _ = 2 ^ L'.length * BwFn n c₁ Bφ L'.length * Bφ L'.length +
                2 * (n : ℝ) * (2 ^ L'.length * BuFn n c₁ Bφ L'.length *
                  (2 ^ L'.length * BuFn n c₁ Bφ L'.length * Bφ L'.length)) := by
              simp; ring
          _ ≤ BuFn n c₁ Bφ (L'.length + 1) := by
              simp only [BuFn, BwFn, BuBwRec]
              exact le_max_right _ _
    · cases L with
      | nil => simpa [pderivList] using hbase_w y hy
      | cons k L' =>
        have hL' : L'.length ≤ N := Nat.le_of_succ_le_succ (by simpa using hL)
        have heq : ∀ z ∈ U, pderiv k (wInv ψ) z =
            (-(2 : ℂ)) * (wInv ψ z * ∑ m : Fin n, uVec ψ m z * Complex.ofReal (pderiv k (pderiv m φ) z)) := by
          intro z hz
          rw [pderiv_wInv_eq hψ h2 (hUG z hz) k]
          ring
        have h2a := hasSymBoundUpTo_mul N hU hSU ih_w (hsum_bound k)
        have h2b := hasSymBoundUpTo_const_mul hU hSU (-(2 : ℂ)) h2a
        have hcongr := hasSymBoundUpTo_congr hU hSU (fun z hz => (heq z hz).symm) h2b
        have hb := hcongr.2.2.2 L' y hL' hy
        simp only [pderivList, List.length_cons]
        have hexp : 2 + (L'.length + 1) = 3 + L'.length := by omega
        rw [hexp]
        calc ‖y - y₀‖ ^ (3 + L'.length) * ‖pderivList L' (pderiv k (wInv ψ)) y‖
            ≤ ‖-(2 : ℂ)‖ * (2 ^ L'.length * BwFn n c₁ Bφ L'.length *
                ((n : ℝ) * (2 ^ L'.length * BuFn n c₁ Bφ L'.length * Bφ L'.length))) := hb
          _ = 2 * (n : ℝ) * (2 ^ L'.length * BwFn n c₁ Bφ L'.length *
                (2 ^ L'.length * BuFn n c₁ Bφ L'.length * Bφ L'.length)) := by
              simp; ring
          _ ≤ BwFn n c₁ Bφ (L'.length + 1) := by
              simp only [BuFn, BwFn, BuBwRec]
              exact le_max_right _ _

noncomputable def ibpBoundRec (n : ℕ) (Bu : ℕ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, B => B
  | m + 1, B => ibpBoundRec n Bu m (fun k => (n : ℝ) * (2 ^ (k + 1) * Bu (k + 1) * B (k + 1)))

lemma hasSymBoundUpTo_iter_ibpStep {n : ℕ} (m : ℕ) {ψ : Space n → ℝ}
    {U S : Set (Space n)} (hU : IsOpen U) (hSU : S ⊆ U)
    {y₀ : Space n} {Bu : ℕ → ℝ}
    (hBu : ∀ j : Fin n, HasSymBoundUpTo m U S y₀ (uVec ψ j) 1 Bu)
    {h : Space n → ℂ} {w : ℕ} {B : ℕ → ℝ}
    (hh : HasSymBoundUpTo m U S y₀ h w B) :
    HasSymBoundUpTo 0 U S y₀ ((ibpStep ψ)^[m] h) (w + 2 * m) (ibpBoundRec n Bu m B) := by
  induction m generalizing h w B with
  | zero => simpa [ibpBoundRec] using hh
  | succ m ih =>
    have hstep : HasSymBoundUpTo m U S y₀ (ibpStep ψ h) (w + 2)
        (fun k => (n : ℝ) * (2 ^ (k + 1) * Bu (k + 1) * B (k + 1))) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasSymBoundUpTo m U S y₀ (pderiv j (fun z => uVec ψ j z * h z)) (w + 2)
            (fun k => 2 ^ (k + 1) * Bu (k + 1) * B (k + 1)) := fun j _ => by
        have hmul := hasSymBoundUpTo_mul (m + 1) hU hSU (hBu j) hh
        have hp := hasSymBoundUpTo_pderiv j hmul
        have hw : 1 + w + 1 = w + 2 := by omega
        rwa [hw] at hp
      by_cases hn : 0 < n
      · have hBu_m := (hBu ⟨0, hn⟩).2.2.1
        have hBu_0 := (hBu ⟨0, hn⟩).2.1
        have hB0' : ∀ k, 0 ≤ 2 ^ (k + 1) * Bu (k + 1) * B (k + 1) := fun k => by
          have := hBu_0 (k + 1); have := hh.2.1 (k + 1); positivity
        have hBm' : Monotone (fun k => 2 ^ (k + 1) * Bu (k + 1) * B (k + 1)) := fun a b hab => by
          have h1 := hBu_m (Nat.add_le_add_right hab 1)
          have h2 := hh.2.2.1 (Nat.add_le_add_right hab 1)
          have h10 := hBu_0 (a + 1)
          have h20 := hh.2.1 (a + 1)
          have hp : (2 : ℝ) ^ (a + 1) ≤ 2 ^ (b + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hab 1)
          exact mul_le_mul (mul_le_mul hp h1 h10 (by positivity)) h2 h20
            (mul_nonneg (by positivity) (h10.trans h1))
        have hsum : HasSymBoundUpTo m U S y₀ (ibpStep ψ h) (w + 2)
            (fun k => ((Finset.univ : Finset (Fin n)).card : ℝ) * (2 ^ (k + 1) * Bu (k + 1) * B (k + 1))) :=
          hasSymBoundUpTo_finset_sum Finset.univ hU hSU hB0' hBm' hterm
        simpa only [Finset.card_univ, Fintype.card_fin] using hsum
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        refine ⟨fun y _ => by
            have : ibpStep ψ h = fun _ => 0 := by ext z; simp [ibpStep]
            rw [this]; exact contDiffAt_const,
          fun k => by simp, fun a b _ => by simp, fun L y _ hy => ?_⟩
        have hzero : pderivList L (ibpStep ψ h) y = 0 := by
          have hEq : ∀ z ∈ U, ibpStep ψ h z = 0 := fun z _ => by simp [ibpStep]
          rw [pderivList_congr_on_open hU L hEq y (hSU hy)]
          cases L with
          | nil => rfl
          | cons j _ => exact Fin.elim0 j
        simp [hzero]
    have hBu_m : ∀ j : Fin n, HasSymBoundUpTo m U S y₀ (uVec ψ j) 1 Bu := fun j =>
      hasSymBoundUpTo_mono_N (Nat.le_succ m) (hBu j)
    have hres := ih hBu_m hstep
    rw [Function.iterate_succ_apply, ibpBoundRec]
    have hexp : w + 2 + 2 * m = w + 2 * (m + 1) := by omega
    rwa [hexp] at hres

/-! Product smooth cutoff χ and its symbol bound -/

noncomputable def bump1d : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def derivIter : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | k + 1, g => derivIter k (deriv g)

lemma contDiff_deriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  ContDiff.iterate_deriv 1 hg

lemma contDiff_derivIter (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (derivIter k g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih => exact ih (contDiff_deriv_infty hg)

lemma hasCompactSupport_derivIter (k : ℕ) {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (derivIter k g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih =>
    refine ih (HasCompactSupport.of_support_subset_isCompact hg.isCompact ?_)
    intro t ht
    by_contra hnot
    have hloc : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have h0 : deriv g t = 0 := by rw [hloc.deriv_eq]; simp
    exact ht h0

lemma pderiv_lift1d {n : ℕ} (i j : Fin n) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (y₀ : Space n) {ρ : ℝ} (hρ : 0 < ρ) :
    pderiv i (fun y : Space n => Complex.ofReal (g ((y j - y₀ j) / ρ))) =
      if i = j then fun y => Complex.ofReal ρ⁻¹ * Complex.ofReal (deriv g ((y j - y₀ j) / ρ))
      else fun _ => 0 := by
  ext y
  have hproj : HasFDerivAt (fun z : Space n => (z j - y₀ j) / ρ)
      ((ρ⁻¹ : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h1 : HasFDerivAt (fun z : Space n => z j) (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Space n => z j - y₀ j) (EuclideanSpace.proj (𝕜 := ℝ) j) y := by
      simpa using h1.sub_const (y₀ j)
    simpa [div_eq_inv_mul] using h2.const_mul ρ⁻¹
  have hg' : HasDerivAt g (deriv g ((y j - y₀ j) / ρ)) ((y j - y₀ j) / ρ) :=
    (hg.differentiable (by simp) _).hasDerivAt
  have hcomp := hg'.comp_hasFDerivAt y hproj
  have hc : HasFDerivAt (fun z : Space n => Complex.ofReal (g ((z j - y₀ j) / ρ))) _ y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hcomp
  simp only [pderiv]
  rw [hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul]
  have hsing : (EuclideanSpace.single i (1 : ℝ)).ofLp j = if j = i then 1 else 0 := by
    simp [EuclideanSpace.single]
  rw [hsing]
  split_ifs with hij hji hji
  · subst hij; simp [mul_comm]
  · exact absurd hij.symm hji
  · exact absurd hji.symm hij
  · simp

lemma exists_bound_bump1d :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ Monotone M ∧
      ∀ (k : ℕ) (t : ℝ), |derivIter k bump1d t| ≤ M k := by
  have hraw : ∀ k : ℕ, ∃ m : ℝ, 0 ≤ m ∧ ∀ t : ℝ, |derivIter k bump1d t| ≤ m := by
    intro k
    have hcd := contDiff_derivIter k bump1d.contDiff
    have hsupp := hasCompactSupport_derivIter k bump1d.hasCompactSupport
    obtain ⟨m, hm⟩ := hcd.continuous.bounded_above_of_compact_support hsupp
    exact ⟨max m 0, le_max_right _ _, fun t =>
      le_trans (by simpa [Real.norm_eq_abs] using hm t) (le_max_left m 0)⟩
  choose m hm0 hm using hraw
  let M : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), m i
  refine ⟨M, fun k => Finset.sum_nonneg fun i _ => hm0 i,
    fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hab 1)) (fun i _ _ => hm0 i),
    fun k t => (hm k t).trans (Finset.single_le_sum (fun i _ => hm0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩

lemma pderivList_const_zero {n : ℕ} (L : List (Fin n)) (y : Space n) :
    pderivList L (fun _ : Space n => (0 : ℂ)) y = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have : pderiv a (fun _ : Space n => (0 : ℂ)) = fun _ => 0 := by ext w; simp [pderiv]
    simp only [pderivList, this]; exact ih

lemma pderivList_const_one_cons {n : ℕ} (j : Fin n) (L : List (Fin n)) (y : Space n) :
    pderivList (j :: L) (fun _ : Space n => (1 : ℂ)) y = 0 := by
  have hp : pderiv j (fun _ : Space n => (1 : ℂ)) = fun _ => 0 := by ext w; simp [pderiv]
  simp only [pderivList, hp]
  exact pderivList_const_zero L y

lemma norm_pderivList_lift1d {n : ℕ} (L : List (Fin n)) (j : Fin n) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (y₀ : Space n) {ρ : ℝ} (hρ : 0 < ρ)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |derivIter L.length g t| ≤ M) (y : Space n) :
    ‖pderivList L (fun z : Space n => Complex.ofReal (g ((z j - y₀ j) / ρ))) y‖ ≤ ρ⁻¹ ^ L.length * M := by
  induction L generalizing g with
  | nil =>
    simp only [pderivList, List.length_nil, pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hM _
  | cons i L ih =>
    simp only [pderivList, List.length_cons]
    rw [pderiv_lift1d i j hg y₀ hρ]
    split_ifs with hij
    · have hcd : ContDiff ℝ ∞ (fun z : Space n => Complex.ofReal (deriv g ((z j - y₀ j) / ρ))) := by
        have hlin : ContDiff ℝ ∞ (fun z : Space n => (z j - y₀ j) / ρ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).div_const ρ
        exact Complex.ofRealCLM.contDiff.comp ((contDiff_deriv_infty hg).comp hlin)
      rw [pderivList_const_mul L (Complex.ofReal ρ⁻¹) hcd, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      have h1 := ih (contDiff_deriv_infty hg) (by simpa [derivIter] using hM)
      rw [pow_succ']
      calc ρ⁻¹ * ‖pderivList L (fun z => Complex.ofReal (deriv g ((z j - y₀ j) / ρ))) y‖
          ≤ ρ⁻¹ * (ρ⁻¹ ^ L.length * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ρ⁻¹ * ρ⁻¹ ^ L.length * M := by ring
    · rw [pderivList_const_zero L y, norm_zero]
      positivity

noncomputable def prodBump {n : ℕ} (y₀ : Space n) (ρ : ℝ) (y : Space n) : ℂ :=
  ∏ j : Fin n, Complex.ofReal (bump1d ((y j - y₀ j) / ρ))

lemma contDiff_prodBump {n : ℕ} (y₀ : Space n) (ρ : ℝ) :
    ContDiff ℝ ∞ (prodBump y₀ ρ) := by
  unfold prodBump
  refine contDiff_prod fun j _ => ?_
  have hlin : ContDiff ℝ ∞ (fun z : Space n => (z j - y₀ j) / ρ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).div_const ρ
  exact Complex.ofRealCLM.contDiff.comp (bump1d.contDiff.comp hlin)

lemma exists_symBound_one_sub_prodBump (n : ℕ) (hn : 0 < n) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ Monotone B ∧
      ∀ (N : ℕ) (U S : Set (Space n)) (y₀ : Space n) {ρ : ℝ}, 0 < ρ →
        HasSymBoundUpTo N U S y₀ (fun y => 1 - prodBump y₀ ρ y) 0 B := by
  obtain ⟨M, hM0, hMm, hM⟩ := exists_bound_bump1d
  have hprod : ∀ (s : Finset (Fin n)) (y₀ : Space n) {ρ : ℝ}, 0 < ρ →
      ∀ (L : List (Fin n)) (y : Space n),
        ‖pderivList L (fun z => ∏ j ∈ s, Complex.ofReal (bump1d ((z j - y₀ j) / ρ))) y‖ ≤
          ((2 : ℝ) ^ L.length) ^ s.card * (M L.length) ^ s.card * ρ⁻¹ ^ L.length := by
    intro s y₀ ρ hρ
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro L y
      cases L with
      | nil => simp [pderivList]
      | cons j L' =>
        simp only [Finset.prod_empty, pderivList_const_one_cons, norm_zero]
        have := hM0 (j :: L').length
        positivity
    | insert a s ha ih =>
      intro L y
      have hfun : (fun z : Space n => ∏ j ∈ insert a s, Complex.ofReal (bump1d ((z j - y₀ j) / ρ))) =
          fun z => Complex.ofReal (bump1d ((z a - y₀ a) / ρ)) *
            ∏ j ∈ s, Complex.ofReal (bump1d ((z j - y₀ j) / ρ)) := by
        ext z; exact Finset.prod_insert ha
      rw [hfun, Finset.card_insert_of_notMem ha]
      have hcd1 : ContDiff ℝ ∞ (fun z : Space n => Complex.ofReal (bump1d ((z a - y₀ a) / ρ))) := by
        have hlin : ContDiff ℝ ∞ (fun z : Space n => (z a - y₀ a) / ρ) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.sub contDiff_const).div_const ρ
        exact Complex.ofRealCLM.contDiff.comp (bump1d.contDiff.comp hlin)
      have hcd2 : ContDiff ℝ ∞ (fun z : Space n => ∏ j ∈ s, Complex.ofReal (bump1d ((z j - y₀ j) / ρ))) :=
        contDiff_prod fun j _ => by
          have hlin : ContDiff ℝ ∞ (fun z : Space n => (z j - y₀ j) / ρ) :=
            ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const).div_const ρ
          exact Complex.ofRealCLM.contDiff.comp (bump1d.contDiff.comp hlin)
      have hmul_scaled : ∀ (L0 : List (Fin n)) (g₁ g₂ : Space n → ℂ)
          (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
          (C₁ C₂ : ℕ → ℝ) (hC₁0 : ∀ k, 0 ≤ C₁ k) (hC₁m : Monotone C₁)
          (hC₂0 : ∀ k, 0 ≤ C₂ k) (hC₂m : Monotone C₂)
          (hb₁ : ∀ L' : List (Fin n), L'.length ≤ L0.length → ∀ z,
            ‖pderivList L' g₁ z‖ ≤ C₁ L'.length * ρ⁻¹ ^ L'.length)
          (hb₂ : ∀ L' : List (Fin n), L'.length ≤ L0.length → ∀ z,
            ‖pderivList L' g₂ z‖ ≤ C₂ L'.length * ρ⁻¹ ^ L'.length)
          (z : Space n),
          ‖pderivList L0 (fun w => g₁ w * g₂ w) z‖ ≤
            2 ^ L0.length * C₁ L0.length * C₂ L0.length * ρ⁻¹ ^ L0.length := by
        intro L0
        induction L0 with
        | nil =>
          intro g₁ g₂ _ _ C₁ C₂ hC₁0 _ _ _ hb₁ hb₂ z
          simp only [pderivList, List.length_nil, pow_zero, one_mul, mul_one, norm_mul]
          have h1 := hb₁ [] le_rfl z
          have h2 := hb₂ [] le_rfl z
          simp only [pderivList, List.length_nil, pow_zero, mul_one] at h1 h2
          exact mul_le_mul h1 h2 (norm_nonneg _) (hC₁0 0)
        | cons i L0 ihL =>
          intro g₁ g₂ hg₁ hg₂ C₁ C₂ hC₁0 hC₁m hC₂0 hC₂m hb₁ hb₂ z
          simp only [pderivList, List.length_cons]
          rw [pderiv_mul i (hg₁.differentiable (by simp)) (hg₂.differentiable (by simp)),
            pderivList_add L0 ((contDiff_pderiv i hg₁).mul hg₂) (hg₁.mul (contDiff_pderiv i hg₂))]
          have h1 := ihL (pderiv i g₁) g₂ (contDiff_pderiv i hg₁) hg₂
            (fun k => ρ⁻¹ * C₁ (k + 1)) C₂
            (fun k => mul_nonneg (by positivity) (hC₁0 (k + 1)))
            (fun a b hab => mul_le_mul_of_nonneg_left (hC₁m (Nat.add_le_add_right hab 1)) (by positivity))
            hC₂0 hC₂m
            (fun L' hL' w => by
              have := hb₁ (i :: L') (by simp only [List.length_cons]; omega) w
              simpa [pderivList, pow_succ', mul_assoc, mul_left_comm, mul_comm] using this)
            (fun L' hL' w => hb₂ L' (by simp only [List.length_cons]; omega) w) z
          have h2 := ihL g₁ (pderiv i g₂) hg₁ (contDiff_pderiv i hg₂)
            C₁ (fun k => ρ⁻¹ * C₂ (k + 1))
            hC₁0 hC₁m
            (fun k => mul_nonneg (by positivity) (hC₂0 (k + 1)))
            (fun a b hab => mul_le_mul_of_nonneg_left (hC₂m (Nat.add_le_add_right hab 1)) (by positivity))
            (fun L' hL' w => hb₁ L' (by simp only [List.length_cons]; omega) w)
            (fun L' hL' w => by
              have := hb₂ (i :: L') (by simp only [List.length_cons]; omega) w
              simpa [pderivList, pow_succ', mul_assoc, mul_left_comm, mul_comm] using this) z
          have hm1 : C₁ L0.length ≤ C₁ (L0.length + 1) := hC₁m (Nat.le_succ _)
          have hm2 : C₂ L0.length ≤ C₂ (L0.length + 1) := hC₂m (Nat.le_succ _)
          have hc1 := hC₁0 (L0.length + 1); have hc2 := hC₂0 (L0.length + 1)
          have hc1' := hC₁0 L0.length; have hc2' := hC₂0 L0.length
          have hρi : 0 ≤ ρ⁻¹ := by positivity
          calc ‖pderivList L0 (fun w => pderiv i g₁ w * g₂ w) z +
                  pderivList L0 (fun w => g₁ w * pderiv i g₂ w) z‖
              ≤ ‖pderivList L0 (fun w => pderiv i g₁ w * g₂ w) z‖ +
                  ‖pderivList L0 (fun w => g₁ w * pderiv i g₂ w) z‖ := norm_add_le _ _
            _ ≤ 2 ^ L0.length * (ρ⁻¹ * C₁ (L0.length + 1)) * C₂ L0.length * ρ⁻¹ ^ L0.length +
                  2 ^ L0.length * C₁ L0.length * (ρ⁻¹ * C₂ (L0.length + 1)) * ρ⁻¹ ^ L0.length :=
                add_le_add h1 h2
            _ ≤ 2 ^ L0.length * (ρ⁻¹ * C₁ (L0.length + 1)) * C₂ (L0.length + 1) * ρ⁻¹ ^ L0.length +
                  2 ^ L0.length * C₁ (L0.length + 1) * (ρ⁻¹ * C₂ (L0.length + 1)) * ρ⁻¹ ^ L0.length := by
                gcongr
            _ = 2 ^ (L0.length + 1) * C₁ (L0.length + 1) * C₂ (L0.length + 1) *
                  ρ⁻¹ ^ (L0.length + 1) := by ring
      have hres := hmul_scaled L _ _ hcd1 hcd2 M
        (fun k => ((2 : ℝ) ^ k) ^ s.card * (M k) ^ s.card)
        hM0 hMm
        (fun k => by have := hM0 k; positivity)
        (fun a b hab => by
          have h1 := hMm hab; have h10 := hM0 a
          have hp : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp _)
            (pow_le_pow_left₀ h10 h1 _) (pow_nonneg h10 _) (by positivity))
        (fun L' _ z => by
          rw [mul_comm]
          exact norm_pderivList_lift1d L' a bump1d.contDiff y₀ hρ (M L'.length) (hM0 _) (hM _) z)
        (fun L' _ z => ih L' z) y
      calc ‖pderivList L _ y‖
          ≤ 2 ^ L.length * M L.length * (((2 : ℝ) ^ L.length) ^ s.card * (M L.length) ^ s.card) *
              ρ⁻¹ ^ L.length := hres
        _ = ((2 : ℝ) ^ L.length) ^ (s.card + 1) * (M L.length) ^ (s.card + 1) * ρ⁻¹ ^ L.length := by
            rw [pow_succ, pow_succ]; ring
  let B : ℕ → ℝ := fun k => max 1 ((2 * √(n : ℝ)) ^ k * (((2 : ℝ) ^ k) ^ n * (M k) ^ n))
  have hsqrt_ge : 1 ≤ 2 * √(n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 ≤ √(n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    linarith
  have hBm : Monotone B := fun a b hab => by
    refine max_le_max_left 1 ?_
    have h1 := hMm hab; have h10 := hM0 a
    have hp1 : (2 * √(n : ℝ)) ^ a ≤ (2 * √(n : ℝ)) ^ b := pow_le_pow_right₀ hsqrt_ge hab
    have hp2 : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
    exact mul_le_mul hp1
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hp2 _)
        (pow_le_pow_left₀ h10 h1 _) (pow_nonneg h10 _) (by positivity))
      (by positivity) (by positivity)
  refine ⟨B, fun k => le_trans zero_le_one (le_max_left _ _), hBm,
    fun N U S y₀ ρ hρ => ⟨fun y _ => (contDiff_const.sub (contDiff_prodBump y₀ ρ)).contDiffAt,
      fun k => le_trans zero_le_one (le_max_left _ _), hBm,
      fun L y _ _ => ?_⟩⟩
  simp only [zero_add]
  cases L with
  | nil =>
    simp only [pderivList, List.length_nil, pow_zero, one_mul]
    have hpb : prodBump y₀ ρ y = Complex.ofReal (∏ j : Fin n, bump1d ((y j - y₀ j) / ρ)) := by
      simp [prodBump]
    rw [hpb, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ ∏ j : Fin n, bump1d ((y j - y₀ j) / ρ) :=
      Finset.prod_nonneg fun j _ => bump1d.nonneg
    have h1 : ∏ j : Fin n, bump1d ((y j - y₀ j) / ρ) ≤ 1 :=
      Finset.prod_le_one (fun j _ => bump1d.nonneg) (fun j _ => bump1d.le_one)
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_max_left 1 _)
  | cons j L' =>
    by_cases hbox : ∀ i : Fin n, |y i - y₀ i| ≤ 2 * ρ
    · have hnorm_le : ‖y - y₀‖ ≤ 2 * √(n : ℝ) * ρ := by
        have hsq : ‖y - y₀‖ ^ 2 ≤ (2 * √(n : ℝ) * ρ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hterm : ∀ i : Fin n, ((y - y₀) i) ^ 2 ≤ (2 * ρ) ^ 2 := fun i => by
            have := hbox i
            rw [PiLp.sub_apply]
            nlinarith [sq_abs (y i - y₀ i), abs_nonneg (y i - y₀ i)]
          calc ∑ i : Fin n, ((y - y₀) i) ^ 2
              ≤ ∑ _i : Fin n, (2 * ρ) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
            _ = (n : ℝ) * (2 * ρ) ^ 2 := by simp
            _ = (2 * √(n : ℝ) * ρ) ^ 2 := by
                simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
        have hb_nn : 0 ≤ 2 * √(n : ℝ) * ρ := by positivity
        nlinarith [norm_nonneg (y - y₀)]
      have hp_sub : pderivList (j :: L') (fun z => 1 - prodBump y₀ ρ z) y =
          - pderivList (j :: L') (prodBump y₀ ρ) y := by
        have hcd := contDiff_prodBump y₀ ρ
        have hEq : ∀ z ∈ (Set.univ : Set (Space n)),
            (1 : ℂ) - prodBump y₀ ρ z = 1 + (-(1 : ℂ)) * prodBump y₀ ρ z := fun z _ => by ring
        rw [pderivList_congr_on_open isOpen_univ (j :: L') hEq y trivial]
        rw [pderivList_add_on_open isOpen_univ (j :: L') (fun _ _ => contDiffAt_const)
          (fun _ _ => (contDiff_const.mul hcd).contDiffAt) y trivial]
        rw [pderivList_const_one_cons, zero_add, pderivList_const_mul_on_open isOpen_univ (j :: L') (-1)
          (fun _ _ => hcd.contDiffAt) y trivial]
        simp
      rw [hp_sub, norm_neg]
      have hpb := hprod Finset.univ y₀ hρ (j :: L') y
      simp only [Finset.card_univ, Fintype.card_fin] at hpb
      calc ‖y - y₀‖ ^ (j :: L').length * ‖pderivList (j :: L') (prodBump y₀ ρ) y‖
          ≤ (2 * √(n : ℝ) * ρ) ^ (j :: L').length *
              (((2 : ℝ) ^ (j :: L').length) ^ n * (M (j :: L').length) ^ n *
                ρ⁻¹ ^ (j :: L').length) := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le (j :: L').length
            exact mul_le_mul h1 hpb (norm_nonneg _) (by positivity)
        _ = (2 * √(n : ℝ)) ^ (j :: L').length *
              (((2 : ℝ) ^ (j :: L').length) ^ n * (M (j :: L').length) ^ n) *
              (ρ * ρ⁻¹) ^ (j :: L').length := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 * √(n : ℝ)) ^ (j :: L').length *
              (((2 : ℝ) ^ (j :: L').length) ^ n * (M (j :: L').length) ^ n) := by
            rw [mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
        _ ≤ B (j :: L').length := le_max_right _ _
    · push Not at hbox
      obtain ⟨i, hi⟩ := hbox
      set V : Set (Space n) := {z | 2 * ρ < |z i - y₀ i|}
      have hV_open : IsOpen V := isOpen_lt continuous_const
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs)
      have hyV : y ∈ V := hi
      have hEq : ∀ z ∈ V, (1 : ℂ) - prodBump y₀ ρ z = 1 := by
        intro z hz
        have hgt : 2 < |(z i - y₀ i) / ρ| := by
          rw [abs_div, abs_of_pos hρ, lt_div_iff₀ hρ]
          exact hz
        have hnot : (z i - y₀ i) / ρ ∉ Metric.ball (0 : ℝ) 2 := by
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
          exact hgt.le
        have hb0 : bump1d ((z i - y₀ i) / ρ) = 0 := by
          by_contra hne
          have hm : (z i - y₀ i) / ρ ∈ Function.support bump1d := hne
          rw [bump1d.support_eq] at hm
          exact hnot hm
        have hpb0 : prodBump y₀ ρ z = 0 := by
          unfold prodBump
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hb0])
        simp [hpb0]
      rw [pderivList_congr_on_open hV_open (j :: L') hEq y hyV, pderivList_const_one_cons,
        norm_zero, mul_zero]
      exact le_trans zero_le_one (le_max_left _ _)

/-! Local stationary phase bound on a compact set where ∇φ is expanding -/

lemma integral_inv_prod_shift (n : ℕ) (y₀ : Space n) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun y : Space n => (∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2))⁻¹) ∧
    ∫ y : Space n, (∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2))⁻¹ = (π / ρ) ^ n := by
  have h1d_int : ∀ j : Fin n, Integrable (fun t : ℝ => (ρ ^ 2 + (t - y₀ j) ^ 2)⁻¹) := fun j => by
    have hEq : (fun t : ℝ => (ρ ^ 2 + (t - y₀ j) ^ 2)⁻¹) =
        fun t => ρ⁻¹ ^ 2 * (1 + (ρ⁻¹ * (t - y₀ j)) ^ 2)⁻¹ := by
      ext t; field_simp
    rw [hEq]
    have h1 : Integrable (fun u : ℝ => (1 + (ρ⁻¹ * u) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hρ.ne')
    exact (h1.comp_sub_right (y₀ j)).const_mul _
  have h1d_val : ∀ j : Fin n, ∫ t : ℝ, (ρ ^ 2 + (t - y₀ j) ^ 2)⁻¹ = π / ρ := fun j => by
    rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => (ρ ^ 2 + u ^ 2)⁻¹) (y₀ j)]
    have hEq : (fun u : ℝ => (ρ ^ 2 + u ^ 2)⁻¹) = fun u => ρ⁻¹ ^ 2 * (1 + (ρ⁻¹ * u) ^ 2)⁻¹ := by
      ext u; field_simp
    rw [hEq, integral_const_mul, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) ρ⁻¹,
      integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hρ, smul_eq_mul]
    field_simp
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hfun : ∀ y : Space n, (∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2))⁻¹ =
      (fun x : Fin n → ℝ => ∏ j : Fin n, (ρ ^ 2 + (x j - y₀ j) ^ 2)⁻¹)
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm y) := by
    intro y; simp [Finset.prod_inv_distrib]
  constructor
  · have hcomp := hmp.integrable_comp_of_integrable (Integrable.fintype_prod h1d_int)
    simpa only [Function.comp_def, ← hfun] using hcomp
  · simp_rw [hfun]
    rw [hmp.integral_comp' (g := fun x : Fin n → ℝ => ∏ j : Fin n, (ρ ^ 2 + (x j - y₀ j) ^ 2)⁻¹),
      MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun j t => (ρ ^ 2 + (t - y₀ j) ^ 2)⁻¹)]
    simp [h1d_val, div_pow]

lemma volume_box_le (n : ℕ) (y₀ : Space n) {r : ℝ} (hr : 0 ≤ r) :
    let Q : Set (Space n) := {y | ∀ j : Fin n, |y j - y₀ j| ≤ r}
    MeasurableSet Q ∧ (volume Q).toReal = (2 * r) ^ n ∧ volume Q < ⊤ := by
  intro Q
  set I : Set (Fin n → ℝ) := Set.Icc (fun j => y₀ j - r) (fun j => y₀ j + r)
  have hQ_eq : Q = (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' I := by
    ext y
    simp only [Q, I, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have := (abs_le.mp (h j)).1; linarith
      · have := (abs_le.mp (h j)).2; linarith
    · rintro ⟨h1, h2⟩ j
      exact abs_le.mpr ⟨by linarith [h1 j], by linarith [h2 j]⟩
  have hmp := PiLp.volume_preserving_ofLp (Fin n)
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hQ_meas : MeasurableSet Q := by
    rw [hQ_eq]; exact hmp.measurable hI_meas
  have hvol : volume Q = volume I := by
    rw [hQ_eq]
    exact hmp.measure_preimage hI_meas.nullMeasurableSet
  have hle : (fun j : Fin n => y₀ j - r) ≤ (fun j : Fin n => y₀ j + r) := fun j => by linarith
  have htoReal : (volume Q).toReal = (2 * r) ^ n := by
    rw [hvol, Real.volume_Icc_pi_toReal hle]
    have hdiff : ∀ j : Fin n, (y₀ j + r) - (y₀ j - r) = 2 * r := fun j => by ring
    simp [hdiff]
  have hlt : volume Q < ⊤ := by
    rw [hvol, Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun j _ => ENNReal.ofReal_lt_top
  exact ⟨hQ_meas, htoReal, hlt⟩

lemma local_stationary_phase_bound {n : ℕ} (hn : 0 < n) {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ)
    {K : Set (Space n)} (hK : IsCompact K) (hKne : K.Nonempty) (hsubK : tsupport f ⊆ K)
    {c : ℝ} (hc : 0 < c)
    (hexp : ∀ y ∈ K, ∀ z ∈ K, c * ‖y - z‖ ≤ ‖fderiv ℝ φ y - fderiv ℝ φ z‖) :
    ∃ M : ℝ, 0 < M ∧ ∀ l : ℝ, ∀ x : Space n, ‖osc f φ l x‖ ≤ M / √((1 + |l|) ^ n) := by
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : Space n)
  set diamK := 2 * max R_K 0 + 1
  have hdiam0 : 0 ≤ diamK := by positivity
  have hdiam : ∀ y ∈ K, ∀ z ∈ K, ‖y - z‖ ≤ diamK := fun y hy z hz => by
    have hy' : ‖y‖ ≤ max R_K 0 := le_trans (by simpa [Metric.mem_closedBall] using hRK hy) (le_max_left _ _)
    have hz' : ‖z‖ ≤ max R_K 0 := le_trans (by simpa [Metric.mem_closedBall] using hRK hz) (le_max_left _ _)
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ ≤ max R_K 0 + max R_K 0 := add_le_add hy' hz'
      _ ≤ diamK := by linarith
  obtain ⟨Bf, hBf0, hBfm, hBf⟩ := exists_uniform_compact_symBound hK hdiam0 hdiam hf
  have hφ2_each : ∀ p : Fin n × Fin n,
      ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ Monotone B ∧
        ∀ (N : ℕ) (U S : Set (Space n)) (y₀ : Space n),
          S ⊆ K → y₀ ∈ K →
          HasSymBoundUpTo N U S y₀ (fun y => Complex.ofReal (pderiv p.2 (pderiv p.1 φ) y)) 0 B := fun p =>
    exists_uniform_compact_symBound hK hdiam0 hdiam
      (Complex.ofRealCLM.contDiff.comp (contDiff_pderiv p.2 (contDiff_pderiv p.1 hφ)))
  choose Bφ_each hBφ_each0 hBφ_eachm hBφ_each using hφ2_each
  let Bφ : ℕ → ℝ := fun k => ∑ p : Fin n × Fin n, Bφ_each p k
  have hBφ0 : ∀ k, 0 ≤ Bφ k := fun k => Finset.sum_nonneg fun p _ => hBφ_each0 p k
  have hBφm : Monotone Bφ := fun a b hab => Finset.sum_le_sum fun p _ => hBφ_eachm p hab
  have hBφ : ∀ (N : ℕ) (U S : Set (Space n)) (y₀ : Space n), S ⊆ K → y₀ ∈ K →
      ∀ j k : Fin n, HasSymBoundUpTo N U S y₀ (fun y => Complex.ofReal (pderiv k (pderiv j φ) y)) 0 Bφ := by
    intro N U S y₀ hSK hy₀ j k
    have h1 := hBφ_each (j, k) N U S y₀ hSK hy₀
    refine ⟨h1.1, hBφ0, hBφm, fun L y hL hy => (h1.2.2.2 L y hL hy).trans ?_⟩
    exact Finset.single_le_sum (fun p _ => hBφ_each0 p L.length) (Finset.mem_univ (j, k))
  obtain ⟨Bchi, hBchi0, hBchim, hBchi⟩ := exists_symBound_one_sub_prodBump n hn
  obtain ⟨Mf0, hMf0⟩ := hf.continuous.bounded_above_of_compact_support hf_supp
  set Mf := max Mf0 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  set c₁ := c / 2
  have hc₁ : 0 < c₁ := by positivity
  let Bf2 : ℕ → ℝ := fun k => 2 ^ k * Bchi k * Bf k
  set Bfinal := ibpBoundRec n (BuFn n c₁ Bφ) n Bf2 0
  have hBfinal_nn : 0 ≤ max Bfinal 0 := le_max_right _ _
  set M_large := Mf * 4 ^ n + 2 ^ n * max Bfinal 0 * π ^ n
  have hM_large_nn : 0 ≤ M_large := by positivity
  set M_small := √((2 : ℝ) ^ n) * (∫ y, ‖f y‖)
  set M := max (√((2 : ℝ) ^ n) * M_large) M_small + 1
  refine ⟨M, by
    have h1 : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ M_small := mul_nonneg (Real.sqrt_nonneg _) h1
    have h3 : 0 ≤ √((2 : ℝ) ^ n) * M_large := mul_nonneg (Real.sqrt_nonneg _) hM_large_nn
    linarith [le_max_left (√((2 : ℝ) ^ n) * M_large) M_small],
    fun l x => ?_⟩
  by_cases hl1 : |l| ≤ 1
  · have h1l : √((1 + |l|) ^ n) ≤ √((2 : ℝ) ^ n) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (by linarith) n)
    have hpos : 0 < √((1 + |l|) ^ n) := Real.sqrt_pos.mpr (pow_pos (by positivity) n)
    rw [le_div_iff₀ hpos]
    have hosc_le : ‖osc f φ l x‖ ≤ ∫ y, ‖f y‖ := by
      unfold osc
      calc ‖∫ y, Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * f y‖
          ≤ ∫ y, ‖Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * f y‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y, ‖f y‖ := by
            congr 1 with y
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hint_nn : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
    calc ‖osc f φ l x‖ * √((1 + |l|) ^ n)
        ≤ (∫ y, ‖f y‖) * √((2 : ℝ) ^ n) := mul_le_mul hosc_le h1l (Real.sqrt_nonneg _) hint_nn
      _ = M_small := by ring
      _ ≤ M := by linarith [le_max_right (√((2 : ℝ) ^ n) * M_large) M_small]
  · push Not at hl1
    have hl_pos : 0 < |l| := by linarith
    have hl_ne : l ≠ 0 := abs_pos.mp hl_pos
    set ψ : Space n → ℝ := fun y => φ y + l⁻¹ * ⟪y, x⟫
    have hψ : ContDiff ℝ ∞ ψ := by
      have hin : ContDiff ℝ ∞ (fun y : Space n => ⟪y, x⟫) := by
        have : (fun y : Space n => ⟪y, x⟫) = fun y => innerSL ℝ x y := by
          ext y; rw [innerSL_apply_apply, real_inner_comm]
        rw [this]; exact (innerSL ℝ x).contDiff
      exact hφ.add (contDiff_const.mul hin)
    have hfderiv_ψ : ∀ y, fderiv ℝ ψ y = fderiv ℝ φ y + l⁻¹ • innerSL ℝ x := by
      intro y
      have h1 := (hφ.differentiable (by simp) y).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Space n => l⁻¹ * ⟪z, x⟫) (l⁻¹ • innerSL ℝ x) y := by
        have hin : HasFDerivAt (fun z : Space n => ⟪z, x⟫) (innerSL ℝ x) y := by
          have : (fun z : Space n => ⟪z, x⟫) = fun z => innerSL ℝ x z := by
            ext z; rw [innerSL_apply_apply, real_inner_comm]
          rw [this]
          exact (innerSL ℝ x).hasFDerivAt
        exact hin.const_mul l⁻¹
      exact (h1.add h2).fderiv
    have h2_ψ : ∀ j k z, pderiv k (pderiv j ψ) z = pderiv k (pderiv j φ) z := by
      intro j k z
      have h1 : pderiv j ψ = fun w => pderiv j φ w + l⁻¹ * ⟪EuclideanSpace.single j (1 : ℝ), x⟫ := by
        ext w
        simp [pderiv, hfderiv_ψ, innerSL_apply_apply, real_inner_comm]
      rw [h1]
      have hd := ((contDiff_pderiv j hφ).differentiable (by simp) z).hasFDerivAt.add_const
        (l⁻¹ * ⟪EuclideanSpace.single j (1 : ℝ), x⟫)
      change fderiv ℝ (fun w => pderiv j φ w + l⁻¹ * ⟪EuclideanSpace.single j (1 : ℝ), x⟫) z
        (EuclideanSpace.single k (1 : ℝ)) = fderiv ℝ (pderiv j φ) z (EuclideanSpace.single k (1 : ℝ))
      rw [hd.fderiv]
    -- Choose y₀ ∈ K minimizing ‖fderiv ℝ ψ y‖ on K
    obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK.exists_isMinOn hKne
      ((hψ.fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn)
    have hgrad_K : ∀ y ∈ K, c₁ * ‖y - y₀‖ ≤ ‖fderiv ℝ ψ y‖ := by
      intro y hy
      have hmin : ‖fderiv ℝ ψ y₀‖ ≤ ‖fderiv ℝ ψ y‖ := hy₀_min hy
      have hdiff : fderiv ℝ ψ y - fderiv ℝ ψ y₀ = fderiv ℝ φ y - fderiv ℝ φ y₀ := by
        rw [hfderiv_ψ y, hfderiv_ψ y₀]; abel
      have htri : c * ‖y - y₀‖ ≤ ‖fderiv ℝ ψ y‖ + ‖fderiv ℝ ψ y₀‖ := by
        calc c * ‖y - y₀‖ ≤ ‖fderiv ℝ φ y - fderiv ℝ φ y₀‖ := hexp y hy y₀ hy₀K
          _ = ‖fderiv ℝ ψ y - fderiv ℝ ψ y₀‖ := by rw [hdiff]
          _ ≤ ‖fderiv ℝ ψ y‖ + ‖fderiv ℝ ψ y₀‖ := norm_sub_le _ _
      simp only [c₁]; linarith
    set ρ : ℝ := (√|l|)⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.mpr hl_pos)
    set f₁ : Space n → ℂ := fun y => prodBump y₀ ρ y * f y
    set f₂ : Space n → ℂ := fun y => (1 - prodBump y₀ ρ y) * f y
    have hf₁_cd : ContDiff ℝ ∞ f₁ := (contDiff_prodBump y₀ ρ).mul hf
    have hf₂_cd : ContDiff ℝ ∞ f₂ := (contDiff_const.sub (contDiff_prodBump y₀ ρ)).mul hf
    have hf₁_supp : HasCompactSupport f₁ := hf_supp.mul_left
    have hf₂_supp : HasCompactSupport f₂ := hf_supp.mul_left
    -- Rewrite osc f φ l x using ψ and split into f₁ + f₂
    have hosc_split : osc f φ l x =
        (∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y) +
        (∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y) := by
      have hint1 : Integrable (fun y => Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y) :=
        ((contDiff_exp_phase hψ l).continuous.mul hf₁_cd.continuous).integrable_of_hasCompactSupport
          hf₁_supp.mul_left
      have hint2 : Integrable (fun y => Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y) :=
        ((contDiff_exp_phase hψ l).continuous.mul hf₂_cd.continuous).integrable_of_hasCompactSupport
          hf₂_supp.mul_left
      rw [← integral_add hint1 hint2]
      unfold osc
      congr 1 with y
      have hphase : ⟪y, x⟫ + l * φ y = l * ψ y := by
        simp only [ψ]; field_simp [hl_ne]; ring
      rw [hphase]
      simp only [f₁, f₂]
      ring
    -- Bound 1: Near part f₁
    have hnear : ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖ ≤
        Mf * 4 ^ n / √(|l| ^ n) := by
      set Q : Set (Space n) := {y | ∀ j : Fin n, |y j - y₀ j| ≤ 2 * ρ}
      obtain ⟨hQ_meas, hQ_vol, hQ_lt⟩ := volume_box_le n y₀ (by positivity : 0 ≤ 2 * ρ)
      have hpt : ∀ y, ‖Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖ ≤
          Set.indicator Q (fun _ => Mf) y := by
        intro y
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        by_cases hyQ : y ∈ Q
        · rw [Set.indicator_of_mem hyQ]
          simp only [f₁, norm_mul]
          have hpb_le : ‖prodBump y₀ ρ y‖ ≤ 1 := by
            have hpb : prodBump y₀ ρ y = ((∏ j : Fin n, bump1d ((y j - y₀ j) / ρ) : ℝ) : ℂ) := by
              simp [prodBump]
            rw [hpb, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.prod_nonneg fun j _ => bump1d.nonneg)]
            exact Finset.prod_le_one (fun j _ => bump1d.nonneg) (fun j _ => bump1d.le_one)
          have hfy : ‖f y‖ ≤ Mf := (hMf0 y).trans (le_max_left _ _)
          calc ‖prodBump y₀ ρ y‖ * ‖f y‖ ≤ 1 * Mf :=
                mul_le_mul hpb_le hfy (norm_nonneg _) zero_le_one
            _ = Mf := one_mul Mf
        · rw [Set.indicator_of_notMem hyQ]
          have hnot : ∃ j : Fin n, 2 * ρ < |y j - y₀ j| := by
            simpa [Q] using hyQ
          obtain ⟨j, hj⟩ := hnot
          have hgt : 2 < |(y j - y₀ j) / ρ| := by
            rw [abs_div, abs_of_pos hρ_pos, lt_div_iff₀ hρ_pos]; exact hj
          have hb0 : bump1d ((y j - y₀ j) / ρ) = 0 := by
            by_contra hne
            have hm : (y j - y₀ j) / ρ ∈ Function.support bump1d := hne
            rw [bump1d.support_eq] at hm
            change (y j - y₀ j) / ρ ∈ Metric.ball (0 : ℝ) 2 at hm
            simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
            linarith
          have hpb0 : prodBump y₀ ρ y = 0 := by
            unfold prodBump
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hb0])
          simp [f₁, hpb0]
      have hint1 : Integrable (fun y => ‖Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖) :=
        (((contDiff_exp_phase hψ l).continuous.mul hf₁_cd.continuous).integrable_of_hasCompactSupport
          hf₁_supp.mul_left).norm
      have hintQ : Integrable (Set.indicator Q (fun _ : Space n => Mf)) :=
        (integrable_indicator_iff hQ_meas).mpr (integrableOn_const (hs := hQ_lt.ne))
      calc ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖
          ≤ ∫ y, ‖Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, Set.indicator Q (fun _ => Mf) y := integral_mono hint1 hintQ hpt
        _ = Mf * (4 * ρ) ^ n := by
            rw [integral_indicator hQ_meas, setIntegral_const, Measure.real_def, hQ_vol,
              smul_eq_mul, mul_comm]
            congr 2; ring
        _ = Mf * 4 ^ n / √(|l| ^ n) := by
            have hsq : √|l| ^ 2 = |l| := Real.sq_sqrt hl_pos.le
            have hsqrt_pow : √(|l| ^ n) = √|l| ^ n := by
              rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul,
                mul_comm n 2, pow_mul, hsq]
            rw [mul_pow, hsqrt_pow, div_eq_mul_inv, ← inv_pow]
            simp only [ρ]; ring
    -- Bound 2: Far part f₂
    set U : Set (Space n) := {y | gradSq ψ y ≠ 0}
    set S : Set (Space n) := {y ∈ K | ρ ≤ ‖y - y₀‖}
    have hU_open : IsOpen U := isOpen_ne.preimage (contDiff_gradSq hψ).continuous
    have hSU : S ⊆ U := by
      intro y ⟨hyK, hyρ⟩
      have h1 : 0 < c₁ * ρ := mul_pos hc₁ hρ_pos
      have h2 : c₁ * ρ ≤ ‖fderiv ℝ ψ y‖ := le_trans (mul_le_mul_of_nonneg_left hyρ hc₁.le) (hgrad_K y hyK)
      have h3 : 0 < gradSq ψ y := by
        have h2_pos : 0 < ‖fderiv ℝ ψ y‖ := lt_of_lt_of_le h1 h2
        rw [← norm_fderiv_sq_eq_gradSq]; positivity
      exact h3.ne'
    have hsupp_f2 : tsupport f₂ ⊆ S := by
      refine closure_minimal ?_ ((hK.isClosed).inter (isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm))
      intro y hy
      have hyf : y ∈ tsupport f := tsupport_mul_subset_right _ f (subset_tsupport _ hy)
      refine ⟨hsubK hyf, ?_⟩
      by_contra hlt
      push_neg at hlt
      have hpb1 : prodBump y₀ ρ y = 1 := by
        unfold prodBump
        refine Finset.prod_eq_one fun j _ => ?_
        have hj : |y j - y₀ j| ≤ ρ := by
          calc |y j - y₀ j| = ‖(y - y₀) j‖ := by simp [PiLp.sub_apply]
            _ ≤ ‖y - y₀‖ := PiLp.norm_apply_le (y - y₀) j
            _ ≤ ρ := hlt.le
        have hmem : (y j - y₀ j) / ρ ∈ Metric.closedBall (0 : ℝ) 1 := by
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hρ_pos]
          rwa [div_le_one hρ_pos]
        simp [bump1d.one_of_mem_closedBall hmem]
      exact hy (by simp [f₂, hpb1])
    have hG_f2 : ∀ y ∈ tsupport f₂, gradSq ψ y ≠ 0 := fun y hy => hSU (hsupp_f2 hy)
    obtain ⟨_, hsupp_iter, hibp_le⟩ :=
      norm_integral_exp_phase_mul_iter_ibpStep n hψ hf₂_cd hf₂_supp hG_f2 hl_ne
    have hSK : S ⊆ K := fun _ hy => hy.1
    obtain ⟨hBu_sym, _⟩ := hasSymBoundUpTo_uVec_wInv n hψ h2_ψ hU_open hSU
      (fun y hy => hy) hc₁ (fun y hy => hgrad_K y hy.1) hBφ0 hBφm (hBφ n U S y₀ hSK hy₀K)
    have hf2_sym : HasSymBoundUpTo n U S y₀ f₂ 0 Bf2 := by
      simpa [f₂, Bf2] using hasSymBoundUpTo_mul n hU_open hSU
        (hBchi n U S y₀ hρ_pos) (hBf n U S y₀ hSK hy₀K)
    have hiter_sym := hasSymBoundUpTo_iter_ibpStep n hU_open hSU hBu_sym hf2_sym
    have hpt_f2 : ∀ y : Space n,
        ‖(ibpStep ψ)^[n] f₂ y‖ ≤
          (2 ^ n * max Bfinal 0) * (∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2))⁻¹ := by
      intro y
      by_cases hy : y ∈ tsupport ((ibpStep ψ)^[n] f₂)
      · have hyS : y ∈ S := hsupp_f2 (hsupp_iter hy)
        have hb := hiter_sym.2.2.2 [] y (by simp) hyS
        simp only [pderivList, List.length_nil, zero_add, add_zero] at hb
        have hyρ : ρ ≤ ‖y - y₀‖ := hyS.2
        have hprod_le : ∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2) ≤ 2 ^ n * ‖y - y₀‖ ^ (2 * n) := by
          have h1 : ∀ j : Fin n, ρ ^ 2 + (y j - y₀ j) ^ 2 ≤ 2 * ‖y - y₀‖ ^ 2 := fun j => by
            have hj1 : (y j - y₀ j) ^ 2 ≤ ‖y - y₀‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq]
              exact Finset.single_le_sum (fun m _ => sq_nonneg ((y - y₀) m)) (Finset.mem_univ j)
            have hj2 : ρ ^ 2 ≤ ‖y - y₀‖ ^ 2 := pow_le_pow_left₀ hρ_pos.le hyρ 2
            linarith
          calc ∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2)
              ≤ ∏ _j : Fin n, (2 * ‖y - y₀‖ ^ 2) :=
                Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => h1 j)
            _ = (2 * ‖y - y₀‖ ^ 2) ^ n := by simp
            _ = 2 ^ n * ‖y - y₀‖ ^ (2 * n) := by rw [mul_pow, ← pow_mul]
        have hprod_pos : 0 < ∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2) :=
          Finset.prod_pos fun j _ => by positivity
        have hynorm_pos : 0 < ‖y - y₀‖ ^ (2 * n) := pow_pos (lt_of_lt_of_le hρ_pos hyρ) _
        rw [← div_eq_mul_inv, le_div_iff₀ hprod_pos]
        calc ‖(ibpStep ψ)^[n] f₂ y‖ * ∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2)
            ≤ ‖(ibpStep ψ)^[n] f₂ y‖ * (2 ^ n * ‖y - y₀‖ ^ (2 * n)) :=
              mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          _ = 2 ^ n * (‖y - y₀‖ ^ (2 * n) * ‖(ibpStep ψ)^[n] f₂ y‖) := by ring
          _ ≤ 2 ^ n * max Bfinal 0 :=
              mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (by positivity)
      · have h0 : (ibpStep ψ)^[n] f₂ y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [h0, norm_zero]
        have hprod_pos : 0 < ∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2) :=
          Finset.prod_pos fun j _ => by positivity
        positivity
    obtain ⟨hint_shift, hval_shift⟩ := integral_inv_prod_shift n y₀ hρ_pos
    have hiter_cd : ContDiff ℝ ∞ ((ibpStep ψ)^[n] f₂) :=
      (norm_integral_exp_phase_mul_iter_ibpStep n hψ hf₂_cd hf₂_supp hG_f2 hl_ne).1
    have hiter_supp : HasCompactSupport ((ibpStep ψ)^[n] f₂) :=
      HasCompactSupport.of_support_subset_isCompact hf₂_supp.isCompact
        ((subset_tsupport _).trans hsupp_iter)
    have hint_iter : Integrable (fun y => ‖(ibpStep ψ)^[n] f₂ y‖) :=
      (hiter_cd.continuous.integrable_of_hasCompactSupport hiter_supp).norm
    have hfar : ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y‖ ≤
        (2 ^ n * max Bfinal 0 * π ^ n) / √(|l| ^ n) := by
      calc ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y‖
          ≤ |l|⁻¹ ^ n * ∫ y, ‖(ibpStep ψ)^[n] f₂ y‖ := hibp_le
        _ ≤ |l|⁻¹ ^ n * ∫ (y : Space n), (2 ^ n * max Bfinal 0) *
              (∏ j : Fin n, (ρ ^ 2 + (y j - y₀ j) ^ 2))⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact integral_mono hint_iter (hint_shift.const_mul _) hpt_f2
        _ = |l|⁻¹ ^ n * ((2 ^ n * max Bfinal 0) * (π / ρ) ^ n) := by
            rw [integral_const_mul, hval_shift]
        _ = (2 ^ n * max Bfinal 0 * π ^ n) / √(|l| ^ n) := by
            have hsqrt_pos : 0 < √|l| := Real.sqrt_pos.mpr hl_pos
            have hsq : √|l| ^ 2 = |l| := Real.sq_sqrt hl_pos.le
            have hsqrt_pow : √(|l| ^ n) = √|l| ^ n := by
              rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul,
                mul_comm n 2, pow_mul, hsq]
            have h1 : |l|⁻¹ * ρ⁻¹ = (√|l|)⁻¹ := by
              simp only [ρ, inv_inv]
              have hm : |l|⁻¹ * √|l| * √|l| = 1 := by
                rw [mul_assoc, Real.mul_self_sqrt hl_pos.le, inv_mul_cancel₀ hl_pos.ne']
              exact eq_inv_of_mul_eq_one_left hm
            rw [div_pow, hsqrt_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
            calc |l|⁻¹ ^ n * (2 ^ n * max Bfinal 0 * (π ^ n * ρ⁻¹ ^ n))
                = 2 ^ n * max Bfinal 0 * π ^ n * (|l|⁻¹ * ρ⁻¹) ^ n := by
                  rw [mul_pow]; ring
              _ = 2 ^ n * max Bfinal 0 * π ^ n * (√|l|)⁻¹ ^ n := by rw [h1]
    -- Combine near + far and convert √(|l|^n) to √((1 + |l|)^n)
    have hcomb : ‖osc f φ l x‖ ≤ M_large / √(|l| ^ n) := by
      rw [hosc_split]
      calc ‖(∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y) +
              (∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y)‖
          ≤ ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₁ y‖ +
              ‖∫ y, Complex.exp (((l * ψ y : ℝ) : ℂ) * Complex.I) * f₂ y‖ := norm_add_le _ _
        _ ≤ Mf * 4 ^ n / √(|l| ^ n) + (2 ^ n * max Bfinal 0 * π ^ n) / √(|l| ^ n) :=
            add_le_add hnear hfar
        _ = M_large / √(|l| ^ n) := by rw [← add_div]
    have h1l_le : √((1 + |l|) ^ n) ≤ √((2 : ℝ) ^ n) * √(|l| ^ n) := by
      rw [← Real.sqrt_mul (by positivity), ← mul_pow]
      exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) (by linarith) n)
    have hpos1 : 0 < √((1 + |l|) ^ n) := Real.sqrt_pos.mpr (pow_pos (by positivity) n)
    have hpos2 : 0 < √(|l| ^ n) := Real.sqrt_pos.mpr (pow_pos hl_pos n)
    rw [le_div_iff₀ hpos1]
    calc ‖osc f φ l x‖ * √((1 + |l|) ^ n)
        ≤ (M_large / √(|l| ^ n)) * (√((2 : ℝ) ^ n) * √(|l| ^ n)) :=
          mul_le_mul hcomb h1l_le (Real.sqrt_nonneg _) (by positivity)
      _ = √((2 : ℝ) ^ n) * M_large := by field_simp
      _ ≤ M := by linarith [le_max_left (√((2 : ℝ) ^ n) * M_large) M_small]

/-! Global L^∞ decay for any smooth phase with injective Hessian on tsupport f -/

lemma exists_antilipschitz_of_injective {n : ℕ} (hn : 0 < n)
    (H : Space n →L[ℝ] (Space n →L[ℝ] ℝ)) (hH : Function.Injective H) :
    ∃ m : ℝ, 0 < m ∧ ∀ u : Space n, m * ‖u‖ ≤ ‖H u‖ := by
  have hcomp : IsCompact (Metric.sphere (0 : Space n) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Space n) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
    simp [Metric.mem_sphere]
  obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn hne (H.continuous.norm.continuousOn)
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h => by simp [h] at hu₀_norm
  have hHu₀ : H u₀ ≠ 0 := fun h => hu₀_ne (hH (by rw [h, map_zero]))
  refine ⟨‖H u₀‖, norm_pos_iff.mpr hHu₀, fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Space n) 1 := by
      simp [Metric.mem_sphere, norm_smul, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
    have h1 : ‖H u₀‖ ≤ ‖H (‖u‖⁻¹ • u)‖ := hmin hmem
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun)] at h1
    calc ‖H u₀‖ * ‖u‖ ≤ (‖u‖⁻¹ * ‖H u‖) * ‖u‖ := mul_le_mul_of_nonneg_right h1 hun.le
      _ = ‖H u‖ := by field_simp

lemma global_Linfty_decay {n : ℕ} {f : Space n → ℂ} {φ : Space n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hφ : ContDiff ℝ ∞ φ)
    (hH : ∀ y ∈ tsupport f, Function.Injective (fderiv ℝ (fderiv ℝ φ) y)) :
    ∃ M : ℝ, 0 < M ∧ ∀ l : ℝ, ∀ x : Space n, ‖osc f φ l x‖ ≤ M / √((1 + |l|) ^ n) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨‖f 0‖ + 1, by positivity, fun l x => ?_⟩
    simp only [pow_zero, Real.sqrt_one, div_one]
    unfold osc
    have hconst : (fun y : Space 0 => Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * f y) =
        fun _ => Complex.exp (((⟪(0 : Space 0), x⟫ + l * φ 0 : ℝ) : ℂ) * Complex.I) * f 0 := by
      ext y; rw [Subsingleton.elim y 0]
    rw [hconst, integral_const]
    have hmp := PiLp.volume_preserving_ofLp (Fin 0)
    have hvol : (volume : Measure (Space 0)) Set.univ = 1 := by
      have hpre : (WithLp.ofLp (p := 2) (V := Fin 0 → ℝ)) ⁻¹' Set.univ = Set.univ := rfl
      rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      have hpi_eq : (Set.univ.pi fun _ : Fin 0 => (Set.univ : Set ℝ)) = Set.univ := by ext; simp
      have hpi : (volume : Measure (Fin 0 → ℝ)) (Set.univ.pi fun _ => Set.univ) =
          ∏ _ : Fin 0, (volume : Measure ℝ) Set.univ :=
        Measure.pi_pi (μ := fun _ : Fin 0 => (volume : Measure ℝ)) (fun _ => Set.univ)
      rw [← hpi_eq, hpi]
      simp
    rw [Measure.real_def, hvol, ENNReal.toReal_one, one_smul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    linarith
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hf0 : f = 0
    · subst hf0
      refine ⟨1, zero_lt_one, fun l x => ?_⟩
      simp only [osc, Pi.zero_apply, mul_zero, integral_zero, norm_zero]
      positivity
    · -- For each p ∈ tsupport f, find δ_p > 0 and c_p > 0 with c_p ‖y - z‖ ≤ ‖fderiv φ y - fderiv φ z‖ on closedBall p (δ_p / 2)
      have hloc : ∀ p ∈ tsupport f, ∃ (δ c : ℝ), 0 < δ ∧ 0 < c ∧
          ∀ y ∈ Metric.closedBall p δ, ∀ z ∈ Metric.closedBall p δ,
            c * ‖y - z‖ ≤ ‖fderiv ℝ φ y - fderiv ℝ φ z‖ := by
        intro p hp
        obtain ⟨m, hm, hm_le⟩ := exists_antilipschitz_of_injective hn_pos
          (fderiv ℝ (fderiv ℝ φ) p) (hH p hp)
        have hcont_norm : ContinuousAt (fun w => ‖fderiv ℝ (fderiv ℝ φ) w - fderiv ℝ (fderiv ℝ φ) p‖) p :=
          (((hφ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous.sub
            continuous_const).norm.continuousAt
        have h0 : ‖fderiv ℝ (fderiv ℝ φ) p - fderiv ℝ (fderiv ℝ φ) p‖ < m / 2 := by
          have hle : ‖fderiv ℝ (fderiv ℝ φ) p - fderiv ℝ (fderiv ℝ φ) p‖ ≤ 0 :=
            ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp
          linarith
        have hev : ∀ᶠ w in 𝓝 p, ‖fderiv ℝ (fderiv ℝ φ) w - fderiv ℝ (fderiv ℝ φ) p‖ < m / 2 :=
          hcont_norm.eventually (gt_mem_nhds h0)
        obtain ⟨r, hr, hr_bound⟩ := Metric.eventually_nhds_iff.mp hev
        refine ⟨r / 2, m / 2, by positivity, by positivity, fun y hy z hz => ?_⟩
        have hball : ∀ w ∈ Metric.closedBall p (r / 2),
            ‖fderiv ℝ (fderiv ℝ φ) w - fderiv ℝ (fderiv ℝ φ) p‖ ≤ m / 2 := fun w hw => by
          have hw' : dist w p < r := by
            have := Metric.mem_closedBall.mp hw; linarith
          exact (hr_bound hw').le
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
          (𝕜 := ℝ) (f := fderiv ℝ φ) (φ := fderiv ℝ (fderiv ℝ φ) p) (C := m / 2)
          (fun w _ => ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) w))
          hball (convex_closedBall p (r / 2)) hz hy
        have htri : ‖fderiv ℝ (fderiv ℝ φ) p (y - z)‖ - ‖fderiv ℝ φ y - fderiv ℝ φ z‖ ≤
            ‖fderiv ℝ φ y - fderiv ℝ φ z - fderiv ℝ (fderiv ℝ φ) p (y - z)‖ := by
          have := norm_sub_norm_le (fderiv ℝ (fderiv ℝ φ) p (y - z)) (fderiv ℝ φ y - fderiv ℝ φ z)
          rw [norm_sub_rev (fderiv ℝ (fderiv ℝ φ) p (y - z))] at this
          exact this
        have hm_yz := hm_le (y - z)
        linarith
      -- Cover compact tsupport f by finitely many balls of radius δ_p / 2
      have hopen_cov : tsupport f ⊆ ⋃ p : {p // p ∈ tsupport f},
          Metric.ball p.1 ((Classical.choose (hloc p.1 p.2)) / 2) := by
        intro p hp
        refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
        have hδ := (Classical.choose_spec (Classical.choose_spec (hloc p hp))).1
        exact Metric.mem_ball_self (by positivity)
      obtain ⟨s, hs_cov⟩ := hf_supp.isCompact.elim_finite_subcover
        (fun p : {p // p ∈ tsupport f} => Metric.ball p.1 ((Classical.choose (hloc p.1 p.2)) / 2))
        (fun _ => Metric.isOpen_ball) hopen_cov
      -- Smooth bump functions for each p ∈ s
      let bumpOf (p : {p // p ∈ tsupport f}) : ContDiffBump p.1 :=
        ⟨(Classical.choose (hloc p.1 p.2)) / 2, Classical.choose (hloc p.1 p.2),
          by have := (Classical.choose_spec (Classical.choose_spec (hloc p.1 p.2))).1; positivity,
          by have := (Classical.choose_spec (Classical.choose_spec (hloc p.1 p.2))).1; linarith⟩
      let Ssum : Space n → ℝ := fun y => ∑ p ∈ s, bumpOf p y
      have hSsum_cd : ContDiff ℝ ∞ Ssum := ContDiff.sum fun p _ => (bumpOf p).contDiff
      have hSsum_pos : ∀ y ∈ tsupport f, 1 ≤ Ssum y := by
        intro y hy
        have hmem := hs_cov hy
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨p, hp_s, hy_ball⟩ := hmem
        have h1 : bumpOf p y = 1 :=
          (bumpOf p).one_of_mem_closedBall (Metric.ball_subset_closedBall hy_ball)
        have hnn : ∀ q ∈ s, 0 ≤ bumpOf q y := fun q _ => (bumpOf q).nonneg
        calc (1 : ℝ) = bumpOf p y := h1.symm
          _ ≤ ∑ q ∈ s, bumpOf q y := Finset.single_le_sum hnn hp_s
      let fi (p : {p // p ∈ tsupport f}) (y : Space n) : ℂ :=
        ((bumpOf p y / Ssum y : ℝ) : ℂ) * f y
      have hfi_cd : ∀ p ∈ s, ContDiff ℝ ∞ (fi p) := fun p _ => by
        refine contDiff_mul_of_contDiffAt_on_tsupport (fun y hy => ?_) hf
        have hne : Ssum y ≠ 0 := by linarith [hSsum_pos y hy]
        exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
          ((bumpOf p).contDiff.contDiffAt.div hSsum_cd.contDiffAt hne)
      have hfi_supp : ∀ p ∈ s, HasCompactSupport (fi p) := fun p _ => hf_supp.mul_left
      have hfi_sub : ∀ p ∈ s, tsupport (fi p) ⊆ Metric.closedBall p.1 (Classical.choose (hloc p.1 p.2)) := by
        intro p _
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro y hy
        have hnot : bumpOf p y ≠ 0 := fun h0 => hy (by simp [fi, h0])
        have hmem : y ∈ tsupport (bumpOf p) := subset_tsupport _ hnot
        rw [(bumpOf p).tsupport_eq] at hmem
        exact hmem
      have hf_sum : ∀ y, f y = ∑ p ∈ s, fi p y := by
        intro y
        by_cases hy : y ∈ tsupport f
        · have hne : Ssum y ≠ 0 := by linarith [hSsum_pos y hy]
          simp only [fi, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]
          change f y = ((Ssum y / Ssum y : ℝ) : ℂ) * f y
          rw [div_self hne, Complex.ofReal_one, one_mul]
        · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [fi, h0]
      have hlocal_each : ∀ p : s, ∃ Mp : ℝ, 0 < Mp ∧ ∀ l x, ‖osc (fi p.1) φ l x‖ ≤ Mp / √((1 + |l|) ^ n) := by
        intro p
        set δ := Classical.choose (hloc p.1.1 p.1.2)
        set c := Classical.choose (Classical.choose_spec (hloc p.1.1 p.1.2))
        have hspec := Classical.choose_spec (Classical.choose_spec (hloc p.1.1 p.1.2))
        exact local_stationary_phase_bound hn_pos (hfi_cd p.1 p.2) (hfi_supp p.1 p.2) hφ
          (isCompact_closedBall p.1.1 δ) (Metric.nonempty_closedBall.mpr hspec.1.le)
          (hfi_sub p.1 p.2) hspec.2.1 hspec.2.2
      choose Mp hMp_pos hMp using hlocal_each
      refine ⟨(∑ p : s, Mp p) + 1, by
        have : 0 ≤ ∑ p : s, Mp p := Finset.sum_nonneg fun p _ => (hMp_pos p).le
        linarith, fun l x => ?_⟩
      have hosc_sum : osc f φ l x = ∑ p ∈ s, osc (fi p) φ l x := by
        unfold osc
        have hint : ∀ p ∈ s, Integrable (fun y => Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I) * fi p y) :=
          fun p hp => by
            have h1 : ContDiff ℝ ∞ (fun y => Complex.exp (((⟪y, x⟫ + l * φ y : ℝ) : ℂ) * Complex.I)) := by
              have hin : ContDiff ℝ ∞ (fun y : Space n => ⟪y, x⟫) := by
                have : (fun y : Space n => ⟪y, x⟫) = fun y => innerSL ℝ x y := by
                  ext y; rw [innerSL_apply_apply, real_inner_comm]
                rw [this]; exact (innerSL ℝ x).contDiff
              exact Complex.contDiff_exp.comp
                ((Complex.ofRealCLM.contDiff.comp (hin.add (contDiff_const.mul hφ))).mul contDiff_const)
            exact (h1.continuous.mul (hfi_cd p hp).continuous).integrable_of_hasCompactSupport
              (hfi_supp p hp).mul_left
        rw [← integral_finset_sum s hint]
        congr 1 with y
        rw [hf_sum y, Finset.mul_sum]
      rw [hosc_sum]
      have hpos_den : 0 < √((1 + |l|) ^ n) := Real.sqrt_pos.mpr (pow_pos (by positivity) n)
      calc ‖∑ p ∈ s, osc (fi p) φ l x‖
          ≤ ∑ p ∈ s, ‖osc (fi p) φ l x‖ := norm_sum_le _ _
        _ = ∑ p : s, ‖osc (fi p.1) φ l x‖ := (Finset.sum_attach s _).symm
        _ ≤ ∑ p : s, Mp p / √((1 + |l|) ^ n) := Finset.sum_le_sum fun p _ => hMp p l x
        _ = (∑ p : s, Mp p) / √((1 + |l|) ^ n) := (Finset.sum_div _ _ _).symm
        _ ≤ ((∑ p : s, Mp p) + 1) / √((1 + |l|) ^ n) :=
            div_le_div_of_nonneg_right (by linarith) hpos_den.le

lemma integral_norm_sq_pos {n : ℕ} {f : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (hf0 : f ≠ 0) :
    0 < ∫ y, ‖f y‖ ^ 2 := by
  have hcont : Continuous (fun y => ‖f y‖ ^ 2) := hf.continuous.norm.pow 2
  have hsupp : HasCompactSupport (fun y => ‖f y‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact ?_
    intro y hy
    exact subset_tsupport f (fun h0 => hy (by simp [h0]))
  have hint : Integrable (fun y => ‖f y‖ ^ 2) := hcont.integrable_of_hasCompactSupport hsupp
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => sq_nonneg _) hint]
  have hopen : IsOpen (Function.support (fun y => ‖f y‖ ^ 2)) :=
    isOpen_ne.preimage hcont
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f y₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf0 (funext h)
  have hne : (Function.support (fun y => ‖f y‖ ^ 2)).Nonempty :=
    ⟨y₀, by simp [Function.mem_support, hy₀]⟩
  exact hopen.measure_pos volume hne

/-! Section 4: Smoothness and non-degenerate Hessian of mainPhase -/

lemma contDiff_mainPhase (n : ℕ) : ContDiff ℝ ∞ (mainPhase (n := n)) := by
  unfold mainPhase
  have hsq : ContDiff ℝ ∞ (fun y : Space n => 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact hsq.sqrt fun y => by positivity

lemma fderiv_mainPhase {n : ℕ} (y : Space n) :
    fderiv ℝ (mainPhase (n := n)) y =
      (mainPhase y)⁻¹ • (innerSL ℝ y) := by
  have h0 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have hnorm : HasFDerivAt (fun z : Space n => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have h1 : HasFDerivAt (fun z : Space n => ‖z‖ ^ 2)
        (fderivInnerCLM ℝ (y, y) ∘L (ContinuousLinearMap.id ℝ (Space n)).prod
          (ContinuousLinearMap.id ℝ (Space n))) y :=
      h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (real_inner_self_eq_norm_sq z).symm)
    refine h1.congr_fderiv ?_
    ext v
    simp [fderivInnerCLM_apply, real_inner_comm, two_smul]
  have h1 : HasFDerivAt (fun z : Space n => 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    simpa using hnorm.const_add (1 : ℝ)
  have hpos : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt hpos
  change fderiv ℝ (fun z : Space n => √(1 + ‖z‖ ^ 2)) y = _
  rw [h2.fderiv]
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, mainPhase, smul_eq_mul]
  ring

lemma fderiv_fderiv_mainPhase_apply {n : ℕ} (y u : Space n) :
    fderiv ℝ (fderiv ℝ (mainPhase (n := n))) y u u =
      ((1 + ‖y‖ ^ 2) * ‖u‖ ^ 2 - ⟪y, u⟫ ^ 2) / (mainPhase y) ^ 3 := by
  have hfun : fderiv ℝ (mainPhase (n := n)) = fun z => (mainPhase z)⁻¹ • innerSL ℝ z := by
    ext z v; rw [fderiv_mainPhase]
  rw [hfun]
  have hpos : mainPhase y ≠ 0 := by
    unfold mainPhase; positivity
  have hd_mp : HasFDerivAt (mainPhase (n := n)) ((mainPhase y)⁻¹ • innerSL ℝ y) y := by
    rw [← fderiv_mainPhase]
    exact ((contDiff_mainPhase n).differentiable (by simp) y).hasFDerivAt
  have hd_inv : HasFDerivAt (fun z => (mainPhase z)⁻¹)
      (-((mainPhase y) ^ 2)⁻¹ • ((mainPhase y)⁻¹ • innerSL ℝ y)) y :=
    (hasDerivAt_inv hpos).comp_hasFDerivAt y hd_mp
  have hd_in : HasFDerivAt (innerSL ℝ : Space n → Space n →L[ℝ] ℝ) (innerSL ℝ) y :=
    (innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ).hasFDerivAt
  have hprod : HasFDerivAt (fun z => (mainPhase z)⁻¹ • innerSL ℝ z) _ y := hd_inv.smul hd_in
  rw [hprod.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
    Pi.add_apply, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have huu : innerSL ℝ u u = ‖u‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hsq : mainPhase y ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcube : mainPhase y ^ 3 = (1 + ‖y‖ ^ 2) * mainPhase y := by
    rw [pow_succ', hsq, mul_comm]
  rw [huu]
  field_simp [hpos]
  rw [hsq]
  ring

lemma injective_hessian_mainPhase {n : ℕ} (y : Space n) :
    Function.Injective (fderiv ℝ (fderiv ℝ (mainPhase (n := n))) y) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h0 : fderiv ℝ (fderiv ℝ (mainPhase (n := n))) y u u = 0 := by
    rw [hu]; simp
  rw [fderiv_fderiv_mainPhase_apply] at h0
  have hpos : 0 < mainPhase y ^ 3 := by
    unfold mainPhase; positivity
  have hnum : (1 + ‖y‖ ^ 2) * ‖u‖ ^ 2 - ⟪y, u⟫ ^ 2 = 0 := by
    exact (div_eq_zero_iff.mp h0).resolve_right hpos.ne'
  have hcs : ⟪y, u⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm y u
    have h2 : 0 ≤ |⟪y, u⟫| := abs_nonneg _
    have h3 : 0 ≤ ‖y‖ * ‖u‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_abs ⟪y, u⟫]
  have hu0 : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu0)

/-! Section 5: Main theorem assembly -/

lemma main_proof :
    (∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ,
        Integrable (osc f φ l) ∧
        (∀ y, (2 * π) ^ n * ‖f y‖ ≤ ∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n) ∧
        (∀ M : ℝ, (∀ x, ‖osc f φ l x‖ ≤ M) →
          (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) ≤ M * ∫ x, ‖osc f φ l x‖)) ∧
    (∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      (∀ y ∈ tsupport f, Function.Injective (fderiv ℝ (fderiv ℝ φ) y)) →
      (∃ M : ℝ, 0 < M ∧ ∀ l : ℝ, ∀ x : Space n,
        ‖osc f φ l x‖ ≤ M / √((1 + |l|) ^ n)) ∧
      (f ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ,
        c * √((1 + |l|) ^ n) ≤ (∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n))) ∧
    (∀ (n : ℕ) (f : Space n → ℂ),
      ContDiff ℝ ∞ f → HasCompactSupport f → f ≠ 0 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ,
        Integrable (osc f mainPhase l) ∧
        c * √((1 + |l|) ^ n) ≤ (∫ x, ‖osc f mainPhase l x‖) ∧
        (∫ x, ‖osc f mainPhase l x‖) ≤ C * √((1 + |l|) ^ n)) := by
  have hpart1 : ∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ,
        Integrable (osc f φ l) ∧
        (∀ y, (2 * π) ^ n * ‖f y‖ ≤ ∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n) ∧
        (∀ M : ℝ, (∀ x, ‖osc f φ l x‖ ≤ M) →
          (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) ≤ M * ∫ x, ‖osc f φ l x‖) := by
    intro n f φ hf hf_supp hφ
    obtain ⟨C, hC_pos, hC⟩ := universal_upper_bound hf hf_supp hφ
    exact ⟨C, hC_pos, fun l => ⟨integrable_osc hf hf_supp hφ l,
      norm_f_le_integral_osc hf hf_supp hφ l, hC l, plancherel_Linfty_L1 hf hf_supp hφ l⟩⟩
  have hpart2 : ∀ (n : ℕ) (f : Space n → ℂ) (φ : Space n → ℝ),
      ContDiff ℝ ∞ f → HasCompactSupport f → ContDiff ℝ ∞ φ →
      (∀ y ∈ tsupport f, Function.Injective (fderiv ℝ (fderiv ℝ φ) y)) →
      (∃ M : ℝ, 0 < M ∧ ∀ l : ℝ, ∀ x : Space n,
        ‖osc f φ l x‖ ≤ M / √((1 + |l|) ^ n)) ∧
      (f ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ,
        c * √((1 + |l|) ^ n) ≤ (∫ x, ‖osc f φ l x‖) ∧
        (∫ x, ‖osc f φ l x‖) ≤ C * √((1 + |l|) ^ n)) := by
    intro n f φ hf hf_supp hφ hH
    obtain ⟨M, hM_pos, hM⟩ := global_Linfty_decay hf hf_supp hφ hH
    refine ⟨⟨M, hM_pos, hM⟩, fun hf0 => ?_⟩
    obtain ⟨C, hC_pos, hC⟩ := universal_upper_bound hf hf_supp hφ
    have hL2_pos : 0 < ∫ y, ‖f y‖ ^ 2 := integral_norm_sq_pos hf hf_supp hf0
    set c := (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) / M
    have hc_pos : 0 < c := by positivity
    refine ⟨c, C, hc_pos, hC_pos, fun l => ⟨?_, hC l⟩⟩
    have hpl := plancherel_Linfty_L1 hf hf_supp hφ l (M / √((1 + |l|) ^ n)) (hM l)
    have hsq_pos : 0 < √((1 + |l|) ^ n) := Real.sqrt_pos.mpr (pow_pos (by positivity) n)
    have h1 : (2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) * √((1 + |l|) ^ n) ≤ M * ∫ x, ‖osc f φ l x‖ := by
      have := mul_le_mul_of_nonneg_right hpl hsq_pos.le
      have hmul : M / √((1 + |l|) ^ n) * (∫ x, ‖osc f φ l x‖) * √((1 + |l|) ^ n) =
          M * ∫ x, ‖osc f φ l x‖ := by field_simp
      linarith
    calc c * √((1 + |l|) ^ n)
        = ((2 * π) ^ n * (∫ y, ‖f y‖ ^ 2) * √((1 + |l|) ^ n)) / M := by
          simp only [c]; ring
      _ ≤ (M * ∫ x, ‖osc f φ l x‖) / M := div_le_div_of_nonneg_right h1 hM_pos.le
      _ = ∫ x, ‖osc f φ l x‖ := by field_simp
  refine ⟨hpart1, hpart2, fun n f hf hf_supp hf0 => ?_⟩
  obtain ⟨c, C, hc, hC, hbounds⟩ :=
    (hpart2 n f mainPhase hf hf_supp (contDiff_mainPhase n)
      (fun y _ => injective_hessian_mainPhase y)).2 hf0
  exact ⟨c, C, hc, hC, fun l => ⟨integrable_osc hf hf_supp (contDiff_mainPhase n) l,
    (hbounds l).1, (hbounds l).2⟩⟩

end OMA.P_mo_334521_c3


theorem OMA.solution : type_of% @OMA.S_mo_334521_c3.main :=
  OMA.P_mo_334521_c3.main_proof
