import OMAStatements.S_mo_436342_c3

/-!
Complete characterization of the weighted half-derivative estimate from
https://mathoverflow.net/questions/436342 for all `a > 0`:
`Admissible a = Set.Ici (a / 2)` for `0 < a < 1`, and `Admissible a = ∅` for `a ≥ 1`.

1. For `a ≥ 1`, monotonicity in `a` reduces to `a = 1`, where `Admissible 1 = ∅`
   using the multi-scale disjoint-support construction reused from `mo-436342-c2`.
2. For `0 < a < 1` and `b ∈ Admissible a`, testing translated and dilated smooth bumps
   `x ↦ φ ((x - x₀) / x₀ ^ a)` as `x₀ → ∞` yields `a / 2 ≤ b`.
3. For `0 < a < 1`, `a / 2 ∈ Admissible a` is proved via a smooth dyadic partition of
   unity, Plancherel interpolation (adapting the `L¹ ∩ L²` Plancherel argument from
   `mo-419053`) on near-diagonal blocks, a Poisson-kernel off-support pointwise bound
   on far blocks, and a finite Schur test. Monotonicity in `b` then gives `Set.Ici (a / 2)`.
-/

namespace OMA.P_mo_436342_c3

open OMA.S_mo_436342_c3
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal FourierTransform ContDiff RealInnerProductSpace

noncomputable section

/-! Part 1: Basic Fourier, weight, and monotonicity lemmas (adapted from mo-436342-c2) -/

private def symbol (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.sqrt |2 * Real.pi * u| : ℂ) * 𝓕 f u

variable {f g : ℝ → ℂ}

private lemma ft_diff (hc : Continuous f) (hk : HasCompactSupport f) :
    Differentiable ℝ (𝓕 f) :=
  Real.differentiable_fourier (hc.integrable_of_hasCompactSupport hk)
    ((continuous_norm.mul hc.norm).integrable_of_hasCompactSupport hk.norm.mul_left)

private lemma sym_cont (hc : Continuous f) (hk : HasCompactSupport f) :
    Continuous (symbol f) :=
  (Complex.continuous_ofReal.comp
    (show Continuous (fun x : ℝ => Real.sqrt |2 * Real.pi * x|) by fun_prop)).mul
      (ft_diff hc hk).continuous

private lemma sym_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (symbol f) := by
  let F := 𝓕 (hk.toSchwartzMap hf)
  have h₁ : Integrable (fun x : ℝ => ‖x‖ * ‖𝓕 f x‖) := by
    have hi := F.integrable_pow_mul volume 1
    simp only [pow_one] at hi
    exact hi
  have h₀ : Integrable (𝓕 f) := F.integrable
  apply ((h₀.norm.add h₁).const_mul (Real.sqrt |2 * Real.pi|)).mono'
    (sym_cont hf.continuous hk).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, ← one_add_mul]
  rw [abs_mul, Real.sqrt_mul (abs_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [Real.sq_sqrt (abs_nonneg x), sq_nonneg (Real.sqrt |x| - 1)]

private lemma sym_memLp2 (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    MemLp (symbol f) 2 volume := by
  let F := 𝓕 (hk.toSchwartzMap hf)
  let C : ℝ := ∫ u : ℝ, ‖f u‖
  have hC' : ∀ x : ℝ, ‖𝓕 f x‖ ≤ C := fun x =>
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f x
  have h₁ : Integrable (fun x : ℝ => ‖x‖ * ‖𝓕 f x‖) := by
    have hi := F.integrable_pow_mul volume 1
    simp only [pow_one] at hi
    exact hi
  have hsq : Integrable (fun x : ℝ => ‖symbol f x‖ ^ 2) := by
    apply (h₁.const_mul (|2 * Real.pi| * C)).mono'
      ((sym_cont hf.continuous hk).norm.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖‖symbol f x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [abs_mul]
    have hFx : ‖𝓕 f x‖ ≤ C := hC' x
    have hnorm : |x| = ‖x‖ := rfl
    rw [hnorm]
    calc
      |2 * Real.pi| * ‖x‖ * ‖𝓕 f x‖ ^ 2
        = |2 * Real.pi| * ‖𝓕 f x‖ * (‖x‖ * ‖𝓕 f x‖) := by ring
      _ ≤ |2 * Real.pi| * C * (‖x‖ * ‖𝓕 f x‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hFx (abs_nonneg _)
  rw [memLp_two_iff_integrable_sq_norm (sym_cont hf.continuous hk).aestronglyMeasurable]
  exact hsq

private lemma ft_cont (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

private lemma hd_cont (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Continuous (halfDerivative f) := by
  change Continuous (𝓕⁻ (symbol f))
  simp_rw [show 𝓕⁻ (symbol f) = (𝓕 (symbol f)) ∘ Neg.neg from
    funext (Real.fourierInv_eq_fourier_neg _)]
  exact (ft_cont (sym_int hf hk)).comp continuous_neg

private lemma ft_add (h : Integrable f) (k : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h k

private lemma hd_add (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (x : ℝ) :
    halfDerivative (f + g) x = halfDerivative f x + halfDerivative g x := by
  have eq : symbol (f + g) = symbol f + symbol g := by
    funext u
    simp only [symbol, ft_add (hf.continuous.integrable_of_hasCompactSupport hk)
      (hg.continuous.integrable_of_hasCompactSupport hl), Pi.add_apply, mul_add]
  change 𝓕⁻ (symbol (f + g)) x = 𝓕⁻ (symbol f) x + 𝓕⁻ (symbol g) x
  simp only [eq, Real.fourierInv_eq_fourier_neg, ft_add (sym_int hf hk) (sym_int hg hl),
    Pi.add_apply]

private lemma hd_zero (x : ℝ) : halfDerivative 0 x = 0 := by
  simp [halfDerivative, Real.fourierInv_eq, Real.fourier_eq]

private lemma hd_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (hK : ∀ i ∈ s, HasCompactSupport (F i)) (x : ℝ) :
    halfDerivative (∑ i ∈ s, F i) x = ∑ i ∈ s, halfDerivative (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hd_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hKa := hK a (Finset.mem_insert_self a s)
    have hFs : ContDiff ℝ ∞ (∑ i ∈ s, F i) := by
      have hsum : (∑ i ∈ s, F i) = fun x => ∑ i ∈ s, F i x := by ext x; simp
      rw [hsum]
      exact ContDiff.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hKs : HasCompactSupport (∑ i ∈ s, F i) :=
      HasCompactSupport.finset_sum fun i hi => hK i (Finset.mem_insert_of_mem hi)
    rw [hd_add hFa hKa hFs hKs, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (fun i hi => hK i (Finset.mem_insert_of_mem hi))]

private lemma weight_cont (a : ℝ) : Continuous (weight a) := by
  unfold weight
  exact (continuous_const.add (continuous_id'.pow 2)).rpow_const (by
    intro x
    left
    dsimp
    positivity)

private lemma weight_pos (a x : ℝ) : 0 < weight a x := by
  unfold weight
  positivity

private lemma weight_anti {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (x : ℝ) :
    weight a₂ x ≤ weight a₁ x := by
  unfold weight
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by linarith)

private lemma weight_sq (a x : ℝ) (z : ℂ) :
    ‖(weight a x : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 / (1 + x ^ 2) ^ a := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight,
    ← Real.rpow_mul_natCast (by positivity), show -a / 2 * ((2 : ℕ) : ℝ) = -a by norm_num,
    Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]

private lemma l2_sq {μ : Measure ℝ} (hf : Continuous f) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [toReal_eLpNorm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private lemma admissible_mono_b {a b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (h : b₁ ∈ Admissible a) :
    b₂ ∈ Admissible a := by
  obtain ⟨hb₁, C, hC, H⟩ := h
  refine ⟨hb₁.trans hb, C, hC, fun f hf hk => ?_⟩
  refine (eLpNorm_mono_enorm fun x => ?_).trans (H f hf hk)
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ _).le, Real.norm_of_nonneg (weight_pos _ _).le]
  exact mul_le_mul_of_nonneg_right (weight_anti hb x) (norm_nonneg _)

private lemma admissible_mono_a {a₁ a₂ b : ℝ} (ha : a₁ ≤ a₂) (h : b ∈ Admissible a₂) :
    b ∈ Admissible a₁ := by
  obtain ⟨hb, C, hC, H⟩ := h
  refine ⟨hb, C, hC, fun f hf hk => (H f hf hk).trans ?_⟩
  gcongr
  refine eLpNorm_mono_enorm fun x => ?_
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ _).le, Real.norm_of_nonneg (weight_pos _ _).le]
  exact mul_le_mul_of_nonneg_right (weight_anti ha x) (norm_nonneg _)

/-! Part 2: Non-existence for a ≥ 1 (reused from mo-436342-c2) -/

private lemma nonlocal_hd (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hn : 𝓕 f 0 ≠ 0) : ¬ HasCompactSupport (halfDerivative f) := by
  intro h
  have hi : Integrable (𝓕 (symbol f)) := by
    have hc : HasCompactSupport (fun x => halfDerivative f (-x)) :=
      h.comp_homeomorph (Homeomorph.neg ℝ)
    have he : (fun x => halfDerivative f (-x)) = 𝓕 (symbol f) := by
      funext x
      change 𝓕⁻ (symbol f) (-x) = _
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [he] at hc
    exact (ft_cont (sym_int hf hk)).integrable_of_hasCompactSupport hc
  have he : 𝓕 (halfDerivative f) = symbol f :=
    (sym_cont hf.continuous hk).fourier_fourierInv_eq (sym_int hf hk) hi
  have hd := ft_diff (hd_cont hf hk) h
  rw [he] at hd
  have df := ft_diff hf.continuous hk
  have hq := (hd 0).div (df 0) hn
  have hr := (Complex.reCLM.differentiableAt.comp (0 : ℝ) hq).pow 2
  apply not_differentiableAt_abs_zero
  apply (hr.div_const (2 * Real.pi)).congr_of_eventuallyEq
  filter_upwards [df.continuous.continuousAt.eventually_ne hn] with x hx
  change |x| = (symbol f x / 𝓕 f x).re ^ 2 / (2 * Real.pi)
  rw [symbol, mul_div_cancel_right₀ _ hx, Complex.ofReal_re, Real.sq_sqrt (abs_nonneg _)]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    mul_div_cancel_left₀ _ (by positivity)]

private lemma shift (f : ℝ → ℂ) (c : ℝ) :
    halfDerivative (fun y => f (y + c)) 0 = halfDerivative f c := by
  have he : 𝓕 (fun y => f (y + c)) =
      fun w => 𝐞 (inner ℝ c w) • 𝓕 f w :=
    VectorFourier.fourierIntegral_comp_add_right _ _ (innerₗ ℝ) f c
  simp only [halfDerivative, Real.fourierInv_eq, he, inner_zero_right,
    AddChar.map_zero_eq_one, one_smul, real_inner_comm (x := c),
    Circle.smul_def, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma seed : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ x : ℝ, |x| < 1 → f x = 0) ∧ halfDerivative f 0 ≠ 0 := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun x => B x
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hk : HasCompactSupport g :=
    B.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hn : 𝓕 g 0 ≠ 0 := by
    have hp : 0 < ∫ x, B x := B.integral_pos
    simpa [Real.fourier_real_eq, g, integral_complex_ofReal] using hp.ne'
  obtain ⟨c, hc, hd⟩ : ∃ c : ℝ, c ∉ Icc (-3 : ℝ) 3 ∧ halfDerivative g c ≠ 0 := by
    by_contra! h
    exact nonlocal_hd hg hk hn (HasCompactSupport.intro isCompact_Icc h)
  refine ⟨fun x => g (x + c), hg.comp (contDiff_id.add contDiff_const),
    hk.comp_homeomorph (Homeomorph.addRight c), ?_, (shift g c).symm ▸ hd⟩
  intro x hx
  have hdist : B.rOut ≤ dist (x + c) 0 := by
    rw [Real.dist_eq, sub_zero]
    change (2 : ℝ) ≤ _
    by_contra! he
    exact hc (by rw [abs_lt] at hx he; constructor <;> linarith)
  simp [g, B.zero_of_le_dist hdist]

private def dil (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (s : ℂ)⁻¹ * f (s ^ 2 * x)

variable {s : ℝ}

private lemma dil_smooth (hf : ContDiff ℝ ∞ f) (s : ℝ) : ContDiff ℝ ∞ (dil s f) :=
  contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

private lemma dil_compact (hk : HasCompactSupport f) (hs : 0 < s) :
    HasCompactSupport (dil s f) :=
  (hk.comp_smul (show s ^ 2 ≠ 0 by positivity)).mul_left (f := fun _ => (s : ℂ)⁻¹)

private lemma ft_dil (hs : 0 < s) (f : ℝ → ℂ) (u : ℝ) :
    𝓕 (dil s f) (s ^ 2 * u) = ((s : ℂ) ^ 2)⁻¹ * ((s : ℂ)⁻¹ * 𝓕 f u) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  have h := Measure.integral_comp_mul_left
    (fun v : ℝ => (s : ℂ)⁻¹ * (𝐞 (-(v * u)) • f v)) (s ^ 2)
  rw [abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [show x * (s ^ 2 * u) = s ^ 2 * x * u by ring]
  simp only [dil, Circle.smul_def, smul_eq_mul]
  ring

private lemma hd_dil (hs : 0 < s) (f : ℝ → ℂ) (x : ℝ) :
    halfDerivative (dil s f) x = halfDerivative f (s ^ 2 * x) := by
  change 𝓕⁻ (symbol (dil s f)) x = 𝓕⁻ (symbol f) (s ^ 2 * x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq, Real.fourier_real_eq]
  let G : ℝ → ℂ := fun v => 𝐞 (-(v * -x)) • symbol (dil s f) v
  have h := Measure.integral_comp_mul_left G (s ^ 2)
  rw [abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow] at h
  apply mul_left_cancel₀ (show ((s : ℂ) ^ 2)⁻¹ ≠ 0 from
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.ne')))
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [G, symbol]
  rw [ft_dil hs, mul_left_comm (2 * Real.pi) (s ^ 2) u, abs_mul,
    abs_of_nonneg (sq_nonneg s), Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq hs.le, Complex.ofReal_mul, show s ^ 2 * u * -x = u * -(s ^ 2 * x) by ring]
  simp only [Circle.smul_def, smul_eq_mul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

private lemma deriv_dil (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (dil s f) x = (s : ℂ) * deriv f (s ^ 2 * x) := by
  have h := (((hf.differentiable (by simp) (s ^ 2 * x)).hasDerivAt).scomp x
    ((hasDerivAt_id' x).const_mul (s ^ 2))).const_mul (s : ℂ)⁻¹
  change deriv (fun y => (s : ℂ)⁻¹ * (f ∘ fun z => s ^ 2 * z) y) x = _
  rw [h.deriv, mul_one, Complex.real_smul, Complex.ofReal_pow]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

private def energy (f : ℝ → ℂ) (x : ℝ) :=
  ‖deriv f x‖ ^ 2 + ‖f x‖ ^ 2 / (1 + x ^ 2)

private def cost (f : ℝ → ℂ) (x : ℝ) := ‖deriv f x‖ ^ 2 + ‖f x‖ ^ 2

private lemma energy_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (energy f) := by
  have hc : Continuous (energy f) := by
    unfold energy
    exact ((hf.continuous_deriv (by simp)).norm.pow 2).add
      ((hf.continuous.norm.pow 2).div (by fun_prop) (by intro x; positivity))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hk.isCompact
  intro x hx
  simp [energy, deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]

private lemma scaled_cost_int (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hs : 0 < s) : Integrable (fun x => s ^ 2 * cost f (s ^ 2 * x)) := by
  have hc : Continuous (cost f) :=
    ((hf.continuous_deriv (by simp)).norm.pow 2).add (hf.continuous.norm.pow 2)
  have hm : HasCompactSupport (cost f) := by
    apply HasCompactSupport.intro hk.isCompact
    intro x hx
    simp [cost, deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]
  have hi : Integrable (cost f) := hc.integrable_of_hasCompactSupport hm
  exact (hi.comp_mul_left' (show s ^ 2 ≠ 0 by positivity)).const_mul (s ^ 2)

private lemma energy_dil (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hs : 0 < s) :
    (∫ x, energy (dil s f) x) ≤ ∫ x, cost f x := by
  calc
    _ ≤ ∫ x, s ^ 2 * cost f (s ^ 2 * x) := by
      apply integral_mono (energy_int (dil_smooth hf s) (dil_compact hk hs))
        (scaled_cost_int hf hk hs)
      intro x
      simp only [energy, deriv_dil hs hf, cost, dil, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow, mul_add]
      apply add_le_add le_rfl
      by_cases hx : |s ^ 2 * x| < 1
      · simp [hz _ hx]
      have h : 1 ≤ (s ^ 2 * x) ^ 2 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀
          (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hx) 2
      rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)]
      calc
        _ = 1 * ‖f (s ^ 2 * x)‖ ^ 2 := (one_mul _).symm
        _ ≤ ((s ^ 2 * x) ^ 2 + (s ^ 2) ^ 2) * ‖f (s ^ 2 * x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left (cost f),
        abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹), smul_eq_mul,
        mul_inv_cancel_left₀ (by positivity)]

private lemma energy_add (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g)
    (hd : ∀ x ∈ tsupport f, x ∉ tsupport g) :
    (∫ x, energy (f + g) x) = (∫ x, energy f x) + ∫ x, energy g x := by
  rw [← integral_add (energy_int hf hk) (energy_int hg hl)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [energy, Pi.add_apply,
    deriv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  by_cases hx : x ∈ tsupport f
  · simp [deriv_of_notMem_tsupport (hd x hx), image_eq_zero_of_notMem_tsupport (hd x hx)]
  · simp [deriv_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx]

private lemma new_copy (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hn : halfDerivative f 0 ≠ 0)
    (hl : HasCompactSupport g) :
    ∃ s : ℝ, 0 < s ∧ (∀ x ∈ tsupport g, x ∉ tsupport (dil s f)) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ‖halfDerivative (dil s f) x - halfDerivative f 0‖ ≤
        ‖halfDerivative f 0‖ / 2 := by
  obtain ⟨R, hR, hsub⟩ := hl.isCompact.isBounded.subset_closedBall_lt 1 0
  have hR' : 0 < R := by linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    ((hd_cont hf hk).continuousAt (x := 0)) (‖halfDerivative f 0‖ / 2)
      (half_pos (norm_pos_iff.mpr hn))
  obtain ⟨r, hr, hr'⟩ := exists_between (show 0 < min δ (1 / R) by positivity)
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hsq : s ^ 2 = r := Real.sq_sqrt hr.le
  have hsmall : s ^ 2 * R < 1 := by
    rw [hsq]
    exact (lt_div_iff₀ hR').mp (lt_min_iff.mp hr').2
  refine ⟨s, hs, ?_, ?_⟩
  · have ht : tsupport (dil s f) ⊆ {x : ℝ | 1 ≤ |s ^ 2 * x|} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      intro x hx
      change 1 ≤ |s ^ 2 * x|
      by_contra! h
      exact hx (by simp [dil, hz _ h])
    intro x hx hmem
    have hbound : |x| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hx
    have hu : 1 ≤ |s ^ 2 * x| := ht hmem
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at hu
    exact hsmall.not_ge (hu.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)))
  · intro x hx
    rw [hd_dil hs, ← dist_eq_norm]
    apply le_of_lt
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg s), hsq]
    exact (mul_le_of_le_one_right hr.le (abs_le.mpr hx)).trans_lt (lt_min_iff.mp hr').1

private lemma many_copies (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hz : ∀ x : ℝ, |x| < 1 → f x = 0) (hn : halfDerivative f 0 ≠ 0) (n : ℕ) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, energy g x) ≤ n * ∫ x, cost f x ∧
      ∀ x ∈ Icc (-1 : ℝ) 1,
        ‖halfDerivative g x - (n : ℂ) * halfDerivative f 0‖ ≤ n * (‖halfDerivative f 0‖ / 2) := by
  induction n with
  | zero =>
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [energy]
    · intro x _
      simp [halfDerivative, Real.fourierInv_eq, Real.fourier_eq]
  | succ n ih =>
    obtain ⟨g, hg, hl, he, hclose⟩ := ih
    obtain ⟨s, hs, hdis, hnear⟩ := new_copy hf hk hz hn hl
    have hd := dil_smooth hf s
    have hc := dil_compact hk hs
    refine ⟨g + dil s f, hg.add hd, hl.add hc, ?_, ?_⟩
    · rw [energy_add hg hl hd hc hdis, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add he (energy_dil hf hk hz hs)
    · intro x hx
      rw [hd_add hg hl hd hc, Nat.cast_succ, Nat.cast_succ, add_mul, one_mul,
        add_mul, one_mul, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (hclose x hx) (hnear x hx))

private lemma lower_bound {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, D ≤ ‖halfDerivative g x‖) :
    2 * (D ^ 2 / (2 : ℝ) ^ b) ≤
      ∫ x in Icc (-1 : ℝ) 1, ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b := by
  have hc : Continuous (fun x : ℝ => ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b) :=
    ((hd_cont hg hl).norm.pow 2).div
      ((Real.continuous_rpow_const hb).comp (by fun_prop)) (by intro x; positivity)
  calc
    _ = ∫ _x in Icc (-1 : ℝ) 1, D ^ 2 / (2 : ℝ) ^ b := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      norm_num
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hc.integrableOn_Icc)
        measurableSet_Icc
      intro x hx
      have hsq : x ^ 2 ≤ 1 := by
        nlinarith [hx.1, hx.2]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hD (h x hx) 2) (by positivity)
        (Real.rpow_le_rpow (by positivity) (by linarith) hb)

private lemma energy_eq (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) :
    (∫ x, energy g x) = (l2Norm (deriv g)).toReal ^ 2 +
      (l2Norm (fun x => (weight 1 x : ℂ) * g x)).toReal ^ 2 := by
  have hd := hg.continuous_deriv (by simp)
  have hw : Continuous (fun x => (weight 1 x : ℂ) * g x) :=
    (Complex.continuous_ofReal.comp (weight_cont 1)).mul hg.continuous
  unfold l2Norm
  rw [l2_sq hd, l2_sq hw]
  simp only [weight_sq, Real.rpow_one]
  have hi : Integrable (fun x => ‖deriv g x‖ ^ 2) := by
    have hcont : Continuous (fun x => ‖deriv g x‖ ^ 2) := hd.norm.pow 2
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hl.isCompact
    intro x hx
    simp [deriv_of_notMem_tsupport hx]
  have hj : Integrable (fun x => ‖g x‖ ^ 2 / (1 + x ^ 2)) := by
    apply ((hg.continuous.norm.pow 2).div (by fun_prop) (by intro x; positivity)
      : Continuous (fun x => ‖g x‖ ^ 2 / (1 + x ^ 2))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hl.isCompact
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact integral_add hi hj

private lemma squared_bound {b : ℝ} (h : b ∈ Admissible 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x in Icc (-1 : ℝ) 1, ‖halfDerivative g x‖ ^ 2 / (1 + x ^ 2) ^ b) ≤
        C * ∫ x, energy g x := by
  obtain ⟨_, c, hc, H⟩ := h
  refine ⟨(c : ℝ) ^ 2 * 2, by positivity, ?_⟩
  intro g hg hl
  let u := fun x => (weight b x : ℂ) * halfDerivative g x
  let v := fun x => (weight 1 x : ℂ) * g x
  have hu : Continuous u :=
    (Complex.continuous_ofReal.comp (weight_cont b)).mul (hd_cont hg hl)
  have hv : Continuous v :=
    (Complex.continuous_ofReal.comp (weight_cont 1)).mul hg.continuous
  have hkv : HasCompactSupport v := hl.mul_left (f := fun x => (weight 1 x : ℂ))
  have h₁ : l2Norm (deriv g) ≠ ⊤ :=
    ((hg.continuous_deriv (by simp)).memLp_of_hasCompactSupport hl.deriv).eLpNorm_ne_top
  have h₂ : l2Norm v ≠ ⊤ := (hv.memLp_of_hasCompactSupport hkv).eLpNorm_ne_top
  have hle : eLpNorm u 2 (volume.restrict (Icc (-1 : ℝ) 1)) ≤
      (c : ℝ≥0∞) * (l2Norm (deriv g) + l2Norm v) :=
    (eLpNorm_mono_measure u Measure.restrict_le_self).trans (H g hg hl)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add h₁ h₂] at hr
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [l2_sq hu, mul_pow] at hs
  simp only [u, weight_sq] at hs
  rw [energy_eq hg hl, mul_assoc]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change ((l2Norm (deriv g)).toReal + (l2Norm v).toReal) ^ 2 ≤
    2 * ((l2Norm (deriv g)).toReal ^ 2 + (l2Norm v).toReal ^ 2)
  nlinarith [sq_nonneg ((l2Norm (deriv g)).toReal - (l2Norm v).toReal)]

private lemma no_exponent : ¬ (Admissible 1).Nonempty := by
  rintro ⟨b, h⟩
  have hb := h.1
  obtain ⟨C, hC, H⟩ := squared_bound h
  obtain ⟨f, hf, hk, hz, hn⟩ := seed
  let d := ‖halfDerivative f 0‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hn)
  let A := ∫ x, cost f x
  let K := 2 * (d ^ 2 / (2 : ℝ) ^ b)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨n, hn'⟩ := exists_nat_gt (max 0 (C * A / K))
  obtain ⟨hn₀, hn₁⟩ := max_lt_iff.mp hn'
  obtain ⟨g, hg, hl, he, hclose⟩ := many_copies hf hk hz hn n
  have hlow : ∀ x ∈ Icc (-1 : ℝ) 1, n * d ≤ ‖halfDerivative g x‖ := by
    intro x hx
    have h := norm_sub_norm_le ((n : ℂ) * halfDerivative f 0) (halfDerivative g x)
    rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at h
    unfold d
    linarith [hclose x hx]
  have hu := H g hg hl
  have hle : (n : ℝ) * (n * K) ≤ n * (C * A) := by
    calc
      _ = 2 * ((n * d) ^ 2 / (2 : ℝ) ^ b) := by unfold K; ring
      _ ≤ _ := lower_bound hb (by positivity) hg hl hlow
      _ ≤ C * (∫ x, energy g x) := hu
      _ ≤ C * (n * A) := mul_le_mul_of_nonneg_left he hC.le
      _ = _ := by ring
  exact (mul_lt_mul_of_pos_left ((div_lt_iff₀ hK).mp hn₁) hn₀).not_ge hle

private lemma admissible_empty_of_ge_one {a : ℝ} (ha : 1 ≤ a) : Admissible a = ∅ := by
  ext b
  simp only [mem_empty_iff_false, iff_false]
  intro hb
  exact no_exponent ⟨b, admissible_mono_a ha hb⟩

/-! Part 3: Lower bound a / 2 ≤ b for 0 < a < 1 -/

private lemma fourierChar_eq_exp (y : ℝ) :
    (𝐞 y : ℂ) = Complex.exp (2 * Real.pi * Complex.I * y) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private def bump (L x₀ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f ((x - x₀) / L)

private lemma bump_smooth (hf : ContDiff ℝ ∞ f) (L x₀ : ℝ) : ContDiff ℝ ∞ (bump L x₀ f) :=
  hf.comp ((contDiff_id.sub contDiff_const).div_const L)

private lemma bump_compact (hk : HasCompactSupport f) (hL : 0 < L) (x₀ : ℝ) :
    HasCompactSupport (bump L x₀ f) := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-x₀)).trans (Homeomorph.mulLeft₀ L⁻¹ (inv_ne_zero hL.ne'))
  have h : bump L x₀ f = f ∘ e := by
    ext x
    change f ((x - x₀) / L) = f (L⁻¹ * (x + -x₀))
    congr 1
    field_simp [hL.ne']
    ring
  rw [h]
  exact hk.comp_homeomorph e

private lemma deriv_bump {L : ℝ} (hf : ContDiff ℝ ∞ f) (x₀ x : ℝ) :
    deriv (bump L x₀ f) x = (L : ℂ)⁻¹ * deriv f ((x - x₀) / L) := by
  have h1 : HasDerivAt (fun y : ℝ => (y - x₀) / L) L⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id' x).sub_const x₀).div_const L
  have h2 := ((hf.differentiable (by simp) ((x - x₀) / L)).hasDerivAt).scomp x h1
  change deriv (f ∘ fun y : ℝ => (y - x₀) / L) x = _
  rw [h2.deriv, Complex.real_smul, Complex.ofReal_inv]

private lemma ft_bump {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (x₀ u : ℝ) :
    𝓕 (bump L x₀ f) u = (L : ℂ) * (𝐞 (-(x₀ * u)) • 𝓕 f (L * u)) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h1 := Measure.integral_comp_mul_left
    (fun y : ℝ => 𝐞 (-((y + x₀) * u)) • f (y / L)) L
  rw [abs_of_pos (inv_pos.mpr hL), Complex.real_smul, Complex.ofReal_inv] at h1
  have h2 : (∫ x : ℝ, 𝐞 (-(x * u)) • f ((x - x₀) / L)) =
      ∫ y : ℝ, 𝐞 (-((y + x₀) * u)) • f (y / L) := by
    simpa [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun y : ℝ => 𝐞 (-(y * u)) • f ((y - x₀) / L)) x₀).symm
  unfold bump
  rw [h2]
  have hinv : (L : ℂ) * ((L : ℂ)⁻¹ * ∫ y : ℝ, 𝐞 (-((y + x₀) * u)) • f (y / L)) =
      ∫ y : ℝ, 𝐞 (-((y + x₀) * u)) • f (y / L) := by
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    exact mul_inv_cancel_left₀ hL' _
  rw [← hinv, ← h1]
  have hmul : (L : ℂ) * ∫ x : ℝ, 𝐞 (-((L * x + x₀) * u)) • f (L * x / L) =
      ∫ x : ℝ, (L : ℂ) * (𝐞 (-((L * x + x₀) * u)) • f (L * x / L)) :=
    (integral_const_mul (L : ℂ) _).symm
  rw [hmul]
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_div_cancel_left₀ y hL.ne']
  have hexp : (𝐞 (-((L * y + x₀) * u)) : ℂ) = 𝐞 (-(x₀ * u)) * 𝐞 (-(y * (L * u))) := by
    rw [fourierChar_eq_exp, fourierChar_eq_exp, fourierChar_eq_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp]
  ring

private lemma hd_bump {L : ℝ} (hL : 0 < L) (f : ℝ → ℂ) (x₀ x : ℝ) :
    halfDerivative (bump L x₀ f) x = (Real.sqrt L : ℂ)⁻¹ * halfDerivative f ((x - x₀) / L) := by
  change 𝓕⁻ (symbol (bump L x₀ f)) x = (Real.sqrt L : ℂ)⁻¹ * 𝓕⁻ (symbol f) ((x - x₀) / L)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq, Real.fourier_real_eq]
  let G : ℝ → ℂ := fun u => 𝐞 (-(u * -x)) • symbol (bump L x₀ f) u
  have h := Measure.integral_comp_mul_left G L⁻¹
  rw [inv_inv, abs_of_pos hL, Complex.real_smul] at h
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hsL' : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hsq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hL.le
  rw [← integral_const_mul]
  apply mul_left_cancel₀ hL'
  rw [← h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [G, symbol]
  rw [ft_bump hL, mul_inv_cancel_left₀ hL.ne']
  rw [show 2 * Real.pi * (L⁻¹ * v) = L⁻¹ * (2 * Real.pi * v) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hL), Real.sqrt_mul (inv_nonneg.mpr hL.le),
    Real.sqrt_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  simp only [Circle.smul_def, smul_eq_mul]
  have hexp : (𝐞 (-(L⁻¹ * v * -x)) : ℂ) * (𝐞 (-(x₀ * (L⁻¹ * v))) : ℂ) =
      (𝐞 (-(v * -((x - x₀) / L))) : ℂ) := by
    rw [fourierChar_eq_exp, fourierChar_eq_exp, fourierChar_eq_exp, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hL']; ring
  calc
    (𝐞 (-(L⁻¹ * v * -x)) : ℂ) * ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt |2 * Real.pi * v| : ℂ) *
        ((L : ℂ) * ((𝐞 (-(x₀ * (L⁻¹ * v))) : ℂ) * 𝓕 f v)))
      = (Real.sqrt L : ℂ)⁻¹ * (L : ℂ) * ((𝐞 (-(L⁻¹ * v * -x)) : ℂ) * (𝐞 (-(x₀ * (L⁻¹ * v))) : ℂ)) *
          ((Real.sqrt |2 * Real.pi * v| : ℂ) * 𝓕 f v) := by ring
    _ = (Real.sqrt L : ℂ) * ((𝐞 (-(v * -((x - x₀) / L))) : ℂ) *
          ((Real.sqrt |2 * Real.pi * v| : ℂ) * 𝓕 f v)) := by
          rw [hexp, ← hsq]; field_simp
    _ = (L : ℂ) * ((Real.sqrt L : ℂ)⁻¹ * ((𝐞 (-(v * -((x - x₀) / L))) : ℂ) *
          ((Real.sqrt |2 * Real.pi * v| : ℂ) * 𝓕 f v))) := by
          rw [← hsq]; field_simp

private lemma le_of_admissible {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : b ∈ Admissible a) :
    a / 2 ≤ b := by
  obtain ⟨hb0, c, hc, H⟩ := hb
  obtain ⟨f, hf, hk, _, hn⟩ := seed
  let d := ‖halfDerivative f 0‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.continuousAt_iff.mp
    ((hd_cont hf hk).continuousAt (x := 0)) d hd
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  obtain ⟨R₀, hR₀_gt, hsub⟩ := hk.isCompact.isBounded.subset_closedBall_lt (max 1 δ) 0
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (lt_max_of_lt_left zero_lt_one) hR₀_gt.le
  have hδ_le : δ ≤ R₀ := le_trans (le_max_right 1 δ) hR₀_gt.le
  let A₁ := ∫ y, ‖deriv f y‖ ^ 2
  let A₀ := ∫ y, ‖f y‖ ^ 2
  have hA₁_nonneg : 0 ≤ A₁ := integral_nonneg fun _ => sq_nonneg _
  have hA₀_nonneg : 0 ≤ A₀ := integral_nonneg fun _ => sq_nonneg _
  have hA₁_int : Integrable (fun y => ‖deriv f y‖ ^ 2) :=
    ((hf.continuous_deriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [deriv_of_notMem_tsupport hx])
  have hA₀_int : Integrable (fun y => ‖f y‖ ^ 2) :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  by_contra hlt
  push Not at hlt
  have hgap : 0 < a / 2 - b := by linarith
  let K_low := Real.sqrt (2 * δ * d ^ 2 / (5 : ℝ) ^ b)
  have hK_low : 0 < K_low := Real.sqrt_pos.mpr (by positivity)
  let K_rhs := (c : ℝ) * (Real.sqrt A₁ + (2 : ℝ) ^ a * Real.sqrt A₀)
  have h1ma : 0 < 1 - a := by linarith
  have hx0_exists : ∃ x₀ : ℝ, 2 ≤ x₀ ∧ R₀ * x₀ ^ a ≤ x₀ / 2 ∧
      K_rhs < K_low * x₀ ^ (a / 2 - b) := by
    let M₁ := (2 * R₀) ^ (1 / (1 - a))
    let M₂ := (max 1 ((K_rhs + 1) / K_low)) ^ (1 / (a / 2 - b))
    refine ⟨max 2 (max M₁ M₂) + 1, by linarith [le_max_left 2 (max M₁ M₂)], ?_, ?_⟩
    · set x₀ := max 2 (max M₁ M₂) + 1
      have hx0_pos : 0 < x₀ := by linarith [le_max_left 2 (max M₁ M₂)]
      have hx0_ge : M₁ ≤ x₀ := by linarith [le_max_left M₁ M₂, le_max_right 2 (max M₁ M₂)]
      have hpow : 2 * R₀ ≤ x₀ ^ (1 - a) := by
        have := Real.rpow_le_rpow (by positivity) hx0_ge h1ma.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ma.ne', Real.rpow_one] at this
      have hmul : 2 * R₀ * x₀ ^ a ≤ x₀ := by
        calc 2 * R₀ * x₀ ^ a ≤ x₀ ^ (1 - a) * x₀ ^ a :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx0_pos.le a)
          _ = x₀ ^ ((1 - a) + a) := (Real.rpow_add hx0_pos (1 - a) a).symm
          _ = x₀ := by ring_nf; exact Real.rpow_one x₀
      linarith
    · set x₀ := max 2 (max M₁ M₂) + 1
      have hx0_pos : 0 < x₀ := by linarith [le_max_left 2 (max M₁ M₂)]
      have hx0_ge : M₂ ≤ x₀ := by linarith [le_max_right M₁ M₂, le_max_right 2 (max M₁ M₂)]
      have hpow : max 1 ((K_rhs + 1) / K_low) ≤ x₀ ^ (a / 2 - b) := by
        have := Real.rpow_le_rpow (by positivity) hx0_ge hgap.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap.ne', Real.rpow_one] at this
      have hgt : (K_rhs + 1) / K_low ≤ x₀ ^ (a / 2 - b) := (le_max_right _ _).trans hpow
      have := (div_le_iff₀ hK_low).mp hgt
      linarith
  obtain ⟨x₀, hx0_ge2, hRL_le, hcontra⟩ := hx0_exists
  have hx0_pos : 0 < x₀ := by linarith
  let L := x₀ ^ a
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hx0_pos a
  let g := bump L x₀ f
  have hg : ContDiff ℝ ∞ g := bump_smooth hf L x₀
  have hkg : HasCompactSupport g := bump_compact hk hL_pos x₀
  have hH := H g hg hkg
  let u := fun x => (weight b x : ℂ) * halfDerivative g x
  let v := fun x => (weight a x : ℂ) * g x
  have hu : Continuous u := (Complex.continuous_ofReal.comp (weight_cont b)).mul (hd_cont hg hkg)
  have hv : Continuous v := (Complex.continuous_ofReal.comp (weight_cont a)).mul hg.continuous
  have hkv : HasCompactSupport v := hkg.mul_left (f := fun x => (weight a x : ℂ))
  have h₁ : l2Norm (deriv g) ≠ ⊤ :=
    ((hg.continuous_deriv (by simp)).memLp_of_hasCompactSupport hkg.deriv).eLpNorm_ne_top
  have h₂ : l2Norm v ≠ ⊤ := (hv.memLp_of_hasCompactSupport hkv).eLpNorm_ne_top
  have hle_I := (eLpNorm_mono_measure u (Measure.restrict_le_self (s := Icc (x₀ - δ * L) (x₀ + δ * L)))).trans hH
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩)) hle_I
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add h₁ h₂] at hr
  -- Compute upper bound on l2Norm (deriv g)
  have hderiv_sq : (l2Norm (deriv g)).toReal ^ 2 = x₀ ^ (-a) * A₁ := by
    unfold l2Norm
    rw [l2_sq (hg.continuous_deriv (by simp))]
    have hEq : (fun x => ‖deriv g x‖ ^ 2) = fun x => L⁻¹ ^ 2 * ‖deriv f ((x - x₀) / L)‖ ^ 2 := by
      ext x
      rw [deriv_bump hf, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hL_pos, mul_pow]
    rw [hEq, integral_const_mul]
    have hshift : (∫ x, ‖deriv f ((x - x₀) / L)‖ ^ 2) = ∫ y, ‖deriv f (L⁻¹ * y)‖ ^ 2 := by
      simpa [div_eq_inv_mul] using
        (integral_sub_right_eq_self (fun y => ‖deriv f (L⁻¹ * y)‖ ^ 2) x₀)
    rw [hshift, Measure.integral_comp_mul_left (fun y => ‖deriv f y‖ ^ 2) L⁻¹,
      inv_inv, abs_of_pos hL_pos, smul_eq_mul]
    have hLinv : L⁻¹ = x₀ ^ (-a) := by rw [Real.rpow_neg hx0_pos.le]
    rw [← hLinv]
    field_simp [hL_pos.ne']
    rfl
  have hderiv_le : (l2Norm (deriv g)).toReal ≤ x₀ ^ (-a / 2) * Real.sqrt A₁ := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hderiv_sq,
      Real.sqrt_mul (Real.rpow_nonneg hx0_pos.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0_pos.le]
    ring_nf; rfl
  -- Compute upper bound on l2Norm v
  have hv_sq : (l2Norm v).toReal ^ 2 ≤ ((2 : ℝ) ^ a * x₀ ^ (-a / 2)) ^ 2 * A₀ := by
    unfold l2Norm
    rw [l2_sq hv]
    have hpt : ∀ x, ‖v x‖ ^ 2 ≤ (2 : ℝ) ^ (2 * a) * x₀ ^ (-2 * a) * ‖g x‖ ^ 2 := by
      intro x
      simp only [v, weight_sq]
      by_cases hx : |(x - x₀) / L| ≤ R₀
      · have hdist : |x - x₀| ≤ R₀ * L := by
          rwa [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos] at hx
        have hx_low : x₀ / 2 ≤ x := by linarith [(abs_le.mp hdist).1]
        have h1x : (x₀ / 2) ^ 2 ≤ 1 + x ^ 2 := by nlinarith
        have hpow : (x₀ / 2) ^ (2 * a) ≤ (1 + x ^ 2) ^ a := by
          have := Real.rpow_le_rpow (by positivity) h1x ha0.le
          rwa [← Real.rpow_natCast (x₀ / 2) 2, ← Real.rpow_mul (by positivity),
            Nat.cast_ofNat] at this
        rw [div_eq_mul_inv, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hinv : ((1 + x ^ 2) ^ a)⁻¹ ≤ ((x₀ / 2) ^ (2 * a))⁻¹ :=
          inv_anti₀ (by positivity) hpow
        refine hinv.trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hx0_pos.le (by norm_num),
          mul_inv, Real.inv_rpow (by norm_num), inv_inv,
          ← Real.rpow_neg hx0_pos.le, neg_mul, mul_comm]
      · push Not at hx
        have hnot : (x - x₀) / L ∉ tsupport f := by
          intro hmem
          have hbnd := hsub hmem
          simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hbnd
          linarith
        have hgz : g x = 0 := by
          dsimp only [g, bump]
          exact image_eq_zero_of_notMem_tsupport hnot
        simp [hgz]
    have hg_sq_int : Integrable (fun x => ‖g x‖ ^ 2) :=
      (hg.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hkg.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    have hv_int : Integrable (fun x => ‖v x‖ ^ 2) :=
      (hv.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hkv.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    calc ∫ x, ‖v x‖ ^ 2
        ≤ ∫ x, (2 : ℝ) ^ (2 * a) * x₀ ^ (-2 * a) * ‖g x‖ ^ 2 :=
          integral_mono hv_int (hg_sq_int.const_mul _) hpt
      _ = (2 : ℝ) ^ (2 * a) * x₀ ^ (-2 * a) * ∫ x, ‖g x‖ ^ 2 := integral_const_mul _ _
      _ = (2 : ℝ) ^ (2 * a) * x₀ ^ (-2 * a) * (L * A₀) := by
          congr 1
          have hshift : (∫ x, ‖g x‖ ^ 2) = ∫ y, ‖f (L⁻¹ * y)‖ ^ 2 := by
            simpa [g, bump, div_eq_inv_mul] using
              (integral_sub_right_eq_self (fun y => ‖f (L⁻¹ * y)‖ ^ 2) x₀)
          rw [hshift, Measure.integral_comp_mul_left (fun y => ‖f y‖ ^ 2) L⁻¹,
            inv_inv, abs_of_pos hL_pos, smul_eq_mul]
      _ = ((2 : ℝ) ^ a * x₀ ^ (-a / 2)) ^ 2 * A₀ := by
          rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul_natCast hx0_pos.le]
          simp only [Nat.cast_ofNat]
          rw [show -a / 2 * 2 = -a by ring, show a * 2 = 2 * a by ring]
          have hmul : x₀ ^ (-2 * a) * L = x₀ ^ (-a) := by
            change x₀ ^ (-2 * a) * x₀ ^ a = x₀ ^ (-a)
            rw [← Real.rpow_add hx0_pos]
            congr 1; ring
          calc (2 : ℝ) ^ (2 * a) * x₀ ^ (-2 * a) * (L * A₀)
              = (2 : ℝ) ^ (2 * a) * (x₀ ^ (-2 * a) * L) * A₀ := by ring
            _ = (2 : ℝ) ^ (2 * a) * x₀ ^ (-a) * A₀ := by rw [hmul]
  have hv_le : (l2Norm v).toReal ≤ (2 : ℝ) ^ a * x₀ ^ (-a / 2) * Real.sqrt A₀ := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg]
    calc Real.sqrt ((l2Norm v).toReal ^ 2)
        ≤ Real.sqrt (((2 : ℝ) ^ a * x₀ ^ (-a / 2)) ^ 2 * A₀) := Real.sqrt_le_sqrt hv_sq
      _ = (2 : ℝ) ^ a * x₀ ^ (-a / 2) * Real.sqrt A₀ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Compute lower bound on LHS restricted to Icc (x₀ - δ * L) (x₀ + δ * L)
  have hlow_sq : (K_low * x₀ ^ (-b)) ^ 2 ≤ (eLpNorm u 2 (volume.restrict (Icc (x₀ - δ * L) (x₀ + δ * L)))).toReal ^ 2 := by
    rw [l2_sq hu]
    have hcont : Continuous (fun x => ‖u x‖ ^ 2) := hu.norm.pow 2
    have hpt : ∀ x ∈ Icc (x₀ - δ * L) (x₀ + δ * L),
        (d ^ 2 / ((5 : ℝ) ^ b * x₀ ^ (2 * b) * L)) ≤ ‖u x‖ ^ 2 := by
      intro x hx
      simp only [u, weight_sq]
      rw [hd_bump hL_pos, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hL_pos), mul_pow, inv_pow, Real.sq_sqrt hL_pos.le]
      have hy : dist ((x - x₀) / L) 0 < δ₀ := by
        have h1 : |x - x₀| ≤ δ * L := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 : |(x - x₀) / L| ≤ δ := by
          rwa [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
        rw [Real.dist_eq, sub_zero]
        unfold δ at h2
        linarith
      have hhd : d ≤ ‖halfDerivative f ((x - x₀) / L)‖ := by
        have hclose : ‖halfDerivative f ((x - x₀) / L) - halfDerivative f 0‖ ≤ d := by
          rw [← dist_eq_norm]
          exact (hnear hy).le
        have htri := norm_sub_norm_le (halfDerivative f 0) (halfDerivative f ((x - x₀) / L))
        rw [norm_sub_rev] at htri
        unfold d at *
        linarith
      have hx_up : |x| ≤ 2 * x₀ := by
        have hδL : δ * L ≤ R₀ * L := mul_le_mul_of_nonneg_right hδ_le hL_pos.le
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hRL_le, hδL]
      have h1x : 1 + x ^ 2 ≤ 5 * x₀ ^ 2 := by
        have hx2 : x ^ 2 ≤ 4 * x₀ ^ 2 := by nlinarith [abs_le.mp hx_up]
        nlinarith [hx0_ge2]
      have hpow : (1 + x ^ 2) ^ b ≤ (5 : ℝ) ^ b * x₀ ^ (2 * b) := by
        calc (1 + x ^ 2) ^ b ≤ (5 * x₀ ^ 2) ^ b := Real.rpow_le_rpow (by positivity) h1x hb0
          _ = (5 : ℝ) ^ b * (x₀ ^ 2) ^ b := Real.mul_rpow (by norm_num) (sq_nonneg x₀)
          _ = (5 : ℝ) ^ b * x₀ ^ (2 * b) := by
              rw [← Real.rpow_natCast x₀ 2, ← Real.rpow_mul hx0_pos.le]; norm_cast
      rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc d ^ 2 * (L * (1 + x ^ 2) ^ b)
          ≤ ‖halfDerivative f ((x - x₀) / L)‖ ^ 2 * (L * ((5 : ℝ) ^ b * x₀ ^ (2 * b))) := by
            gcongr
        _ = ‖halfDerivative f ((x - x₀) / L)‖ ^ 2 * ((5 : ℝ) ^ b * x₀ ^ (2 * b) * L) := by ring
    have hint_const : ∫ _x in Icc (x₀ - δ * L) (x₀ + δ * L),
        (d ^ 2 / ((5 : ℝ) ^ b * x₀ ^ (2 * b) * L)) = (K_low * x₀ ^ (-b)) ^ 2 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        show (x₀ + δ * L) - (x₀ - δ * L) = 2 * δ * L by ring,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      rw [mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_mul_natCast hx0_pos.le, Nat.cast_ofNat,
        show -b * 2 = -(2 * b) by ring, Real.rpow_neg hx0_pos.le]
      field_simp [hL_pos.ne']
    rw [← hint_const]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hcont.integrableOn_Icc
      measurableSet_Icc hpt
  have hlow : K_low * x₀ ^ (-b) ≤ (eLpNorm u 2 (volume.restrict (Icc (x₀ - δ * L) (x₀ + δ * L)))).toReal := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ K_low * x₀ ^ (-b)),
      ← Real.sqrt_sq ENNReal.toReal_nonneg]
    exact Real.sqrt_le_sqrt hlow_sq
  have hcomb : K_low * x₀ ^ (-b) ≤ K_rhs * x₀ ^ (-a / 2) := by
    calc K_low * x₀ ^ (-b)
        ≤ (c : ℝ) * ((l2Norm (deriv g)).toReal + (l2Norm v).toReal) := hlow.trans hr
      _ ≤ (c : ℝ) * (x₀ ^ (-a / 2) * Real.sqrt A₁ + (2 : ℝ) ^ a * x₀ ^ (-a / 2) * Real.sqrt A₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hderiv_le hv_le) c.coe_nonneg
      _ = K_rhs * x₀ ^ (-a / 2) := by unfold K_rhs; ring
  have hfin : K_low * x₀ ^ (a / 2 - b) ≤ K_rhs := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hx0_pos.le (a / 2))
    rw [mul_assoc, ← Real.rpow_add hx0_pos, show -b + a / 2 = a / 2 - b by ring,
      mul_assoc, ← Real.rpow_add hx0_pos, show -a / 2 + a / 2 = 0 by ring,
      Real.rpow_zero, mul_one] at hmul
    exact hmul
  linarith


private lemma plancherel_eLpNorm {h : ℝ → ℂ} (h1 : Integrable h volume) (h2 : MemLp h 2 volume) :
    eLpNorm (𝓕 h) 2 volume = eLpNorm h 2 volume := by
  let h₂ : Lp (α := ℝ) ℂ 2 := h2.toLp h
  let H : Lp (α := ℝ) ℂ 2 := 𝓕 h₂
  have hH_ae : (H : ℝ → ℂ) =ᵐ[volume] 𝓕 h := by
    have hcont : Continuous (𝓕 h) := ft_cont h1
    have hloc : LocallyIntegrable (fun x : ℝ => H x - 𝓕 h x) volume :=
      ((Lp.memLp H).locallyIntegrable one_le_two).sub hcont.locallyIntegrable
    have hzero : (fun x : ℝ => H x - 𝓕 h x) =ᵐ[volume] 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      intro φ hφ_smooth hφ_cpt
      have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
      let ψ : SchwartzMap ℝ ℂ := hψ_cpt.toSchwartzMap hψ_smooth
      have hψ_int : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
      have h1' : Integrable (fun x : ℝ => (ψ x) * (H x)) volume :=
        (ψ.memLp 2 volume).integrable_mul (Lp.memLp H)
      have h2' : Integrable (fun x : ℝ => (ψ x) * (𝓕 h x)) volume := by
        have hbd : ∀ x : ℝ, ‖𝓕 h x‖ ≤ ∫ u : ℝ, ‖h u‖ := fun x =>
          VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) h x
        refine (hψ_int.norm.mul_const (∫ u : ℝ, ‖h u‖)).mono'
          (ψ.continuous.mul hcont).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
      have hsub : (∫ x : ℝ, φ x • (H x - 𝓕 h x)) =
          (∫ x : ℝ, ψ x * H x) - (∫ x : ℝ, ψ x * 𝓕 h x) := by
        have heq : (fun x : ℝ => φ x • (H x - 𝓕 h x)) =
            fun x : ℝ => ψ x * H x - ψ x * 𝓕 h x := by
          ext x
          change (φ x : ℂ) * (H x - 𝓕 h x) = (φ x : ℂ) * H x - (φ x : ℂ) * 𝓕 h x
          ring
        rw [heq, integral_sub h1' h2']
      rw [hsub, sub_eq_zero]
      have hLHS : (∫ x : ℝ, ψ x * H x) = (H : TemperedDistribution ℝ ℂ) ψ := by
        rw [Lp.toTemperedDistribution_apply]; rfl
      have hF : (H : TemperedDistribution ℝ ℂ) ψ = ∫ u : ℝ, (𝓕 ψ) u * h u := by
        rw [show (H : TemperedDistribution ℝ ℂ) = 𝓕 (h₂ : TemperedDistribution ℝ ℂ) from
          (Lp.fourier_toTemperedDistribution_eq h₂).symm]
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with u hu
        simp [h₂, hu, smul_eq_mul]
      have hflip : (∫ u : ℝ, (𝓕 ψ) u * h u) = ∫ x : ℝ, ψ x * 𝓕 h x := by
        have hf := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ ℝ)
          (f := (ψ : ℝ → ℂ)) (g := h)
          Real.continuous_fourierChar (innerSL ℝ).continuous₂ hψ_int h1
        have hLflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by ext; simp
        rw [hLflip] at hf
        simp only [SchwartzMap.fourier_coe]
        simpa [smul_eq_mul, VectorFourier.fourierIntegral, Real.fourier_eq] using hf
      rw [hLHS, hF, hflip]
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  have hnorm : eLpNorm (H : ℝ → ℂ) 2 volume = eLpNorm h 2 volume := by
    have h1' : ‖H‖ = ‖h₂‖ := Lp.norm_fourier_eq h₂
    rw [Lp.norm_def, Lp.norm_def] at h1'
    have h2' : eLpNorm (H : ℝ → ℂ) 2 volume = eLpNorm (h₂ : ℝ → ℂ) 2 volume :=
      (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top H) (Lp.eLpNorm_ne_top h₂)).mp h1'
    rw [h2']
    exact eLpNorm_congr_ae h2.coeFn_toLp
  rw [← eLpNorm_congr_ae hH_ae, hnorm]

private lemma plancherel_sq {h : ℝ → ℂ} (hc : Continuous h) (h1 : Integrable h volume)
    (h2 : MemLp h 2 volume) :
    ∫ x, ‖𝓕 h x‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  rw [← l2_sq (ft_cont h1), ← l2_sq hc, plancherel_eLpNorm h1 h2]

private lemma hd_l2_eq_sym (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∫ x, ‖halfDerivative f x‖ ^ 2 = ∫ ξ, ‖symbol f ξ‖ ^ 2 := by
  have h1 : (fun x => ‖halfDerivative f x‖ ^ 2) = fun x => ‖𝓕 (symbol f) (-1 * x)‖ ^ 2 := by
    ext x
    change ‖𝓕⁻ (symbol f) x‖ ^ 2 = _
    rw [Real.fourierInv_eq_fourier_neg, neg_one_mul]
  rw [h1, Measure.integral_comp_mul_left (fun x => ‖𝓕 (symbol f) x‖ ^ 2) (-1)]
  rw [inv_neg, inv_one, abs_neg, abs_one, one_smul]
  exact plancherel_sq (sym_cont hf.continuous hk) (sym_int hf hk) (sym_memLp2 hf hk)

private lemma ft_deriv (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (ξ : ℝ) :
    𝓕 (deriv f) ξ = (2 * Real.pi * Complex.I * ξ) * 𝓕 f ξ := by
  obtain ⟨R, hR, hsub⟩ := hk.isCompact.isBounded.subset_closedBall_lt 1 0
  have hR_pos : 0 < R := by linarith
  let R' := R + 1
  have hR'_pos : 0 < R' := by linarith
  have hnot_out : ∀ x : ℝ, x ∉ Ioc (-R') R' → f x = 0 ∧ deriv f x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport f := by
      intro hmem
      have hbnd : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hmem
      exact hx ⟨by linarith [(abs_le.mp hbnd).1], by linarith [(abs_le.mp hbnd).2]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, deriv_of_notMem_tsupport hnot⟩
  have hf_R' : f R' = 0 := by
    have hnot : R' ∉ tsupport f := by
      intro hmem
      have hbnd : |R'| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hmem
      linarith [(abs_le.mp hbnd).2]
    exact image_eq_zero_of_notMem_tsupport hnot
  have hf_negR' : f (-R') = 0 := (hnot_out (-R') (by simp)).1
  let c : ℂ := -(2 * Real.pi * Complex.I * ξ)
  let u : ℝ → ℂ := fun x => Complex.exp (c * x)
  have hu_eq : ∀ x (z : ℂ), 𝐞 (-(x * ξ)) • z = u x * z := by
    intro x z
    simp only [Circle.smul_def, smul_eq_mul, fourierChar_eq_exp, u, c]
    congr 2
    push_cast
    ring
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  simp_rw [hu_eq]
  have h1 : (∫ x : ℝ, u x * deriv f x) = ∫ x in (-R')..R', u x * deriv f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [(hnot_out x hx).2]).symm
  have h2 : (∫ x : ℝ, u x * f x) = ∫ x in (-R')..R', u x * f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [(hnot_out x hx).1]).symm
  rw [h1, h2]
  have hu_deriv : ∀ x ∈ uIcc (-R') R', HasDerivAt u (c * u x) x := by
    intro x _
    have hd1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [u, mul_comm] using hd1.cexp
  have hf_deriv : ∀ x ∈ uIcc (-R') R', HasDerivAt f (deriv f x) x := fun x _ =>
    (hf.differentiable (by simp) x).hasDerivAt
  have hu'_int : IntervalIntegrable (fun x => c * u x) volume (-R') R' :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hf'_int : IntervalIntegrable (deriv f) volume (-R') R' :=
    (hf.continuous_deriv (by simp)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hf_deriv hu'_int hf'_int]
  rw [hf_R', hf_negR', mul_zero, mul_zero, sub_zero, zero_sub]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  simp only [c, neg_mul, neg_neg]
  ring

private lemma hd_interp_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖halfDerivative f x‖ ^ 2 ≤
      (1 / 2 : ℝ) * t ^ (-2 : ℤ) * (∫ x, ‖deriv f x‖ ^ 2) +
      (1 / 2 : ℝ) * t ^ (2 : ℤ) * (∫ x, ‖f x‖ ^ 2) := by
  rw [hd_l2_eq_sym hf hk]
  have h1 : Integrable (fun ξ => ‖symbol f ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (sym_cont hf.continuous hk).aestronglyMeasurable).mp
      (sym_memLp2 hf hk)
  have hF_int : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (ft_cont (hf.continuous.integrable_of_hasCompactSupport hk)).aestronglyMeasurable).mp
      ((hk.toSchwartzMap hf |> 𝓕).memLp 2 volume)
  have hFd_int : Integrable (fun ξ => ‖𝓕 (deriv f) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm
      (ft_cont ((hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hk.deriv)).aestronglyMeasurable).mp
      ((hk.deriv.toSchwartzMap (contDiff_infty_iff_deriv.mp hf).2 |> 𝓕).memLp 2 volume)
  have hle : ∫ ξ, ‖symbol f ξ‖ ^ 2 ≤
      ∫ ξ, ((1 / 2 : ℝ) * t ^ (-2 : ℤ) * ‖𝓕 (deriv f) ξ‖ ^ 2 +
            (1 / 2 : ℝ) * t ^ (2 : ℤ) * ‖𝓕 f ξ‖ ^ 2) := by
    apply integral_mono h1 ((hFd_int.const_mul _).add (hF_int.const_mul _))
    intro ξ
    dsimp only
    simp only [Pi.add_apply]
    have hsym : ‖symbol f ξ‖ ^ 2 = |2 * Real.pi * ξ| * ‖𝓕 f ξ‖ ^ 2 := by
      simp only [symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _)]
    have hfd : ‖𝓕 (deriv f) ξ‖ = |2 * Real.pi * ξ| * ‖𝓕 f ξ‖ := by
      rw [ft_deriv hf hk ξ, norm_mul]
      congr 1
      have : 2 * Real.pi * Complex.I * (ξ : ℂ) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hsym, hfd, mul_pow, zpow_neg, zpow_two]
    have ht' : t ≠ 0 := ht.ne'
    have hsq : 0 ≤ (t⁻¹ * (|2 * Real.pi * ξ| * ‖𝓕 f ξ‖) - t * ‖𝓕 f ξ‖) ^ 2 := sq_nonneg _
    have hexp : (t⁻¹ * (|2 * Real.pi * ξ| * ‖𝓕 f ξ‖) - t * ‖𝓕 f ξ‖) ^ 2 =
        (t * t)⁻¹ * (|2 * Real.pi * ξ| ^ 2 * ‖𝓕 f ξ‖ ^ 2) -
        2 * (|2 * Real.pi * ξ| * ‖𝓕 f ξ‖ ^ 2) + (t * t) * ‖𝓕 f ξ‖ ^ 2 := by
      field_simp [ht']; ring
    linarith
  calc ∫ ξ, ‖symbol f ξ‖ ^ 2
      ≤ ∫ ξ, ((1 / 2 : ℝ) * t ^ (-2 : ℤ) * ‖𝓕 (deriv f) ξ‖ ^ 2 +
              (1 / 2 : ℝ) * t ^ (2 : ℤ) * ‖𝓕 f ξ‖ ^ 2) := hle
    _ = (1 / 2 : ℝ) * t ^ (-2 : ℤ) * (∫ ξ, ‖𝓕 (deriv f) ξ‖ ^ 2) +
        (1 / 2 : ℝ) * t ^ (2 : ℤ) * (∫ ξ, ‖𝓕 f ξ‖ ^ 2) := by
        rw [integral_add (hFd_int.const_mul _) (hF_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (1 / 2 : ℝ) * t ^ (-2 : ℤ) * (∫ x, ‖deriv f x‖ ^ 2) +
        (1 / 2 : ℝ) * t ^ (2 : ℤ) * (∫ x, ‖f x‖ ^ 2) := by
        rw [plancherel_sq (hf.continuous_deriv (by simp))
              ((hf.continuous_deriv (by simp)).integrable_of_hasCompactSupport hk.deriv)
              ((hf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hk.deriv),
            plancherel_sq hf.continuous
              (hf.continuous.integrable_of_hasCompactSupport hk)
              (hf.continuous.memLp_of_hasCompactSupport hk)]

/-! Sub-lemma 4.2: Poisson kernel and off-support pointwise bound -/

private lemma exp_abs_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : ℝ => Real.exp (-c * |ξ|)) := by
  have h1 : IntegrableOn (fun ξ : ℝ => Real.exp (-c * ξ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h1' : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |ξ|)) (Ioi 0) :=
    h1.congr_fun (fun ξ hξ => by rw [abs_of_pos hξ]) measurableSet_Ioi
  have h2 : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |ξ|)) (Iic 0) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have hcomp : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |-ξ|)) (Iio 0) := by
      rw [← hpre]
      exact h1'.comp_neg
    have hcongr : IntegrableOn (fun ξ : ℝ => Real.exp (-c * |ξ|)) (Iio 0) := by
      simpa [abs_neg] using hcomp
    exact hcongr.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion : Ioi (0 : ℝ) ∪ Iic 0 = univ := by ext x; simp
  rw [← integrableOn_univ, ← hunion]
  exact h1'.union h2

private lemma poisson_integral {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ∫ ξ : ℝ, 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) =
      (((1 / Real.pi) * (t / (t ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : Integrable (fun ξ : ℝ => 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) := by
    have hcont : Continuous (fun ξ : ℝ => 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) :=
      (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id)).smul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)))
    refine (exp_abs_integrable (show 0 < 2 * Real.pi * t by positivity)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    ring_nf; rfl
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
  rw [hcompl]
  let a₁ : ℂ := -(2 * Real.pi * t : ℝ) + (2 * Real.pi * z : ℝ) * Complex.I
  let a₂ : ℂ := -(2 * Real.pi * t : ℝ) - (2 * Real.pi * z : ℝ) * Complex.I
  have ha₁ : a₁.re < 0 := by simp [a₁]; positivity
  have ha₂ : a₂.re < 0 := by simp [a₂]; positivity
  have hIoi : (∫ ξ in Ioi (0 : ℝ), 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) =
      -1 / a₁ := by
    have hcongr : EqOn (fun ξ : ℝ => 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ))
        (fun ξ : ℝ => Complex.exp (a₁ * ξ)) (Ioi 0) := by
      intro ξ hξ
      have hξ0 : 0 < ξ := mem_Ioi.mp hξ
      simp only [Circle.smul_def, smul_eq_mul, fourierChar_eq_exp, abs_of_pos hξ0,
        Complex.ofReal_exp, ← Complex.exp_add, a₁]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi ha₁ 0]
    simp
  have hIic : (∫ ξ in Iic (0 : ℝ), 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) =
      -1 / a₂ := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    have hneg : (∫ ξ in Iio (0 : ℝ), 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) =
        ∫ ξ in Ioi (0 : ℝ), 𝐞 (z * (-ξ)) • (Real.exp (-2 * Real.pi * t * |-ξ|) : ℂ) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have h := Measure.integral_comp_mul_left
        (fun ξ : ℝ => (Iio (0 : ℝ)).indicator
          (fun ξ : ℝ => 𝐞 (z * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) ξ) (-1)
      rw [inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
      simp only [neg_one_mul] at h
      rw [← h]
      apply integral_congr_ae
      filter_upwards with ξ
      by_cases hξ : 0 < ξ
      · have hnegξ : -ξ < 0 := by linarith
        simp [indicator, hξ, hnegξ]
      · have hnegξ : ¬ (-ξ < 0) := by linarith
        simp [indicator, hξ, hnegξ]
    rw [hneg]
    have hcongr : EqOn (fun ξ : ℝ => 𝐞 (z * (-ξ)) • (Real.exp (-2 * Real.pi * t * |-ξ|) : ℂ))
        (fun ξ : ℝ => Complex.exp (a₂ * ξ)) (Ioi 0) := by
      intro ξ hξ
      have hξ0 : 0 < ξ := mem_Ioi.mp hξ
      simp only [Circle.smul_def, smul_eq_mul, fourierChar_eq_exp, abs_neg, abs_of_pos hξ0,
        Complex.ofReal_exp, ← Complex.exp_add, a₂]
      congr 1; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi ha₂ 0]
    simp
  rw [hIoi, hIic]
  have ha₁_ne : a₁ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have ha₂_ne : a₂ ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hdenom : (t ^ 2 + z ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < t ^ 2 + z ^ 2).ne'
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast
  field_simp [ha₁_ne, ha₂_ne, hdenom, hpi']
  simp only [a₁, a₂]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma c1_integrable :
    IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).1
    refine hdom.mono' ?_ ?_
    · exact (Measurable.mul (by fun_prop) (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h1 : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      have h2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg hu0.le _))]
      calc (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))
          ≤ u * u ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _)
        _ = u ^ (1 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = u ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hu0]; norm_num
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · exact (Measurable.mul (by fun_prop) (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have h1 : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      have h2 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
      rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg hu0.le _))]
      simpa using mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _)

private def c1 : ℝ := ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))

private lemma c1_pos : 0 < c1 := by
  unfold c1
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))) ∩ Ioi 0 := by
      intro u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      refine ⟨?_, hu⟩
      simp only [Function.mem_support]
      have h1 : 0 < 1 - Real.exp (-u) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]
      exact (mul_pos h1 (Real.rpow_pos_of_pos hu0 _)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have h1 : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
    exact mul_nonneg h1 (Real.rpow_nonneg hu0.le _)
  · exact c1_integrable

private lemma c1_sqrt_eq {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * r)) * t ^ (-(3 / 2 : ℝ)) = c1 * Real.sqrt r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have h := integral_comp_mul_left_Ioi
      (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))) 0 hr_pos
    rw [mul_zero, smul_eq_mul] at h
    have hEq : EqOn (fun t : ℝ => (1 - Real.exp (-(r * t))) * (r * t) ^ (-(3 / 2 : ℝ)))
        (fun t : ℝ => r ^ (-(3 / 2 : ℝ)) * ((1 - Real.exp (-t * r)) * t ^ (-(3 / 2 : ℝ)))) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [Real.mul_rpow hr_pos.le (mem_Ioi.mp ht).le, mul_comm r t]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul] at h
    have hne : r ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hmul : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * r)) * t ^ (-(3 / 2 : ℝ)) =
        (r ^ (-(3 / 2 : ℝ)))⁻¹ * (r⁻¹ * c1) := by
      change _ = (r ^ (-(3 / 2 : ℝ)))⁻¹ * (r⁻¹ * ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ)))
      rw [← h, inv_mul_cancel_left₀ hne]
    rw [hmul, ← Real.rpow_neg hr_pos.le, neg_neg, ← Real.rpow_neg_one, ← mul_assoc,
      ← Real.rpow_add hr_pos]
    rw [show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, mul_comm]

private lemma c1_scaled_integrable {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * r)) * t ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have hcomp : IntegrableOn (fun t : ℝ => (1 - Real.exp (-(r * t))) * (r * t) ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have h1 : Integrable (fun t : ℝ => (Ioi (0 : ℝ)).indicator
          (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-(3 / 2 : ℝ))) (r * t)) :=
        ((integrable_indicator_iff measurableSet_Ioi).mpr c1_integrable).comp_mul_left' hr_pos.ne'
      refine h1.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : 0 < t
      · have hrt : 0 < r * t := mul_pos hr_pos ht
        simp [indicator, ht, hrt]
      · have hrt : ¬ (0 < r * t) := fun h => ht (pos_of_mul_pos_right h hr_pos.le)
        simp [indicator, ht, hrt]
    have hcongr : EqOn (fun t : ℝ => (1 - Real.exp (-t * r)) * t ^ (-(3 / 2 : ℝ)))
        (fun t : ℝ => r ^ (3 / 2 : ℝ) * ((1 - Real.exp (-(r * t))) * (r * t) ^ (-(3 / 2 : ℝ)))) (Ioi 0) := by
      intro t ht
      dsimp only
      rw [Real.mul_rpow hr_pos.le (mem_Ioi.mp ht).le, show -t * r = -(r * t) by ring]
      have hmul : r ^ (3 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 - Real.exp (-(r * t))) * t ^ (-(3 / 2 : ℝ))
          = (r ^ (3 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) * ((1 - Real.exp (-(r * t))) * t ^ (-(3 / 2 : ℝ))) := by
            rw [hmul, one_mul]
        _ = _ := by ring
    exact IntegrableOn.congr_fun (Integrable.const_mul hcomp (r ^ (3 / 2 : ℝ)))
      hcongr.symm measurableSet_Ioi

private lemma c2_integrable :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + 1)) (Ioi 0) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).1
    refine hdom.mono' (Measurable.div (measurable_id.pow_const _) (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs.1.le _) (by positivity))]
    exact div_le_self (Real.rpow_nonneg hs.1.le _) (by nlinarith [sq_nonneg s])
  · have hdom : IntegrableOn (fun s : ℝ => s ^ (-(5 / 2 : ℝ))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) zero_lt_one
    refine hdom.mono' (Measurable.div (measurable_id.pow_const _) (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hs0.le _) (by positivity))]
    calc s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + 1)
        ≤ s ^ (-(1 / 2 : ℝ)) / s ^ 2 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hs0.le _) (by positivity) (by linarith)
      _ = s ^ (-(1 / 2 : ℝ)) / s ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = s ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_sub hs0]; norm_num

private def c2 : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + 1)

private lemma c2_nonneg : 0 ≤ c2 :=
  setIntegral_nonneg measurableSet_Ioi fun s hs =>
    div_nonneg (Real.rpow_nonneg hs.le _) (by positivity)

private lemma c2_scaled {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2) = d ^ (-(3 / 2 : ℝ)) * c2 := by
  have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd
  have hcomp_int : IntegrableOn (fun t : ℝ => (d⁻¹ * t) ^ (-(1 / 2 : ℝ)) / ((d⁻¹ * t) ^ 2 + 1)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have h1 : Integrable (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + 1)) (d⁻¹ * t)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr c2_integrable).comp_mul_left' hd_inv.ne'
    refine h1.congr (Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · have hdt : 0 < d⁻¹ * t := mul_pos hd_inv ht
      simp [indicator, ht, hdt]
    · have hdt : ¬ (0 < d⁻¹ * t) := fun h => ht (pos_of_mul_pos_right h hd_inv.le)
      simp [indicator, ht, hdt]
  have hEq : EqOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2))
      (fun t : ℝ => d ^ (-(5 / 2 : ℝ)) * ((d⁻¹ * t) ^ (-(1 / 2 : ℝ)) / ((d⁻¹ * t) ^ 2 + 1))) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [Real.mul_rpow hd_inv.le (mem_Ioi.mp ht).le, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg]
    have h1 : (d⁻¹ * t) ^ 2 + 1 = (d ^ 2)⁻¹ * (t ^ 2 + d ^ 2) := by
      field_simp [hd.ne']
    rw [h1]
    have hpow : d ^ (-(5 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) * d ^ 2 = 1 := by
      rw [← Real.rpow_add hd, ← Real.rpow_two, ← Real.rpow_add hd]
      norm_num
    field_simp [hd.ne', (show t ^ 2 + d ^ 2 ≠ 0 by positivity)]
    calc t ^ (-(1 / 2 : ℝ)) = 1 * t ^ (-(1 / 2 : ℝ)) := (one_mul _).symm
      _ = (d ^ (-(5 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) * d ^ 2) * t ^ (-(1 / 2 : ℝ)) := by rw [hpow]
      _ = _ := by ring
  refine ⟨IntegrableOn.congr_fun (Integrable.const_mul hcomp_int _) hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul]
  have hsc := integral_comp_mul_left_Ioi
    (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) / (s ^ 2 + 1)) 0 hd_inv
  rw [mul_zero, inv_inv, smul_eq_mul] at hsc
  rw [hsc, ← mul_assoc]
  have hd_pow : d ^ (-(5 / 2 : ℝ)) * d = d ^ (-(3 / 2 : ℝ)) := by
    calc d ^ (-(5 / 2 : ℝ)) * d = d ^ (-(5 / 2 : ℝ)) * d ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = d ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hd]; norm_num
  rw [hd_pow]
  rfl

private def cKer : ℝ := c2 / (Real.pi * c1)

private lemma cKer_nonneg : 0 ≤ cKer := by
  unfold cKer
  exact div_nonneg c2_nonneg (mul_nonneg Real.pi_pos.le c1_pos.le)

private lemma hd_off_support_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {x d : ℝ} (hd : 0 < d) (hfar : ∀ y : ℝ, |x - y| < d → f y = 0) :
    ‖halfDerivative f x‖ ≤ cKer * d ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  have hfx0 : f x = 0 := hfar x (by simpa using hd)
  have hf_int : Integrable f := hf.continuous.integrable_of_hasCompactSupport hk
  have hFf_int : Integrable (𝓕 f) := (hk.toSchwartzMap hf |> 𝓕).integrable
  -- Step 1: Fubini 1
  let F : ℝ → ℝ → ℂ := fun ξ t =>
    (((1 - Real.exp (-t * |2 * Real.pi * ξ|)) * t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
      (𝐞 (x * ξ) • 𝓕 f ξ)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    unfold Function.uncurry F
    refine AEStronglyMeasurable.mul ?_ ?_
    · have hm : Measurable (fun p : ℝ × ℝ =>
          (((1 - Real.exp (-p.2 * |2 * Real.pi * p.1|)) * p.2 ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by
        refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
        · exact measurable_const.sub (Real.measurable_exp.comp
            ((measurable_snd.neg).mul (measurable_abs.comp (measurable_const.mul measurable_fst))))
        · exact measurable_snd.pow_const _
      exact hm.aestronglyMeasurable
    · have hc : Continuous (fun p : ℝ × ℝ => 𝐞 (x * p.1) • 𝓕 f p.1) :=
        (Real.continuous_fourierChar.comp (continuous_const.mul continuous_fst)).smul
          ((ft_cont hf_int).comp continuous_fst)
      exact hc.aestronglyMeasurable
  have hF_int_prod : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
    · have hsc := c1_scaled_integrable (abs_nonneg (2 * Real.pi * ξ))
      have h1 : IntegrableOn (fun t : ℝ => (((1 - Real.exp (-t * |2 * Real.pi * ξ|)) *
          t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) (Ioi 0) :=
        Complex.ofRealCLM.integrable_comp hsc
      exact h1.mul_const (𝐞 (x * ξ) • 𝓕 f ξ)
    · have hnorm_eq : (fun ξ : ℝ => ∫ t in Ioi (0 : ℝ), ‖F ξ t‖) =
          fun ξ : ℝ => c1 * ‖symbol f ξ‖ := by
        ext ξ
        have hEq : EqOn (fun t : ℝ => ‖F ξ t‖)
            (fun t : ℝ => ((1 - Real.exp (-t * |2 * Real.pi * ξ|)) * t ^ (-(3 / 2 : ℝ))) * ‖𝓕 f ξ‖) (Ioi 0) := by
          intro t ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          dsimp only [F]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.smul_def, smul_eq_mul,
            norm_mul, Circle.norm_coe, one_mul]
          have h1 : 0 ≤ 1 - Real.exp (-t * |2 * Real.pi * ξ|) := by
            have : -t * |2 * Real.pi * ξ| ≤ 0 := by nlinarith [ht0.le, abs_nonneg (2 * Real.pi * ξ)]
            linarith [Real.exp_le_one_iff.mpr this]
          rw [abs_of_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht0.le _))]
        rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_mul_const,
          c1_sqrt_eq (abs_nonneg _)]
        simp only [symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      change Integrable (fun ξ : ℝ => ∫ t in Ioi (0 : ℝ), ‖F ξ t‖) volume
      rw [hnorm_eq]
      exact (sym_int hf hk).norm.const_mul c1
  have hFub1 : (c1 : ℂ) * halfDerivative f x = ∫ t in Ioi (0 : ℝ), ∫ ξ : ℝ, F ξ t := by
    rw [← integral_integral_swap hF_int_prod]
    change (c1 : ℂ) * 𝓕⁻ (symbol f) x = _
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [show -(ξ * -x) = x * ξ by ring]
    dsimp only [F, symbol]
    rw [integral_mul_const, integral_complex_ofReal, c1_sqrt_eq (abs_nonneg _)]
    simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]
    ring
  -- Step 2: Evaluate inner ξ-integral for each t > 0
  have hinner : ∀ t : ℝ, 0 < t →
      (∫ ξ : ℝ, F ξ t) =
        -((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ y : ℝ, (((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y := by
    intro t ht
    have hsplit : (fun ξ : ℝ => F ξ t) = fun ξ : ℝ =>
        ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((𝐞 (x * ξ) • 𝓕 f ξ) -
            (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) • 𝓕 f ξ)) := by
      ext ξ
      simp only [F]
      have habs : -t * |2 * Real.pi * ξ| = -2 * Real.pi * t * |ξ| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        ring
      rw [habs]
      push_cast
      ring
    rw [hsplit, integral_const_mul]
    have hcont1 : Continuous (fun ξ : ℝ => 𝐞 (x * ξ) • 𝓕 f ξ) :=
      (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id)).smul (ft_cont hf_int)
    have hterm1_int : Integrable (fun ξ : ℝ => 𝐞 (x * ξ) • 𝓕 f ξ) := by
      refine hFf_int.norm.mono' hcont1.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
    have hcont2 : Continuous (fun ξ : ℝ =>
        (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) • 𝓕 f ξ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).mul hcont1
    have hterm2_int : Integrable (fun ξ : ℝ =>
        (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) • 𝓕 f ξ)) := by
      refine hFf_int.norm.mono' hcont2.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Circle.smul_def, smul_eq_mul, Circle.norm_coe, one_mul]
      have hnonpos : -2 * Real.pi * t * |ξ| ≤ 0 := by
        have hpos : 0 ≤ 2 * Real.pi * t * |ξ| := by positivity
        linarith
      have hle1 : Real.exp (-2 * Real.pi * t * |ξ|) ≤ 1 := Real.exp_le_one_iff.mpr hnonpos
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    rw [integral_sub hterm1_int hterm2_int]
    have hterm1 : (∫ ξ : ℝ, 𝐞 (x * ξ) • 𝓕 f ξ) = 0 := by
      have hinv := hf.continuous.fourierInv_fourier_eq hf_int hFf_int
      have hval := congrFun hinv x
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq] at hval
      simpa [neg_mul_neg, mul_comm] using hval.trans hfx0
    rw [hterm1, zero_sub, mul_neg, ← neg_mul]
    congr 1
    -- Fubini 2 for the second term
    let G : ℝ → ℝ → ℂ := fun ξ y =>
      (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) • (𝐞 (-(y * ξ)) • f y))
    have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * Real.pi * t * |p.1|) * ‖f p.2‖)
          (volume.prod volume) := by
        have h := (exp_abs_integrable (by positivity : 0 < 2 * Real.pi * t)).mul_prod hf_int.norm
        simpa [neg_mul] using h
      have hG_cont : Continuous (Function.uncurry G) := by
        unfold Function.uncurry G
        refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp continuous_fst)))).mul ?_
        refine (Real.continuous_fourierChar.comp (continuous_const.mul continuous_fst)).smul ?_
        exact (Real.continuous_fourierChar.comp (continuous_snd.mul continuous_fst).neg).smul
          (hf.continuous.comp continuous_snd)
      refine hdom.mono' hG_cont.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), Circle.smul_def, smul_eq_mul, Circle.norm_coe, one_mul]
      rfl
    have hG_eq : (∫ ξ : ℝ, (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) • 𝓕 f ξ)) =
        ∫ ξ : ℝ, ∫ y : ℝ, G ξ y := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [Real.fourier_real_eq]
      simp only [G, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rw [hG_eq, integral_integral_swap hG_int]
    apply integral_congr_ae
    filter_upwards with y
    have hG_y : (fun ξ : ℝ => G ξ y) =
        fun ξ : ℝ => (𝐞 ((x - y) * ξ) • (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) * f y := by
      ext ξ
      simp only [G, Circle.smul_def, smul_eq_mul]
      have hexp : (𝐞 (x * ξ) : ℂ) * (𝐞 (-(y * ξ)) : ℂ) = (𝐞 ((x - y) * ξ) : ℂ) := by
        rw [fourierChar_eq_exp, fourierChar_eq_exp, fourierChar_eq_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ) * (𝐞 (x * ξ) * (𝐞 (-(y * ξ)) * f y))
          = ((𝐞 (x * ξ) * 𝐞 (-(y * ξ))) * (Real.exp (-2 * Real.pi * t * |ξ|) : ℂ)) * f y := by ring
        _ = _ := by rw [hexp]
    rw [hG_y, integral_mul_const, poisson_integral ht (x - y)]
  -- Step 3: Take norm and dominate by d^(-3/2) * c2
  have hnorm_le : c1 * ‖halfDerivative f x‖ ≤
      (1 / Real.pi) * (d ^ (-(3 / 2 : ℝ)) * c2) * ∫ y, ‖f y‖ := by
    have hlhs : c1 * ‖halfDerivative f x‖ = ‖(c1 : ℂ) * halfDerivative f x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c1_pos]
    rw [hlhs, hFub1]
    have h1 := norm_integral_le_integral_norm (fun t => ∫ ξ : ℝ, F ξ t) (μ := volume.restrict (Ioi 0))
    refine h1.trans ?_
    have hF_t_int : IntegrableOn (fun t : ℝ => ‖∫ ξ : ℝ, F ξ t‖) (Ioi 0) :=
      (hF_int_prod.integral_prod_right).norm
    have hdom_int : IntegrableOn
        (fun t : ℝ => ((1 / Real.pi) * ∫ y, ‖f y‖) * (t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2)))
        (Ioi 0) :=
      (c2_scaled hd).1.const_mul _
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖∫ ξ : ℝ, F ξ t‖ ≤ ((1 / Real.pi) * ∫ y, ‖f y‖) * (t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2)) := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [hinner t ht0, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hnorm_y := norm_integral_le_integral_norm (μ := volume)
        (fun y : ℝ => (((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y)
      have hy_cont : Continuous (fun y : ℝ =>
          ‖(((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y‖) := by
        refine ((Complex.continuous_ofReal.comp ?_).mul hf.continuous).norm
        exact continuous_const.mul (continuous_const.div
          (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
          fun y => by positivity)
      have hy_int : Integrable
          (fun y : ℝ => ‖(((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y‖) := by
        refine (hf_int.norm.const_mul ((1 / Real.pi) * (t / t ^ 2))).mono'
          hy_cont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        gcongr
        nlinarith [sq_nonneg (x - y)]
      have hmono_y : (∫ y : ℝ, ‖(((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y‖) ≤
          ∫ y : ℝ, ((1 / Real.pi) * (t / (t ^ 2 + d ^ 2))) * ‖f y‖ := by
        apply integral_mono hy_int (hf_int.norm.const_mul _)
        intro y
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hxy : |x - y| < d
        · simp [hfar y hxy]
        · push Not at hxy
          have hsq : d ^ 2 ≤ (x - y) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hd.le hxy 2
          gcongr
      have hcomb := hnorm_y.trans hmono_y
      rw [integral_const_mul] at hcomb
      calc t ^ (-(3 / 2 : ℝ)) * ‖∫ y, (((1 / Real.pi) * (t / (t ^ 2 + (x - y) ^ 2)) : ℝ) : ℂ) * f y‖
          ≤ t ^ (-(3 / 2 : ℝ)) * ((1 / Real.pi) * (t / (t ^ 2 + d ^ 2)) * ∫ y, ‖f y‖) :=
            mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg ht0.le _)
        _ = ((1 / Real.pi) * ∫ y, ‖f y‖) * (t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2)) := by
            have ht_pow : t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(1 / 2 : ℝ)) := by
              calc t ^ (-(3 / 2 : ℝ)) * t = t ^ (-(3 / 2 : ℝ)) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = t ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add ht0]; norm_num
            calc t ^ (-(3 / 2 : ℝ)) * ((1 / Real.pi) * (t / (t ^ 2 + d ^ 2)) * ∫ y, ‖f y‖)
                = ((1 / Real.pi) * ∫ y, ‖f y‖) * ((t ^ (-(3 / 2 : ℝ)) * t) / (t ^ 2 + d ^ 2)) := by ring
              _ = _ := by rw [ht_pow]
    calc (∫ t in Ioi (0 : ℝ), ‖∫ ξ : ℝ, F ξ t‖)
        ≤ ∫ t in Ioi (0 : ℝ), ((1 / Real.pi) * ∫ y, ‖f y‖) * (t ^ (-(1 / 2 : ℝ)) / (t ^ 2 + d ^ 2)) :=
          setIntegral_mono_on hF_t_int hdom_int measurableSet_Ioi hpt
      _ = ((1 / Real.pi) * ∫ y, ‖f y‖) * (d ^ (-(3 / 2 : ℝ)) * c2) := by
          rw [integral_const_mul, (c2_scaled hd).2]
      _ = (1 / Real.pi) * (d ^ (-(3 / 2 : ℝ)) * c2) * ∫ y, ‖f y‖ := by ring
  calc ‖halfDerivative f x‖
      = (c1 * ‖halfDerivative f x‖) / c1 := by field_simp [c1_pos.ne']
    _ ≤ ((1 / Real.pi) * (d ^ (-(3 / 2 : ℝ)) * c2) * ∫ y, ‖f y‖) / c1 :=
        div_le_div_of_nonneg_right hnorm_le c1_pos.le
    _ = cKer * d ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by unfold cKer; ring


private def etaBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def chi : ℕ → ℝ → ℝ
  | 0, x => etaBump x
  | k + 1, x => etaBump (x / (2 : ℝ) ^ (k + 1)) - etaBump (x / (2 : ℝ) ^ k)

private def annS : ℕ → Set ℝ
  | 0 => {x : ℝ | |x| ≤ 2}
  | k + 1 => {x : ℝ | (2 : ℝ) ^ k ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ (k + 2)}

private def ringA : ℕ → Set ℝ
  | 0 => {x : ℝ | |x| ≤ 1}
  | j + 1 => {x : ℝ | (2 : ℝ) ^ j < |x| ∧ |x| ≤ (2 : ℝ) ^ (j + 1)}

private lemma chi_smooth (k : ℕ) : ContDiff ℝ ∞ (chi k) := by
  cases k with
  | zero => exact etaBump.contDiff
  | succ k =>
    exact (etaBump.contDiff.comp (contDiff_id.div_const _)).sub
      (etaBump.contDiff.comp (contDiff_id.div_const _))

private lemma chi_compact (k : ℕ) : HasCompactSupport (chi k) := by
  cases k with
  | zero => exact etaBump.hasCompactSupport
  | succ k =>
    have h1 : HasCompactSupport (fun x : ℝ => etaBump (x / (2 : ℝ) ^ (k + 1))) := by
      simpa [div_eq_inv_mul] using etaBump.hasCompactSupport.comp_smul
        (show ((2 : ℝ) ^ (k + 1))⁻¹ ≠ 0 by positivity)
    have h2 : HasCompactSupport (fun x : ℝ => etaBump (x / (2 : ℝ) ^ k)) := by
      simpa [div_eq_inv_mul] using etaBump.hasCompactSupport.comp_smul
        (show ((2 : ℝ) ^ k)⁻¹ ≠ 0 by positivity)
    exact h1.sub h2

private lemma chi_sum (N : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), chi k x = etaBump (x / (2 : ℝ) ^ N) := by
  induction N with
  | zero => simp [chi]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, chi]
    ring

private lemma chi_abs_le_one (k : ℕ) (x : ℝ) : |chi k x| ≤ 1 := by
  cases k with
  | zero =>
    rw [chi, abs_of_nonneg etaBump.nonneg]
    exact etaBump.le_one
  | succ k =>
    rw [chi, abs_le]
    have h1 := etaBump.nonneg (x := x / (2 : ℝ) ^ (k + 1))
    have h2 := etaBump.le_one (x := x / (2 : ℝ) ^ (k + 1))
    have h3 := etaBump.nonneg (x := x / (2 : ℝ) ^ k)
    have h4 := etaBump.le_one (x := x / (2 : ℝ) ^ k)
    constructor <;> linarith

private lemma eta_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv etaBump x| ≤ M := by
  have hcont : Continuous (deriv etaBump) := (etaBump.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hcomp : IsCompact (tsupport (deriv etaBump)) := etaBump.hasCompactSupport.deriv.isCompact
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (deriv etaBump)
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

private lemma chi_deriv_le {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv etaBump x| ≤ M)
    (k : ℕ) (x : ℝ) : |deriv (chi k) x| ≤ 3 * M / (2 : ℝ) ^ k := by
  cases k with
  | zero =>
    show |deriv etaBump x| ≤ 3 * M / (2 : ℝ) ^ 0
    rw [pow_zero, div_one]
    linarith [hM x]
  | succ k =>
    have h1 : HasDerivAt (fun y : ℝ => etaBump (y / (2 : ℝ) ^ (k + 1)))
        (((2 : ℝ) ^ (k + 1))⁻¹ * deriv etaBump (x / (2 : ℝ) ^ (k + 1))) x := by
      have hd1 : HasDerivAt (fun y : ℝ => y / (2 : ℝ) ^ (k + 1)) (((2 : ℝ) ^ (k + 1))⁻¹) x := by
        simpa [one_div] using (hasDerivAt_id' x).div_const ((2 : ℝ) ^ (k + 1))
      have hd2 := ((etaBump.contDiff (n := ⊤)).differentiable (by simp) (x / (2 : ℝ) ^ (k + 1))).hasDerivAt
      change HasDerivAt (etaBump ∘ fun y : ℝ => y / (2 : ℝ) ^ (k + 1)) _ x
      simpa [mul_comm] using hd2.comp x hd1
    have h2 : HasDerivAt (fun y : ℝ => etaBump (y / (2 : ℝ) ^ k))
        (((2 : ℝ) ^ k)⁻¹ * deriv etaBump (x / (2 : ℝ) ^ k)) x := by
      have hd1 : HasDerivAt (fun y : ℝ => y / (2 : ℝ) ^ k) (((2 : ℝ) ^ k)⁻¹) x := by
        simpa [one_div] using (hasDerivAt_id' x).div_const ((2 : ℝ) ^ k)
      have hd2 := ((etaBump.contDiff (n := ⊤)).differentiable (by simp) (x / (2 : ℝ) ^ k)).hasDerivAt
      change HasDerivAt (etaBump ∘ fun y : ℝ => y / (2 : ℝ) ^ k) _ x
      simpa [mul_comm] using hd2.comp x hd1
    have hsub : deriv (fun y => etaBump (y / (2 : ℝ) ^ (k + 1)) - etaBump (y / (2 : ℝ) ^ k)) x =
        ((2 : ℝ) ^ (k + 1))⁻¹ * deriv etaBump (x / (2 : ℝ) ^ (k + 1)) -
        ((2 : ℝ) ^ k)⁻¹ * deriv etaBump (x / (2 : ℝ) ^ k) := (h1.sub h2).deriv
    change |deriv (fun y => etaBump (y / (2 : ℝ) ^ (k + 1)) - etaBump (y / (2 : ℝ) ^ k)) x| ≤ _
    rw [hsub]
    calc |((2 : ℝ) ^ (k + 1))⁻¹ * deriv etaBump (x / (2 : ℝ) ^ (k + 1)) -
          ((2 : ℝ) ^ k)⁻¹ * deriv etaBump (x / (2 : ℝ) ^ k)|
        ≤ |((2 : ℝ) ^ (k + 1))⁻¹ * deriv etaBump (x / (2 : ℝ) ^ (k + 1))| +
          |((2 : ℝ) ^ k)⁻¹ * deriv etaBump (x / (2 : ℝ) ^ k)| := abs_sub _ _
      _ = ((2 : ℝ) ^ (k + 1))⁻¹ * |deriv etaBump (x / (2 : ℝ) ^ (k + 1))| +
          ((2 : ℝ) ^ k)⁻¹ * |deriv etaBump (x / (2 : ℝ) ^ k)| := by
          rw [abs_mul, abs_mul,
            abs_of_pos (show (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ by positivity),
            abs_of_pos (show (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ by positivity)]
      _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * M + ((2 : ℝ) ^ k)⁻¹ * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hM _) (by positivity))
            (mul_le_mul_of_nonneg_left (hM _) (by positivity))
      _ = 3 * M / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; field_simp; ring

private lemma annS_isClosed (k : ℕ) : IsClosed (annS k) := by
  cases k with
  | zero => exact isClosed_le continuous_abs continuous_const
  | succ k =>
    exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)

private lemma annS_measurable (k : ℕ) : MeasurableSet (annS k) :=
  (annS_isClosed k).measurableSet

private lemma tsupport_chi_subset_annS (k : ℕ) : tsupport (chi k) ⊆ annS k := by
  apply closure_minimal _ (annS_isClosed k)
  intro x hx
  by_contra hnot
  apply hx
  cases k with
  | zero =>
    have hgt : 2 < |x| := by simpa [annS] using hnot
    exact etaBump.zero_of_le_dist (by simpa [etaBump, Real.dist_eq] using hgt.le)
  | succ k =>
    simp only [annS, mem_setOf_eq, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · have h1 : etaBump (x / (2 : ℝ) ^ (k + 1)) = 1 := by
        apply etaBump.one_of_mem_closedBall
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, etaBump]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity),
          div_le_one (by positivity), pow_succ]
        linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      have h2 : etaBump (x / (2 : ℝ) ^ k) = 1 := by
        apply etaBump.one_of_mem_closedBall
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, etaBump]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity),
          div_le_one (by positivity)]
        exact hlt.le
      simp [chi, h1, h2]
    · have h1 : etaBump (x / (2 : ℝ) ^ (k + 1)) = 0 := by
        apply etaBump.zero_of_le_dist
        simp only [Real.dist_eq, sub_zero, etaBump]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity),
          le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
        linarith
      have h2 : etaBump (x / (2 : ℝ) ^ k) = 0 := by
        apply etaBump.zero_of_le_dist
        simp only [Real.dist_eq, sub_zero, etaBump]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ k by positivity),
          le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
        linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      simp [chi, h1, h2]

private lemma annS_subset_Icc (k : ℕ) :
    annS k ⊆ Icc (-(2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 1)) := by
  intro x hx
  have hle : |x| ≤ (2 : ℝ) ^ (k + 1) := by
    cases k with
    | zero => simpa [annS] using hx
    | succ k => exact hx.2
  exact abs_le.mp hle

private lemma annS_volume_le (k : ℕ) : (volume (annS k)).toReal ≤ 4 * (2 : ℝ) ^ k := by
  have hsub : volume (annS k) ≤ volume (Icc (-(2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 1))) :=
    measure_mono (annS_subset_Icc k)
  have hfin : volume (Icc (-(2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 1))) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin hsub
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity])] at hle
  linarith [show (2 : ℝ) ^ (k + 1) - -(2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ k by ring]

open Classical in
private lemma annS_finite_overlap (N : ℕ) (x : ℝ) :
    (Finset.filter (fun k => x ∈ annS k) (Finset.range (N + 1))).card ≤ 3 := by
  set s := Finset.filter (fun k => x ∈ annS k) (Finset.range (N + 1))
  by_cases hs : s.Nonempty
  · let k₀ := s.min' hs
    have hk₀_mem : k₀ ∈ s := Finset.min'_mem s hs
    have hk₀_in : x ∈ annS k₀ := (Finset.mem_filter.mp hk₀_mem).2
    have hsub : s ⊆ Finset.Icc k₀ (k₀ + 2) := by
      intro k hk
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le s k hk, ?_⟩
      by_contra hgt
      push Not at hgt
      have hk_in : x ∈ annS k := (Finset.mem_filter.mp hk).2
      have hk_pos : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hlow : (2 : ℝ) ^ m ≤ |x| := hk_in.1
      have hup : |x| ≤ (2 : ℝ) ^ (k₀ + 1) := by
        have := annS_subset_Icc k₀ hk₀_in
        exact abs_le.mpr this
      have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k₀ + 1) := hlow.trans hup
      have hle : m ≤ k₀ + 1 := by
        by_contra hlt
        push Not at hlt
        have : (2 : ℝ) ^ (k₀ + 1) < (2 : ℝ) ^ m :=
          pow_lt_pow_right₀ (by norm_num) hlt
        linarith
      omega
    calc s.card ≤ (Finset.Icc k₀ (k₀ + 2)).card := Finset.card_le_card hsub
      _ = 3 := by simp; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma sum_annS_integral_le {h : ℝ → ℝ} (hh : Integrable h) (h0 : ∀ x, 0 ≤ h x) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∫ x in annS k, h x ≤ 3 * ∫ x, h x := by
  classical
  have h1 : ∀ k ∈ Finset.range (N + 1),
      (∫ x in annS k, h x) = ∫ x, (annS k).indicator h x := fun k _ =>
    (integral_indicator (annS_measurable k)).symm
  rw [Finset.sum_congr rfl h1,
    ← integral_finsetSum _ (fun k _ => hh.indicator (annS_measurable k))]
  calc ∫ x, ∑ k ∈ Finset.range (N + 1), (annS k).indicator h x
      ≤ ∫ x, 3 * h x := by
        apply integral_mono (integrable_finsetSum _ fun k _ => hh.indicator (annS_measurable k))
          (hh.const_mul 3)
        intro x
        have hsum' : (∑ k ∈ Finset.range (N + 1), (annS k).indicator h x) =
            ((Finset.filter (fun k => x ∈ annS k) (Finset.range (N + 1))).card : ℝ) * h x := by
          simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        dsimp only
        rw [hsum']
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast annS_finite_overlap N x) (h0 x)
    _ = 3 * ∫ x, h x := integral_const_mul 3 h

private lemma ringA_measurable (j : ℕ) : MeasurableSet (ringA j) := by
  cases j with
  | zero => exact measurableSet_le measurable_abs measurable_const
  | succ j =>
    exact (measurableSet_lt measurable_const measurable_abs).inter
      (measurableSet_le measurable_abs measurable_const)

private lemma ringA_pairwiseDisjoint : Pairwise (Function.onFun Disjoint ringA) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  wlog hlt : i < j generalizing i j
  · exact this hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hgt : (2 : ℝ) ^ m < |x| := hj.1
  have hle : |x| ≤ (2 : ℝ) ^ i := by
    cases i with
    | zero => simpa [ringA] using hi
    | succ i' => exact hi.2
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma ringA_iUnion : ⋃ j, ringA j = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : |x| ≤ 1
  · exact ⟨0, hx⟩
  · push Not at hx
    have hex : ∃ n : ℕ, |x| ≤ (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      exact ⟨n, hn.le.trans (h2n.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))⟩
    classical
    let j := Nat.find hex
    have hj : |x| ≤ (2 : ℝ) ^ (j + 1) := Nat.find_spec hex
    refine ⟨j + 1, ?_, hj⟩
    cases hj_eq : j with
    | zero => simpa using hx
    | succ j' =>
      have hmin := Nat.find_min hex (show j' < Nat.find hex by omega)
      push Not at hmin
      exact hmin

private lemma ringA_subset_Icc (j : ℕ) :
    ringA j ⊆ Icc (-(2 : ℝ) ^ j) ((2 : ℝ) ^ j) := by
  intro x hx
  have hle : |x| ≤ (2 : ℝ) ^ j := by
    cases j with
    | zero => simpa [ringA] using hx
    | succ j' => exact hx.2
  exact abs_le.mp hle

private lemma ringA_volume_le (j : ℕ) : (volume (ringA j)).toReal ≤ 2 * (2 : ℝ) ^ j := by
  have hsub : volume (ringA j) ≤ volume (Icc (-(2 : ℝ) ^ j) ((2 : ℝ) ^ j)) :=
    measure_mono (ringA_subset_Icc j)
  have hfin : volume (Icc (-(2 : ℝ) ^ j) ((2 : ℝ) ^ j)) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hfin hsub
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity])] at hle
  linarith

private lemma ringA_weight_le {a : ℝ} (ha : 0 < a) {j : ℕ} {x : ℝ} (hx : x ∈ ringA j) :
    1 / (1 + x ^ 2) ^ (a / 2) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ (-a * (j : ℝ)) := by
  have hlow : (2 : ℝ) ^ (2 * (j : ℝ) - 2) ≤ 1 + x ^ 2 := by
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_sub]
      have : (2 : ℝ) ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      nlinarith [sq_nonneg x]
    | succ j' =>
      have hgt : (2 : ℝ) ^ j' < |x| := hx.1
      have hsq : ((2 : ℝ) ^ j') ^ 2 ≤ x ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgt.le 2
      have hpow : (2 : ℝ) ^ (2 * ((j' + 1 : ℕ) : ℝ) - 2) = ((2 : ℝ) ^ j') ^ 2 := by
        rw [Nat.cast_succ, show 2 * ((j' : ℝ) + 1) - 2 = (2 * j' : ℕ) by push_cast; ring,
          Real.rpow_natCast, pow_mul']
      rw [hpow]
      linarith
  have hpow : (2 : ℝ) ^ (a * (j : ℝ) - a) ≤ (1 + x ^ 2) ^ (a / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlow (by positivity : 0 ≤ a / 2)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    simpa [show (2 * (j : ℝ) - 2) * (a / 2) = a * (j : ℝ) - a by ring] using h1
  calc 1 / (1 + x ^ 2) ^ (a / 2)
      ≤ 1 / (2 : ℝ) ^ (a * (j : ℝ) - a) := div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
    _ = (2 : ℝ) ^ (-(a * (j : ℝ) - a)) := by rw [one_div, ← Real.rpow_neg (by norm_num)]
    _ = (2 : ℝ) ^ a * (2 : ℝ) ^ (-a * (j : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

private lemma ringA_annS_dist {j k : ℕ} (hfar : 3 ≤ Int.natAbs ((j : ℤ) - k))
    {x y : ℝ} (hx : x ∈ ringA j) (hy : y ∈ annS k) :
    (1 / 4 : ℝ) * (2 : ℝ) ^ (max j k) ≤ |x - y| := by
  by_cases hjk : j ≤ k
  · have hkj : j + 3 ≤ k := by omega
    rw [max_eq_right hjk]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hy_low : (2 : ℝ) ^ m ≤ |y| := hy.1
    have hx_up : |x| ≤ (2 : ℝ) ^ j := by
      cases j with
      | zero => simpa [ringA] using hx
      | succ j' => exact hx.2
    have hpow : (2 : ℝ) ^ j ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ j * 4 = (2 : ℝ) ^ (j + 2) := by ring
      have hle : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have htri : |y| - |x| ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm] at this
      exact this
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have : (2 : ℝ) ^ m.succ = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
    linarith
  · push Not at hjk
    have hjk' : k + 3 ≤ j := by omega
    rw [max_eq_left hjk.le]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hx_low : (2 : ℝ) ^ m < |x| := hx.1
    have hy_up : |y| ≤ (2 : ℝ) ^ (k + 1) := by
      cases k with
      | zero => simpa [annS] using hy
      | succ k' => exact hy.2
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
      have : (2 : ℝ) ^ (k + 1) * 2 = (2 : ℝ) ^ (k + 2) := by ring
      have hle : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have htri : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have : (2 : ℝ) ^ m.succ = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
    linarith

private lemma geom_sum_natAbs_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) ≤ 2 / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  have hle_sum : ∀ n : ℕ, ∑ d ∈ Finset.range n, r ^ d ≤ 1 / (1 - r) := by
    intro n
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) h1mr.le
  let s₁ := (Finset.range N).filter (fun k => k ≤ j)
  let s₂ := (Finset.range N).filter (fun k => ¬ k ≤ j)
  have hsplit : ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) =
      (∑ k ∈ s₁, r ^ Int.natAbs ((j : ℤ) - k)) + (∑ k ∈ s₂, r ^ Int.natAbs ((j : ℤ) - k)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hs1 : ∑ k ∈ s₁, r ^ Int.natAbs ((j : ℤ) - k) ≤ 1 / (1 - r) := by
    have hinj : ∀ k₁ ∈ s₁, ∀ k₂ ∈ s₁, j - k₁ = j - k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      omega
    have hEq : ∑ k ∈ s₁, r ^ Int.natAbs ((j : ℤ) - k) = ∑ k ∈ s₁, r ^ (j - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hle := (Finset.mem_filter.mp hk).2
      congr 1; omega
    rw [hEq, ← Finset.sum_image hinj]
    have hsub : s₁.image (fun k => j - k) ⊆ Finset.range (j + 1) := by
      intro d hd
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
      rw [Finset.mem_range]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _).trans
      (hle_sum (j + 1))
  have hs2 : ∑ k ∈ s₂, r ^ Int.natAbs ((j : ℤ) - k) ≤ 1 / (1 - r) := by
    have hinj : ∀ k₁ ∈ s₂, ∀ k₂ ∈ s₂, k₁ - j = k₂ - j → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      omega
    have hEq : ∑ k ∈ s₂, r ^ Int.natAbs ((j : ℤ) - k) = ∑ k ∈ s₂, r ^ (k - j) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hgt := (Finset.mem_filter.mp hk).2
      congr 1; omega
    rw [hEq, ← Finset.sum_image hinj]
    have hsub : s₂.image (fun k => k - j) ⊆ Finset.range (N + 1) := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hkN := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      rw [Finset.mem_range]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _).trans
      (hle_sum (N + 1))
  calc (∑ k ∈ s₁, r ^ Int.natAbs ((j : ℤ) - k)) + (∑ k ∈ s₂, r ^ Int.natAbs ((j : ℤ) - k))
      ≤ 1 / (1 - r) + 1 / (1 - r) := add_le_add hs1 hs2
    _ = 2 / (1 - r) := by ring

private lemma schur_finite {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J N : ℕ) (v : ℕ → ℝ) :
    ∑ j ∈ Finset.range J, (∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * v k) ^ 2 ≤
      (2 / (1 - r)) ^ 2 * ∑ k ∈ Finset.range N, (v k) ^ 2 := by
  have h1mr : 0 < 1 - r := by linarith
  have hrow : ∀ j ∈ Finset.range J,
      (∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * v k) ^ 2 ≤
        (2 / (1 - r)) * ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * (v k) ^ 2 := by
    intro j _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k => Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)))
      (fun k => Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)) * v k)
    have hL : (∑ k ∈ Finset.range N,
        Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)) *
        (Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)) * v k)) =
        ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * v k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
    have hR1 : (∑ k ∈ Finset.range N, Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)) ^ 2) =
        ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) := by
      apply Finset.sum_congr rfl; intro k _; exact Real.sq_sqrt (pow_nonneg hr0 _)
    have hR2 : (∑ k ∈ Finset.range N, (Real.sqrt (r ^ Int.natAbs ((j : ℤ) - k)) * v k) ^ 2) =
        ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * (v k) ^ 2 := by
      apply Finset.sum_congr rfl; intro k _; rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
    rw [hL, hR1, hR2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (geom_sum_natAbs_le hr0 hr1 j N)
      (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)))
  calc ∑ j ∈ Finset.range J, (∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * v k) ^ 2
      ≤ ∑ j ∈ Finset.range J,
          (2 / (1 - r)) * ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * (v k) ^ 2 :=
        Finset.sum_le_sum hrow
    _ = (2 / (1 - r)) * ∑ j ∈ Finset.range J,
          ∑ k ∈ Finset.range N, r ^ Int.natAbs ((j : ℤ) - k) * (v k) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 / (1 - r)) * ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.range J, r ^ Int.natAbs ((j : ℤ) - k)) * (v k) ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
    _ ≤ (2 / (1 - r)) * ∑ k ∈ Finset.range N, (2 / (1 - r)) * (v k) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hsym : ∀ j : ℕ, Int.natAbs ((j : ℤ) - k) = Int.natAbs ((k : ℤ) - j) := by
          intro j; omega
        simp_rw [hsym]
        exact geom_sum_natAbs_le hr0 hr1 k J
    _ = (2 / (1 - r)) ^ 2 * ∑ k ∈ Finset.range N, (v k) ^ 2 := by
        rw [← Finset.mul_sum, sq, mul_assoc]


/-! Part 4.4: Assembly of the dyadic estimate and main theorem -/

private lemma l1_le_sqrt_vol_mul_l2 {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s)
    (hvol : volume s ≠ ⊤) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : IntegrableOn g s) (hg2 : IntegrableOn (fun x => g x ^ 2) s) :
    ∫ x in s, g x ≤ Real.sqrt ((volume s).toReal * ∫ x in s, g x ^ 2) := by
  let V := (volume s).toReal
  let I := ∫ x in s, g x ^ 2
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hI : 0 ≤ I := setIntegral_nonneg hs fun x _ => sq_nonneg _
  have hbound : ∀ t : ℝ, 0 < t → ∫ x in s, g x ≤ (1 / 2 : ℝ) * t * V + (1 / 2 : ℝ) * t⁻¹ * I := by
    intro t ht
    have hconst : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ) * t) s :=
      integrableOn_const hvol
    have hle : ∫ x in s, g x ≤ ∫ x in s, ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t⁻¹ * g x ^ 2) := by
      apply setIntegral_mono_on hg1 (hconst.add (hg2.const_mul _)) hs
      intro x _
      have hsq : 0 ≤ (t - g x) ^ 2 := sq_nonneg _
      have hmul : g x * (2 * t) ≤ t ^ 2 + g x ^ 2 := by nlinarith
      have hdiv : g x ≤ (t ^ 2 + g x ^ 2) / (2 * t) := (le_div_iff₀ (by positivity)).mpr hmul
      calc g x ≤ (t ^ 2 + g x ^ 2) / (2 * t) := hdiv
        _ = (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t⁻¹ * g x ^ 2 := by field_simp [ht.ne']
    refine hle.trans_eq ?_
    rw [integral_add hconst (hg2.const_mul _), setIntegral_const, Measure.real, smul_eq_mul,
      integral_const_mul]
    ring
  by_cases hVI : 0 < V * I
  · have hV_pos : 0 < V := by
      rcases hV.eq_or_lt with h0 | hp
      · rw [← h0, zero_mul] at hVI; exact absurd hVI (lt_irrefl 0)
      · exact hp
    have hI_pos : 0 < I := by
      rcases hI.eq_or_lt with h0 | hp
      · rw [← h0, mul_zero] at hVI; exact absurd hVI (lt_irrefl 0)
      · exact hp
    let t := Real.sqrt (I / V)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hI_pos hV_pos)
    refine (hbound t ht).trans_eq ?_
    change (1 / 2 : ℝ) * t * V + (1 / 2 : ℝ) * t⁻¹ * I = Real.sqrt (V * I)
    have ht_eq : t = Real.sqrt I / Real.sqrt V := Real.sqrt_div hI V
    have hsqV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV
    have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
    have hVne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hIne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
    rw [ht_eq, Real.sqrt_mul hV]
    field_simp [hVne, hIne]
    rw [hsqV, hsqI]
    ring
  · have hVI0 : V * I = 0 := le_antisymm (not_lt.mp hVI) (mul_nonneg hV hI)
    change ∫ x in s, g x ≤ Real.sqrt (V * I)
    rcases mul_eq_zero.mp hVI0 with hV0 | hI0
    · have hvol0 : volume s = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff (volume s)).mp hV0 with h0 | htop
        · exact h0
        · exact absurd htop hvol
      rw [setIntegral_measure_zero (fun _ => g _) (by simp [hvol0]), hV0, zero_mul, Real.sqrt_zero]
    · rw [hI0, mul_zero, Real.sqrt_zero]
      by_contra hpos
      push Not at hpos
      let t := (∫ x in s, g x) / (V + 1)
      have ht : 0 < t := div_pos hpos (by linarith)
      have hb := hbound t ht
      rw [hI0, mul_zero, add_zero] at hb
      have hlt : (1 / 2 : ℝ) * t * V < ∫ x in s, g x := by
        have h1 : V / (V + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h2 : t * V = (∫ x in s, g x) * (V / (V + 1)) := by unfold t; ring
        rw [mul_assoc, h2]
        nlinarith
      linarith

private lemma memLp_ringA {w : ℝ → ℂ} (hw : Continuous w) (j : ℕ) :
    MemLp w 2 (volume.restrict (ringA j)) := by
  have hfin : volume (ringA j) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (ringA_subset_Icc j)) ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (ringA j)) := ⟨by simpa using hfin⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn (s := Icc (-(2 : ℝ) ^ j) ((2 : ℝ) ^ j)))
  refine MemLp.of_bound hw.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (ringA_measurable j)] with x hx
  exact hC x (ringA_subset_Icc j hx)

private lemma l2_sum_le_ringA {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i ∈ s, Continuous (u i)) (j : ℕ) :
    Real.sqrt (∫ x in ringA j, ‖∑ i ∈ s, u i x‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∫ x in ringA j, ‖u i x‖ ^ 2) := by
  classical
  let μ := volume.restrict (ringA j)
  have hsqrt : ∀ w : ℝ → ℂ, Continuous w →
      Real.sqrt (∫ x in ringA j, ‖w x‖ ^ 2) = (eLpNorm w 2 μ).toReal := by
    intro w hw
    rw [← l2_sq hw (μ := μ), Real.sqrt_sq ENNReal.toReal_nonneg]
  have hsum_cont : Continuous (fun x : ℝ => ∑ i ∈ s, u i x) :=
    continuous_finsetSum s hu
  rw [hsqrt _ hsum_cont,
    Finset.sum_congr rfl fun i hi => hsqrt (u i) (hu i hi),
    ← ENNReal.toReal_sum fun i hi => (memLp_ringA (hu i hi) j).eLpNorm_ne_top]
  apply ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun i hi => (memLp_ringA (hu i hi) j).eLpNorm_ne_top)
  clear hsum_cont
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cont := hu a (Finset.mem_insert_self a s)
    have hs_cont : Continuous (fun x : ℝ => ∑ i ∈ s, u i x) :=
      continuous_finsetSum s fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x : ℝ => ∑ i ∈ insert a s, u i x) =
        u a + fun x : ℝ => ∑ i ∈ s, u i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    refine (eLpNorm_add_le ha_cont.aestronglyMeasurable hs_cont.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    gcongr
    exact ih fun i hi => hu i (Finset.mem_insert_of_mem hi)

private lemma diag_block_bound {a M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv etaBump x| ≤ M)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (j k : ℕ)
    (hnear : Int.natAbs ((j : ℤ) - k) ≤ 2) :
    let δ : ℝ := (1 - a) / 2
    let r : ℝ := (2 : ℝ) ^ (-δ)
    let φk : ℝ → ℂ := fun x => (chi k x : ℂ) * f x
    let ak : ℝ := Real.sqrt (∫ x in annS k, ‖deriv f x‖ ^ 2)
    let bk : ℝ := (2 : ℝ) ^ (-a * (k : ℝ)) * Real.sqrt (∫ x in annS k, ‖f x‖ ^ 2)
    (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2) ≤
      ((2 : ℝ) ^ a * (1 + 3 * M) * r⁻¹ ^ 2) * r ^ Int.natAbs ((j : ℤ) - k) * (ak + bk) := by
  intro δ r φk ak bk
  have hδ : 0 < δ := by unfold δ; linarith
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hak0 : 0 ≤ ak := Real.sqrt_nonneg _
  have hbk0 : 0 ≤ bk := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hφ_smooth : ContDiff ℝ ∞ φk := (Complex.ofRealCLM.contDiff.comp (chi_smooth k)).mul hf
  have hφ_compact : HasCompactSupport φk := ((chi_compact k).comp_left Complex.ofReal_zero).mul_right
  have hφ_tsupp : tsupport φk ⊆ annS k := by
    apply closure_minimal _ (annS_isClosed k)
    intro x hx
    by_contra hnot
    apply hx
    have hnot' : x ∉ tsupport (chi k) := fun hm => hnot (tsupport_chi_subset_annS k hm)
    simp [φk, image_eq_zero_of_notMem_tsupport hnot']
  have hf_sq_int : Integrable (fun x => ‖f x‖ ^ 2) :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hdf_sq_int : Integrable (fun x => ‖deriv f x‖ ^ 2) :=
    ((hf.continuous_deriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [deriv_of_notMem_tsupport hx])
  have hφ_int : Integrable (fun x => ‖φk x‖ ^ 2) :=
    (hφ_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφ_compact.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hdφ_int : Integrable (fun x => ‖deriv φk x‖ ^ 2) :=
    ((hφ_smooth.continuous_deriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hφ_compact.isCompact fun x hx => by
        simp [deriv_of_notMem_tsupport hx])
  have hφ_l2 : ∫ x, ‖φk x‖ ^ 2 ≤ ∫ x in annS k, ‖f x‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := annS k) fun x hx => by
      have hnot : x ∉ tsupport φk := fun hm => hx (hφ_tsupp hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]]
    apply setIntegral_mono_on hφ_int.integrableOn hf_sq_int.integrableOn (annS_measurable k)
    intro x _
    simp only [φk, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |chi k x| ^ 2 ≤ 1 := by
      have := chi_abs_le_one k x
      nlinarith [abs_nonneg (chi k x)]
    nlinarith [sq_nonneg ‖f x‖]
  have hbk_sq : bk ^ 2 = (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ∫ x in annS k, ‖f x‖ ^ 2 := by
    unfold bk
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      Real.sq_sqrt (setIntegral_nonneg (annS_measurable k) fun _ _ => sq_nonneg _)]
    congr 2; push_cast; ring
  have hdφ_l2 : ∫ x, ‖deriv φk x‖ ^ 2 ≤ 2 * ak ^ 2 + 18 * M ^ 2 * bk ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := annS k) fun x hx => by
      have hnot : x ∉ tsupport φk := fun hm => hx (hφ_tsupp hm)
      simp [deriv_of_notMem_tsupport hnot]]
    have hpt : ∀ x ∈ annS k, ‖deriv φk x‖ ^ 2 ≤
        2 * ‖deriv f x‖ ^ 2 + 18 * M ^ 2 * (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ‖f x‖ ^ 2 := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ => (chi k y : ℂ)) ((deriv (chi k) x : ℝ) : ℂ) x :=
        ((chi_smooth k).differentiable (by simp) x).hasDerivAt.ofReal_comp
      have hd2 : HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
      have hprod : deriv φk x = ((deriv (chi k) x : ℝ) : ℂ) * f x + (chi k x : ℂ) * deriv f x :=
        (hd1.mul hd2).deriv
      rw [hprod]
      have htri : ‖((deriv (chi k) x : ℝ) : ℂ) * f x + (chi k x : ℂ) * deriv f x‖ ≤
          (3 * M / (2 : ℝ) ^ k) * ‖f x‖ + ‖deriv f x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (chi_deriv_le hM0 hM k x) (norm_nonneg _)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one k x)
      have hsq : ‖((deriv (chi k) x : ℝ) : ℂ) * f x + (chi k x : ℂ) * deriv f x‖ ^ 2 ≤
          2 * ‖deriv f x‖ ^ 2 + 2 * ((3 * M / (2 : ℝ) ^ k) * ‖f x‖) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg ((3 * M / (2 : ℝ) ^ k) * ‖f x‖ - ‖deriv f x‖)]
      refine hsq.trans ?_
      have hpow_le : (1 / (2 : ℝ) ^ k) ^ 2 ≤ (2 : ℝ) ^ (-2 * a * (k : ℝ)) := by
        have h1 : (1 / (2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (-2 * (k : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        rw [h1]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have h2 : 2 * ((3 * M / (2 : ℝ) ^ k) * ‖f x‖) ^ 2 =
          18 * M ^ 2 * (1 / (2 : ℝ) ^ k) ^ 2 * ‖f x‖ ^ 2 := by ring
      rw [h2]
      have h3 : 18 * M ^ 2 * (1 / (2 : ℝ) ^ k) ^ 2 * ‖f x‖ ^ 2 ≤
          18 * M ^ 2 * (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ‖f x‖ ^ 2 := by gcongr
      linarith
    have hmono := setIntegral_mono_on hdφ_int.integrableOn
      ((hdf_sq_int.integrableOn.const_mul 2).add (hf_sq_int.integrableOn.const_mul _))
      (annS_measurable k) hpt
    refine hmono.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hdf_sq_int.integrableOn.const_mul 2) (hf_sq_int.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul]
    have hak_sq : ak ^ 2 = ∫ x in annS k, ‖deriv f x‖ ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg (annS_measurable k) fun _ _ => sq_nonneg _)
    rw [hak_sq, hbk_sq]; ring
  let tk : ℝ := (2 : ℝ) ^ (-(a / 2) * (k : ℝ))
  have htk : 0 < tk := Real.rpow_pos_of_pos (by norm_num) _
  have hint_bd := hd_interp_bound hφ_smooth hφ_compact htk
  have htk_neg2 : (2 : ℝ) ^ (-a * (k : ℝ)) * tk ^ (-2 : ℤ) = 1 := by
    unfold tk
    rw [zpow_neg, zpow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -(a / 2) * (k : ℝ) + -(a / 2) * (k : ℝ) = -a * (k : ℝ) by ring]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have htk_pos2 : (2 : ℝ) ^ (-a * (k : ℝ)) * tk ^ (2 : ℤ) = (2 : ℝ) ^ (-2 * a * (k : ℝ)) := by
    unfold tk
    rw [zpow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hhd_k_int : Integrable (fun x => ‖halfDerivative φk x‖ ^ 2) := by
    have hFsym_mem : MemLp (𝓕 (symbol φk)) 2 volume := by
      refine ⟨(ft_cont (sym_int hφ_smooth hφ_compact)).aestronglyMeasurable, ?_⟩
      rw [plancherel_eLpNorm (sym_int hφ_smooth hφ_compact) (sym_memLp2 hφ_smooth hφ_compact)]
      exact (sym_memLp2 hφ_smooth hφ_compact).eLpNorm_lt_top
    have hFsym_int : Integrable (fun x => ‖𝓕 (symbol φk) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm
        (ft_cont (sym_int hφ_smooth hφ_compact)).aestronglyMeasurable).mp hFsym_mem
    have hEq : (fun x => ‖halfDerivative φk x‖ ^ 2) = fun x => ‖𝓕 (symbol φk) (-x)‖ ^ 2 := by
      ext x
      change ‖𝓕⁻ (symbol φk) x‖ ^ 2 = _
      rw [Real.fourierInv_eq_fourier_neg]
    rw [hEq]
    exact hFsym_int.comp_neg
  have hres_le : ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 ≤ ∫ x, ‖halfDerivative φk x‖ ^ 2 :=
    setIntegral_le_integral hhd_k_int (Eventually.of_forall fun _ => sq_nonneg _)
  have hscaled_sq : (2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 ≤
      ((1 + 3 * M) * (ak + bk)) ^ 2 := by
    have hmul : (2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 ≤
        (1 / 2 : ℝ) * (∫ x, ‖deriv φk x‖ ^ 2) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-2 * a * (k : ℝ)) * ∫ x, ‖φk x‖ ^ 2) := by
      calc (2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2
          ≤ (2 : ℝ) ^ (-a * (k : ℝ)) *
              ((1 / 2 : ℝ) * tk ^ (-2 : ℤ) * (∫ x, ‖deriv φk x‖ ^ 2) +
               (1 / 2 : ℝ) * tk ^ (2 : ℤ) * (∫ x, ‖φk x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hres_le.trans hint_bd)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-a * (k : ℝ)) * tk ^ (-2 : ℤ)) * (∫ x, ‖deriv φk x‖ ^ 2) +
            (1 / 2 : ℝ) * (((2 : ℝ) ^ (-a * (k : ℝ)) * tk ^ (2 : ℤ)) * ∫ x, ‖φk x‖ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (∫ x, ‖deriv φk x‖ ^ 2) +
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (-2 * a * (k : ℝ)) * ∫ x, ‖φk x‖ ^ 2) := by
            rw [htk_neg2, htk_pos2, mul_one]
    have hterm2 : (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ∫ x, ‖φk x‖ ^ 2 ≤ bk ^ 2 := by
      rw [hbk_sq]
      exact mul_le_mul_of_nonneg_left hφ_l2 (Real.rpow_nonneg (by norm_num) _)
    have hcomb : (2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 ≤
        ak ^ 2 + (9 * M ^ 2 + 1 / 2) * bk ^ 2 := by linarith
    refine hcomb.trans ?_
    have hdiff : ((1 + 3 * M) * (ak + bk)) ^ 2 - (ak ^ 2 + (9 * M ^ 2 + 1 / 2) * bk ^ 2) =
        (6 * M + 9 * M ^ 2) * ak ^ 2 + 2 * (1 + 3 * M) ^ 2 * ak * bk + (1 / 2 + 6 * M) * bk ^ 2 := by
      ring
    have hpos : 0 ≤ (6 * M + 9 * M ^ 2) * ak ^ 2 + 2 * (1 + 3 * M) ^ 2 * ak * bk +
        (1 / 2 + 6 * M) * bk ^ 2 := by positivity
    linarith
  have hsqrt_k : (2 : ℝ) ^ (-(a / 2) * (k : ℝ)) *
      Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2) ≤ (1 + 3 * M) * (ak + bk) := by
    have hlhs : ((2 : ℝ) ^ (-(a / 2) * (k : ℝ)) *
        Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)) ^ 2 =
        (2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
        Real.sq_sqrt (setIntegral_nonneg (ringA_measurable j) fun _ _ => sq_nonneg _)]
      congr 2; push_cast; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (-(a / 2) * (k : ℝ)) *
        Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)), hlhs]
    calc Real.sqrt ((2 : ℝ) ^ (-a * (k : ℝ)) * ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)
        ≤ Real.sqrt (((1 + 3 * M) * (ak + bk)) ^ 2) := Real.sqrt_le_sqrt hscaled_sq
      _ = (1 + 3 * M) * (ak + bk) := Real.sqrt_sq (by positivity)
  have hj_le_k : (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ (-(a / 2) * (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hdiff : (k : ℝ) - (j : ℝ) ≤ 2 := by
      have : (k : ℤ) - j ≤ 2 := by omega
      exact_mod_cast this
    nlinarith
  have hr_ge : 1 ≤ r⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k) := by
    have h1 : r ^ 2 ≤ r ^ Int.natAbs ((j : ℤ) - k) :=
      pow_le_pow_of_le_one hr0.le hr1.le hnear
    have h2 : r⁻¹ ^ 2 * r ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr0.ne')]
    calc (1 : ℝ) = r⁻¹ ^ 2 * r ^ 2 := h2.symm
      _ ≤ r⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)
      ≤ ((2 : ℝ) ^ a * (2 : ℝ) ^ (-(a / 2) * (k : ℝ))) *
        Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hj_le_k (Real.sqrt_nonneg _)
    _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ (-(a / 2) * (k : ℝ)) *
        Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ a * ((1 + 3 * M) * (ak + bk)) :=
        mul_le_mul_of_nonneg_left hsqrt_k (Real.rpow_nonneg (by norm_num) _)
    _ = ((2 : ℝ) ^ a * (1 + 3 * M) * (ak + bk)) * 1 := by ring
    _ ≤ ((2 : ℝ) ^ a * (1 + 3 * M) * (ak + bk)) *
        (r⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) :=
        mul_le_mul_of_nonneg_left hr_ge (by positivity)
    _ = ((2 : ℝ) ^ a * (1 + 3 * M) * r⁻¹ ^ 2) * r ^ Int.natAbs ((j : ℤ) - k) * (ak + bk) := by ring

private lemma offdiag_block_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (j k : ℕ)
    (hfar : 3 ≤ Int.natAbs ((j : ℤ) - k)) :
    let δ : ℝ := (1 - a) / 2
    let r : ℝ := (2 : ℝ) ^ (-δ)
    let φk : ℝ → ℂ := fun x => (chi k x : ℂ) * f x
    let bk : ℝ := (2 : ℝ) ^ (-a * (k : ℝ)) * Real.sqrt (∫ x in annS k, ‖f x‖ ^ 2)
    (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2) ≤
      (16 * Real.sqrt 2 * cKer) * r ^ Int.natAbs ((j : ℤ) - k) * bk := by
  intro δ r φk bk
  have hbk0 : 0 ≤ bk := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hφ_smooth : ContDiff ℝ ∞ φk := (Complex.ofRealCLM.contDiff.comp (chi_smooth k)).mul hf
  have hφ_compact : HasCompactSupport φk := ((chi_compact k).comp_left Complex.ofReal_zero).mul_right
  have hφ_tsupp : tsupport φk ⊆ annS k := by
    apply closure_minimal _ (annS_isClosed k)
    intro x hx
    by_contra hnot
    apply hx
    have hnot' : x ∉ tsupport (chi k) := fun hm => hnot (tsupport_chi_subset_annS k hm)
    simp [φk, image_eq_zero_of_notMem_tsupport hnot']
  have hf_sq_int : Integrable (fun x => ‖f x‖ ^ 2) :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  let d : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ (max j k)
  have hd_pos : 0 < d := by unfold d; positivity
  have hl1_φ : ∫ y, ‖φk y‖ ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 2 + a * (k : ℝ)) * bk := by
    have hvol_fin : volume (annS k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (annS_subset_Icc k))
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := annS k) fun y hy => by
      have hnot : y ∉ tsupport φk := fun hm => hy (hφ_tsupp hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]]
    have hφ_norm_int : Integrable (fun y => ‖φk y‖) :=
      (hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_compact).norm
    have hφ_sq_int : Integrable (fun y => ‖φk y‖ ^ 2) :=
      (hφ_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hφ_compact.isCompact fun y hy => by
          simp [image_eq_zero_of_notMem_tsupport hy])
    have hcs := l1_le_sqrt_vol_mul_l2 (annS_measurable k) hvol_fin
      (fun _ => norm_nonneg _) hφ_norm_int.integrableOn hφ_sq_int.integrableOn
    have hφ_sq_le : ∫ y in annS k, ‖φk y‖ ^ 2 ≤ ∫ y in annS k, ‖f y‖ ^ 2 := by
      apply setIntegral_mono_on hφ_sq_int.integrableOn hf_sq_int.integrableOn (annS_measurable k)
      intro y _
      simp only [φk, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have h1 : |chi k y| ^ 2 ≤ 1 := by
        have := chi_abs_le_one k y; nlinarith [abs_nonneg (chi k y)]
      nlinarith [sq_nonneg ‖f y‖]
    refine hcs.trans ?_
    have hmul_le : (volume (annS k)).toReal * ∫ y in annS k, ‖φk y‖ ^ 2 ≤
        (4 * (2 : ℝ) ^ k) * ∫ y in annS k, ‖f y‖ ^ 2 :=
      mul_le_mul (annS_volume_le k) hφ_sq_le
        (setIntegral_nonneg (annS_measurable k) fun _ _ => sq_nonneg _) (by positivity)
    have h2k_sqrt : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc Real.sqrt ((volume (annS k)).toReal * ∫ y in annS k, ‖φk y‖ ^ 2)
        ≤ Real.sqrt ((4 * (2 : ℝ) ^ k) * ∫ y in annS k, ‖f y‖ ^ 2) := Real.sqrt_le_sqrt hmul_le
      _ = Real.sqrt (4 * (2 : ℝ) ^ k) * Real.sqrt (∫ y in annS k, ‖f y‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = 2 * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (∫ y in annS k, ‖f y‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], h2k_sqrt]
      _ = 2 * (2 : ℝ) ^ ((k : ℝ) / 2 + a * (k : ℝ)) * bk := by
          unfold bk
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hcancel : (2 : ℝ) ^ (a * (k : ℝ)) * (2 : ℝ) ^ (-a * (k : ℝ)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show a * (k : ℝ) + -a * (k : ℝ) = 0 by ring, Real.rpow_zero]
          calc 2 * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (∫ y in annS k, ‖f y‖ ^ 2)
              = 2 * (2 : ℝ) ^ ((k : ℝ) / 2) * ((2 : ℝ) ^ (a * (k : ℝ)) * (2 : ℝ) ^ (-a * (k : ℝ))) *
                  Real.sqrt (∫ y in annS k, ‖f y‖ ^ 2) := by rw [hcancel, mul_one]
            _ = _ := by ring
  let B : ℝ := 16 * cKer * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ) +
      ((k : ℝ) / 2 + a * (k : ℝ))) * bk
  have hB0 : 0 ≤ B := by
    unfold B
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) cKer_nonneg)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) hbk0
  have hd_rpow : d ^ (-(3 / 2 : ℝ)) = 8 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ)) := by
    unfold d
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) (max j k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : ((1 / 4 : ℝ)) ^ (-(3 / 2 : ℝ)) = 8 := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h1, mul_comm ((max j k : ℕ) : ℝ)]
  have hpt_A : ∀ x ∈ ringA j, ‖halfDerivative φk x‖ ≤ B := by
    intro x hx
    have hfar_x : ∀ y : ℝ, |x - y| < d → φk y = 0 := by
      intro y hy
      have hnot : y ∉ annS k := fun hm => not_le_of_gt hy (ringA_annS_dist hfar hx hm)
      exact image_eq_zero_of_notMem_tsupport fun hm => hnot (hφ_tsupp hm)
    have hbd := hd_off_support_bound hφ_smooth hφ_compact hd_pos hfar_x
    refine hbd.trans ?_
    rw [hd_rpow]
    have hcoef : 0 ≤ cKer * (8 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ))) :=
      mul_nonneg cKer_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
    have hmul := mul_le_mul_of_nonneg_left hl1_φ hcoef
    refine hmul.trans_eq ?_
    unfold B
    calc cKer * (8 * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ))) *
          (2 * (2 : ℝ) ^ ((k : ℝ) / 2 + a * (k : ℝ)) * bk)
        = 16 * cKer * ((2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ)) *
            (2 : ℝ) ^ ((k : ℝ) / 2 + a * (k : ℝ))) * bk := by ring
      _ = 16 * cKer * (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ) +
            ((k : ℝ) / 2 + a * (k : ℝ))) * bk := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hring_int : ∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2 ≤ 2 * (2 : ℝ) ^ j * B ^ 2 := by
    have hvol_fin : volume (ringA j) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (ringA_subset_Icc j))
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hmem := memLp_ringA (hd_cont hφ_smooth hφ_compact) j
    have hint_A : IntegrableOn (fun x => ‖halfDerivative φk x‖ ^ 2) (ringA j) :=
      (memLp_two_iff_integrable_sq_norm (hd_cont hφ_smooth hφ_compact).aestronglyMeasurable).mp hmem
    have hle := setIntegral_mono_on hint_A (integrableOn_const hvol_fin) (ringA_measurable j)
      fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hpt_A x hx) 2
    rw [setIntegral_const, Measure.real, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (ringA_volume_le j) (sq_nonneg B))
  have h2j_sqrt : Real.sqrt ((2 : ℝ) ^ j) = (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hsqrt_A : Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2) ≤
      Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * B := by
    calc Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)
        ≤ Real.sqrt (2 * (2 : ℝ) ^ j * B ^ 2) := Real.sqrt_le_sqrt hring_int
      _ = Real.sqrt (2 * (2 : ℝ) ^ j) * Real.sqrt (B ^ 2) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * B := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hB0, h2j_sqrt]
  have hexp_le : -(a / 2) * (j : ℝ) + (j : ℝ) / 2 +
      (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ) + ((k : ℝ) / 2 + a * (k : ℝ))) ≤
      -δ * (Int.natAbs ((j : ℤ) - k) : ℝ) := by
    unfold δ
    by_cases hjk : j ≤ k
    · rw [max_eq_right hjk]
      have hnat_eq : Int.natAbs ((j : ℤ) - k) = k - j := by omega
      rw [hnat_eq, Nat.cast_sub hjk]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · push Not at hjk
      rw [max_eq_left hjk.le]
      have hnat_eq : Int.natAbs ((j : ℤ) - k) = j - k := by omega
      rw [hnat_eq, Nat.cast_sub hjk.le]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hdiff : (0 : ℝ) ≤ (j : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjk.le
        linarith
      nlinarith
  have hrpow_le : (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) / 2) *
      (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ) + ((k : ℝ) / 2 + a * (k : ℝ))) ≤
      r ^ Int.natAbs ((j : ℤ) - k) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hr_eq : r ^ Int.natAbs ((j : ℤ) - k) =
        (2 : ℝ) ^ (-δ * (Int.natAbs ((j : ℤ) - k) : ℝ)) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  calc (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * Real.sqrt (∫ x in ringA j, ‖halfDerivative φk x‖ ^ 2)
      ≤ (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * (Real.sqrt 2 * (2 : ℝ) ^ ((j : ℝ) / 2) * B) :=
        mul_le_mul_of_nonneg_left hsqrt_A (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = (16 * Real.sqrt 2 * cKer) * ((2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) / 2) *
        (2 : ℝ) ^ (-(3 / 2 : ℝ) * ((max j k : ℕ) : ℝ) + ((k : ℝ) / 2 + a * (k : ℝ)))) * bk := by
        unfold B; ring
    _ ≤ (16 * Real.sqrt 2 * cKer) * r ^ Int.natAbs ((j : ℤ) - k) * bk := by
        have hc0 : 0 ≤ 16 * Real.sqrt 2 * cKer := mul_nonneg (by positivity) cKer_nonneg
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hc0) hbk0

private lemma half_mem_admissible {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a / 2 ∈ Admissible a := by
  obtain ⟨M, hM0, hM⟩ := eta_deriv_bound
  let δ : ℝ := (1 - a) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  let Cdiag : ℝ := (2 : ℝ) ^ a * (1 + 3 * M) * r⁻¹ ^ 2
  let Coff : ℝ := 16 * Real.sqrt 2 * cKer
  let C4 : ℝ := max Cdiag Coff
  have hCdiag0 : 0 ≤ Cdiag := by unfold Cdiag; positivity
  have hCoff0 : 0 ≤ Coff := mul_nonneg (by positivity) cKer_nonneg
  have hC4_0 : 0 ≤ C4 := le_trans hCdiag0 (le_max_left _ _)
  let K : ℝ := (2 : ℝ) ^ a * (2 * C4 ^ 2 * (2 / (1 - r)) ^ 2 * (3 * (5 : ℝ) ^ a))
  have hK0 : 0 ≤ K := by unfold K; positivity
  let Cnn : ℝ≥0 := ⟨Real.sqrt K + 1, by positivity⟩
  have hCnn_pos : 0 < Cnn := by
    change (0 : ℝ) < Real.sqrt K + 1
    positivity
  refine ⟨by linarith, Cnn, hCnn_pos, ?_⟩
  intro f hf hk
  obtain ⟨R, hR, hsub⟩ := hk.isCompact.isBounded.subset_closedBall_lt 1 0
  obtain ⟨N, hN_gt⟩ := exists_nat_gt R
  have h2N : R ≤ (2 : ℝ) ^ N :=
    hN_gt.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
  let φ : ℕ → ℝ → ℂ := fun k x => (chi k x : ℂ) * f x
  have hφ_smooth : ∀ k, ContDiff ℝ ∞ (φ k) := fun k =>
    (Complex.ofRealCLM.contDiff.comp (chi_smooth k)).mul hf
  have hφ_compact : ∀ k, HasCompactSupport (φ k) := fun k =>
    ((chi_compact k).comp_left Complex.ofReal_zero).mul_right
  have hφ_sum : (∑ k ∈ Finset.range (N + 1), φ k) = f := by
    ext x
    simp only [Finset.sum_apply, φ, ← Finset.sum_mul, ← Complex.ofReal_sum, chi_sum]
    by_cases hx : x ∈ tsupport f
    · have hbx : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hx
      have h1 : etaBump (x / (2 : ℝ) ^ N) = 1 := by
        apply etaBump.one_of_mem_closedBall
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, etaBump]
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ N by positivity),
          div_le_one (by positivity)]
        exact hbx.trans h2N
      simp [h1]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hhd_eq : ∀ x : ℝ, halfDerivative f x =
      ∑ k ∈ Finset.range (N + 1), halfDerivative (φ k) x := by
    intro x
    conv_lhs => rw [← hφ_sum]
    exact hd_sum (Finset.range (N + 1)) φ (fun k _ => hφ_smooth k) (fun k _ => hφ_compact k) x
  let ak : ℕ → ℝ := fun k => Real.sqrt (∫ x in annS k, ‖deriv f x‖ ^ 2)
  let bk : ℕ → ℝ := fun k => (2 : ℝ) ^ (-a * (k : ℝ)) * Real.sqrt (∫ x in annS k, ‖f x‖ ^ 2)
  have hak0 : ∀ k, 0 ≤ ak k := fun _ => Real.sqrt_nonneg _
  have hbk0 : ∀ k, 0 ≤ bk k := fun k => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hf_sq_int : Integrable (fun x => ‖f x‖ ^ 2) :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hdf_sq_int : Integrable (fun x => ‖deriv f x‖ ^ 2) :=
    ((hf.continuous_deriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hk.isCompact fun x hx => by simp [deriv_of_notMem_tsupport hx])
  have hblock : ∀ j k : ℕ,
      (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * Real.sqrt (∫ x in ringA j, ‖halfDerivative (φ k) x‖ ^ 2) ≤
        C4 * r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k) := by
    intro j k
    by_cases hnear : Int.natAbs ((j : ℤ) - k) ≤ 2
    · exact (diag_block_bound ha0 ha1 hM0 hM hf hk j k hnear).trans (by
        have : Cdiag ≤ C4 := le_max_left _ _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this (pow_nonneg hr0.le _)) (add_nonneg (hak0 k) (hbk0 k)))
    · have hfar : 3 ≤ Int.natAbs ((j : ℤ) - k) := by omega
      refine (offdiag_block_bound ha0 ha1 hf hk j k hfar).trans ?_
      have h1 : Coff * r ^ Int.natAbs ((j : ℤ) - k) * bk k ≤
          Coff * r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hak0 k))
          (mul_nonneg hCoff0 (pow_nonneg hr0.le _))
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr0.le _))
        (add_nonneg (hak0 k) (hbk0 k)))
  -- Sum over k via Minkowski on ringA j, then apply Schur over j ∈ range J
  have hsum_ak_bk : ∑ k ∈ Finset.range (N + 1), (ak k + bk k) ^ 2 ≤
      2 * (3 * (5 : ℝ) ^ a) *
        ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2)) := by
    have hstep1 : ∑ k ∈ Finset.range (N + 1), (ak k + bk k) ^ 2 ≤
        2 * (∑ k ∈ Finset.range (N + 1), (ak k) ^ 2 + ∑ k ∈ Finset.range (N + 1), (bk k) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      nlinarith [sq_nonneg (ak k - bk k)]
    have hak_sum : ∑ k ∈ Finset.range (N + 1), (ak k) ^ 2 ≤ 3 * ∫ x, ‖deriv f x‖ ^ 2 := by
      have hEq : ∀ k ∈ Finset.range (N + 1), (ak k) ^ 2 = ∫ x in annS k, ‖deriv f x‖ ^ 2 :=
        fun k _ => Real.sq_sqrt (setIntegral_nonneg (annS_measurable k) fun _ _ => sq_nonneg _)
      rw [Finset.sum_congr rfl hEq]
      exact sum_annS_integral_le hdf_sq_int (fun _ => sq_nonneg _) N
    have hwf_int : Integrable (fun x => ‖(weight a x : ℂ) * f x‖ ^ 2) :=
      (((Complex.continuous_ofReal.comp (weight_cont a)).mul hf.continuous).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hk.isCompact fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])
    have hbk_sum : ∑ k ∈ Finset.range (N + 1), (bk k) ^ 2 ≤
        3 * (5 : ℝ) ^ a * ∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2 := by
      have hle_k : ∀ k ∈ Finset.range (N + 1),
          (bk k) ^ 2 ≤ (5 : ℝ) ^ a * ∫ x in annS k, ‖(weight a x : ℂ) * f x‖ ^ 2 := by
        intro k _
        have hbk_sq : (bk k) ^ 2 = (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ∫ x in annS k, ‖f x‖ ^ 2 := by
          unfold bk
          rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
            Real.sq_sqrt (setIntegral_nonneg (annS_measurable k) fun _ _ => sq_nonneg _)]
          congr 2; push_cast; ring
        rw [hbk_sq, ← integral_const_mul, ← integral_const_mul]
        apply setIntegral_mono_on (hf_sq_int.integrableOn.const_mul _)
          (hwf_int.integrableOn.const_mul _) (annS_measurable k)
        intro x hx
        rw [weight_sq]
        have hx_le : |x| ≤ (2 : ℝ) ^ (k + 1) := abs_le.mpr (annS_subset_Icc k hx)
        have hx2 : x ^ 2 ≤ 4 * ((2 : ℝ) ^ k) ^ 2 := by
          have : x ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx_le 2
          linarith [show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 by ring]
        have h1x : 1 + x ^ 2 ≤ 5 * ((2 : ℝ) ^ k) ^ 2 := by
          have : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
          linarith
        have hpow : (1 + x ^ 2) ^ a ≤ (5 : ℝ) ^ a * (2 : ℝ) ^ (2 * a * (k : ℝ)) := by
          calc (1 + x ^ 2) ^ a ≤ (5 * ((2 : ℝ) ^ k) ^ 2) ^ a :=
                Real.rpow_le_rpow (by positivity) h1x ha0.le
            _ = (5 : ℝ) ^ a * (((2 : ℝ) ^ k) ^ 2) ^ a := Real.mul_rpow (by norm_num) (sq_nonneg _)
            _ = (5 : ℝ) ^ a * (2 : ℝ) ^ (2 * a * (k : ℝ)) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
                congr 2; push_cast; ring
        have hinv : (2 : ℝ) ^ (-2 * a * (k : ℝ)) ≤ (5 : ℝ) ^ a / (1 + x ^ 2) ^ a := by
          rw [le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ (-2 * a * (k : ℝ)) * (1 + x ^ 2) ^ a
              ≤ (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ((5 : ℝ) ^ a * (2 : ℝ) ^ (2 * a * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)
            _ = (5 : ℝ) ^ a * ((2 : ℝ) ^ (-2 * a * (k : ℝ)) * (2 : ℝ) ^ (2 * a * (k : ℝ))) := by ring
            _ = (5 : ℝ) ^ a := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                  show -2 * a * (k : ℝ) + 2 * a * (k : ℝ) = 0 by ring, Real.rpow_zero, mul_one]
        calc (2 : ℝ) ^ (-2 * a * (k : ℝ)) * ‖f x‖ ^ 2
            ≤ ((5 : ℝ) ^ a / (1 + x ^ 2) ^ a) * ‖f x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
          _ = (5 : ℝ) ^ a * (‖f x‖ ^ 2 / (1 + x ^ 2) ^ a) := by ring
      calc ∑ k ∈ Finset.range (N + 1), (bk k) ^ 2
          ≤ ∑ k ∈ Finset.range (N + 1), (5 : ℝ) ^ a * ∫ x in annS k, ‖(weight a x : ℂ) * f x‖ ^ 2 :=
            Finset.sum_le_sum hle_k
        _ = (5 : ℝ) ^ a * ∑ k ∈ Finset.range (N + 1), ∫ x in annS k, ‖(weight a x : ℂ) * f x‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (5 : ℝ) ^ a * (3 * ∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_annS_integral_le hwf_int (fun _ => sq_nonneg _) N)
              (Real.rpow_nonneg (by norm_num) _)
        _ = 3 * (5 : ℝ) ^ a * ∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2 := by ring
    have h5ge : (1 : ℝ) ≤ (5 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha0.le
    have hI1 : 0 ≤ ∫ x, ‖deriv f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hI2 : 0 ≤ ∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    nlinarith
  -- Partial sum bound over ringA j
  let u : ℝ → ℂ := fun x => (weight (a / 2) x : ℂ) * halfDerivative f x
  have hu_cont : Continuous u :=
    (Complex.continuous_ofReal.comp (weight_cont (a / 2))).mul (hd_cont hf hk)
  have hpart : ∀ J : ℕ, ∑ j ∈ Finset.range J, ∫⁻ x in ringA j, ‖u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (K * ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2))) := by
    intro J
    have hpiece : ∀ j ∈ Finset.range J, ∫⁻ x in ringA j, ‖u x‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 : ℝ) ^ a * ((2 : ℝ) ^ (-a * (j : ℝ)) *
          ∫ x in ringA j, ‖halfDerivative f x‖ ^ 2)) := by
      intro j _
      have hu_mem := memLp_ringA hu_cont j
      have hu_sq_int : IntegrableOn (fun x => ‖u x‖ ^ 2) (ringA j) :=
        (memLp_two_iff_integrable_sq_norm hu_cont.aestronglyMeasurable).mp hu_mem
      have hhd_mem := memLp_ringA (hd_cont hf hk) j
      have hhd_sq_int : IntegrableOn (fun x => ‖halfDerivative f x‖ ^ 2) (ringA j) :=
        (memLp_two_iff_integrable_sq_norm (hd_cont hf hk).aestronglyMeasurable).mp hhd_mem
      have hlin : (∫⁻ x in ringA j, ‖u x‖ₑ ^ 2) = ENNReal.ofReal (∫ x in ringA j, ‖u x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hu_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
        apply setLIntegral_congr_fun (ringA_measurable j)
        intro x _
        dsimp only
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hlin]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc, ← integral_const_mul]
      apply setIntegral_mono_on hu_sq_int (hhd_sq_int.const_mul _) (ringA_measurable j)
      intro x hx
      simp only [u, weight_sq]
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right (ringA_weight_le ha0 hx) (sq_nonneg _)
    calc ∑ j ∈ Finset.range J, ∫⁻ x in ringA j, ‖u x‖ₑ ^ 2
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal ((2 : ℝ) ^ a * ((2 : ℝ) ^ (-a * (j : ℝ)) *
            ∫ x in ringA j, ‖halfDerivative f x‖ ^ 2)) := Finset.sum_le_sum hpiece
      _ = ENNReal.ofReal (∑ j ∈ Finset.range J, (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a * (j : ℝ)) *
            ∫ x in ringA j, ‖halfDerivative f x‖ ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (setIntegral_nonneg (ringA_measurable j) fun _ _ => sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (K * ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]
          have hJ_le : ∀ j ∈ Finset.range J,
              (2 : ℝ) ^ (-a * (j : ℝ)) * ∫ x in ringA j, ‖halfDerivative f x‖ ^ 2 ≤
                C4 ^ 2 * (∑ k ∈ Finset.range (N + 1),
                  r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k)) ^ 2 := by
            intro j _
            have hmink : Real.sqrt (∫ x in ringA j, ‖halfDerivative f x‖ ^ 2) ≤
                ∑ k ∈ Finset.range (N + 1),
                  Real.sqrt (∫ x in ringA j, ‖halfDerivative (φ k) x‖ ^ 2) := by
              have hEq : (fun x => ‖halfDerivative f x‖ ^ 2) =
                  fun x => ‖∑ k ∈ Finset.range (N + 1), halfDerivative (φ k) x‖ ^ 2 := by
                ext x; rw [hhd_eq x]
              rw [hEq]
              exact l2_sum_le_ringA (Finset.range (N + 1)) (fun k => halfDerivative (φ k))
                (fun k _ => hd_cont (hφ_smooth k) (hφ_compact k)) j
            have hmul : (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) *
                Real.sqrt (∫ x in ringA j, ‖halfDerivative f x‖ ^ 2) ≤
                C4 * ∑ k ∈ Finset.range (N + 1),
                  r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k) := by
              calc (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) *
                    Real.sqrt (∫ x in ringA j, ‖halfDerivative f x‖ ^ 2)
                  ≤ (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) * ∑ k ∈ Finset.range (N + 1),
                      Real.sqrt (∫ x in ringA j, ‖halfDerivative (φ k) x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg (by norm_num) _)
                _ = ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (-(a / 2) * (j : ℝ)) *
                      Real.sqrt (∫ x in ringA j, ‖halfDerivative (φ k) x‖ ^ 2) := Finset.mul_sum _ _ _
                _ ≤ ∑ k ∈ Finset.range (N + 1), C4 * r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k) :=
                    Finset.sum_le_sum fun k _ => hblock j k
                _ = C4 * ∑ k ∈ Finset.range (N + 1),
                      r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k) := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            have hsq := pow_le_pow_left₀ (by positivity) hmul 2
            rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num),
              Real.sq_sqrt (setIntegral_nonneg (ringA_measurable j) fun _ _ => sq_nonneg _),
              mul_pow] at hsq
            have hexp_eq : -(a / 2) * (j : ℝ) * ((2 : ℕ) : ℝ) = -a * (j : ℝ) := by push_cast; ring
            rw [hexp_eq] at hsq
            exact hsq
          calc (2 : ℝ) ^ a * ∑ j ∈ Finset.range J,
                (2 : ℝ) ^ (-a * (j : ℝ)) * ∫ x in ringA j, ‖halfDerivative f x‖ ^ 2
              ≤ (2 : ℝ) ^ a * ∑ j ∈ Finset.range J, C4 ^ 2 *
                  (∑ k ∈ Finset.range (N + 1),
                    r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k)) ^ 2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJ_le) (Real.rpow_nonneg (by norm_num) _)
            _ = (2 : ℝ) ^ a * C4 ^ 2 * ∑ j ∈ Finset.range J,
                  (∑ k ∈ Finset.range (N + 1),
                    r ^ Int.natAbs ((j : ℤ) - k) * (ak k + bk k)) ^ 2 := by
                rw [← Finset.mul_sum]; ring
            _ ≤ (2 : ℝ) ^ a * C4 ^ 2 * ((2 / (1 - r)) ^ 2 *
                  ∑ k ∈ Finset.range (N + 1), (ak k + bk k) ^ 2) :=
                mul_le_mul_of_nonneg_left (schur_finite hr0.le hr1 J (N + 1) (fun k => ak k + bk k))
                  (by positivity)
            _ ≤ (2 : ℝ) ^ a * C4 ^ 2 * ((2 / (1 - r)) ^ 2 *
                  (2 * (3 * (5 : ℝ) ^ a) *
                    ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ak_bk (by positivity))
                  (by positivity)
            _ = K * ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2)) := by
                unfold K; ring
  -- Conclude full lintegral bound via iUnion and iSup
  have hfull : ∫⁻ x, ‖u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (K * ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2))) := by
    have hunion : ∫⁻ x, ‖u x‖ₑ ^ 2 = ∑' j, ∫⁻ x in ringA j, ‖u x‖ₑ ^ 2 := by
      rw [← setLIntegral_univ, ← ringA_iUnion,
        lintegral_iUnion ringA_measurable ringA_pairwiseDisjoint]
    rw [hunion, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hpart
  -- Take square root to get l2Norm bound
  let D := (l2Norm (deriv f)).toReal
  let V := (l2Norm (fun x => (weight a x : ℂ) * f x)).toReal
  have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hD_sq : ∫ x, ‖deriv f x‖ ^ 2 = D ^ 2 := (l2_sq (hf.continuous_deriv (by simp))).symm
  have hV_sq : ∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2 = V ^ 2 :=
    (l2_sq ((Complex.continuous_ofReal.comp (weight_cont a)).mul hf.continuous)).symm
  have h1_ne : l2Norm (deriv f) ≠ ⊤ :=
    ((hf.continuous_deriv (by simp)).memLp_of_hasCompactSupport hk.deriv).eLpNorm_ne_top
  have h2_ne : l2Norm (fun x => (weight a x : ℂ) * f x) ≠ ⊤ :=
    (((Complex.continuous_ofReal.comp (weight_cont a)).mul hf.continuous).memLp_of_hasCompactSupport
      (hk.mul_left (f := fun x => (weight a x : ℂ)))).eLpNorm_ne_top
  have hsq_le : K * ((∫ x, ‖deriv f x‖ ^ 2) + (∫ x, ‖(weight a x : ℂ) * f x‖ ^ 2)) ≤
      ((Cnn : ℝ) * (D + V)) ^ 2 := by
    rw [hD_sq, hV_sq, mul_pow]
    have hDV : D ^ 2 + V ^ 2 ≤ (D + V) ^ 2 := by nlinarith
    have hKC : K ≤ (Cnn : ℝ) ^ 2 := by
      change K ≤ (Real.sqrt K + 1) ^ 2
      nlinarith [Real.sq_sqrt hK0, Real.sqrt_nonneg K]
    exact mul_le_mul hKC hDV (by positivity) (sq_nonneg _)
  have hfull' : ∫⁻ x, ‖u x‖ₑ ^ 2 ≤ ENNReal.ofReal (((Cnn : ℝ) * (D + V)) ^ 2) :=
    hfull.trans (ENNReal.ofReal_le_ofReal hsq_le)
  have hl2_eq : l2Norm u = (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    unfold l2Norm
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    apply lintegral_congr
    intro x
    norm_cast
  rw [hl2_eq]
  calc (∫⁻ x, ‖u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (((Cnn : ℝ) * (D + V)) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hfull' (by norm_num)
    _ = ENNReal.ofReal ((Cnn : ℝ) * (D + V)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    _ = (Cnn : ℝ≥0∞) * (l2Norm (deriv f) + l2Norm (fun x => (weight a x : ℂ) * f x)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg Cnn), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_add hD_nonneg hV_nonneg,
          ENNReal.ofReal_toReal h1_ne, ENNReal.ofReal_toReal h2_ne]

lemma main_proof : ∀ a : ℝ, 0 < a →
    Admissible a = if a < 1 then Set.Ici (a / 2) else ∅ := by
  intro a ha
  by_cases ha1 : a < 1
  · rw [if_pos ha1]
    ext b
    simp only [Set.mem_Ici]
    exact ⟨le_of_admissible ha ha1, fun hb => admissible_mono_b hb (half_mem_admissible ha ha1)⟩
  · rw [if_neg ha1]
    exact admissible_empty_of_ge_one (not_lt.mp ha1)


end

end OMA.P_mo_436342_c3

theorem OMA.solution : type_of% @OMA.S_mo_436342_c3.main :=
  OMA.P_mo_436342_c3.main_proof
