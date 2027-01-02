import OMAStatements.S_mo_195117_c3

/-!
Proof of `OMA.S_mo_195117_c3.main` (https://mathoverflow.net/questions/195117).

- Part A establishes the exact ellipsoidal Newtonian potential formula in terms
  of the profile `f` via the Gaussian heat-kernel representation of `1 / |x - y|`,
  Tonelli theorem, 1D Gaussian integrals, and Weierstrass polynomial approximation
  on `[0, 1]`.
- Part B derives monotonicity of superlevel sets in `tailInt f`, the exact global
  maximum at `0` and nonemptiness threshold, coordinate-box monotonicity, spherical
  convexity, and non-spherical anisotropy / non-ellipsoidality.
- Part C disproves convexity of both open and closed superlevel sets in general;
  this two-scale prolate-spheroid counterexample adapts lemmas from `mo-195117-c2`.
-/

namespace OMA.P_mo_195117_c3

open MeasureTheory Set Filter Topology OMA.S_mo_195117_c3
open scoped ENNReal

noncomputable section

/-! Part A: Exact Ellipsoidal Potential Formula via Gaussian Heat Kernel and Weierstrass -/

lemma q_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : E) :
    0 ≤ Q a b c x := by
  unfold Q; positivity

lemma qtau_nonneg {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ) (x : E) :
    0 ≤ Qtau a b c τ x := by
  unfold Qtau; positivity

lemma ellipWeight_pos {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ) :
    0 < ellipWeight a b c τ := by
  unfold ellipWeight
  positivity

lemma integrableOn_inv_sqrt_cube {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun τ : ℝ => (Real.sqrt ((1 + m * τ) ^ 3))⁻¹) (Ioi 0) := by
  let g : ℝ → ℝ := fun τ => -2 / (m * Real.sqrt (1 + m * τ))
  have hderiv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt g ((Real.sqrt ((1 + m * τ) ^ 3))⁻¹) τ := by
    intro τ hτ
    have h1 : 0 < 1 + m * τ := by nlinarith [mem_Ici.mp hτ]
    have hs : 0 < Real.sqrt (1 + m * τ) := Real.sqrt_pos.mpr h1
    have hd1 : HasDerivAt (fun x => 1 + m * x) m τ := by
      simpa using ((hasDerivAt_id τ).const_mul m).const_add 1
    have hd2 : HasDerivAt (fun x => Real.sqrt (1 + m * x)) (m / (2 * Real.sqrt (1 + m * τ))) τ :=
      hd1.sqrt h1.ne'
    have hd3 : HasDerivAt (fun x => m * Real.sqrt (1 + m * x))
        (m * (m / (2 * Real.sqrt (1 + m * τ)))) τ := hd2.const_mul m
    have hne : m * Real.sqrt (1 + m * τ) ≠ 0 := by positivity
    have hd4 : HasDerivAt g
        ((-2 : ℝ) * (-(m * (m / (2 * Real.sqrt (1 + m * τ)))) / (m * Real.sqrt (1 + m * τ)) ^ 2)) τ := by
      have hfg : g = fun y => (-2 : ℝ) * (m * Real.sqrt (1 + m * y))⁻¹ := by
        ext y; simp [g, div_eq_mul_inv]
      rw [hfg]
      exact (hd3.inv hne).const_mul (-2 : ℝ)
    have hval : (-2 : ℝ) * (-(m * (m / (2 * Real.sqrt (1 + m * τ)))) / (m * Real.sqrt (1 + m * τ)) ^ 2) =
        (Real.sqrt ((1 + m * τ) ^ 3))⁻¹ := by
      have hsq : Real.sqrt ((1 + m * τ) ^ 3) = (1 + m * τ) * Real.sqrt (1 + m * τ) := by
        rw [show (1 + m * τ) ^ 3 = (1 + m * τ) ^ 2 * (1 + m * τ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
      rw [hsq]
      have hsq2 : Real.sqrt (1 + m * τ) ^ 2 = 1 + m * τ := Real.sq_sqrt h1.le
      field_simp [hm.ne', hs.ne', h1.ne']
      nlinarith [hsq2]
    rwa [hval] at hd4
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlin : Tendsto (fun τ : ℝ => 1 + m * τ) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hm)
    have hsqrt : Tendsto (fun τ : ℝ => Real.sqrt (1 + m * τ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hlin
    have hden : Tendsto (fun τ : ℝ => m * Real.sqrt (1 + m * τ)) atTop atTop :=
      hsqrt.const_mul_atTop hm
    simpa [g, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (-2 : ℝ)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun τ hτ => by positivity) htend

lemma integrableOn_ellipWeight {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (ellipWeight a b c) (Ioi 0) := by
  let m := min (min a b) c
  have hm : 0 < m := lt_min (lt_min ha hb) hc
  have hma : m ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmb : m ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmc : m ≤ c := min_le_right _ _
  refine (integrableOn_inv_sqrt_cube hm).mono' ?_ ?_
  · exact (by unfold ellipWeight; fun_prop : Measurable (ellipWeight a b c)).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := hτ
    rw [Real.norm_of_nonneg (ellipWeight_pos ha hb hc hτ0.le).le]
    unfold ellipWeight
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    have h1 : 1 + m * τ ≤ 1 + a * τ := by nlinarith
    have h2 : 1 + m * τ ≤ 1 + b * τ := by nlinarith
    have h3 : 1 + m * τ ≤ 1 + c * τ := by nlinarith
    have h12 : (1 + m * τ) * (1 + m * τ) ≤ (1 + a * τ) * (1 + b * τ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc (1 + m * τ) ^ 3 = (1 + m * τ) * (1 + m * τ) * (1 + m * τ) := by ring
      _ ≤ (1 + a * τ) * (1 + b * τ) * (1 + c * τ) :=
        mul_le_mul h12 h3 (by positivity) (by positivity)

lemma lintegral_inv_sqrt_mul_exp {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt t)⁻¹ * Real.exp (-t * r)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / r)) := by
  have himg : (fun u : ℝ => u ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * u) (Ioi 0) u := by
    intro u _
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u ^ 2) (Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 0 ≤ u₁ := le_of_lt hu₁
    have h2 : 0 ≤ u₂ := le_of_lt hu₂
    nlinarith [sq_nonneg (u₁ - u₂)]
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr : ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal |2 * u| * ENNReal.ofReal ((Real.sqrt (u ^ 2))⁻¹ * Real.exp (-(u ^ 2) * r)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-r * u ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    rw [abs_of_pos (by positivity : 0 < 2 * u), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_sq hu0.le]
    have : 2 * u * (u⁻¹ * Real.exp (-(u ^ 2) * r)) = 2 * Real.exp (-r * u ^ 2) := by
      have hmul : 2 * u * u⁻¹ = 2 := by field_simp [hu0.ne']
      calc 2 * u * (u⁻¹ * Real.exp (-(u ^ 2) * r))
          = (2 * u * u⁻¹) * Real.exp (-(u ^ 2) * r) := by ring
        _ = 2 * Real.exp (-r * u ^ 2) := by rw [hmul]; congr 1; ring
    exact this
  rw [hcongr]
  have hint : IntegrableOn (fun u : ℝ => 2 * Real.exp (-r * u ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hr).const_mul 2).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => by positivity)]
  rw [integral_const_mul, integral_gaussian_Ioi]
  congr 1
  ring

lemma lintegral_gaussian_1d {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-p * y ^ 2 - t * (x - y) ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / (p + t)) * Real.exp (-(p * t / (p + t)) * x ^ 2)) := by
  have hpt : 0 < p + t := by linarith
  have heq : ∀ y : ℝ, Real.exp (-p * y ^ 2 - t * (x - y) ^ 2) =
      Real.exp (-(p * t / (p + t)) * x ^ 2) *
        Real.exp (-(p + t) * (y - t * x / (p + t)) ^ 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    field_simp [hpt.ne']
    ring
  simp_rw [heq]
  have hint : Integrable (fun y : ℝ => Real.exp (-(p * t / (p + t)) * x ^ 2) *
      Real.exp (-(p + t) * (y - t * x / (p + t)) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hpt).comp_sub_right (t * x / (p + t))).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-(p + t) * y ^ 2)),
    integral_gaussian]
  congr 1
  ring

lemma lintegral_gaussian_3d_heat {α a b c t : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (Real.exp (-α * Q a b c y) * Real.exp (-t * D x y)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / (α * a + t)) *
        Real.sqrt (Real.pi / (α * b + t)) *
        Real.sqrt (Real.pi / (α * c + t)) *
        Real.exp (-((α * a * t / (α * a + t)) * x.1 ^ 2 +
          (α * b * t / (α * b + t)) * x.2.1 ^ 2 +
          (α * c * t / (α * c + t)) * x.2.2 ^ 2))) := by
  let g1 : ℝ → ℝ≥0∞ := fun y1 => ENNReal.ofReal (Real.exp (-(α * a) * y1 ^ 2 - t * (x.1 - y1) ^ 2))
  let g2 : ℝ → ℝ≥0∞ := fun y2 => ENNReal.ofReal (Real.exp (-(α * b) * y2 ^ 2 - t * (x.2.1 - y2) ^ 2))
  let g3 : ℝ → ℝ≥0∞ := fun y3 => ENNReal.ofReal (Real.exp (-(α * c) * y3 ^ 2 - t * (x.2.2 - y3) ^ 2))
  have hfac : ∀ y : E,
      ENNReal.ofReal (Real.exp (-α * Q a b c y) * Real.exp (-t * D x y)) =
        g1 y.1 * (g2 y.2.1 * g3 y.2.2) := by
    intro y
    simp only [g1, g2, g3]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Q D
    ring
  simp_rw [hfac]
  have hm1 : AEMeasurable g1 volume :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable).aemeasurable
  have hm2 : AEMeasurable g2 volume :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable).aemeasurable
  have hm3 : AEMeasurable g3 volume :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable).aemeasurable
  have hm23 : AEMeasurable (fun z : ℝ × ℝ => g2 z.1 * g3 z.2) (volume.prod volume) :=
    (hm2.comp_fst).mul (hm3.comp_snd)
  change ∫⁻ y : ℝ × (ℝ × ℝ), g1 y.1 * (g2 y.2.1 * g3 y.2.2) ∂(volume.prod (volume.prod volume)) = _
  rw [lintegral_prod_mul (μ := volume) (ν := volume.prod volume) hm1 hm23, lintegral_prod_mul hm2 hm3]
  rw [lintegral_gaussian_1d (by positivity) ht x.1,
    lintegral_gaussian_1d (by positivity) ht x.2.1,
    lintegral_gaussian_1d (by positivity) ht x.2.2]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : Real.exp (-(α * a * t / (α * a + t)) * x.1 ^ 2) *
      Real.exp (-(α * b * t / (α * b + t)) * x.2.1 ^ 2) *
      Real.exp (-(α * c * t / (α * c + t)) * x.2.2 ^ 2) =
      Real.exp (-((α * a * t / (α * a + t)) * x.1 ^ 2 +
        (α * b * t / (α * b + t)) * x.2.1 ^ 2 +
        (α * c * t / (α * c + t)) * x.2.2 ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.sqrt (Real.pi / (α * a + t)) * Real.exp (-(α * a * t / (α * a + t)) * x.1 ^ 2) *
        (Real.sqrt (Real.pi / (α * b + t)) * Real.exp (-(α * b * t / (α * b + t)) * x.2.1 ^ 2) *
          (Real.sqrt (Real.pi / (α * c + t)) * Real.exp (-(α * c * t / (α * c + t)) * x.2.2 ^ 2)))
      = Real.sqrt (Real.pi / (α * a + t)) * Real.sqrt (Real.pi / (α * b + t)) *
        Real.sqrt (Real.pi / (α * c + t)) *
        (Real.exp (-(α * a * t / (α * a + t)) * x.1 ^ 2) *
          Real.exp (-(α * b * t / (α * b + t)) * x.2.1 ^ 2) *
          Real.exp (-(α * c * t / (α * c + t)) * x.2.2 ^ 2)) := by ring
    _ = _ := by rw [hexp]

lemma lintegral_gaussian_potential {α a b c : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (Real.exp (-α * Q a b c y) / Real.sqrt (D x y)) =
      ENNReal.ofReal Real.pi *
        ∫⁻ τ in Ioi (0 : ℝ),
          ENNReal.ofReal (α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ) := by
  let G : E → ℝ → ℝ≥0∞ := fun y t =>
    ENNReal.ofReal (Real.exp (-α * Q a b c y) * ((Real.sqrt t)⁻¹ * Real.exp (-t * D x y)))
  have hGmeas : Measurable (Function.uncurry G) := by
    unfold Function.uncurry G Q D
    fun_prop
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure E))
    (ν := (volume.restrict (Ioi (0 : ℝ)))) hGmeas.aemeasurable
  have hlhs : ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), G y t =
      ENNReal.ofReal (Real.sqrt Real.pi) *
        ∫⁻ y : E, ENNReal.ofReal (Real.exp (-α * Q a b c y) / Real.sqrt (D x y)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    have hsing : volume ({x} : Set E) = 0 := by
      rw [show ({x} : Set E) = {x.1} ×ˢ ({x.2.1} ×ˢ {x.2.2}) by
        ext y; simp [Prod.ext_iff]]
      change (volume.prod (volume.prod volume)) ({x.1} ×ˢ ({x.2.1} ×ˢ {x.2.2})) = 0
      simp
    filter_upwards [ae_iff.mpr (show volume {y : E | ¬ y ≠ x} = 0 by simpa using hsing)] with y hy
    have hD : 0 < D x y := by
      unfold D
      by_contra hle
      push Not at hle
      have h1 : x.1 - y.1 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
      have h2 : x.2.1 - y.2.1 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
      have h3 : x.2.2 - y.2.2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
      apply hy
      ext <;> linarith
    have hpull : ∀ t : ℝ, G y t =
        ENNReal.ofReal (Real.exp (-α * Q a b c y)) *
          ENNReal.ofReal ((Real.sqrt t)⁻¹ * Real.exp (-t * D x y)) := fun t =>
      ENNReal.ofReal_mul (Real.exp_nonneg _)
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sqrt_mul_exp hD]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le]
    ring
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : E, G y t =
      ENNReal.ofReal (Real.sqrt Real.pi) *
        (ENNReal.ofReal Real.pi *
          ∫⁻ τ in Ioi (0 : ℝ),
            ENNReal.ofReal (α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ)) := by
    have hinner : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : E, G y t =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((Real.sqrt t)⁻¹ *
          (Real.sqrt (Real.pi / (α * a + t)) *
           Real.sqrt (Real.pi / (α * b + t)) *
           Real.sqrt (Real.pi / (α * c + t)) *
           Real.exp (-((α * a * t / (α * a + t)) * x.1 ^ 2 +
             (α * b * t / (α * b + t)) * x.2.1 ^ 2 +
             (α * c * t / (α * c + t)) * x.2.2 ^ 2)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      have hGeq : ∀ y : E, G y t =
          ENNReal.ofReal (Real.sqrt t)⁻¹ *
            ENNReal.ofReal (Real.exp (-α * Q a b c y) * Real.exp (-t * D x y)) := by
        intro y
        unfold G
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      simp_rw [hGeq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gaussian_3d_heat hα ha hb hc ht0 x,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [hinner]
    have himg : (fun τ : ℝ => α / τ) '' Ioi 0 = Ioi 0 := by
      ext t
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨τ, hτ, rfl⟩; positivity
      · intro ht; exact ⟨α / t, by positivity, by field_simp [ht.ne']⟩
    have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => α / s) (-α / τ ^ 2) (Ioi 0) τ := by
      intro τ hτ
      have hτ0 : τ ≠ 0 := ne_of_gt hτ
      have hd : HasDerivAt (fun s : ℝ => α * s⁻¹) (α * -(τ ^ 2)⁻¹) τ :=
        (hasDerivAt_inv hτ0).const_mul α
      have hfun : (fun s : ℝ => α * s⁻¹) = (fun s : ℝ => α / s) := by ext s; rw [div_eq_mul_inv]
      have hval : α * -(τ ^ 2)⁻¹ = -α / τ ^ 2 := by ring
      rw [hfun, hval] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn (fun τ : ℝ => α / τ) (Ioi (0 : ℝ)) := by
      intro τ₁ hτ₁ τ₂ hτ₂ heq
      have h1 : 0 < τ₁ := hτ₁
      have h2 : 0 < τ₂ := hτ₂
      have : α * τ₂ = α * τ₁ := by
        have := (div_eq_div_iff h1.ne' h2.ne').mp heq
        linarith
      nlinarith
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 < τ := hτ
    rw [abs_of_neg (by
      have hpos : 0 < α / τ ^ 2 := by positivity
      have hneg : -α / τ ^ 2 = -(α / τ ^ 2) := by ring
      linarith : -α / τ ^ 2 < 0)]
    rw [show -(-α / τ ^ 2) = α / τ ^ 2 by ring]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1a : 0 < 1 + a * τ := by positivity
    have h1b : 0 < 1 + b * τ := by positivity
    have h1c : 0 < 1 + c * τ := by positivity
    have hqeq : (α * a * (α / τ) / (α * a + α / τ)) * x.1 ^ 2 +
        (α * b * (α / τ) / (α * b + α / τ)) * x.2.1 ^ 2 +
        (α * c * (α / τ) / (α * c + α / τ)) * x.2.2 ^ 2 = α * Qtau a b c τ x := by
      unfold Qtau
      have ha1 : α * a * (α / τ) / (α * a + α / τ) = α * a / (1 + a * τ) := by
        field_simp [hτ0.ne', h1a.ne', hα.ne']; ring
      have hb1 : α * b * (α / τ) / (α * b + α / τ) = α * b / (1 + b * τ) := by
        field_simp [hτ0.ne', h1b.ne', hα.ne']; ring
      have hc1 : α * c * (α / τ) / (α * c + α / τ) = α * c / (1 + c * τ) := by
        field_simp [hτ0.ne', h1c.ne', hα.ne']; ring
      rw [ha1, hb1, hc1]; ring
    rw [hqeq]
    have hsq_eq : Real.sqrt (Real.pi / (α * a + α / τ)) *
        Real.sqrt (Real.pi / (α * b + α / τ)) *
        Real.sqrt (Real.pi / (α * c + α / τ)) =
        Real.sqrt Real.pi * Real.pi * (Real.sqrt (τ / α)) ^ 3 * ellipWeight a b c τ := by
      have ha' : α * a + α / τ = (α / τ) * (1 + a * τ) := by field_simp [hτ0.ne']; ring
      have hb' : α * b + α / τ = (α / τ) * (1 + b * τ) := by field_simp [hτ0.ne']; ring
      have hc' : α * c + α / τ = (α / τ) * (1 + c * τ) := by field_simp [hτ0.ne']; ring
      rw [ha', hb', hc']
      have hdiv : ∀ u : ℝ, 0 < u → Real.sqrt (Real.pi / ((α / τ) * u)) =
          Real.sqrt Real.pi * Real.sqrt (τ / α) * (Real.sqrt u)⁻¹ := by
        intro u hu
        rw [show Real.pi / ((α / τ) * u) = Real.pi * (τ / α) * u⁻¹ by field_simp [hτ0.ne', hα.ne', hu.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_pos.le, Real.sqrt_inv]
      rw [hdiv _ h1a, hdiv _ h1b, hdiv _ h1c]
      unfold ellipWeight
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul h1a.le, mul_inv, mul_inv]
      have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      calc Real.sqrt Real.pi * Real.sqrt (τ / α) * (Real.sqrt (1 + a * τ))⁻¹ *
            (Real.sqrt Real.pi * Real.sqrt (τ / α) * (Real.sqrt (1 + b * τ))⁻¹) *
            (Real.sqrt Real.pi * Real.sqrt (τ / α) * (Real.sqrt (1 + c * τ))⁻¹)
          = Real.sqrt Real.pi * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (Real.sqrt (τ / α)) ^ 3 *
            ((Real.sqrt (1 + a * τ))⁻¹ * (Real.sqrt (1 + b * τ))⁻¹ * (Real.sqrt (1 + c * τ))⁻¹) := by ring
        _ = Real.sqrt Real.pi * Real.pi * (Real.sqrt (τ / α)) ^ 3 *
            ((Real.sqrt (1 + a * τ))⁻¹ * (Real.sqrt (1 + b * τ))⁻¹ * (Real.sqrt (1 + c * τ))⁻¹) := by rw [hpi]
    rw [hsq_eq]
    have hsqrt_inv : (Real.sqrt (α / τ))⁻¹ = Real.sqrt (τ / α) := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hsqrt_inv]
    have hpow4 : Real.sqrt (τ / α) * (Real.sqrt (τ / α)) ^ 3 = (τ / α) ^ 2 := by
      have h2 : Real.sqrt (τ / α) ^ 2 = τ / α := Real.sq_sqrt (by positivity)
      calc Real.sqrt (τ / α) * (Real.sqrt (τ / α)) ^ 3
          = (Real.sqrt (τ / α) ^ 2) ^ 2 := by ring
        _ = (τ / α) ^ 2 := by rw [h2]
    rw [show -(α * Qtau a b c τ x) = -α * Qtau a b c τ x by ring]
    calc α / τ ^ 2 * (Real.sqrt (τ / α) * (Real.sqrt Real.pi * Real.pi * (Real.sqrt (τ / α)) ^ 3 *
          ellipWeight a b c τ * Real.exp (-α * Qtau a b c τ x)))
        = α / τ ^ 2 * (Real.sqrt (τ / α) * (Real.sqrt (τ / α)) ^ 3) *
          (Real.sqrt Real.pi * Real.pi * ellipWeight a b c τ * Real.exp (-α * Qtau a b c τ x)) := by ring
      _ = α / τ ^ 2 * (τ / α) ^ 2 *
          (Real.sqrt Real.pi * Real.pi * ellipWeight a b c τ * Real.exp (-α * Qtau a b c τ x)) := by rw [hpow4]
      _ = Real.sqrt Real.pi * Real.pi * (α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ) := by
          field_simp [hτ0.ne', hα.ne']
  have hcomb : ENNReal.ofReal (Real.sqrt Real.pi) *
      ∫⁻ y : E, ENNReal.ofReal (Real.exp (-α * Q a b c y) / Real.sqrt (D x y)) =
      ENNReal.ofReal (Real.sqrt Real.pi) *
        (ENNReal.ofReal Real.pi *
          ∫⁻ τ in Ioi (0 : ℝ),
            ENNReal.ofReal (α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ)) := by
    rw [← hlhs, hswap, hrhs]
  have hne0 : ENNReal.ofReal (Real.sqrt Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  exact (ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hcomb

lemma integrable_gaussian_potential {α a b c : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : E) :
    Integrable (fun y : E => Real.exp (-α * Q a b c y) / Real.sqrt (D x y)) := by
  have hmeas : AEStronglyMeasurable (fun y : E => Real.exp (-α * Q a b c y) / Real.sqrt (D x y)) volume :=
    (by unfold Q D; fun_prop : Measurable (fun y : E => Real.exp (-α * Q a b c y) / Real.sqrt (D x y))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ y : E, 0 ≤ Real.exp (-α * Q a b c y) / Real.sqrt (D x y) := fun y => by positivity
  simp_rw [Real.enorm_eq_ofReal (hnn _)]
  rw [lintegral_gaussian_potential hα ha hb hc x]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hint : IntegrableOn (fun τ => α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ) (Ioi 0) := by
    refine ((integrableOn_ellipWeight ha hb hc).const_mul α⁻¹).mono' ?_ ?_
    · exact (by unfold Qtau ellipWeight; fun_prop : Measurable _).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      rw [Real.norm_of_nonneg (by have := ellipWeight_pos ha hb hc hτ0; positivity)]
      have hexp : Real.exp (-α * Qtau a b c τ x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := qtau_nonneg ha hb hc hτ0 x
        nlinarith
      have hw := (ellipWeight_pos ha hb hc hτ0).le
      nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ α⁻¹)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
      have := ellipWeight_pos ha hb hc (le_of_lt hτ); positivity)]
  exact ENNReal.ofReal_lt_top

lemma potential_gaussian {α a b c : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : E) :
    V (fun y : E => Real.exp (-α * Q a b c y)) x =
      Real.pi * ∫ τ in Ioi (0 : ℝ),
        α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ := by
  have hint_lhs := integrable_gaussian_potential hα ha hb hc x
  have hint_rhs : IntegrableOn (fun τ => α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ) (Ioi 0) := by
    refine ((integrableOn_ellipWeight ha hb hc).const_mul α⁻¹).mono' ?_ ?_
    · exact (by unfold Qtau ellipWeight; fun_prop : Measurable _).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      rw [Real.norm_of_nonneg (by have := ellipWeight_pos ha hb hc hτ0; positivity)]
      have hexp : Real.exp (-α * Qtau a b c τ x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := qtau_nonneg ha hb hc hτ0 x
        nlinarith
      have hw := (ellipWeight_pos ha hb hc hτ0).le
      nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ α⁻¹)]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun y => by positivity)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_rhs
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
      have := ellipWeight_pos ha hb hc (le_of_lt hτ); positivity)
  have h3 : ENNReal.ofReal (V (fun y => Real.exp (-α * Q a b c y)) x) =
      ENNReal.ofReal (Real.pi * ∫ τ in Ioi (0 : ℝ),
        α⁻¹ * Real.exp (-α * Qtau a b c τ x) * ellipWeight a b c τ) := by
    unfold V
    rw [h1, lintegral_gaussian_potential hα ha hb hc x, ← h2,
      ← ENNReal.ofReal_mul Real.pi_pos.le]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ => by positivity)
    (mul_nonneg Real.pi_pos.le (setIntegral_nonneg measurableSet_Ioi fun τ hτ => by
      have := ellipWeight_pos ha hb hc (le_of_lt hτ); positivity))).mp h3

lemma integral_exp_Ioi {α : ℝ} (hα : 0 < α) (q : ℝ) :
    ∫ m in Ioi q, Real.exp (-α * m) = α⁻¹ * Real.exp (-α * q) := by
  let g : ℝ → ℝ := fun m => -α⁻¹ * Real.exp (-α * m)
  have hderiv : ∀ m ∈ Ici q, HasDerivAt g (Real.exp (-α * m)) m := by
    intro m _
    have hd : HasDerivAt (fun x => -α * x) (-α) m := by
      simpa using (hasDerivAt_id m).const_mul (-α)
    have h1 : HasDerivAt g (-α⁻¹ * (Real.exp (-α * m) * -α)) m := hd.exp.const_mul (-α⁻¹)
    have hval : -α⁻¹ * (Real.exp (-α * m) * -α) = Real.exp (-α * m) := by
      have hmul : -α⁻¹ * (Real.exp (-α * m) * -α) = (α⁻¹ * α) * Real.exp (-α * m) := by ring
      rw [hmul, inv_mul_cancel₀ hα.ne', one_mul]
    rwa [hval] at h1
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => -α * m) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [g] using (Real.tendsto_exp_atBot.comp h1).const_mul (-α⁻¹)
  have hint : IntegrableOn (fun m => Real.exp (-α * m)) (Ioi q) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ => (Real.exp_pos _).le) htend
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [g]

lemma integrableOn_exp_Ioi {α : ℝ} (hα : 0 < α) (q : ℝ) :
    IntegrableOn (fun m => Real.exp (-α * m)) (Ioi q) := by
  let g : ℝ → ℝ := fun m => -α⁻¹ * Real.exp (-α * m)
  have hderiv : ∀ m ∈ Ici q, HasDerivAt g (Real.exp (-α * m)) m := by
    intro m _
    have hd : HasDerivAt (fun x => -α * x) (-α) m := by
      simpa using (hasDerivAt_id m).const_mul (-α)
    have h1 : HasDerivAt g (-α⁻¹ * (Real.exp (-α * m) * -α)) m := hd.exp.const_mul (-α⁻¹)
    have hval : -α⁻¹ * (Real.exp (-α * m) * -α) = Real.exp (-α * m) := by
      have hmul : -α⁻¹ * (Real.exp (-α * m) * -α) = (α⁻¹ * α) * Real.exp (-α * m) := by ring
      rw [hmul, inv_mul_cancel₀ hα.ne', one_mul]
    rwa [hval] at h1
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => -α * m) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa [g] using (Real.tendsto_exp_atBot.comp h1).const_mul (-α⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ => (Real.exp_pos _).le) htend

lemma validProfile_bdd {f : ℝ → ℝ} (hf : ValidProfile f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → |f s| ≤ M := by
  have hc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (fun s => |f s|) (Icc 0 1) :=
    continuous_abs.comp_continuousOn (hf.1.mono Icc_subset_Ici_self)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  by_cases h1 : s ≤ 1
  · have := hM s ⟨hs, h1⟩
    rw [Real.norm_eq_abs, abs_abs] at this
    exact le_trans this (le_max_left _ _)
  · push Not at h1
    rw [hf.2 s h1.le, abs_zero]
    exact le_max_right _ _

lemma tailInt_eq_setIntegral_Ioi {f : ℝ → ℝ} (hf : ValidProfile f) (q : ℝ) :
    tailInt f q = ∫ m in Ioi q, f m := by
  by_cases h1 : q ≤ 1
  · unfold tailInt
    rw [min_eq_left h1, intervalIntegral.integral_of_le h1]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext m
    by_cases hmq : q < m
    · by_cases hm1 : m ≤ 1
      · simp [Set.indicator, mem_Ioc, mem_Ioi, hmq, hm1]
      · push Not at hm1
        simp [Set.indicator, mem_Ioc, mem_Ioi, hmq, not_le.mpr hm1, hf.2 m hm1.le]
    · simp [Set.indicator, mem_Ioc, mem_Ioi, hmq]
  · push Not at h1
    unfold tailInt
    rw [min_eq_right h1.le, intervalIntegral.integral_same]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun m hm => hf.2 m (by linarith [mem_Ioi.mp hm])

lemma integrableOn_validProfile_Ioi {f : ℝ → ℝ} (hf : ValidProfile f) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn f (Ioi q) := by
  obtain ⟨M, hM0, hM⟩ := validProfile_bdd hf
  refine ((integrableOn_exp_Ioi one_pos q).const_mul (M * Real.exp 1)).mono' ?_ ?_
  · exact (hf.1.aestronglyMeasurable measurableSet_Ici).mono_set (fun s hs => le_trans hq (le_of_lt hs))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_trans hq (le_of_lt hs)
    rw [Real.norm_eq_abs]
    by_cases h1 : s ≤ 1
    · have hexp : Real.exp (-1 * s) ≥ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr; linarith
      have hmul : 1 ≤ Real.exp 1 * Real.exp (-1 * s) := by
        calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp 1 * Real.exp (-1 * s) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le
      calc |f s| ≤ M := hM s hs0
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (Real.exp 1 * Real.exp (-1 * s)) := mul_le_mul_of_nonneg_left hmul hM0
        _ = M * Real.exp 1 * Real.exp (-1 * s) := by ring
    · push Not at h1
      rw [hf.2 s h1.le, abs_zero]
      positivity

lemma integrable_validProfile_potential {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : ValidProfile f) (x : E) :
    Integrable (fun y : E => (f ∘ Q a b c) y / Real.sqrt (D x y)) := by
  obtain ⟨M, hM0, hM⟩ := validProfile_bdd hf
  have hint := (integrable_gaussian_potential one_pos ha hb hc x).const_mul (M * Real.exp 1)
  refine hint.mono' ?_ ?_
  · have hcomp : Continuous (f ∘ Q a b c) :=
      hf.1.comp_continuous (by unfold Q; fun_prop) (q_nonneg ha hb hc)
    exact (hcomp.measurable.div (Continuous.measurable (by unfold D; fun_prop))).aestronglyMeasurable
  · filter_upwards with y
    have hq := q_nonneg ha hb hc y
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), Function.comp_apply]
    have hbd : |f (Q a b c y)| ≤ M * Real.exp 1 * Real.exp (-1 * Q a b c y) := by
      by_cases h1 : Q a b c y ≤ 1
      · have hexp : Real.exp (-1) ≤ Real.exp (-1 * Q a b c y) := Real.exp_le_exp.mpr (by linarith)
        have hmul : 1 ≤ Real.exp 1 * Real.exp (-1 * Q a b c y) := by
          calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
            _ ≤ Real.exp 1 * Real.exp (-1 * Q a b c y) :=
              mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le
        calc |f (Q a b c y)| ≤ M := hM _ hq
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (Real.exp 1 * Real.exp (-1 * Q a b c y)) := mul_le_mul_of_nonneg_left hmul hM0
          _ = M * Real.exp 1 * Real.exp (-1 * Q a b c y) := by ring
      · push Not at h1
        rw [hf.2 _ h1.le, abs_zero]
        positivity
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbd (Real.sqrt_nonneg _)

lemma integrableOn_tailInt_ellipWeight {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : ValidProfile f) (x : E) :
    IntegrableOn (fun τ => tailInt f (Qtau a b c τ x) * ellipWeight a b c τ) (Ioi 0) := by
  obtain ⟨M, hM0, hM⟩ := validProfile_bdd hf
  have hcont_tail : ContinuousOn (tailInt f) (Ici 0) := by
    have hint : IntegrableOn f (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hf.1.mono fun t ht => ht.1).integrableOn_Icc
    have hprim : ContinuousOn (fun u => ∫ m in u..(1 : ℝ), f m) (Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval_left hint
    exact hprim.comp (continuous_id.min continuous_const).continuousOn
      (fun s hs => ⟨le_min hs zero_le_one, min_le_right _ _⟩)
  have hcont_q : ContinuousOn (fun τ => Qtau a b c τ x) (Ioi 0) := by
    unfold Qtau
    refine ((continuousOn_const.div ?_ ?_).add (continuousOn_const.div ?_ ?_)).add
      (continuousOn_const.div ?_ ?_) <;>
      first | fun_prop | (intro τ hτ; have : 0 < τ := hτ; positivity)
  have hcont_w : ContinuousOn (ellipWeight a b c) (Ioi 0) := by
    unfold ellipWeight
    refine ContinuousOn.inv₀ (by fun_prop) fun τ hτ => ?_
    have hτ0 : 0 < τ := hτ
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmeas : AEStronglyMeasurable (fun τ => tailInt f (Qtau a b c τ x) * ellipWeight a b c τ)
      (volume.restrict (Ioi 0)) := by
    refine ((hcont_tail.comp hcont_q fun τ hτ => qtau_nonneg ha hb hc (le_of_lt hτ) x).mul
      hcont_w).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_ellipWeight ha hb hc).const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ0 : 0 ≤ τ := le_of_lt hτ
  have hq0 := qtau_nonneg ha hb hc hτ0 x
  have hmin0 : 0 ≤ min (Qtau a b c τ x) 1 := le_min hq0 zero_le_one
  have hmin1 : min (Qtau a b c τ x) 1 ≤ 1 := min_le_right _ _
  have htail : |tailInt f (Qtau a b c τ x)| ≤ M := by
    unfold tailInt
    calc |∫ m in min (Qtau a b c τ x) 1..1, f m|
        = ‖∫ m in min (Qtau a b c τ x) 1..1, f m‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * |1 - min (Qtau a b c τ x) 1| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun m hm => ?_
          rw [uIoc_of_le hmin1] at hm
          rw [Real.norm_eq_abs]
          exact hM m (le_trans hmin0 (le_of_lt hm.1))
      _ ≤ M * 1 := by
          rw [abs_of_nonneg (by linarith)]
          nlinarith
      _ = M := mul_one M
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ellipWeight_pos ha hb hc hτ0).le]
  exact mul_le_mul_of_nonneg_right htail (ellipWeight_pos ha hb hc hτ0).le

lemma exists_exp_poly_approx {f : ℝ → ℝ} (hf : ValidProfile f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ s : ℝ, 0 ≤ s →
      |Real.exp (-s) * P.eval (Real.exp (-s)) - f s| ≤ ε * Real.exp (-s) := by
  let hfun : ℝ → ℝ := fun w => if w ≤ 0 then 0 else w⁻¹ * f (-Real.log w)
  have hcont : ContinuousOn hfun (Icc (0 : ℝ) 1) := by
    intro w hw
    by_cases hw0 : w < Real.exp (-1)
    · have hzero : ∀ z ∈ Iio (Real.exp (-1)), hfun z = 0 := by
        intro z hz
        simp only [hfun]
        split_ifs with hz0
        · rfl
        · push Not at hz0
          have hlog : Real.log z < -1 := by
            have := Real.log_lt_log hz0 hz
            rwa [Real.log_exp] at this
          rw [hf.2 (-Real.log z) (by linarith), mul_zero]
      have hev : hfun =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hw0) hzero
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push Not at hw0
      have hwpos : 0 < w := lt_of_lt_of_le (Real.exp_pos (-1)) hw0
      have hpos_ev : ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1] w, hfun z = z⁻¹ * f (-Real.log z) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hwpos)] with z hz
        simp [hfun, not_le.mpr (mem_Ioi.mp hz)]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hpos_ev
        (by simp [hfun, not_le.mpr hwpos])
      have hc1 : ContinuousWithinAt (fun z : ℝ => z⁻¹) (Icc 0 1) w :=
        (continuousAt_inv₀ hwpos.ne').continuousWithinAt
      have hc2 : ContinuousWithinAt (fun z : ℝ => -Real.log z) (Icc 0 1) w :=
        (Real.continuousAt_log hwpos.ne').neg.continuousWithinAt
      have hlog0 : 0 ≤ -Real.log w := by
        have := Real.log_nonpos hw.1 hw.2
        linarith
      have hmaps : MapsTo (fun z : ℝ => -Real.log z) (Icc 0 1) (Ici 0) := by
        intro z hz
        exact neg_nonneg.mpr (Real.log_nonpos hz.1 hz.2)
      exact hc1.mul (ContinuousWithinAt.comp (g := f) (f := fun z => -Real.log z) (hf.1 (-Real.log w) hlog0) hc2 hmaps)
  let hmap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun w => hfun w.1, hcont.comp_continuous continuous_subtype_val fun w => w.2⟩
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 hmap ε hε
  refine ⟨P, fun s hs => ?_⟩
  have he_mem : Real.exp (-s) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hdist : |P.eval (Real.exp (-s)) - hfun (Real.exp (-s))| < ε := by
    have := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Icc (0 : ℝ) 1) - hmap) ⟨Real.exp (-s), he_mem⟩
    have hlt := lt_of_le_of_lt this hP
    simpa [ContinuousMap.coe_sub, Real.norm_eq_abs, hmap] using hlt
  have hval : hfun (Real.exp (-s)) = Real.exp s * f s := by
    simp only [hfun, not_le.mpr (Real.exp_pos (-s)), ↓reduceIte, Real.log_exp, neg_neg,
      ← Real.exp_neg, neg_neg]
  rw [hval] at hdist
  have heq : Real.exp (-s) * P.eval (Real.exp (-s)) - f s =
      Real.exp (-s) * (P.eval (Real.exp (-s)) - Real.exp s * f s) := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos (-s))]
  nlinarith [Real.exp_pos (-s)]

lemma potential_formula {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : ValidProfile f) (x : E) :
    V (f ∘ Q a b c) x =
      Real.pi * ∫ τ in Ioi (0 : ℝ), tailInt f (Qtau a b c τ x) * ellipWeight a b c τ := by
  let C1 := V (fun y => Real.exp (-1 * Q a b c y)) x
  let C2 := Real.pi * ∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ
  have hC1 : 0 ≤ C1 := integral_nonneg fun _ => by positivity
  have hC2 : 0 ≤ C2 := mul_nonneg Real.pi_pos.le
    (setIntegral_nonneg measurableSet_Ioi fun τ hτ => (ellipWeight_pos ha hb hc (le_of_lt hτ)).le)
  have hdiff : ∀ ε : ℝ, 0 < ε →
      |V (f ∘ Q a b c) x - Real.pi * ∫ τ in Ioi (0 : ℝ),
        tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| ≤ ε * (C1 + C2) := by
    intro ε hε
    obtain ⟨P, hP⟩ := exists_exp_poly_approx hf hε
    let g : ℝ → ℝ := fun s => Real.exp (-s) * P.eval (Real.exp (-s))
    let G : ℝ → ℝ := fun q => ∑ k ∈ P.support, P.coeff k * (((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * q))
    have hg_sum : ∀ s : ℝ, g s = ∑ k ∈ P.support, P.coeff k * Real.exp (-((k : ℝ) + 1) * s) := by
      intro s
      simp only [g, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul]
      have : Real.exp (-s) * (P.coeff k * Real.exp ((k : ℝ) * -s)) =
          P.coeff k * (Real.exp (-s) * Real.exp ((k : ℝ) * -s)) := by ring
      rw [this, ← Real.exp_add]
      congr 2
      ring
    -- Exact identity for g:
    have hg_pot : V (g ∘ Q a b c) x =
        Real.pi * ∫ τ in Ioi (0 : ℝ), G (Qtau a b c τ x) * ellipWeight a b c τ := by
      have hint_term : ∀ k ∈ P.support,
          Integrable (fun y : E => P.coeff k * Real.exp (-((k : ℝ) + 1) * Q a b c y) / Real.sqrt (D x y)) := by
        intro k _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        simpa [mul_div_assoc] using (integrable_gaussian_potential hpos ha hb hc x).const_mul (P.coeff k)
      have hlhs_sum : V (g ∘ Q a b c) x =
          ∑ k ∈ P.support, P.coeff k * V (fun y => Real.exp (-((k : ℝ) + 1) * Q a b c y)) x := by
        unfold V
        simp_rw [Function.comp_apply, hg_sum, Finset.sum_div]
        rw [integral_finsetSum _ hint_term]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_div_assoc]
        rw [integral_const_mul]
      have hint_rhs_term : ∀ k ∈ P.support,
          IntegrableOn (fun τ => P.coeff k * (((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x)) *
            ellipWeight a b c τ) (Ioi 0) := by
        intro k _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        refine ((integrableOn_ellipWeight ha hb hc).const_mul (|P.coeff k| * ((k : ℝ) + 1)⁻¹)).mono' ?_ ?_
        · exact (by unfold Qtau ellipWeight; fun_prop : Measurable _).aestronglyMeasurable.restrict
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
          have hτ0 : 0 ≤ τ := le_of_lt hτ
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hpos), abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (ellipWeight_pos ha hb hc hτ0).le]
          have hexp : Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have := qtau_nonneg ha hb hc hτ0 x
            nlinarith
          have hw := (ellipWeight_pos ha hb hc hτ0).le
          nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ |P.coeff k| * ((k : ℝ) + 1)⁻¹)]
      rw [hlhs_sum]
      simp_rw [show ∀ k : ℕ, V (fun y => Real.exp (-((k : ℝ) + 1) * Q a b c y)) x =
        Real.pi * ∫ τ in Ioi (0 : ℝ), ((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) *
          ellipWeight a b c τ from fun k => potential_gaussian (by positivity) ha hb hc x]
      rw [show (∑ k ∈ P.support, P.coeff k * (Real.pi * ∫ τ in Ioi (0 : ℝ),
            ((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) * ellipWeight a b c τ)) =
          Real.pi * ∑ k ∈ P.support, ∫ τ in Ioi (0 : ℝ),
            P.coeff k * (((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x)) * ellipWeight a b c τ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show P.coeff k * (Real.pi * ∫ τ in Ioi (0 : ℝ),
              ((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) * ellipWeight a b c τ) =
            Real.pi * (P.coeff k * ∫ τ in Ioi (0 : ℝ),
              ((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) * ellipWeight a b c τ) by ring]
        congr 1
        rw [← integral_const_mul]
        congr 1; ext τ; ring]
      congr 1
      rw [← integral_finsetSum _ hint_rhs_term]
      congr 1; ext τ
      dsimp only [G]
      rw [Finset.sum_mul]
    -- Error on LHS:
    have hint_g : Integrable (fun y : E => (g ∘ Q a b c) y / Real.sqrt (D x y)) := by
      have hterm : ∀ k ∈ P.support,
          Integrable (fun y : E => P.coeff k * Real.exp (-((k : ℝ) + 1) * Q a b c y) / Real.sqrt (D x y)) := by
        intro k _
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        simpa [mul_div_assoc] using (integrable_gaussian_potential hpos ha hb hc x).const_mul (P.coeff k)
      have heq : (fun y : E => (g ∘ Q a b c) y / Real.sqrt (D x y)) =
          fun y => ∑ k ∈ P.support, P.coeff k * Real.exp (-((k : ℝ) + 1) * Q a b c y) / Real.sqrt (D x y) := by
        ext y; simp [hg_sum, Finset.sum_div]
      rw [heq]
      exact integrable_finsetSum _ hterm
    have hint_f := integrable_validProfile_potential ha hb hc hf x
    have herr_lhs : |V (f ∘ Q a b c) x - V (g ∘ Q a b c) x| ≤ ε * C1 := by
      unfold V C1
      rw [← integral_sub hint_f hint_g]
      calc |∫ y, ((f ∘ Q a b c) y / Real.sqrt (D x y) - (g ∘ Q a b c) y / Real.sqrt (D x y))|
          ≤ ∫ y, |(f ∘ Q a b c) y / Real.sqrt (D x y) - (g ∘ Q a b c) y / Real.sqrt (D x y)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y, ε * (Real.exp (-1 * Q a b c y) / Real.sqrt (D x y)) := by
            refine integral_mono (hint_f.sub hint_g).abs
              ((integrable_gaussian_potential one_pos ha hb hc x).const_mul ε) fun y => ?_
            rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            have := hP (Q a b c y) (q_nonneg ha hb hc y)
            rw [abs_sub_comm] at this
            simpa [g, neg_one_mul] using this
        _ = ε * ∫ y, Real.exp (-1 * Q a b c y) / Real.sqrt (D x y) := integral_const_mul _ _
    -- Error on G vs tailInt f:
    have hG_err : ∀ q : ℝ, 0 ≤ q → |G q - tailInt f q| ≤ ε := by
      intro q hq
      have hG_int : G q = ∫ m in Ioi q, g m := by
        simp_rw [hg_sum]
        rw [integral_finsetSum _ fun k _ => (integrableOn_exp_Ioi (by positivity) q).const_mul (P.coeff k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_exp_Ioi (by positivity) q]
      have hint_g_Ioi : IntegrableOn g (Ioi q) := by
        have heq : g = fun s => ∑ k ∈ P.support, P.coeff k * Real.exp (-((k : ℝ) + 1) * s) :=
          funext hg_sum
        rw [heq]
        exact integrable_finsetSum _ fun k _ => (integrableOn_exp_Ioi (by positivity) q).const_mul (P.coeff k)
      have hint_f_Ioi := integrableOn_validProfile_Ioi hf hq
      rw [hG_int, tailInt_eq_setIntegral_Ioi hf q, ← integral_sub hint_g_Ioi hint_f_Ioi]
      calc |∫ m in Ioi q, (g m - f m)|
          ≤ ∫ m in Ioi q, |g m - f m| := abs_integral_le_integral_abs
        _ ≤ ∫ m in Ioi q, ε * Real.exp (-1 * m) := by
            refine setIntegral_mono_on (hint_g_Ioi.sub hint_f_Ioi).abs
              ((integrableOn_exp_Ioi one_pos q).const_mul ε) measurableSet_Ioi fun m hm => ?_
            simpa [g, neg_one_mul] using hP m (le_trans hq (le_of_lt hm))
        _ = ε * (1⁻¹ * Real.exp (-1 * q)) := by
            rw [integral_const_mul, integral_exp_Ioi one_pos q]
        _ ≤ ε := by
            have hexp : Real.exp (-1 * q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith
    -- Error on RHS:
    have hint_G_rhs : IntegrableOn (fun τ => G (Qtau a b c τ x) * ellipWeight a b c τ) (Ioi 0) := by
      have heq : (fun τ => G (Qtau a b c τ x) * ellipWeight a b c τ) =
          fun τ => ∑ k ∈ P.support,
            P.coeff k * (((k : ℝ) + 1)⁻¹ * Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x)) *
              ellipWeight a b c τ := by
        ext τ; dsimp only [G]; rw [Finset.sum_mul]
      rw [heq]
      refine integrable_finsetSum _ fun k _ => ?_
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ((integrableOn_ellipWeight ha hb hc).const_mul (|P.coeff k| * ((k : ℝ) + 1)⁻¹)).mono' ?_ ?_
      · exact (by unfold Qtau ellipWeight; fun_prop : Measurable _).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτ0 : 0 ≤ τ := le_of_lt hτ
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hpos), abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (ellipWeight_pos ha hb hc hτ0).le]
        have hexp : Real.exp (-((k : ℝ) + 1) * Qtau a b c τ x) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := qtau_nonneg ha hb hc hτ0 x
          nlinarith
        have hw := (ellipWeight_pos ha hb hc hτ0).le
        nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ |P.coeff k| * ((k : ℝ) + 1)⁻¹)]
    have hint_tail_rhs := integrableOn_tailInt_ellipWeight ha hb hc hf x
    let R1 := Real.pi * ∫ τ in Ioi (0 : ℝ), G (Qtau a b c τ x) * ellipWeight a b c τ
    let R2 := Real.pi * ∫ τ in Ioi (0 : ℝ), tailInt f (Qtau a b c τ x) * ellipWeight a b c τ
    have herr_rhs : |R1 - R2| ≤ ε * C2 := by
      simp only [R1, R2]
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, ← integral_sub hint_G_rhs hint_tail_rhs]
      have hbound : |∫ τ in Ioi (0 : ℝ), (G (Qtau a b c τ x) * ellipWeight a b c τ -
          tailInt f (Qtau a b c τ x) * ellipWeight a b c τ)| ≤
          ε * ∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ := by
        calc |∫ τ in Ioi (0 : ℝ), (G (Qtau a b c τ x) * ellipWeight a b c τ -
              tailInt f (Qtau a b c τ x) * ellipWeight a b c τ)|
            ≤ ∫ τ in Ioi (0 : ℝ), |G (Qtau a b c τ x) * ellipWeight a b c τ -
              tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| := abs_integral_le_integral_abs
          _ ≤ ∫ τ in Ioi (0 : ℝ), ε * ellipWeight a b c τ := by
              refine setIntegral_mono_on (hint_G_rhs.sub hint_tail_rhs).abs
                ((integrableOn_ellipWeight ha hb hc).const_mul ε) measurableSet_Ioi fun τ hτ => ?_
              have hτ0 : 0 ≤ τ := le_of_lt hτ
              rw [← sub_mul, abs_mul, abs_of_nonneg (ellipWeight_pos ha hb hc hτ0).le]
              exact mul_le_mul_of_nonneg_right (hG_err _ (qtau_nonneg ha hb hc hτ0 x))
                (ellipWeight_pos ha hb hc hτ0).le
          _ = ε * ∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ := integral_const_mul _ _
      calc Real.pi * |∫ τ in Ioi (0 : ℝ), (G (Qtau a b c τ x) * ellipWeight a b c τ -
              tailInt f (Qtau a b c τ x) * ellipWeight a b c τ)|
          ≤ Real.pi * (ε * ∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ) :=
            mul_le_mul_of_nonneg_left hbound Real.pi_pos.le
        _ = ε * C2 := by simp [C2]; ring
    -- Combine via triangle inequality:
    change |V (f ∘ Q a b c) x - R2| ≤ ε * (C1 + C2)
    have hpot_eq : V (g ∘ Q a b c) x = R1 := hg_pot
    calc |V (f ∘ Q a b c) x - R2|
        = |(V (f ∘ Q a b c) x - R1) + (R1 - R2)| := by ring_nf
      _ ≤ |V (f ∘ Q a b c) x - R1| + |R1 - R2| := abs_add_le _ _
      _ = |V (f ∘ Q a b c) x - V (g ∘ Q a b c) x| + |R1 - R2| := by rw [hpot_eq]
      _ ≤ ε * C1 + ε * C2 := add_le_add herr_lhs herr_rhs
      _ = ε * (C1 + C2) := by ring
  by_contra hne
  have hpos : 0 < |V (f ∘ Q a b c) x - Real.pi * ∫ τ in Ioi (0 : ℝ),
      tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < C1 + C2 + 1 := by linarith
  have hle := hdiff (|V (f ∘ Q a b c) x - Real.pi * ∫ τ in Ioi (0 : ℝ),
      tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| / (C1 + C2 + 1)) (div_pos hpos hden)
  have hlt : |V (f ∘ Q a b c) x - Real.pi * ∫ τ in Ioi (0 : ℝ),
      tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| / (C1 + C2 + 1) * (C1 + C2) <
      |V (f ∘ Q a b c) x - Real.pi * ∫ τ in Ioi (0 : ℝ),
      tailInt f (Qtau a b c τ x) * ellipWeight a b c τ| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  linarith

/-! Part B: Structural Properties of Superlevel Sets in Terms of f -/

lemma tailInt_antitoneOn {f : ℝ → ℝ} (hf : ValidProfile f) (hf0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s) :
    AntitoneOn (tailInt f) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hm1 : 0 ≤ min s₁ 1 := le_min hs₁ zero_le_one
  have hm2 : min s₁ 1 ≤ min s₂ 1 := min_le_min_right 1 hle
  have hm3 : min s₂ 1 ≤ 1 := min_le_right _ _
  have hint1 : IntervalIntegrable f volume (min s₁ 1) (min s₂ 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm2]
    exact hf.1.mono fun t ht => le_trans hm1 ht.1
  have hint2 : IntervalIntegrable f volume (min s₂ 1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm3]
    exact hf.1.mono fun t ht => le_trans (le_trans hm1 hm2) ht.1
  unfold tailInt
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnn : 0 ≤ ∫ m in min s₁ 1..min s₂ 1, f m :=
    intervalIntegral.integral_nonneg hm2 fun m hm =>
      hf0 m ⟨le_trans hm1 hm.1, le_trans hm.2 hm3⟩
  linarith

lemma exists_pos_window {f : ℝ → ℝ} (hf : ValidProfile f) (hfpos : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ m ∈ Icc (0 : ℝ) δ, f 0 / 2 ≤ f m := by
  have hcont : ContinuousWithinAt f (Ici 0) 0 := hf.1 0 (mem_Ici.mpr le_rfl)
  have hmem : Ioi (f 0 / 2) ∈ 𝓝 (f 0) := Ioi_mem_nhds (by linarith)
  have hpre : f ⁻¹' Ioi (f 0 / 2) ∈ 𝓝[Ici (0 : ℝ)] 0 := hcont hmem
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨r, hr, hsub⟩ := hpre
  refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun m hm => ?_⟩
  have hm_ball : m ∈ Metric.ball (0 : ℝ) r ∩ Ici 0 := by
    refine ⟨?_, hm.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hm.1]
    have : m ≤ r / 2 := le_trans hm.2 (min_le_left _ _)
    linarith
  exact le_of_lt (hsub hm_ball)

lemma tailInt_strict_of_lt_window {f : ℝ → ℝ} (hf : ValidProfile f)
    (hf0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hwin : ∀ m ∈ Icc (0 : ℝ) δ, f 0 / 2 ≤ f m) (hfpos : 0 < f 0)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ < s₂) (hs₁δ : s₁ < δ) :
    tailInt f s₂ < tailInt f s₁ := by
  have hm1 : min s₁ 1 = s₁ := min_eq_left (le_trans hs₁δ.le hδ1)
  have hmid : s₁ < min s₂ δ := lt_min h12 hs₁δ
  have hmid1 : min s₂ δ ≤ min s₂ 1 := min_le_min_left s₂ hδ1
  have hm2 : min s₂ 1 ≤ 1 := min_le_right _ _
  have hint1 : IntervalIntegrable f volume s₁ (min s₂ δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hmid.le]
    exact hf.1.mono fun t ht => le_trans hs₁ ht.1
  have hint2 : IntervalIntegrable f volume (min s₂ δ) (min s₂ 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hmid1]
    exact hf.1.mono fun t ht => le_trans (le_trans hs₁ hmid.le) ht.1
  have hint3 : IntervalIntegrable f volume (min s₂ 1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hm2]
    exact hf.1.mono fun t ht => le_trans (le_trans (le_trans hs₁ hmid.le) hmid1) ht.1
  have hpos_seg : 0 < ∫ m in s₁..min s₂ δ, f m := by
    have hle : (min s₂ δ - s₁) * (f 0 / 2) ≤ ∫ m in s₁..min s₂ δ, f m := by
      calc (min s₂ δ - s₁) * (f 0 / 2)
          = ∫ _ in s₁..min s₂ δ, (f 0 / 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ m in s₁..min s₂ δ, f m :=
            intervalIntegral.integral_mono_on hmid.le intervalIntegrable_const hint1
              fun m hm => hwin m ⟨le_trans hs₁ hm.1, le_trans hm.2 (min_le_right _ _)⟩
    have hmul : 0 < (min s₂ δ - s₁) * (f 0 / 2) := by nlinarith
    linarith
  have hnn_seg : 0 ≤ ∫ m in min s₂ δ..min s₂ 1, f m :=
    intervalIntegral.integral_nonneg hmid1 fun m hm =>
      hf0 m ⟨le_trans (le_trans hs₁ hmid.le) hm.1, le_trans hm.2 hm2⟩
  unfold tailInt
  rw [hm1]
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
  linarith

lemma setIntegral_lt_of_le_of_lt_tail {g₁ g₂ : ℝ → ℝ}
    (hi₁ : IntegrableOn g₁ (Ioi (0 : ℝ))) (hi₂ : IntegrableOn g₂ (Ioi (0 : ℝ)))
    (hle : ∀ τ ∈ Ioi (0 : ℝ), g₁ τ ≤ g₂ τ)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hlt : ∀ τ ∈ Ioi τ₀, g₁ τ < g₂ τ) :
    ∫ τ in Ioi (0 : ℝ), g₁ τ < ∫ τ in Ioi (0 : ℝ), g₂ τ := by
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ => g₂ τ - g₁ τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    change 0 ≤ g₂ τ - g₁ τ
    linarith [hle τ hτ]
  have hpos : 0 < ∫ τ in Ioi (0 : ℝ), (g₂ τ - g₁ τ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn (hi₂.sub hi₁)]
    have hsub : Ioi τ₀ ⊆ Function.support (fun τ => g₂ τ - g₁ τ) ∩ Ioi (0 : ℝ) := by
      intro τ hτ
      have hτ_pos : 0 < τ := lt_of_le_of_lt hτ₀ hτ
      exact ⟨sub_ne_zero.mpr (ne_of_gt (hlt τ hτ)), hτ_pos⟩
    have hvol : (0 : ℝ≥0∞) < volume (Ioi τ₀) := by
      rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  rw [integral_sub hi₂ hi₁] at hpos
  linarith

lemma part2_monotone {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ValidProfile f₁) (hf₂ : ValidProfile f₂)
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, tailInt f₁ s ≤ tailInt f₂ s) (t : ℝ) :
    {x : E | t < V (f₁ ∘ Q a b c) x} ⊆ {x : E | t < V (f₂ ∘ Q a b c) x} := by
  intro x hx
  change t < V (f₂ ∘ Q a b c) x
  change t < V (f₁ ∘ Q a b c) x at hx
  rw [potential_formula ha hb hc hf₁ x] at hx
  rw [potential_formula ha hb hc hf₂ x]
  have hint1 := integrableOn_tailInt_ellipWeight ha hb hc hf₁ x
  have hint2 := integrableOn_tailInt_ellipWeight ha hb hc hf₂ x
  have hmono : ∫ τ in Ioi (0 : ℝ), tailInt f₁ (Qtau a b c τ x) * ellipWeight a b c τ ≤
      ∫ τ in Ioi (0 : ℝ), tailInt f₂ (Qtau a b c τ x) * ellipWeight a b c τ := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    have hw := (ellipWeight_pos ha hb hc hτ0).le
    refine mul_le_mul_of_nonneg_right ?_ hw
    have hq0 := qtau_nonneg ha hb hc hτ0 x
    by_cases h1 : Qtau a b c τ x ≤ 1
    · exact hle _ ⟨hq0, h1⟩
    · push Not at h1
      simp [tailInt, min_eq_right h1.le]
  have := mul_le_mul_of_nonneg_left hmono Real.pi_pos.le
  linarith

lemma part3_structural {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : ValidProfile f) (hf0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s) (hfpos : 0 < f 0) :
    let u := f ∘ Q a b c
    let vmax := Real.pi * (∫ τ in Ioi (0 : ℝ), ellipWeight a b c τ) * ∫ m in (0 : ℝ)..1, f m
    V u 0 = vmax ∧
    (∀ x : E, x ≠ 0 → V u x < vmax) ∧
    (∀ t : ℝ, ({x : E | t < V u x}).Nonempty ↔ t < vmax) ∧
    (∀ x y : E, |x.1| ≤ |y.1| → |x.2.1| ≤ |y.2.1| → |x.2.2| ≤ |y.2.2| → V u y ≤ V u x) ∧
    (a = b → b = c → ∀ t : ℝ, Convex ℝ {x : E | t < V u x}) ∧
    (a < c → ∀ r : ℝ, 0 < r →
      V u (0, 0, r) < V u (r, 0, 0) ∧
      V u (r / Real.sqrt a, 0, 0) < V u (0, 0, r / Real.sqrt c)) := by
  intro u vmax
  have hanti := tailInt_antitoneOn hf hf0
  obtain ⟨δ, hδ0, hδ1, hwin⟩ := exists_pos_window hf hfpos
  have hv0 : V u 0 = vmax := by
    rw [potential_formula ha hb hc hf 0]
    have hq0 : ∀ τ : ℝ, Qtau a b c τ 0 = 0 := fun τ => by simp [Qtau]
    have ht0 : tailInt f 0 = ∫ m in (0 : ℝ)..1, f m := by simp [tailInt]
    simp_rw [hq0, ht0]
    rw [integral_const_mul]
    simp only [vmax]
    ring
  have hstrict0 : ∀ x : E, x ≠ 0 → V u x < vmax := by
    intro x hx
    rw [← hv0, potential_formula ha hb hc hf x, potential_formula ha hb hc hf 0]
    refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
    refine setIntegral_lt_of_le_of_lt_tail
      (integrableOn_tailInt_ellipWeight ha hb hc hf x)
      (integrableOn_tailInt_ellipWeight ha hb hc hf 0)
      (fun τ hτ => ?_) le_rfl (fun τ hτ => ?_)
    · have hτ0 : 0 ≤ τ := le_of_lt hτ
      have hq : Qtau a b c τ 0 ≤ Qtau a b c τ x := by
        simp [Qtau]; positivity
      exact mul_le_mul_of_nonneg_right
        (hanti (by simp [Qtau]) (qtau_nonneg ha hb hc hτ0 x) hq)
        (ellipWeight_pos ha hb hc hτ0).le
    · have hτ0 : 0 < τ := hτ
      have hqpos : 0 < Qtau a b c τ x := by
        unfold Qtau
        by_contra hle
        push Not at hle
        have h1 : 0 ≤ a * x.1 ^ 2 / (1 + a * τ) := by positivity
        have h2 : 0 ≤ b * x.2.1 ^ 2 / (1 + b * τ) := by positivity
        have h3 : 0 ≤ c * x.2.2 ^ 2 / (1 + c * τ) := by positivity
        have he1 : a * x.1 ^ 2 / (1 + a * τ) = 0 := by linarith
        have he2 : b * x.2.1 ^ 2 / (1 + b * τ) = 0 := by linarith
        have he3 : c * x.2.2 ^ 2 / (1 + c * τ) = 0 := by linarith
        have hx1 : x.1 = 0 := by
          have hden : 0 < 1 + a * τ := by positivity
          have : a * x.1 ^ 2 = 0 := by rwa [div_eq_zero_iff, or_iff_left hden.ne'] at he1
          have : x.1 ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp this
        have hx2 : x.2.1 = 0 := by
          have hden : 0 < 1 + b * τ := by positivity
          have : b * x.2.1 ^ 2 = 0 := by rwa [div_eq_zero_iff, or_iff_left hden.ne'] at he2
          have : x.2.1 ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp this
        have hx3 : x.2.2 = 0 := by
          have hden : 0 < 1 + c * τ := by positivity
          have : c * x.2.2 ^ 2 = 0 := by rwa [div_eq_zero_iff, or_iff_left hden.ne'] at he3
          have : x.2.2 ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp this
        exact hx (by ext <;> assumption)
      have hq0 : Qtau a b c τ 0 = 0 := by simp [Qtau]
      rw [hq0]
      exact mul_lt_mul_of_pos_right
        (tailInt_strict_of_lt_window hf hf0 hδ1 hwin hfpos le_rfl hqpos hδ0)
        (ellipWeight_pos ha hb hc hτ0.le)
  have hnonempty : ∀ t : ℝ, ({x : E | t < V u x}).Nonempty ↔ t < vmax := by
    intro t
    constructor
    · rintro ⟨x, hx⟩
      change t < V u x at hx
      by_cases h0 : x = 0
      · subst h0; rwa [hv0] at hx
      · exact lt_trans hx (hstrict0 x h0)
    · intro ht
      exact ⟨0, by change t < V u 0; rwa [hv0]⟩
  have hbox : ∀ x y : E, |x.1| ≤ |y.1| → |x.2.1| ≤ |y.2.1| → |x.2.2| ≤ |y.2.2| → V u y ≤ V u x := by
    intro x y h1 h2 h3
    rw [potential_formula ha hb hc hf y, potential_formula ha hb hc hf x]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    refine setIntegral_mono_on (integrableOn_tailInt_ellipWeight ha hb hc hf y)
      (integrableOn_tailInt_ellipWeight ha hb hc hf x) measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := le_of_lt hτ
    have hsq1 : x.1 ^ 2 ≤ y.1 ^ 2 := sq_le_sq.mpr h1
    have hsq2 : x.2.1 ^ 2 ≤ y.2.1 ^ 2 := sq_le_sq.mpr h2
    have hsq3 : x.2.2 ^ 2 ≤ y.2.2 ^ 2 := sq_le_sq.mpr h3
    have hqle : Qtau a b c τ x ≤ Qtau a b c τ y := by
      unfold Qtau
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 ha.le) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 hb.le) (by positivity)
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq3 hc.le) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (hanti (qtau_nonneg ha hb hc hτ0 x) (qtau_nonneg ha hb hc hτ0 y) hqle)
      (ellipWeight_pos ha hb hc hτ0).le
  have hsphere : a = b → b = c → ∀ t : ℝ, Convex ℝ {x : E | t < V u x} := by
    rintro rfl rfl t x hx y hy α β hα hβ hsum
    change t < V u (α • x + β • y)
    change t < V u x at hx
    change t < V u y at hy
    let z := α • x + β • y
    have hsq : ∀ u₁ v₁ : ℝ, (α * u₁ + β * v₁) ^ 2 ≤ α * u₁ ^ 2 + β * v₁ ^ 2 := by
      intro u₁ v₁
      have : α * u₁ ^ 2 + β * v₁ ^ 2 - (α * u₁ + β * v₁) ^ 2 = α * β * (u₁ - v₁) ^ 2 := by
        have h1 : α = 1 - β := by linarith
        rw [h1]; ring
      nlinarith [sq_nonneg (u₁ - v₁), mul_nonneg hα hβ]
    have hN : z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 ≤
        max (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by
      have hz1 : z.1 = α * x.1 + β * y.1 := rfl
      have hz2 : z.2.1 = α * x.2.1 + β * y.2.1 := rfl
      have hz3 : z.2.2 = α * x.2.2 + β * y.2.2 := rfl
      rw [hz1, hz2, hz3]
      have hcomb : (α * x.1 + β * y.1) ^ 2 + (α * x.2.1 + β * y.2.1) ^ 2 + (α * x.2.2 + β * y.2.2) ^ 2 ≤
          α * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + β * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by
        linarith [hsq x.1 y.1, hsq x.2.1 y.2.1, hsq x.2.2 y.2.2]
      have hmax : α * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + β * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) ≤
          max (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by
        have hmx := le_max_left (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)
        have hmy := le_max_right (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)
        calc α * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + β * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)
            ≤ α * max (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) +
              β * max (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hmx hα) (mul_le_mul_of_nonneg_left hmy hβ)
          _ = max (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by
              rw [← add_mul, hsum, one_mul]
      linarith
    have hVmono : ∀ w : E, z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 ≤ w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 →
        V u w ≤ V u z := by
      intro w hzw
      rw [potential_formula ha ha ha hf w, potential_formula ha ha ha hf z]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      refine setIntegral_mono_on (integrableOn_tailInt_ellipWeight ha ha ha hf w)
        (integrableOn_tailInt_ellipWeight ha ha ha hf z) measurableSet_Ioi fun τ hτ => ?_
      have hτ0 : 0 ≤ τ := le_of_lt hτ
      have hqle : Qtau a a a τ z ≤ Qtau a a a τ w := by
        unfold Qtau
        have hz_eq : a * z.1 ^ 2 / (1 + a * τ) + a * z.2.1 ^ 2 / (1 + a * τ) + a * z.2.2 ^ 2 / (1 + a * τ) =
            a * (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) / (1 + a * τ) := by ring
        have hw_eq : a * w.1 ^ 2 / (1 + a * τ) + a * w.2.1 ^ 2 / (1 + a * τ) + a * w.2.2 ^ 2 / (1 + a * τ) =
            a * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2) / (1 + a * τ) := by ring
        rw [hz_eq, hw_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzw ha.le) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (hanti (qtau_nonneg ha ha ha hτ0 z) (qtau_nonneg ha ha ha hτ0 w) hqle)
        (ellipWeight_pos ha ha ha hτ0).le
    rcases le_total (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) with hxy | hyx
    · rw [max_eq_right hxy] at hN
      exact lt_of_lt_of_le hy (hVmono y hN)
    · rw [max_eq_left hyx] at hN
      exact lt_of_lt_of_le hx (hVmono x hN)
  have haniso : a < c → ∀ r : ℝ, 0 < r →
      V u (0, 0, r) < V u (r, 0, 0) ∧
      V u (r / Real.sqrt a, 0, 0) < V u (0, 0, r / Real.sqrt c) := by
    intro hac r hr
    constructor
    · rw [potential_formula ha hb hc hf (0, 0, r), potential_formula ha hb hc hf (r, 0, 0)]
      refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
      have hqlt : ∀ τ : ℝ, 0 < τ → Qtau a b c τ (r, 0, 0) < Qtau a b c τ (0, 0, r) := by
        intro τ hτ
        simp only [Qtau, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, zero_add]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hr]
      refine setIntegral_lt_of_le_of_lt_tail
        (integrableOn_tailInt_ellipWeight ha hb hc hf (0, 0, r))
        (integrableOn_tailInt_ellipWeight ha hb hc hf (r, 0, 0))
        (fun τ hτ => mul_le_mul_of_nonneg_right
          (hanti (qtau_nonneg ha hb hc (le_of_lt hτ) _) (qtau_nonneg ha hb hc (le_of_lt hτ) _)
            (hqlt τ hτ).le)
          (ellipWeight_pos ha hb hc (le_of_lt hτ)).le)
        (by positivity : 0 ≤ r ^ 2 / δ)
        (fun τ hτ => ?_)
      have hτ0 : 0 < τ := lt_of_le_of_lt (by positivity) hτ
      have hsmall : Qtau a b c τ (r, 0, 0) < δ := by
        simp only [Qtau, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
        rw [div_lt_iff₀ (by positivity)]
        have : r ^ 2 < τ * δ := (div_lt_iff₀ hδ0).mp hτ
        nlinarith [sq_pos_of_pos hr]
      exact mul_lt_mul_of_pos_right
        (tailInt_strict_of_lt_window hf hf0 hδ1 hwin hfpos
          (qtau_nonneg ha hb hc hτ0.le _) (hqlt τ hτ0) hsmall)
        (ellipWeight_pos ha hb hc hτ0.le)
    · rw [potential_formula ha hb hc hf (r / Real.sqrt a, 0, 0),
          potential_formula ha hb hc hf (0, 0, r / Real.sqrt c)]
      refine mul_lt_mul_of_pos_left ?_ Real.pi_pos
      have hq1 : ∀ τ : ℝ, Qtau a b c τ (r / Real.sqrt a, 0, 0) = r ^ 2 / (1 + a * τ) := by
        intro τ
        simp only [Qtau, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, div_pow, Real.sq_sqrt ha.le]
        have : a * (r ^ 2 / a) = r ^ 2 := mul_div_cancel₀ _ ha.ne'
        rw [this]
      have hq2 : ∀ τ : ℝ, Qtau a b c τ (0, 0, r / Real.sqrt c) = r ^ 2 / (1 + c * τ) := by
        intro τ
        simp only [Qtau, zero_pow two_ne_zero, mul_zero, zero_div, zero_add, div_pow, Real.sq_sqrt hc.le]
        have : c * (r ^ 2 / c) = r ^ 2 := mul_div_cancel₀ _ hc.ne'
        rw [this]
      have hqlt : ∀ τ : ℝ, 0 < τ →
          Qtau a b c τ (0, 0, r / Real.sqrt c) < Qtau a b c τ (r / Real.sqrt a, 0, 0) := by
        intro τ hτ
        rw [hq1, hq2]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hlt_ac : a * τ < c * τ := mul_lt_mul_of_pos_right hac hτ
        nlinarith [sq_pos_of_pos hr]
      refine setIntegral_lt_of_le_of_lt_tail
        (integrableOn_tailInt_ellipWeight ha hb hc hf (r / Real.sqrt a, 0, 0))
        (integrableOn_tailInt_ellipWeight ha hb hc hf (0, 0, r / Real.sqrt c))
        (fun τ hτ => mul_le_mul_of_nonneg_right
          (hanti (qtau_nonneg ha hb hc (le_of_lt hτ) _) (qtau_nonneg ha hb hc (le_of_lt hτ) _)
            (hqlt τ hτ).le)
          (ellipWeight_pos ha hb hc (le_of_lt hτ)).le)
        (by positivity : 0 ≤ r ^ 2 / (c * δ))
        (fun τ hτ => ?_)
      have hτ0 : 0 < τ := lt_of_le_of_lt (by positivity) hτ
      have hsmall : Qtau a b c τ (0, 0, r / Real.sqrt c) < δ := by
        rw [hq2, div_lt_iff₀ (by positivity)]
        have : r ^ 2 < τ * (c * δ) := (div_lt_iff₀ (by positivity : 0 < c * δ)).mp hτ
        nlinarith [sq_pos_of_pos hr]
      exact mul_lt_mul_of_pos_right
        (tailInt_strict_of_lt_window hf hf0 hδ1 hwin hfpos
          (qtau_nonneg ha hb hc hτ0.le _) (hqlt τ hτ0) hsmall)
        (ellipWeight_pos ha hb hc hτ0.le)
  exact ⟨hv0, hstrict0, hnonempty, hbox, hsphere, haniso⟩

/-! Part C: Counterexample Disproving Convexity (adapted from mo-195117-c2) -/

namespace Rod

def Qd (d : ℝ) (x : E) : ℝ := x.1 ^ 2 + (x.2.1 / d) ^ 2 + (x.2.2 / d) ^ 2
def B (k s : ℝ) : ℝ := expNegInvGlue (1 - k * s)

lemma nonneg (k s : ℝ) : 0 ≤ B k s := by
  unfold B expNegInvGlue
  split <;> positivity

lemma strict {k s t : ℝ} (hk : 0 < k) (h : s < t) (hs : 0 < B k s) :
    B k t < B k s := by
  by_cases ht : 1 - k * t ≤ 0
  · simpa [B, expNegInvGlue.zero_of_nonpos ht] using hs
  have hh : 1 - k * t < 1 - k * s := by nlinarith
  simp only [B, expNegInvGlue, if_neg ht, if_neg (not_le.mpr ((not_le.mp ht).trans hh))]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ (not_le.mp ht) hh))

lemma anti {k : ℝ} (hk : 0 < k) : Antitone (B k) := by
  intro s t h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hs : 1 - k * s ≤ 0
  · have ht : 1 - k * t ≤ 0 := by nlinarith
    simp [B, expNegInvGlue.zero_of_nonpos hs, expNegInvGlue.zero_of_nonpos ht]
  exact (strict hk h (expNegInvGlue.pos_of_pos (not_le.mp hs))).le

def U (d k : ℝ) (x : E) : ℝ := B k (Qd d x)
def box (d : ℝ) : Set E := Icc (-1 : ℝ) 1 ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)

lemma smooth (d k : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (U d k) := by
  unfold U B Qd
  apply expNegInvGlue.contDiff.comp (f := fun x : E => 1 - k * Qd d x)
  unfold Qd
  fun_prop

lemma small {d k : ℝ} {x : E} (h : U d k x ≠ 0) : k * Qd d x < 1 := by
  by_contra! he
  exact h (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr he))

set_option maxHeartbeats 800000 in
lemma bounds {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {x : E}
    (h : U d k x ≠ 0) : x ∈ box d := by
  have e := small h
  unfold Qd at e
  have hq : x.1 ^ 2 + (x.2.1 / d) ^ 2 + (x.2.2 / d) ^ 2 < 1 := by
    by_contra! hp
    nlinarith
  have aux (z : ℝ) (hz : (z / d) ^ 2 < 1) : z ∈ Icc (-d) d := by
    have h1 : -1 ≤ z / d := by nlinarith
    have h2 : z / d ≤ 1 := by nlinarith
    constructor
    · linarith [(le_div_iff₀ hd).mp h1]
    · linarith [(div_le_iff₀ hd).mp h2]
  have a := sq_nonneg x.1
  have b := sq_nonneg (x.2.1 / d)
  have c := sq_nonneg (x.2.2 / d)
  exact ⟨⟨by nlinarith, by nlinarith⟩, aux _ (by linarith), aux _ (by linarith)⟩

lemma compact {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) : HasCompactSupport (U d k) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun _ h => bounds hd hk h)

lemma integr {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) :
    Integrable (U d k) := (smooth d k).continuous.integrable_of_hasCompactSupport (compact hd hk)

def K (d k : ℝ) (p y : E) : ℝ := U d k y / Real.sqrt (D p y)

set_option maxHeartbeats 800000 in
lemma ki {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {p : E} (hp : d < p.2.1 ∨ 2 ≤ p.1) :
    Integrable (K d k p) := by
  have sub : Function.support (K d k p) ⊆ box d := by
    intro y h
    apply bounds hd hk
    intro e
    exact h (by simp [K, e])
  have hc : IsCompact (box d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_support_subset_isCompact hc sub)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ box d
  · apply (smooth d k).continuous.continuousAt.div
    · unfold D; fun_prop
    · apply (Real.sqrt_pos.2 _).ne'
      unfold D
      rcases hp with h | h
      · have he : 0 < p.2.1 - y.2.1 := by linarith [hy.2.1.2]
        positivity
      · have he : 0 < p.1 - y.1 := by linarith [hy.1.2]
        positivity
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (not_ne_iff.mp fun h => hz (sub h)).symm

lemma vol (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Icc (-r) r ×ˢ Icc (-r) r) = 4 * r ^ 2 := by
  change ((volume.prod volume) (Icc (-r) r ×ˢ Icc (-r) r)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc (-r) r) * volume.real (Icc (-r) r) = _
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

set_option maxHeartbeats 800000 in
lemma mass {d : ℝ} (hd : 0 < d) : (∫ x, U d 2 x) ≤ 8 * d ^ 2 := by
  have hc : IsCompact (box d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box d)
    (fun x hx => not_ne_iff.mp fun h => hx (bounds hd (le_refl 2) h))]
  calc
    _ ≤ ∫ _x in box d, (1 : ℝ) := by
      apply setIntegral_mono_on (integr hd le_rfl).integrableOn
        (continuousOn_const.integrableOn_compact hc) hc.measurableSet
      intro x _
      unfold U B expNegInvGlue
      split
      · norm_num
      · apply Real.exp_le_one_iff.mpr
        exact neg_nonpos.mpr (inv_nonneg.mpr (by linarith))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change ((volume.prod volume) (Icc (-1 : ℝ) 1 ×ˢ (Icc (-d) d ×ˢ Icc (-d) d))).toReal = _
      rw [Measure.prod_prod, ENNReal.toReal_mul]
      change volume.real (Icc (-1 : ℝ) 1) * volume.real (Icc (-d) d ×ˢ Icc (-d) d) = _
      rw [vol d hd.le, Real.volume_real_Icc]
      norm_num
      ring

lemma bmin {s : ℝ} (hs : s ≤ 3 / 8) : 1 / 100 ≤ B 2 s := by
  apply le_trans _ (anti (by norm_num : (0 : ℝ) < 2) hs)
  norm_num [B, expNegInvGlue, Real.exp_neg]
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le h 4
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

def R (d : ℝ) : Set E := Icc (1 / 4 + 4 * d) (1 / 2) ×ˢ (Icc (-d / 4) (d / 4) ×ˢ Icc (-d / 4) (d / 4))
def q (d : ℝ) : E := (1 / 4, 2 * d, 0)
def F (x : ℝ) : ℝ := (1 / 200 : ℝ) * (x - 1 / 4)⁻¹

set_option maxHeartbeats 800000 in
lemma rodPoint {d : ℝ} (hd : 0 < d) {y : E} (hy : y ∈ R d) :
    F y.1 * 1 ≤ K d 2 (q d) y := by
  rcases hy with ⟨⟨a, b⟩, ⟨c, e⟩, ⟨g, h⟩⟩
  have aux (z : ℝ) (l : -d / 4 ≤ z) (r : z ≤ d / 4) : (z / d) ^ 2 ≤ 1 / 16 := by
    have ll : -(1 / 4) ≤ z / d := (le_div_iff₀ hd).mpr (by linarith)
    have rr : z / d ≤ 1 / 4 := (div_le_iff₀ hd).mpr (by linarith)
    nlinarith
  have hu : 1 / 100 ≤ U d 2 y := by
    apply bmin
    unfold Qd
    nlinarith [aux _ c e, aux _ g h]
  have hp : 0 < y.1 - 1 / 4 := by linarith
  have hx : 0 < Real.sqrt (D (q d) y) := by
    apply Real.sqrt_pos.mpr
    simp only [D, q]
    nlinarith [sq_nonneg (2 * d - y.2.1), sq_nonneg (0 - y.2.2), sq_pos_of_pos hp]
  have ub : Real.sqrt (D (q d) y) ≤ 2 * (y.1 - 1 / 4) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [D, q]
    have h1 : (2 * d - y.2.1) ^ 2 ≤ (3 * d) ^ 2 := by nlinarith
    have h2 : (0 - y.2.2) ^ 2 ≤ d ^ 2 := by nlinarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4 * d) (show 4 * d ≤ y.1 - 1 / 4 by linarith) 2]
  unfold F K
  rw [mul_one, ← div_eq_mul_inv, div_le_div_iff₀ hp hx]
  nlinarith

set_option maxHeartbeats 800000 in
lemma rod {d : ℝ} (hd : 0 < d) (ht : d < 1 / 1024)
    (hl : Real.log ((1 / 4) / (4 * d)) = 100000000) :
    20000 * d ^ 2 ≤ V (U d 2) (q d) := by
  have hc : IsCompact (R d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi := ki hd (le_refl 2) (p := q d) (Or.inl (by simp [q]; linarith))
  have hf : ContinuousOn (fun y : E => F y.1 * 1) (R d) := by
    unfold F
    refine (continuousOn_const.mul ((continuous_fst.continuousOn.sub continuousOn_const).inv₀ ?_)).mul continuousOn_const
    intro y hy
    change y.1 - 1 / 4 ≠ 0
    linarith [hy.1.1]
  have le : 1 / 4 + 4 * d ≤ 1 / 2 := by linarith
  have i : (∫ x in Icc (1 / 4 + 4 * d) (1 / 2), F x) = 500000 := by
    unfold F
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹),
      show 1 / 4 + 4 * d - 1 / 4 = 4 * d by ring, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      integral_inv, hl]
    · norm_num
    · rw [uIcc_of_le (by linarith)]
      exact fun h => by linarith [h.1]
  calc
    _ ≤ ∫ y in R d, F y.1 * (1 : ℝ) := by
      change _ ≤ ∫ y in R d, F y.1 * (1 : ℝ) ∂(volume.prod volume)
      unfold R
      rw [setIntegral_prod_mul (μ := volume) (ν := volume) F (fun _ : ℝ × ℝ => (1 : ℝ)),
        i, setIntegral_const, smul_eq_mul, neg_div, vol _ (by positivity)]
      nlinarith [sq_nonneg d]
    _ ≤ ∫ y in R d, K d 2 (q d) y := setIntegral_mono_on (hf.integrableOn_compact hc)
      hi.integrableOn hc.measurableSet (fun _ hy => rodPoint hd hy)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ =>
      div_nonneg (nonneg _ _) (Real.sqrt_nonneg _))

def p : E := (0, 1 / 64, 0)
def m (d : ℝ) : E := (1 / 8, 1 / 128 + d, 0)
def W (d A : ℝ) (x : E) : ℝ := U d 2 x + A * U d 10000 x

lemma splitV {d : ℝ} (hd : 0 < d) (A : ℝ) {x : E} (hx : d < x.2.1 ∨ 2 ≤ x.1) :
    V (W d A) x = V (U d 2) x + A * V (U d 10000) x := by
  unfold V W
  simp only [add_div, mul_div_assoc]
  change (∫ y, K d 2 x y + A * K d 10000 x y) = (∫ y, K d 2 x y) + A * ∫ y, K d 10000 x y
  rw [integral_add (ki hd le_rfl hx) ((ki hd (by norm_num : (2 : ℝ) ≤ 10000) hx).const_mul A),
    integral_const_mul]

lemma vn (d k : ℝ) (x : E) : 0 ≤ V (U d k) x :=
  integral_nonneg fun _ => div_nonneg (nonneg _ _) (Real.sqrt_nonneg _)

lemma core {d : ℝ} {y : E} (hy : U d 10000 y ≠ 0) : y.1 ^ 2 ≤ 1 / 10000 := by
  have h := small hy
  unfold Qd at h
  linarith [sq_nonneg (y.2.1 / d), sq_nonneg (y.2.2 / d)]

set_option maxHeartbeats 800000 in
lemma near {d : ℝ} (hd : 0 < d) (ht : d < 1 / 1024) :
    32 * (∫ y, U d 10000 y) ≤ V (U d 10000) p := by
  have hk : (2 : ℝ) ≤ 10000 := by norm_num
  rw [← integral_const_mul]
  apply integral_mono ((integr hd hk).const_mul _) (ki hd hk (p := p) (.inl (by change d < 1 / 64; linarith)))
  intro y
  change 32 * U d 10000 y ≤ U d 10000 y / Real.sqrt (D p y)
  by_cases hy : U d 10000 y = 0
  · simp [hy]
  have b := bounds hd hk hy
  have a : 0 < 1 / 64 - y.2.1 := by linarith [b.2.1.2]
  have pos : 0 < Real.sqrt (D p y) := by
    apply Real.sqrt_pos.mpr
    simp only [D, p]
    positivity
  have ub : Real.sqrt (D p y) ≤ 1 / 32 := by
    rw [Real.sqrt_le_iff]
    simp only [D, p]
    refine ⟨by norm_num, ?_⟩
    have t : (1 / 64 - y.2.1) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by nlinarith [b.2.1.1]
    have z : y.2.2 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith [b.2.2.1, b.2.2.2]
    nlinarith [core hy]
  have hn : 0 ≤ U d 10000 y := nonneg _ _
  rw [le_div_iff₀ pos]
  nlinarith

lemma upper {d k C : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {x : E} (hx : d < x.2.1 ∨ 2 ≤ x.1)
    (hc : 0 < C) (h : ∀ y, U d k y ≠ 0 → (1 / C) ^ 2 ≤ D x y) :
    V (U d k) x ≤ C * (∫ y, U d k y) := by
  rw [← integral_const_mul]
  apply integral_mono (ki hd hk hx) ((integr hd hk).const_mul _)
  intro y
  change U d k y / Real.sqrt (D x y) ≤ C * U d k y
  by_cases hy : U d k y = 0
  · simp [hy]
  have hs := (Real.le_sqrt (by positivity : 0 ≤ 1 / C) (by unfold D; positivity : 0 ≤ D x y)).mpr (h y hy)
  have he := (div_le_iff₀ hc).mp hs
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)]
  have hn : 0 ≤ U d k y := nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_left he hn]

set_option maxHeartbeats 800000 in
lemma far {d A : ℝ} (hd : 0 < d) (ht : d < 1 / 1024) (ha : 0 < A)
    (eq : A * (∫ y, U d 10000 y) = 800 * d ^ 2)
    {x : E} (hx : 1 / 8 ≤ x.1) (hy : 1 / 128 ≤ x.2.1 ∨ 2 ≤ x.1) :
    V (W d A) x < 19000 * d ^ 2 := by
  have ho : d < x.2.1 ∨ 2 ≤ x.1 := hy.imp_left (fun h => by linarith)
  have hu : V (U d 2) x ≤ 256 * (∫ y, U d 2 y) := by
    apply upper hd le_rfl ho (by norm_num)
    intro y h
    have b := bounds hd le_rfl h
    unfold D
    rcases hy with h' | h'
    · have z : 1 / 256 ≤ x.2.1 - y.2.1 := by linarith [b.2.1.2]
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.2 - y.2.2)]
    · have z : 1 / 256 ≤ x.1 - y.1 := by linarith [b.1.2]
      nlinarith [sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
  have hv : V (U d 10000) x ≤ 10 * (∫ y, U d 10000 y) := by
    apply upper hd (by norm_num) ho (by norm_num)
    intro y h
    have z : 1 / 10 ≤ x.1 - y.1 := by nlinarith [core h]
    unfold D
    nlinarith [sq_nonneg (x.2.1 - y.2.1), sq_nonneg (x.2.2 - y.2.2)]
  rw [splitV hd A ho]
  nlinarith [mass hd, mul_le_mul_of_nonneg_left hv ha.le, sq_pos_of_pos hd]

set_option maxHeartbeats 800000 in
lemma thin : ∃ d : ℝ, 0 < d ∧ d < 1 / 1024 ∧ Real.log ((1 / 4) / (4 * d)) = 100000000 := by
  refine ⟨1 / (16 * Real.exp 100000000), by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp 100000000]
  · have he : (1 / 4) / (4 * (1 / (16 * Real.exp 100000000))) = Real.exp 100000000 := by
      field_simp
      ring
    rw [he, Real.log_exp]

lemma q_eq_two_qd {d : ℝ} (hd : 0 < d) (x : E) :
    Q 2 (2 / d ^ 2) (2 / d ^ 2) x = 2 * Qd d x := by
  unfold Q Qd
  field_simp [hd.ne']

set_option maxHeartbeats 800000 in
lemma smooth_admiss {d A : ℝ} (hd : 0 < d) (ha : 0 < A) :
    SmoothStrictlyDecreasing 2 (2 / d ^ 2) (2 / d ^ 2)
      (fun s => B 1 s + A * B 5000 s) (W d A) := by
  have hk : (2 : ℝ) ≤ 10000 := by norm_num
  have hcont : Continuous (fun s => B 1 s + A * B 5000 s) := by
    unfold B
    have h1 : Continuous (fun s : ℝ => expNegInvGlue (1 - 1 * s)) :=
      (expNegInvGlue.contDiff (n := (↑(⊤ : ℕ∞)))).continuous.comp (by fun_prop)
    have h2 : Continuous (fun s : ℝ => expNegInvGlue (1 - 5000 * s)) :=
      (expNegInvGlue.contDiff (n := (↑(⊤ : ℕ∞)))).continuous.comp (by fun_prop)
    exact h1.add (continuous_const.mul h2)
  have hvalid : ValidProfile (fun s => B 1 s + A * B 5000 s) := by
    refine ⟨hcont.continuousOn, fun s hs => ?_⟩
    have h1 : B 1 s = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have h2 : B 5000 s = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    simp [h1, h2]
  have hcomp : W d A = (fun s => B 1 s + A * B 5000 s) ∘ Q 2 (2 / d ^ 2) (2 / d ^ 2) := by
    funext x
    simp only [W, U, B, Function.comp_apply, q_eq_two_qd hd]
    congr 2 <;> ring
  refine ⟨by norm_num, by positivity, by positivity, hvalid, ?_, ?_, ?_, ?_, hcomp, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by norm_num))
      (mul_nonneg ha.le (nonneg _ _))
  · exact fun _ => add_nonneg (nonneg _ _) (mul_nonneg ha.le (nonneg _ _))
  · intro s t h
    exact add_le_add (anti one_pos h)
      (mul_le_mul_of_nonneg_left (anti (by norm_num : (0 : ℝ) < 5000) h) ha.le)
  · intro s t _ hst ht1
    have hb : 0 < B 1 s := expNegInvGlue.pos_of_pos (by linarith)
    exact add_lt_add_of_lt_of_le (strict one_pos hst hb)
      (mul_le_mul_of_nonneg_left (anti (by norm_num : (0 : ℝ) < 5000) hst.le) ha.le)
  · exact (smooth d 2).add (contDiff_const.mul (smooth d 10000))
  · apply HasCompactSupport.of_support_subset_isCompact (K := box d)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    intro x h
    by_cases hx : U d 2 x = 0
    · apply bounds hd hk
      intro e
      exact h (by simp [W, hx, e])
    exact bounds hd le_rfl hx
  · intro x
    rw [hcomp, Function.comp_apply]
    constructor
    · intro hpos
      by_contra! hge
      have h0 := hvalid.2 _ hge
      linarith
    · intro hlt
      exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
        (mul_nonneg ha.le (nonneg _ _))

end Rod

lemma part4_counterexample :
    ∃ a b c f u, SmoothStrictlyDecreasing a b c f u ∧
      ∃ t : ℝ, 0 < t ∧
        ¬ Convex ℝ {x : E | t < V u x} ∧
        ¬ Convex ℝ {x : E | t ≤ V u x} := by
  obtain ⟨d, hd, ht, hl⟩ := Rod.thin
  have h0 : Rod.U d 10000 0 ≠ 0 := by
    apply ne_of_gt
    apply expNegInvGlue.pos_of_pos
    norm_num [Rod.Qd]
  have hm : 0 < ∫ y, Rod.U d 10000 y :=
    (Rod.smooth d 10000).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (Rod.compact hd (by norm_num)) (fun _ => Rod.nonneg _ _) h0
  let A := 800 * d ^ 2 / (∫ y, Rod.U d 10000 y)
  have ha : 0 < A := by unfold A; positivity
  have eq : A * (∫ y, Rod.U d 10000 y) = 800 * d ^ 2 := div_mul_cancel₀ _ hm.ne'
  have hp : 19000 * d ^ 2 < V (Rod.W d A) Rod.p := by
    have hge : 20000 * d ^ 2 ≤ V (Rod.W d A) Rod.p := by
      rw [Rod.splitV hd A (Or.inl (by change d < 1 / 64; linarith))]
      nlinarith [Rod.vn d 2 Rod.p, mul_le_mul_of_nonneg_left (Rod.near hd ht) ha.le, sq_nonneg d]
    nlinarith [sq_pos_of_pos hd]
  have hq : 19000 * d ^ 2 < V (Rod.W d A) (Rod.q d) := by
    have hge : 20000 * d ^ 2 ≤ V (Rod.W d A) (Rod.q d) := by
      rw [Rod.splitV hd A (Or.inl (by change d < 2 * d; linarith))]
      exact le_add_of_le_of_nonneg (Rod.rod hd ht hl) (mul_nonneg ha.le (Rod.vn _ _ _))
    nlinarith [sq_pos_of_pos hd]
  have hmid : V (Rod.W d A) (Rod.m d) < 19000 * d ^ 2 :=
    Rod.far hd ht ha eq le_rfl (Or.inl (by change 1 / 128 ≤ 1 / 128 + d; linarith))
  have hmid_eq : (1 / 2 : ℝ) • Rod.p + (1 / 2 : ℝ) • Rod.q d = Rod.m d := by
    ext <;> simp [Rod.p, Rod.q, Rod.m] <;> ring
  refine ⟨2, 2 / d ^ 2, 2 / d ^ 2, _, Rod.W d A, Rod.smooth_admiss hd ha,
    19000 * d ^ 2, by positivity, ?_, ?_⟩
  · intro hc
    have h : 19000 * d ^ 2 < V (Rod.W d A) ((1 / 2 : ℝ) • Rod.p + (1 / 2 : ℝ) • Rod.q d) :=
      hc hp hq (by norm_num) (by norm_num) (by norm_num)
    rw [hmid_eq] at h
    linarith
  · intro hc
    have h : 19000 * d ^ 2 ≤ V (Rod.W d A) ((1 / 2 : ℝ) • Rod.p + (1 / 2 : ℝ) • Rod.q d) :=
      hc hp.le hq.le (by norm_num) (by norm_num) (by norm_num)
    rw [hmid_eq] at h
    linarith

end

end OMA.P_mo_195117_c3


theorem OMA.solution : type_of% @OMA.S_mo_195117_c3.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_195117_c3.part4_counterexample⟩
  · intro a b c ha hb hc f hf x
    exact OMA.P_mo_195117_c3.potential_formula ha hb hc hf x
  · intro a b c ha hb hc f₁ f₂ hf₁ hf₂ hle t
    exact OMA.P_mo_195117_c3.part2_monotone ha hb hc hf₁ hf₂ hle t
  · intro a b c ha hb hc f hf hf0 hfpos
    exact OMA.P_mo_195117_c3.part3_structural ha hb hc hf hf0 hfpos
