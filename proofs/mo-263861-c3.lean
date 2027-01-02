import OMAStatements.S_mo_263861_c3

/-!
Proof of the exact closed-form 2k-dimensional Lebesgue measure of k-hop ellipses in the Euclidean
plane for all k, and the explicit specialization for k = 2.
-/

open MeasureTheory Real Filter Topology
open scoped ENNReal BigOperators

namespace OMA.P_mo_263861_c3

open OMA.S_mo_263861_c3

/-! Section 1: Master 1D Gaussian-Glasser Identity -/

private lemma lintegral_exp_neg_sq :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-1 * x ^ 2)) := integrable_exp_neg_mul_sq one_pos
  have h := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [integral_gaussian (1 : ℝ), div_one] at h
  simpa using h.symm

private lemma lintegral_exp_neg_sq_Ioi :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (0 : ℝ) * Real.exp (-1 * x ^ (2 : ℝ))) (Set.Ioi 0) := by
    have h := integrableOn_Ioi_exp_neg_mul_sq_iff.mpr one_pos
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp [Real.rpow_two, hx0.ne']
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 0) (b := 1)
    (by norm_num) (by norm_num) one_pos
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le)
  rw [hval] at h1
  have hrhs : (1 : ℝ) ^ (-(0 + 1 : ℝ) / 2) * (1 / 2) * Real.Gamma ((0 + 1 : ℝ) / 2) =
      Real.sqrt Real.pi / 2 := by
    rw [Real.one_rpow, one_mul, zero_add, Real.Gamma_one_half_eq]
    ring
  rw [hrhs] at h1
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp [Real.rpow_two]

private lemma lintegral_exp_sq_sub_div {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((u - c / u) ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  set I := ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((u - c / u) ^ 2)))
  have hI_inv : I = ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-((u - c / u) ^ 2)) * (c / u ^ 2)) := by
    have himg : (fun u : ℝ => c / u) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact div_pos hc hu
      · intro hy; exact ⟨c / y, div_pos hc hy, by field_simp⟩
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x => c / x) (-c / u ^ 2) (Set.Ioi 0) u := by
      intro u hu
      have hfn : (fun x : ℝ => c / x) = (fun x : ℝ => c * x⁻¹) := by ext x; rw [div_eq_mul_inv]
      have hval : c * -(u ^ 2)⁻¹ = -c / u ^ 2 := by ring
      rw [hfn, ← hval]
      exact ((hasDerivAt_inv hu.ne').const_mul c).hasDerivWithinAt
    have hinj : Set.InjOn (fun u : ℝ => c / u) (Set.Ioi 0) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx0 : x ≠ 0 := hx.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have h1 : c * y = c * x := by
        calc c * y = (c / x) * (x * y) := by field_simp
        _ = (c / y) * (x * y) := by rw [hxy]
        _ = c * x := by field_simp
      exact (mul_left_cancel₀ hc.ne' h1).symm
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun y => ENNReal.ofReal (Real.exp (-((y - c / y) ^ 2))))
    rw [himg] at hchg
    rw [show I = _ from hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have habs : |-c / u ^ 2| = c / u ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hc, abs_of_pos (sq_pos_of_pos hu0)]
    have hsq : (c / u - c / (c / u)) ^ 2 = (u - c / u) ^ 2 := by
      have : c / (c / u) = u := by field_simp
      rw [this]
      ring
    rw [habs, hsq, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have h2I : I + I = ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hadd : I + I = ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((u - c / u) ^ 2)) * (1 + c / u ^ 2)) := by
      nth_rw 2 [hI_inv]
      rw [← lintegral_add_left]
      · refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
        congr 1
        ring
      · refine Measurable.ennreal_ofReal ?_
        exact Real.measurable_exp.comp (measurable_neg.comp ((measurable_id.sub (measurable_const.div measurable_id)).pow_const 2))
    rw [hadd]
    have himg : (fun u : ℝ => u - c / u) '' Set.Ioi 0 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
      let u := (y + Real.sqrt (y ^ 2 + 4 * c)) / 2
      have hdisc : 0 < y ^ 2 + 4 * c := by nlinarith
      have hsq : Real.sqrt (y ^ 2 + 4 * c) ^ 2 = y ^ 2 + 4 * c := Real.sq_sqrt hdisc.le
      have hgt : |y| < Real.sqrt (y ^ 2 + 4 * c) := by
        rw [← sq_lt_sq₀ (abs_nonneg y) (Real.sqrt_nonneg _), sq_abs, hsq]
        linarith
      have hu : 0 < u := by
        have : -y < Real.sqrt (y ^ 2 + 4 * c) := lt_of_le_of_lt (neg_le_abs y) hgt
        dsimp [u]; linarith
      refine ⟨u, hu, ?_⟩
      have hprod : u * (u - y) = c := by
        dsimp [u]
        nlinarith [hsq]
      field_simp [hu.ne']
      linarith
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => x - c / x) (1 + c / u ^ 2) (Set.Ioi 0) u := by
      intro u hu
      have hfn : (fun x : ℝ => x - c / x) = (fun x : ℝ => x - c * x⁻¹) := by ext x; rw [div_eq_mul_inv]
      have hval : 1 - c * -(u ^ 2)⁻¹ = 1 + c / u ^ 2 := by ring
      rw [hfn, ← hval]
      exact ((hasDerivAt_id u).sub ((hasDerivAt_inv hu.ne').const_mul c)).hasDerivWithinAt
    have hinj : Set.InjOn (fun u : ℝ => u - c / u) (Set.Ioi 0) := by
      intro x hx y hy hxy
      have hmono : StrictMonoOn (fun u : ℝ => u - c / u) (Set.Ioi 0) := by
        intro a ha b hb hab
        have h1 : c / b < c / a := div_lt_div_of_pos_left hc ha hab
        linarith
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (hmono hx hy h).ne
      · exact h
      · exact absurd hxy.symm (hmono hy hx h).ne
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun y => ENNReal.ofReal (Real.exp (-(y ^ 2))))
    rw [himg, Measure.restrict_univ, lintegral_exp_neg_sq] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hpos : 0 < 1 + c / u ^ 2 := by positivity
    rw [abs_of_pos hpos, ← ENNReal.ofReal_mul hpos.le, mul_comm]
  have h2mul : (2 : ℝ≥0∞) * I = ENNReal.ofReal (Real.sqrt Real.pi) := by
    rw [two_mul, h2I]
  have hne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc I = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * I) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.sqrt Real.pi) := by rw [h2mul]
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt Real.pi) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
          ENNReal.ofReal_ofNat, one_div]
    _ = ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private lemma lintegral_rpow_neg_half_exp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t - b / t)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a) * Real.exp (-2 * Real.sqrt (a * b))) := by
  have himg : (fun u : ℝ => u ^ 2 / a) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht
      refine ⟨Real.sqrt (a * t), Real.sqrt_pos.mpr (mul_pos ha ht), ?_⟩
      rw [Real.sq_sqrt (mul_pos ha ht).le]
      field_simp [ha.ne']
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2 / a) (2 * u / a) (Set.Ioi 0) u := by
    intro u _
    have hval : ((2 : ℕ) : ℝ) * u ^ (2 - 1) / a = 2 * u / a := by norm_num
    rw [← hval]
    exact ((hasDerivAt_pow 2 u).div_const a).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => u ^ 2 / a) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hsq : x ^ 2 = y ^ 2 := by
      have := congrArg (· * a) hxy
      simpa [div_mul_cancel₀ _ ha.ne'] using this
    nlinarith [hx.out, hy.out]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun t => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t - b / t)))
  rw [himg] at hchg
  rw [hchg]
  have hsimp : ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal |2 * u / a| *
        ENNReal.ofReal ((u ^ 2 / a) ^ (-(1 / 2 : ℝ)) * Real.exp (-a * (u ^ 2 / a) - b / (u ^ 2 / a))) =
      ENNReal.ofReal (2 / Real.sqrt a) *
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(u ^ 2) - a * b / u ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have h1 : |2 * u / a| = 2 * u / a := abs_of_pos (by positivity)
    rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (u ^ 2 / a) ^ (-(1 / 2 : ℝ)) = Real.sqrt a / u := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu0.le, inv_div]
    have hexp : -a * (u ^ 2 / a) - b / (u ^ 2 / a) = -(u ^ 2) - a * b / u ^ 2 := by
      field_simp [ha.ne', hu0.ne']
    rw [hpow, hexp]
    have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    field_simp [ha.ne', hu0.ne', (Real.sqrt_pos.mpr ha).ne']
    nlinarith [hsqa]
  rw [hsimp]
  rcases hb.eq_or_lt with rfl | hbpos
  · simp only [mul_zero, zero_div, sub_zero, Real.sqrt_zero, Real.exp_zero, mul_one]
    rw [lintegral_exp_neg_sq_Ioi, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div Real.pi_nonneg]
    field_simp [(Real.sqrt_pos.mpr ha).ne']
  · set c := Real.sqrt (a * b)
    have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hbpos)
    have hc2 : c ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hbpos).le
    have hsplit : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(u ^ 2) - a * b / u ^ 2)) =
        ENNReal.ofReal (Real.exp (-2 * c)) *
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((u - c / u) ^ 2))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu0 : 0 < u := hu
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      have : -(u ^ 2) - a * b / u ^ 2 = -2 * c + -((u - c / u) ^ 2) := by
        rw [← hc2]
        field_simp [hu0.ne']
        ring
      exact this
    rw [hsplit, lintegral_exp_sq_sub_div hc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.sqrt_div Real.pi_nonneg]
    field_simp [(Real.sqrt_pos.mpr ha).ne']

/-! Section 2: 2D Heat Kernel Semigroup -/

private noncomputable def heatKernel1D (t x : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-(x ^ 2) / (4 * t))

private noncomputable def heatKernel (t : ℝ) (v : Plane) : ℝ :=
  (1 / (4 * Real.pi * t)) * Real.exp (-(‖v‖ ^ 2) / (4 * t))

private lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (v : Plane) : 0 ≤ heatKernel t v := by
  unfold heatKernel; positivity

private lemma heatKernel_eq_mul {t : ℝ} (ht : 0 < t) (v : Plane) :
    heatKernel t v = heatKernel1D t (v 0) * heatKernel1D t (v 1) := by
  unfold heatKernel heatKernel1D
  have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsq : Real.sqrt (4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t) = 4 * Real.pi * t :=
    Real.mul_self_sqrt (by positivity)
  rw [hnorm, mul_mul_mul_comm, ← Real.exp_add]
  have h1 : (1 / Real.sqrt (4 * Real.pi * t)) * (1 / Real.sqrt (4 * Real.pi * t)) =
      1 / (4 * Real.pi * t) := by
    rw [one_div_mul_one_div, hsq]
  rw [h1]
  congr 2
  ring

private lemma exp_neg_mul_norm_eq_lintegral {s : ℝ} (hs : 0 < s) (v : Plane) :
    ENNReal.ofReal (Real.exp (-s * ‖v‖)) =
      ENNReal.ofReal (4 * Real.sqrt Real.pi * s) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (1 / 2 : ℝ) * Real.exp (-(s ^ 2) * t) * heatKernel t v) := by
  have h := lintegral_rpow_neg_half_exp (a := s ^ 2) (b := ‖v‖ ^ 2 / 4)
    (sq_pos_of_pos hs) (by positivity)
  have hrhs : Real.sqrt (Real.pi / s ^ 2) * Real.exp (-2 * Real.sqrt (s ^ 2 * (‖v‖ ^ 2 / 4))) =
      Real.sqrt Real.pi / s * Real.exp (-s * ‖v‖) := by
    have h1 : Real.sqrt (Real.pi / s ^ 2) = Real.sqrt Real.pi / s := by
      rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hs.le]
    have h2 : Real.sqrt (s ^ 2 * (‖v‖ ^ 2 / 4)) = s * ‖v‖ / 2 := by
      have : s ^ 2 * (‖v‖ ^ 2 / 4) = (s * ‖v‖ / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h1, h2]
    congr 2; ring
  rw [hrhs] at h
  have hmul : ENNReal.ofReal (s / Real.sqrt Real.pi) *
      ENNReal.ofReal (Real.sqrt Real.pi / s * Real.exp (-s * ‖v‖)) =
      ENNReal.ofReal (Real.exp (-s * ‖v‖)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [← hmul, ← h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold heatKernel
  have htpow : t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) / t := by
    rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [(Real.sqrt_pos.mpr ht0).ne']
    nlinarith [hsq]
  have hexp : -(s ^ 2) * t - ‖v‖ ^ 2 / 4 / t = -(s ^ 2) * t + -(‖v‖ ^ 2) / (4 * t) := by ring
  rw [htpow, hexp, Real.exp_add]
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [ht0.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith [hsqpi]

private lemma lintegral_heatKernel1D_conv {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2) (a : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (heatKernel1D t1 x * heatKernel1D t2 (a - x)) =
      ENNReal.ofReal (heatKernel1D (t1 + t2) a) := by
  set α := (t1 + t2) / (4 * t1 * t2)
  have hα : 0 < α := by positivity
  set μ := t1 / (t1 + t2) * a
  set C := (1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2)) *
    Real.exp (-(a ^ 2) / (4 * (t1 + t2)))
  have hC : 0 ≤ C := by positivity
  have hrew : ∀ x : ℝ, heatKernel1D t1 x * heatKernel1D t2 (a - x) =
      C * Real.exp (-α * (x - μ) ^ 2) := by
    intro x
    unfold heatKernel1D
    dsimp only [C, α, μ]
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc ((1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2))), ← Real.exp_add]
    congr 2
    field_simp [ht1.ne', ht2.ne', (add_pos ht1 ht2).ne']
    ring
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (heatKernel1D t1 x * heatKernel1D t2 (a - x)) =
      ENNReal.ofReal C * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-α * (x - μ) ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun x => ?_)
    rw [hrew x, ENNReal.ofReal_mul hC]
  rw [h1]
  have hshift : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-α * (x - μ) ^ 2)) =
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-α * x ^ 2)) :=
    lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (Real.exp (-α * x ^ 2))) μ
  rw [hshift]
  have hgauss : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-α * x ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / α)) := by
    have hint := integrable_exp_neg_mul_sq hα
    have h := ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_gaussian α] at h
    exact h.symm
  rw [hgauss, ← ENNReal.ofReal_mul hC]
  congr 1
  unfold heatKernel1D
  dsimp only [C, α]
  have hcoef : (1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2)) *
      Real.sqrt (Real.pi / ((t1 + t2) / (4 * t1 * t2))) =
      1 / Real.sqrt (4 * Real.pi * (t1 + t2)) := by
    have h1 : Real.pi / ((t1 + t2) / (4 * t1 * t2)) = 4 * Real.pi * t1 * t2 / (t1 + t2) := by
      field_simp [ht1.ne', ht2.ne', (add_pos ht1 ht2).ne']
    rw [h1]
    have hpos : 0 < 4 * Real.pi * t1 := by positivity
    have hpos2 : 0 < 4 * Real.pi * t2 := by positivity
    have hpos3 : 0 < 4 * Real.pi * (t1 + t2) := by positivity
    have hLHS : 0 ≤ (1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2)) *
        Real.sqrt (4 * Real.pi * t1 * t2 / (t1 + t2)) := by positivity
    have hRHS : 0 ≤ 1 / Real.sqrt (4 * Real.pi * (t1 + t2)) := by positivity
    rw [← sq_eq_sq₀ hLHS hRHS]
    rw [mul_pow, mul_pow, one_div, one_div, one_div, inv_pow, inv_pow, inv_pow,
      Real.sq_sqrt hpos.le, Real.sq_sqrt hpos2.le, Real.sq_sqrt hpos3.le,
      Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne', ht1.ne', ht2.ne', (add_pos ht1 ht2).ne']
  calc (1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2)) *
        Real.exp (-(a ^ 2) / (4 * (t1 + t2))) * Real.sqrt (Real.pi / ((t1 + t2) / (4 * t1 * t2)))
      = ((1 / Real.sqrt (4 * Real.pi * t1)) * (1 / Real.sqrt (4 * Real.pi * t2)) *
          Real.sqrt (Real.pi / ((t1 + t2) / (4 * t1 * t2)))) *
          Real.exp (-(a ^ 2) / (4 * (t1 + t2))) := by ring
    _ = 1 / Real.sqrt (4 * Real.pi * (t1 + t2)) * Real.exp (-(a ^ 2) / (4 * (t1 + t2))) := by
        rw [hcoef]

private lemma lintegral_heatKernel_conv {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2) (p q : Plane) :
    ∫⁻ x : Plane, ENNReal.ofReal (heatKernel t1 (x - p) * heatKernel t2 (q - x)) =
      ENNReal.ofReal (heatKernel (t1 + t2) (q - p)) := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
  have he_symm : MeasurePreserving e.symm volume volume := he.symm e
  have hcomp := he_symm.lintegral_comp
    (f := fun x : Plane => ENNReal.ofReal (heatKernel t1 (x - p) * heatKernel t2 (q - x)))
  have hmeas : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel t1 (x - p) * heatKernel t2 (q - x))) := by
    refine Measurable.ennreal_ofReal ?_
    unfold heatKernel
    fun_prop
  rw [← hcomp hmeas]
  rw [Measure.volume_eq_prod, lintegral_prod]
  swap
  · exact (hmeas.comp e.symm.measurable).aemeasurable
  have hcoord : ∀ z : ℝ × ℝ,
      heatKernel t1 (e.symm z - p) * heatKernel t2 (q - e.symm z) =
        (heatKernel1D t1 (z.1 - p 0) * heatKernel1D t2 (q 0 - z.1)) *
        (heatKernel1D t1 (z.2 - p 1) * heatKernel1D t2 (q 1 - z.2)) := by
    intro z
    rw [heatKernel_eq_mul ht1, heatKernel_eq_mul ht2]
    have hz0 : (e.symm z) 0 = z.1 := rfl
    have hz1 : (e.symm z) 1 = z.2 := rfl
    simp only [PiLp.sub_apply, hz0, hz1]
    ring
  simp_rw [hcoord]
  have hconv_shift : ∀ a b : ℝ,
      ∫⁻ x : ℝ, ENNReal.ofReal (heatKernel1D t1 (x - a) * heatKernel1D t2 (b - x)) =
        ENNReal.ofReal (heatKernel1D (t1 + t2) (b - a)) := by
    intro a b
    have h1 : (fun x : ℝ => ENNReal.ofReal (heatKernel1D t1 (x - a) * heatKernel1D t2 (b - x))) =
        (fun x : ℝ => ENNReal.ofReal (heatKernel1D t1 (x - a) * heatKernel1D t2 ((b - a) - (x - a)))) := by
      ext x; congr 3; ring
    rw [h1, lintegral_sub_right_eq_self
      (fun y : ℝ => ENNReal.ofReal (heatKernel1D t1 y * heatKernel1D t2 ((b - a) - y))) a]
    exact lintegral_heatKernel1D_conv ht1 ht2 (b - a)
  calc ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        ENNReal.ofReal ((heatKernel1D t1 (x - p 0) * heatKernel1D t2 (q 0 - x)) *
          (heatKernel1D t1 (y - p 1) * heatKernel1D t2 (q 1 - y)))
      = ∫⁻ x : ℝ,
          ENNReal.ofReal (heatKernel1D t1 (x - p 0) * heatKernel1D t2 (q 0 - x)) *
          ∫⁻ y : ℝ, ENNReal.ofReal (heatKernel1D t1 (y - p 1) * heatKernel1D t2 (q 1 - y)) := by
        refine lintegral_congr (fun x => ?_)
        have hx_nn : 0 ≤ heatKernel1D t1 (x - p 0) * heatKernel1D t2 (q 0 - x) := by
          unfold heatKernel1D; positivity
        simp_rw [ENNReal.ofReal_mul hx_nn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = (∫⁻ x : ℝ, ENNReal.ofReal (heatKernel1D t1 (x - p 0) * heatKernel1D t2 (q 0 - x))) *
        ENNReal.ofReal (heatKernel1D (t1 + t2) (q 1 - p 1)) := by
        simp_rw [hconv_shift (p 1) (q 1)]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (heatKernel1D (t1 + t2) (q 0 - p 0)) *
        ENNReal.ofReal (heatKernel1D (t1 + t2) (q 1 - p 1)) := by
        rw [hconv_shift (p 0) (q 0)]
    _ = ENNReal.ofReal (heatKernel (t1 + t2) (q - p)) := by
        rw [← ENNReal.ofReal_mul (by unfold heatKernel1D; positivity),
          heatKernel_eq_mul (add_pos ht1 ht2)]
        rfl

/-! Section 3: Beta Convolution and Iterated Path Integral -/

private lemma lintegral_beta_interval {a b T : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hT : 0 < T) :
    ∫⁻ t in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (t ^ (a - 1) * (T - t) ^ (b - 1)) =
      ENNReal.ofReal (T ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ (a - 1) * (T - t) ^ (b - 1)) (Set.Icc 0 T) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by linarith))
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun _ _ => Or.inr (by linarith))
  have hint_Icc : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (T - t) ^ (b - 1)) (Set.Icc 0 T) :=
    hcont.integrableOn_Icc
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1) * (T - t) ^ (b - 1)) (Set.Ioo 0 T) :=
    hint_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 ≤ t ^ (a - 1) * (T - t) ^ (b - 1) := by
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  congr 1
  have hIoo : ∫ t in Set.Ioo (0 : ℝ) T, t ^ (a - 1) * (T - t) ^ (b - 1) =
      ∫ t in (0 : ℝ)..T, t ^ (a - 1) * (T - t) ^ (b - 1) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hC := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hT
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha0) (by simpa using hb0)
  have hGne : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos ha0 hb0)).ne'
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ hGne
    rw [← hG]
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    field_simp [(Real.Gamma_pos_of_pos (add_pos ha0 hb0)).ne']
  rw [hbeta] at hC
  have hreal_int : (∫ t in (0 : ℝ)..T, (t : ℂ) ^ ((a : ℂ) - 1) * ((T : ℂ) - t) ^ ((b : ℂ) - 1)) =
      ((∫ t in (0 : ℝ)..T, t ^ (a - 1) * (T - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [Set.uIoc_of_le hT.le] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hTt : 0 ≤ T - t := sub_nonneg.mpr ht.2
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
    rw [← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow hTt]
    push_cast; rfl
  rw [hreal_int] at hC
  have hpowC : ((T : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1)) = ((T ^ (a + b - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hT.le]
  rw [hpowC, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

private lemma lintegral_beta_conv {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t1 in Set.Ioi (0 : ℝ), ∫⁻ t2 in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t1 ^ (a - 1) * t2 ^ (b - 1)) * h (t1 + t2) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ∫⁻ T in Set.Ioi (0 : ℝ), ENNReal.ofReal (T ^ (a + b - 1)) * h T := by
  have hinner : ∀ t1 ∈ Set.Ioi (0 : ℝ),
      ∫⁻ t2 in Set.Ioi (0 : ℝ), ENNReal.ofReal (t1 ^ (a - 1) * t2 ^ (b - 1)) * h (t1 + t2) =
        ∫⁻ T in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioi t1)
            (fun T => ENNReal.ofReal (t1 ^ (a - 1) * (T - t1) ^ (b - 1)) * h T) T := by
    intro t1 ht1
    have ht1_pos : 0 < t1 := ht1
    have himg : (fun t2 : ℝ => t1 + t2) '' Set.Ioi 0 = Set.Ioi t1 := by
      ext T
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t2, ht2, rfl⟩; linarith
      · intro hT; exact ⟨T - t1, by linarith, by ring⟩
    have hderiv : ∀ t2 ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => t1 + x) 1 (Set.Ioi 0) t2 :=
      fun t2 _ => ((hasDerivAt_id t2).const_add t1).hasDerivWithinAt
    have hinj : Set.InjOn (fun t2 : ℝ => t1 + t2) (Set.Ioi 0) :=
      fun x _ y _ hxy => add_left_cancel hxy
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun T => ENNReal.ofReal (t1 ^ (a - 1) * (T - t1) ^ (b - 1)) * h T)
    rw [himg] at hchg
    have h1 : ∫⁻ t2 in Set.Ioi (0 : ℝ), ENNReal.ofReal (t1 ^ (a - 1) * t2 ^ (b - 1)) * h (t1 + t2) =
        ∫⁻ T in Set.Ioi t1, ENNReal.ofReal (t1 ^ (a - 1) * (T - t1) ^ (b - 1)) * h T := by
      rw [hchg]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t2 _ => ?_)
      simp [add_sub_cancel_left]
    rw [h1]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr (fun T => ?_)
    by_cases hT : t1 < T
    · have hT0 : 0 < T := lt_trans ht1_pos hT
      simp [Set.indicator_of_mem, hT, hT0]
    · by_cases hT0 : 0 < T <;> simp [Set.indicator, hT, hT0]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [lintegral_lintegral_swap]
  swap
  · refine AEMeasurable.indicator ?_ ?_
    · refine (Measurable.ennreal_ofReal ?_).mul (hh.comp measurable_snd) |>.aemeasurable
      exact (measurable_fst.pow_const (a - 1)).mul
        ((measurable_snd.sub measurable_fst).pow_const (b - 1))
    · exact measurableSet_lt measurable_fst measurable_snd
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun T hT => ?_)
  have hT0 : 0 < T := hT
  have hind : ∫⁻ t1 in Set.Ioi (0 : ℝ),
      Set.indicator (Set.Ioi t1)
        (fun T => ENNReal.ofReal (t1 ^ (a - 1) * (T - t1) ^ (b - 1)) * h T) T =
      (∫⁻ t1 in Set.Ioo (0 : ℝ) T, ENNReal.ofReal (t1 ^ (a - 1) * (T - t1) ^ (b - 1))) * h T := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_mul_const _ _]
    swap
    · exact (Measurable.ennreal_ofReal ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _))).indicator measurableSet_Ioo
    refine lintegral_congr (fun t1 => ?_)
    by_cases h0 : 0 < t1
    · by_cases hlt : t1 < T
      · simp [Set.indicator_of_mem, h0, hlt]
      · simp [Set.indicator_of_notMem, h0, hlt]
    · simp [Set.indicator_of_notMem, h0]
  rw [hind, lintegral_beta_interval ha hb hT0]
  rw [mul_comm (T ^ (a + b - 1)), ENNReal.ofReal_mul (by positivity), mul_assoc]

private lemma continuous_pathLength (k : ℕ) (p q : Plane) :
    Continuous (pathLength k p q) := by
  have hjoint : ∀ m : ℕ, Continuous (fun z : Plane × (Fin m → Plane) => pathLength m z.1 q z.2) := by
    intro m
    induction m with
    | zero =>
      exact continuous_fst.dist continuous_const
    | succ m ihm =>
      have ha : Continuous (fun z : Plane × (Fin (m + 1) → Plane) => dist z.1 (z.2 0)) :=
        continuous_fst.dist ((continuous_apply (0 : Fin (m + 1))).comp continuous_snd)
      have hb : Continuous (fun z : Plane × (Fin (m + 1) → Plane) =>
          (z.2 0, fun j : Fin m => z.2 j.succ)) :=
        ((continuous_apply (0 : Fin (m + 1))).comp continuous_snd).prodMk
          (continuous_pi fun j : Fin m => (continuous_apply j.succ).comp continuous_snd)
      exact ha.add (ihm.comp hb)
  exact (hjoint k).comp (continuous_const.prodMk continuous_id)

private lemma measurable_pathLength (k : ℕ) (p q : Plane) :
    Measurable (pathLength k p q) :=
  (continuous_pathLength k p q).measurable

private lemma pathLength_nonneg (k : ℕ) (p q : Plane) (xs : Fin k → Plane) :
    0 ≤ pathLength k p q xs := by
  induction k generalizing p with
  | zero => exact dist_nonneg
  | succ k ih => exact add_nonneg dist_nonneg (ih (xs 0) (fun j => xs j.succ))

private lemma lintegral_exp_pathLength (k : ℕ) {s : ℝ} (hs : 0 < s) (p q : Plane) :
    ∫⁻ xs : Fin k → Plane, ENNReal.ofReal (Real.exp (-s * pathLength k p q xs)) =
      ENNReal.ofReal ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma (3 * (k + 1 : ℝ) / 2)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ (3 * (k + 1 : ℝ) / 2 - 1) * Real.exp (-(s ^ 2) * T) * heatKernel T (q - p)) := by
  induction k generalizing p with
  | zero =>
    have huniq : ∫⁻ xs : Fin 0 → Plane, ENNReal.ofReal (Real.exp (-s * pathLength 0 p q xs)) =
        ENNReal.ofReal (Real.exp (-s * dist p q)) := by
      have hvol : (volume : Measure (Fin 0 → Plane)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) Set.univ = 1
        rw [Measure.pi_univ]
        exact Finset.prod_eq_one (fun i _ => Fin.elim0 i)
      rw [show (fun xs : Fin 0 → Plane => ENNReal.ofReal (Real.exp (-s * pathLength 0 p q xs))) =
          fun _ => ENNReal.ofReal (Real.exp (-s * dist p q)) from rfl]
      rw [lintegral_const, hvol, mul_one]
    rw [huniq, dist_comm, dist_eq_norm, exp_neg_mul_norm_eq_lintegral hs (q - p)]
    have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hcoef : (2 * Real.pi * s) ^ (0 + 1) / Real.Gamma (3 * ((0 : ℕ) + 1 : ℝ) / 2) =
        4 * Real.sqrt Real.pi * s := by
      simp only [Nat.cast_zero, zero_add, pow_one, mul_one, hG32]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      nlinarith [hsq]
    rw [hcoef]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi (fun T _ => ?_)
    have hexp : 3 * ((0 : ℕ) + 1 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp]
  | succ k ih =>
    have hsplit := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0)
    have hmeas_full : Measurable (fun xs : Fin (k + 1) → Plane =>
        ENNReal.ofReal (Real.exp (-s * pathLength (k + 1) p q xs))) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const.mul (measurable_pathLength (k + 1) p q)))
    rw [← hsplit.lintegral_comp hmeas_full]
    rw [Measure.volume_eq_prod, lintegral_prod]
    swap
    · exact (hmeas_full.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
    have hstep1 : ∀ x : Plane,
        ∫⁻ ys : Fin k → Plane,
          ENNReal.ofReal (Real.exp (-s * pathLength (k + 1) p q
            ((MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0).symm (x, ys)))) =
          ENNReal.ofReal (Real.exp (-s * ‖x - p‖)) *
            ∫⁻ ys : Fin k → Plane, ENNReal.ofReal (Real.exp (-s * pathLength k x q ys)) := by
      intro x
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr (fun ys => ?_)
      have h0 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm (x, ys)) 0 = x := by
        simp [MeasurableEquiv.piFinSuccAbove]
      have hsucc : (fun j : Fin k => ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0).symm (x, ys)) j.succ) = ys := by
        ext j
        simp [MeasurableEquiv.piFinSuccAbove]
      rw [pathLength, h0, hsucc, dist_comm p x, dist_eq_norm,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    simp_rw [hstep1, ih]
    set α : ℝ := 3 * (k + 1 : ℝ) / 2
    have hα_ge : (1 : ℝ) ≤ α := by
      dsimp only [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hα_pos : 0 < α := by linarith
    -- Pull out the constants and substitute exp_neg_mul_norm_eq_lintegral
    have hC1 : 0 ≤ 4 * Real.sqrt Real.pi * s := by positivity
    have hC2 : 0 ≤ (2 * Real.pi * s) ^ (k + 1) / Real.Gamma α :=
      div_nonneg (by positivity) (Real.Gamma_pos_of_pos hα_pos).le
    have hexpand : ∀ x : Plane,
        ENNReal.ofReal (Real.exp (-s * ‖x - p‖)) *
          (ENNReal.ofReal ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma α) *
            ∫⁻ t2 in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t2 ^ (α - 1) * Real.exp (-(s ^ 2) * t2) * heatKernel t2 (q - x))) =
        ENNReal.ofReal ((4 * Real.sqrt Real.pi * s) * ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma α)) *
          ∫⁻ t1 in Set.Ioi (0 : ℝ), ∫⁻ t2 in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) *
              (heatKernel t1 (x - p) * heatKernel t2 (q - x))) := by
      intro x
      rw [exp_neg_mul_norm_eq_lintegral hs (x - p)]
      rw [ENNReal.ofReal_mul hC1]
      have hrearr :
          ENNReal.ofReal (4 * Real.sqrt Real.pi * s) *
            (∫⁻ t1 in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * Real.exp (-(s ^ 2) * t1) * heatKernel t1 (x - p))) *
          (ENNReal.ofReal ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma α) *
            ∫⁻ t2 in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t2 ^ (α - 1) * Real.exp (-(s ^ 2) * t2) * heatKernel t2 (q - x))) =
          (ENNReal.ofReal (4 * Real.sqrt Real.pi * s) *
            ENNReal.ofReal ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma α)) *
          ((∫⁻ t1 in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * Real.exp (-(s ^ 2) * t1) * heatKernel t1 (x - p))) *
           (∫⁻ t2 in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (t2 ^ (α - 1) * Real.exp (-(s ^ 2) * t2) * heatKernel t2 (q - x)))) := by
        ring
      rw [hrearr]
      congr 1
      rw [← lintegral_mul_const]
      swap
      · refine Measurable.ennreal_ofReal ?_
        unfold heatKernel; fun_prop
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t1 ht1 => ?_)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t2 ht2 => ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht1.le _) (Real.exp_pos _).le)
        (heatKernel_nonneg ht1 _))]
      congr 1
      rw [mul_add, Real.exp_add]
      ring
    simp_rw [hexpand]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    -- Swap ∫⁻ x with ∫⁻ t1 and ∫⁻ t2
    have hmeas_3 : Measurable (fun z : Plane × ℝ × ℝ =>
        ENNReal.ofReal (z.2.1 ^ (1 / 2 : ℝ) * z.2.2 ^ (α - 1) * Real.exp (-(s ^ 2) * (z.2.1 + z.2.2)) *
          (heatKernel z.2.1 (z.1 - p) * heatKernel z.2.2 (q - z.1)))) := by
      refine Measurable.ennreal_ofReal ?_
      unfold heatKernel
      fun_prop
    have hswap1 :
        ∫⁻ x : Plane, ∫⁻ t1 in Set.Ioi (0 : ℝ), ∫⁻ t2 in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) *
            (heatKernel t1 (x - p) * heatKernel t2 (q - x))) =
        ∫⁻ t1 in Set.Ioi (0 : ℝ), ∫⁻ x : Plane, ∫⁻ t2 in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) *
            (heatKernel t1 (x - p) * heatKernel t2 (q - x))) := by
      refine lintegral_lintegral_swap ?_
      exact (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioi 0))
        (hmeas_3.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).aemeasurable
    rw [hswap1]
    have hswap2 : ∀ t1 ∈ Set.Ioi (0 : ℝ),
        ∫⁻ x : Plane, ∫⁻ t2 in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) *
            (heatKernel t1 (x - p) * heatKernel t2 (q - x))) =
        ∫⁻ t2 in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t1 ^ (3 / 2 - 1 : ℝ) * t2 ^ (α - 1)) *
            ENNReal.ofReal (Real.exp (-(s ^ 2) * (t1 + t2)) * heatKernel (t1 + t2) (q - p)) := by
      intro t1 ht1
      rw [lintegral_lintegral_swap]
      swap
      · exact (hmeas_3.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t2 ht2 => ?_)
      have hpre_nn : 0 ≤ t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht1.le _) (Real.rpow_nonneg ht2.le _)) (Real.exp_pos _).le
      have hf : ∀ x : Plane,
          ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2)) *
            (heatKernel t1 (x - p) * heatKernel t2 (q - x))) =
          ENNReal.ofReal (t1 ^ (1 / 2 : ℝ) * t2 ^ (α - 1) * Real.exp (-(s ^ 2) * (t1 + t2))) *
            ENNReal.ofReal (heatKernel t1 (x - p) * heatKernel t2 (q - x)) :=
        fun x => ENNReal.ofReal_mul hpre_nn
      simp_rw [hf]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_conv ht1 ht2 p q]
      rw [← ENNReal.ofReal_mul hpre_nn, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht1.le _) (Real.rpow_nonneg ht2.le _))]
      congr 1
      norm_num
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hswap2]
    have hmeas_h : Measurable (fun T : ℝ =>
        ENNReal.ofReal (Real.exp (-(s ^ 2) * T) * heatKernel T (q - p))) := by
      refine Measurable.ennreal_ofReal ?_
      unfold heatKernel; fun_prop
    rw [lintegral_beta_conv (by norm_num : (1 : ℝ) ≤ 3 / 2) hα_ge hmeas_h]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC1 hC2)]
    have hα_next : (3 / 2 : ℝ) + α = 3 * ((k + 1 : ℕ) + 1 : ℝ) / 2 := by
      dsimp only [α]; push_cast; ring
    have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hcoef : (4 * Real.sqrt Real.pi * s * ((2 * Real.pi * s) ^ (k + 1) / Real.Gamma α)) *
        (Real.Gamma (3 / 2) * Real.Gamma α / Real.Gamma (3 / 2 + α)) =
        (2 * Real.pi * s) ^ (k + 1 + 1) / Real.Gamma (3 * ((k + 1 : ℕ) + 1 : ℝ) / 2) := by
      rw [hα_next, hG32]
      have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
      have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      rw [pow_succ (2 * Real.pi * s) (k + 1)]
      field_simp [hGne]
      rw [hsq]; ring
    rw [hcoef]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi (fun T hT => ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), hα_next]
    congr 1; ring

private lemma lintegral_laplace_hopVolume (k : ℕ) {s : ℝ} (hs : 0 < s) (p q : Plane) :
    ∫⁻ L in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * L)) * hopVolume k p q L =
      ENNReal.ofReal ((2 * Real.pi) ^ (k + 1) * s ^ k / (4 * Real.pi * Real.Gamma (3 * (k + 1 : ℝ) / 2))) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ ((3 * (k : ℝ) - 1) / 2) *
            Real.exp (-(s ^ 2) * T - dist p q ^ 2 / (4 * T))) := by
  have hvol_ind : ∀ L : ℝ,
      hopVolume k p q L =
        ∫⁻ xs : Fin k → Plane,
          Set.indicator {xs : Fin k → Plane | pathLength k p q xs ≤ L} (1 : (Fin k → Plane) → ℝ≥0∞) xs := by
    intro L
    unfold hopVolume
    have hm : MeasurableSet {xs : Fin k → Plane | pathLength k p q xs ≤ L} :=
      measurableSet_le (measurable_pathLength k p q) measurable_const
    rw [lintegral_indicator_one hm]
  simp_rw [hvol_ind]
  have hpull : ∀ L : ℝ,
      ENNReal.ofReal (Real.exp (-s * L)) *
        (∫⁻ xs : Fin k → Plane,
          Set.indicator {xs : Fin k → Plane | pathLength k p q xs ≤ L} (1 : (Fin k → Plane) → ℝ≥0∞) xs) =
      ∫⁻ xs : Fin k → Plane,
        Set.indicator {z : ℝ × (Fin k → Plane) | pathLength k p q z.2 ≤ z.1}
          (fun z => ENNReal.ofReal (Real.exp (-s * z.1))) (L, xs) := by
    intro L
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun xs => ?_)
    by_cases h : pathLength k p q xs ≤ L <;> simp [Set.indicator, h]
  simp_rw [hpull]
  rw [lintegral_lintegral_swap]
  swap
  · refine AEMeasurable.indicator ?_ ?_
    · exact (Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (measurable_const.mul measurable_fst))).aemeasurable
    · exact measurableSet_le ((measurable_pathLength k p q).comp measurable_snd) measurable_fst
  have hinner : ∀ xs : Fin k → Plane,
      ∫⁻ L in Set.Ioi (0 : ℝ),
        Set.indicator {z : ℝ × (Fin k → Plane) | pathLength k p q z.2 ≤ z.1}
          (fun z => ENNReal.ofReal (Real.exp (-s * z.1))) (L, xs) =
      ENNReal.ofReal (1 / s) * ENNReal.ofReal (Real.exp (-s * pathLength k p q xs)) := by
    intro xs
    set r := pathLength k p q xs
    have hr : 0 ≤ r := pathLength_nonneg k p q xs
    have hI : ∫⁻ L in Set.Ioi (0 : ℝ),
        Set.indicator {z : ℝ × (Fin k → Plane) | pathLength k p q z.2 ≤ z.1}
          (fun z => ENNReal.ofReal (Real.exp (-s * z.1))) (L, xs) =
        ∫⁻ L in Set.Ioi r, ENNReal.ofReal (Real.exp (-s * L)) := by
      have h1 : ∫⁻ L in Set.Ioi (0 : ℝ),
          Set.indicator {z : ℝ × (Fin k → Plane) | pathLength k p q z.2 ≤ z.1}
            (fun z => ENNReal.ofReal (Real.exp (-s * z.1))) (L, xs) =
          ∫⁻ L in Set.Ici r ∩ Set.Ioi 0, ENNReal.ofReal (Real.exp (-s * L)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (measurableSet_Ici.inter measurableSet_Ioi)]
        refine lintegral_congr (fun L => ?_)
        by_cases h0 : 0 < L <;> by_cases hle : r ≤ L <;> simp [Set.indicator, r, h0, hle]
      rw [h1]
      have hae : (Set.Ici r ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioi r := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨?_, ?_⟩
        · have : (Set.Ici r ∩ Set.Ioi 0) \ Set.Ioi r ⊆ {r} := by
            rintro x ⟨⟨hx, _⟩, hnot⟩
            exact le_antisymm (not_lt.mp hnot) hx
          exact measure_mono_null this (measure_singleton r)
        · have hsub1 : Set.Ioi r ⊆ Set.Ici r ∩ Set.Ioi 0 := fun x hx => ⟨le_of_lt hx.out, lt_of_le_of_lt hr hx.out⟩
          rw [Set.diff_eq_empty.mpr hsub1, measure_empty]
      exact setLIntegral_congr hae
    rw [hI]
    have hint : IntegrableOn (fun L : ℝ => Real.exp (-s * L)) (Set.Ioi r) :=
      exp_neg_integrableOn_Ioi r hs
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)]
    have heval : ∫ L in Set.Ioi r, Real.exp (-s * L) = 1 / s * Real.exp (-s * r) := by
      have hderiv : ∀ x ∈ Set.Ioi r,
          HasDerivAt (fun t : ℝ => -(1 / s) * Real.exp (-s * t)) (Real.exp (-s * x)) x := by
        intro x _
        have h1 := ((hasDerivAt_id x).const_mul (-s)).exp.const_mul (-(1 / s))
        have hval : -(1 / s) * (Real.exp (-s * x) * (-s * 1)) = Real.exp (-s * x) := by
          field_simp [hs.ne']
        rw [← hval]
        exact h1
      have hcont : ContinuousWithinAt (fun t : ℝ => -(1 / s) * Real.exp (-s * t)) (Set.Ici r) r :=
        (Continuous.continuousAt (by fun_prop)).continuousWithinAt
      have htend : Tendsto (fun t : ℝ => -(1 / s) * Real.exp (-s * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -s * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / s))
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
      rw [hftc]; ring
    rw [heval, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_pathLength k hs p q]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hrew : ∫⁻ T in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (T ^ (3 * (k + 1 : ℝ) / 2 - 1) * Real.exp (-(s ^ 2) * T) * heatKernel T (q - p)) =
      ENNReal.ofReal (1 / (4 * Real.pi)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ ((3 * (k : ℝ) - 1) / 2) * Real.exp (-(s ^ 2) * T - dist p q ^ 2 / (4 * T))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun T hT => ?_)
    have hT0 : 0 < T := hT
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold heatKernel
    rw [dist_comm p q, dist_eq_norm]
    have hexp : -(s ^ 2) * T - ‖q - p‖ ^ 2 / (4 * T) = -(s ^ 2) * T + -(‖q - p‖ ^ 2) / (4 * T) := by ring
    rw [hexp, Real.exp_add]
    have hpow : T ^ (3 * ((k : ℝ) + 1) / 2 - 1) / T = T ^ ((3 * (k : ℝ) - 1) / 2) := by
      have : T ^ (3 * ((k : ℝ) + 1) / 2 - 1) / T = T ^ (3 * ((k : ℝ) + 1) / 2 - 1 - 1) := by
        rw [Real.rpow_sub hT0 (3 * ((k : ℝ) + 1) / 2 - 1) 1, Real.rpow_one]
      rw [this]
      congr 1; ring
    calc T ^ (3 * ((k : ℝ) + 1) / 2 - 1) * Real.exp (-(s ^ 2) * T) *
          (1 / (4 * Real.pi * T) * Real.exp (-(‖q - p‖ ^ 2) / (4 * T)))
        = 1 / (4 * Real.pi) * ((T ^ (3 * ((k : ℝ) + 1) / 2 - 1) / T) *
            (Real.exp (-(s ^ 2) * T) * Real.exp (-(‖q - p‖ ^ 2) / (4 * T)))) := by
          field_simp [Real.pi_pos.ne', hT0.ne']
      _ = 1 / (4 * Real.pi) * (T ^ ((3 * (k : ℝ) - 1) / 2) *
            (Real.exp (-(s ^ 2) * T) * Real.exp (-(‖q - p‖ ^ 2) / (4 * T)))) := by
          rw [hpow]
  rw [hrew, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow, pow_succ, pow_succ]
  field_simp [hs.ne', Real.pi_pos.ne']

/-! Section 4: Laplace Transform of `(x^2 - d^2)^β` -/

private lemma lintegral_laplace_sq_sub_rpow {β d s : ℝ} (hβ : 1 ≤ β) (hd : 0 ≤ d) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi d, ENNReal.ofReal (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β) =
      ENNReal.ofReal (Real.Gamma (β + 1) / Real.sqrt Real.pi * (2 : ℝ) ^ (2 * β)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ (β - 1 / 2) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T))) := by
  have hβ0 : 0 < β := by linarith
  -- Step 4a: Gamma integral for (4T)^β
  have hGam : ∀ T ∈ Set.Ioi (0 : ℝ),
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (β - 1) * Real.exp (-u / (4 * T))) =
        ENNReal.ofReal (Real.Gamma β * (4 * T) ^ β) := by
    intro T hT
    have hT0 : 0 < T := hT
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := β - 1) (b := 1 / (4 * T))
      one_pos (by linarith) (by positivity)
    have hint : IntegrableOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u ^ (1 : ℝ))) (Set.Ioi 0) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u)) (Set.Ioi 0) := by
        have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(1 / (8 * T)) * u)) (Set.Ioi 0) :=
          exp_neg_integrableOn_Ioi 0 (by positivity)
        have hlo : (fun u : ℝ => u ^ (β - 1)) =o[atTop] (fun u : ℝ => Real.exp ((1 / (8 * T)) * u)) :=
          isLittleO_rpow_exp_pos_mul_atTop (β - 1) (by positivity)
        obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
        have hR' : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right R 1)
        set M := max R 1
        have hI1 : IntegrableOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u)) (Set.Ioo 0 M) := by
          have hc : ContinuousOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u)) (Set.Icc 0 M) := by
            refine ContinuousOn.mul ?_ (by fun_prop)
            exact ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by linarith))
          exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        have hI2 : IntegrableOn (fun u : ℝ => u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u)) (Set.Ici M) := by
          refine (hdom.mono_set (Set.Ici_subset_Ioi.mpr hR')).mono' ?_ ?_
          · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici)
            refine ContinuousOn.mul ?_ (by fun_prop)
            exact ContinuousOn.rpow_const continuousOn_id (fun u hu => Or.inl (lt_of_lt_of_le hR' hu).ne')
          · refine ae_restrict_of_forall_mem measurableSet_Ici (fun u hu => ?_)
            have huR : R ≤ u := le_trans (le_max_left R 1) hu
            have hu0 : 0 < u := lt_of_lt_of_le hR' hu
            have hb := hR u huR
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
              abs_of_pos (Real.exp_pos _), one_mul] at hb
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)]
            calc u ^ (β - 1) * Real.exp (-(1 / (4 * T)) * u)
                ≤ Real.exp (1 / (8 * T) * u) * Real.exp (-(1 / (4 * T)) * u) :=
                  mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
              _ = Real.exp (-(1 / (8 * T)) * u) := by
                  rw [← Real.exp_add]; congr 1; ring
        have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 M ∪ Set.Ici M := by
          ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
          constructor
          · intro hu
            by_cases h : u < M
            · exact Or.inl ⟨hu, h⟩
            · exact Or.inr (not_lt.mp h)
          · rintro (⟨hu, _⟩ | hu)
            · exact hu
            · exact lt_of_lt_of_le hR' hu
        rw [hunion]
        exact hI1.union hI2
      refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
      rw [Real.rpow_one]
    have h2 := ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
    rw [hval] at h2
    have hsimp_rhs : (1 / (4 * T)) ^ (-((β - 1) + 1) / 1) * (1 / 1) * Real.Gamma (((β - 1) + 1) / 1) =
        Real.Gamma β * (4 * T) ^ β := by
      have : -((β - 1) + 1) / 1 = -β := by ring
      have h2' : ((β - 1) + 1) / 1 = β := by ring
      rw [this, h2', div_one, mul_one, Real.rpow_neg (by positivity), one_div,
        Real.inv_rpow (by positivity), inv_inv, mul_comm]
    rw [hsimp_rhs] at h2
    rw [h2]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    rw [Real.rpow_one]
    congr 3; ring
  -- Step 4b: Double integral via Tonelli + Master 1D identity
  have htonelli :
      ENNReal.ofReal (Real.Gamma β * (2 : ℝ) ^ (2 * β)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ (β - 1 / 2) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T))) =
      ENNReal.ofReal (Real.sqrt Real.pi / s) *
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (β - 1) * Real.exp (-s * Real.sqrt (d ^ 2 + u))) := by
    have hL : ENNReal.ofReal (Real.Gamma β * (2 : ℝ) ^ (2 * β)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ (β - 1 / 2) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T))) =
        ∫⁻ T in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (β - 1) * (T ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) * T - (d ^ 2 + u) / (4 * T)))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun T hT => ?_)
      have hT0 : 0 < T := hT
      have h4T : (4 * T) ^ β = (2 : ℝ) ^ (2 * β) * T ^ β := by
        rw [Real.mul_rpow (by norm_num) hT0.le]
        have h4 : (4 : ℝ) ^ β = (2 : ℝ) ^ (2 * β) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        rw [h4]
      have hpre : ENNReal.ofReal (Real.Gamma β * (2 : ℝ) ^ (2 * β)) *
          ENNReal.ofReal (T ^ (β - 1 / 2) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T))) =
          ENNReal.ofReal (T ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T))) *
          ENNReal.ofReal (Real.Gamma β * (4 * T) ^ β) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.Gamma_pos_of_pos hβ0).le (by positivity)),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.exp_pos _).le)]
        congr 1
        rw [h4T]
        have hTp : T ^ (β - 1 / 2) = T ^ β * T ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hT0, sub_eq_add_neg]
        rw [hTp]; ring
      rw [hpre, ← hGam T hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hT0.le _) (Real.exp_pos _).le)]
      congr 1
      have hexp : -(s ^ 2) * T - (d ^ 2 + u) / (4 * T) =
          (-(s ^ 2) * T - d ^ 2 / (4 * T)) + (-u / (4 * T)) := by ring
      rw [hexp, Real.exp_add]; ring
    rw [hL, lintegral_lintegral_swap]
    swap
    · refine (Measurable.ennreal_ofReal ?_).aemeasurable
      fun_prop
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have hpull : ∀ T : ℝ,
        ENNReal.ofReal (u ^ (β - 1) * (T ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) * T - (d ^ 2 + u) / (4 * T)))) =
        ENNReal.ofReal (u ^ (β - 1)) *
          ENNReal.ofReal (T ^ (-(1 / 2 : ℝ)) * Real.exp (-(s ^ 2) * T - ((d ^ 2 + u) / 4) / T)) := by
      intro T
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _)]
      congr 4; ring
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_neg_half_exp (sq_pos_of_pos hs) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.sqrt (Real.pi / s ^ 2) = Real.sqrt Real.pi / s := by
      rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hs.le]
    have h2 : Real.sqrt (s ^ 2 * ((d ^ 2 + u) / 4)) = s * Real.sqrt (d ^ 2 + u) / 2 := by
      rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
        Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
      ring
    rw [h1, h2]
    ring_nf
  -- Step 4c: Change variable u = x^2 - d^2
  have hsubst :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (β - 1) * Real.exp (-s * Real.sqrt (d ^ 2 + u))) =
      ∫⁻ x in Set.Ioi d, ENNReal.ofReal (2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) := by
    have himg : (fun x : ℝ => x ^ 2 - d ^ 2) '' Set.Ioi d = Set.Ioi 0 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩; nlinarith
      · intro hu
        have hu0 : 0 < u := hu
        refine ⟨Real.sqrt (d ^ 2 + u), ?_, ?_⟩
        · nth_rw 1 [← Real.sqrt_sq hd]
          exact Real.sqrt_lt_sqrt (sq_nonneg d) (lt_add_of_pos_right (d ^ 2) hu0)
        · rw [Real.sq_sqrt (by positivity)]; ring
    have hderiv : ∀ x ∈ Set.Ioi d, HasDerivWithinAt (fun t : ℝ => t ^ 2 - d ^ 2) (2 * x) (Set.Ioi d) x := by
      intro x _
      have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x := by norm_num
      rw [← hval]
      exact ((hasDerivAt_pow 2 x).sub_const (d ^ 2)).hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ => x ^ 2 - d ^ 2) (Set.Ioi d) := by
      intro x hx y hy hxy
      nlinarith [hx.out, hy.out]
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun u => ENNReal.ofReal (u ^ (β - 1) * Real.exp (-s * Real.sqrt (d ^ 2 + u))))
    rw [himg] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := lt_of_le_of_lt hd hx
    rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : Real.sqrt (d ^ 2 + (x ^ 2 - d ^ 2)) = x := by
      have : d ^ 2 + (x ^ 2 - d ^ 2) = x ^ 2 := by ring
      rw [this, Real.sqrt_sq hx0.le]
    rw [hsq]; ring
  -- Step 4d: Integration by parts once on Ioi d
  have hibp :
      ∫⁻ x in Set.Ioi d, ENNReal.ofReal (2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) =
      ENNReal.ofReal (s / β) *
        ∫⁻ x in Set.Ioi d, ENNReal.ofReal (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β) := by
    have hInt_pow : ∀ γ : ℝ, 0 ≤ γ →
        IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ γ) (Set.Ioi d) := by
      intro γ hγ
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * x)) (Set.Ioi d) :=
        exp_neg_integrableOn_Ioi d (by positivity)
      have hlo : (fun x : ℝ => x ^ (2 * γ)) =o[atTop] (fun x : ℝ => Real.exp ((s / 2) * x)) :=
        isLittleO_rpow_exp_pos_mul_atTop (2 * γ) (by positivity)
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
      set M := max (max R d) 1
      have hM_gt_d : d < M + 1 := by
        have : d ≤ M := le_trans (le_max_right R d) (le_max_left _ 1)
        linarith
      have hM_pos : 0 < M + 1 := by
        have : (1 : ℝ) ≤ M := le_max_right _ 1
        linarith
      have hI1 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ γ) (Set.Ioo d (M + 1)) := by
        have hc : ContinuousOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ γ) (Set.Icc d (M + 1)) := by
          refine ContinuousOn.mul (by fun_prop) ?_
          exact ContinuousOn.rpow_const ((continuousOn_pow 2).sub continuousOn_const)
            (fun _ _ => Or.inr hγ)
        exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hI2 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ γ) (Set.Ici (M + 1)) := by
        refine (hdom.mono_set (Set.Ici_subset_Ioi.mpr hM_gt_d)).mono' ?_ ?_
        · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici)
          refine ContinuousOn.mul (by fun_prop) ?_
          exact ContinuousOn.rpow_const ((continuousOn_pow 2).sub continuousOn_const)
            (fun _ _ => Or.inr hγ)
        · refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
          have hxM : M + 1 ≤ x := hx
          have hxR : R ≤ x := by
            have : R ≤ M := le_trans (le_max_left R d) (le_max_left _ 1)
            linarith
          have hxd : d < x := lt_of_lt_of_le hM_gt_d hx
          have hx0 : 0 < x := lt_of_lt_of_le hM_pos hx
          have hsub_nn : 0 ≤ x ^ 2 - d ^ 2 := by nlinarith
          have hsub_le : (x ^ 2 - d ^ 2) ^ γ ≤ x ^ (2 * γ) := by
            calc (x ^ 2 - d ^ 2) ^ γ ≤ (x ^ 2) ^ γ :=
                  Real.rpow_le_rpow hsub_nn (by nlinarith) hγ
              _ = x ^ (2 * γ) := by
                  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
          have hb := hR x hxR
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
            abs_of_pos (Real.exp_pos _), one_mul] at hb
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hsub_nn _))]
          calc Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ γ
              ≤ Real.exp (-s * x) * Real.exp (s / 2 * x) :=
                mul_le_mul_of_nonneg_left (le_trans hsub_le hb) (Real.exp_pos _).le
            _ = Real.exp (-(s / 2) * x) := by rw [← Real.exp_add]; congr 1; ring
      have hunion : Set.Ioi d = Set.Ioo d (M + 1) ∪ Set.Ici (M + 1) := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hx
          by_cases h : x < M + 1
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (not_lt.mp h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact lt_of_lt_of_le hM_gt_d hx
      rw [hunion]
      exact hI1.union hI2
    have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β) (Set.Ioi d) :=
      hInt_pow β hβ0.le
    have hint2 : IntegrableOn (fun x : ℝ => 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) (Set.Ioi d) := by
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * x)) (Set.Ioi d) :=
        exp_neg_integrableOn_Ioi d (by positivity)
      have hlo : (fun x : ℝ => x ^ (2 * β - 1)) =o[atTop] (fun x : ℝ => Real.exp ((s / 2) * x)) :=
        isLittleO_rpow_exp_pos_mul_atTop (2 * β - 1) (by positivity)
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
      set M := max (max R d) 1
      have hM_gt_d : d < M + 1 := by
        have : d ≤ M := le_trans (le_max_right R d) (le_max_left _ 1)
        linarith
      have hM_pos : 0 < M + 1 := by
        have : (1 : ℝ) ≤ M := le_max_right _ 1
        linarith
      have hI1 : IntegrableOn (fun x : ℝ => 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) (Set.Ioo d (M + 1)) := by
        have hc : ContinuousOn (fun x : ℝ => 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) (Set.Icc d (M + 1)) := by
          refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
          exact ContinuousOn.rpow_const ((continuousOn_pow 2).sub continuousOn_const)
            (fun _ _ => Or.inr (by linarith))
        exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hI2 : IntegrableOn (fun x : ℝ => 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) (Set.Ici (M + 1)) := by
        refine (IntegrableOn.mono_set (hdom.const_mul 2) (Set.Ici_subset_Ioi.mpr hM_gt_d)).mono' ?_ ?_
        · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici)
          refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
          exact ContinuousOn.rpow_const ((continuousOn_pow 2).sub continuousOn_const)
            (fun _ _ => Or.inr (by linarith))
        · refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
          have hxM : M + 1 ≤ x := hx
          have hxR : R ≤ x := by
            have : R ≤ M := le_trans (le_max_left R d) (le_max_left _ 1)
            linarith
          have hxd : d < x := lt_of_lt_of_le hM_gt_d hx
          have hx0 : 0 < x := lt_of_lt_of_le hM_pos hx
          have hsub_nn : 0 ≤ x ^ 2 - d ^ 2 := by nlinarith
          have hsub_le : x * (x ^ 2 - d ^ 2) ^ (β - 1) ≤ x ^ (2 * β - 1) := by
            have h1 : (x ^ 2 - d ^ 2) ^ (β - 1) ≤ x ^ (2 * (β - 1)) := by
              calc (x ^ 2 - d ^ 2) ^ (β - 1) ≤ (x ^ 2) ^ (β - 1) :=
                    Real.rpow_le_rpow hsub_nn (by nlinarith) (by linarith)
                _ = x ^ (2 * (β - 1)) := by
                    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]; norm_num
            calc x * (x ^ 2 - d ^ 2) ^ (β - 1)
                ≤ x ^ (1 : ℝ) * x ^ (2 * (β - 1)) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left h1 hx0.le
              _ = x ^ (2 * β - 1) := by rw [← Real.rpow_add hx0]; congr 1; ring
          have hb := hR x hxR
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
            abs_of_pos (Real.exp_pos _), one_mul] at hb
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)
              = 2 * (x * (x ^ 2 - d ^ 2) ^ (β - 1)) * Real.exp (-s * x) := by ring
            _ ≤ 2 * Real.exp (s / 2 * x) * Real.exp (-s * x) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hsub_le hb) (by norm_num))
                  (Real.exp_pos _).le
            _ = 2 * Real.exp (-(s / 2) * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hunion : Set.Ioi d = Set.Ioo d (M + 1) ∪ Set.Ici (M + 1) := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hx
          by_cases h : x < M + 1
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (not_lt.mp h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact lt_of_lt_of_le hM_gt_d hx
      rw [hunion]
      exact hI1.union hI2
    have hderiv : ∀ x ∈ Set.Ioi d,
        HasDerivAt (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 - d ^ 2) ^ β)
          (β * (2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) -
            s * (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β)) x := by
      intro x hx
      have hpos : 0 < x ^ 2 - d ^ 2 := by nlinarith [hx.out]
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * x) * (-s)) x := by
        have := ((hasDerivAt_id x).const_mul (-s)).exp
        simpa [mul_comm] using this
      have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 - d ^ 2) ^ β)
          (β * (x ^ 2 - d ^ 2) ^ (β - 1) * (2 * x)) x := by
        have ha : HasDerivAt (fun t : ℝ => t ^ 2 - d ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).sub_const (d ^ 2)
        have hval : 2 * x * β * (x ^ 2 - d ^ 2) ^ (β - 1) =
            β * (x ^ 2 - d ^ 2) ^ (β - 1) * (2 * x) := by ring
        rw [← hval]
        exact ha.rpow_const (p := β) (Or.inl hpos.ne')
      have hmul := h1.mul h2
      have hval : Real.exp (-s * x) * (-s) * (x ^ 2 - d ^ 2) ^ β +
          Real.exp (-s * x) * (β * (x ^ 2 - d ^ 2) ^ (β - 1) * (2 * x)) =
          β * (2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x)) -
            s * (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β) := by ring
      rw [← hval]
      exact hmul
    have hcont : ContinuousWithinAt (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 - d ^ 2) ^ β) (Set.Ici d) d := by
      have hc : ContinuousOn (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 - d ^ 2) ^ β) (Set.Ici d) := by
        refine ContinuousOn.mul (by fun_prop) ?_
        exact ContinuousOn.rpow_const ((continuousOn_pow 2).sub continuousOn_const) (fun _ _ => Or.inr hβ0.le)
      exact hc d Set.self_mem_Ici
    have htend : Tendsto (fun t : ℝ => Real.exp (-s * t) * (t ^ 2 - d ^ 2) ^ β) atTop (𝓝 0) := by
      have hlo : (fun t : ℝ => t ^ (2 * β)) =o[atTop] (fun t : ℝ => Real.exp (s * t)) :=
        isLittleO_rpow_exp_pos_mul_atTop (2 * β) hs
      have ht0 : Tendsto (fun t : ℝ => t ^ (2 * β) / Real.exp (s * t)) atTop (𝓝 0) :=
        hlo.tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ ht0
      filter_upwards [Filter.eventually_gt_atTop (max d 0)] with t ht
      have htd : d < t := lt_of_le_of_lt (le_max_left _ _) ht
      have ht0' : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have hsub_nn : 0 ≤ t ^ 2 - d ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hsub_nn _)),
        neg_mul, Real.exp_neg, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
      calc (t ^ 2 - d ^ 2) ^ β ≤ (t ^ 2) ^ β := Real.rpow_le_rpow hsub_nn (by nlinarith) hβ0.le
        _ = t ^ (2 * β) := by rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0'.le]; norm_num
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      ((hint2.const_mul β).sub (hint1.const_mul s)) htend
    have hval0 : Real.exp (-s * d) * (d ^ 2 - d ^ 2) ^ β = 0 := by
      rw [sub_self, Real.zero_rpow hβ0.ne', mul_zero]
    rw [hval0, sub_zero, integral_sub (hint2.const_mul β) (hint1.const_mul s),
      integral_const_mul, integral_const_mul] at hftc
    have heq_real : ∫ x in Set.Ioi d, 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x) =
        s / β * ∫ x in Set.Ioi d, Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β := by
      have h1 : β * ∫ x in Set.Ioi d, 2 * x * (x ^ 2 - d ^ 2) ^ (β - 1) * Real.exp (-s * x) =
          s * ∫ x in Set.Ioi d, Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β := by linarith
      rw [div_mul_eq_mul_div, eq_div_iff hβ0.ne']
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          have : 0 < x := lt_of_le_of_lt hd hx
          have : 0 ≤ x ^ 2 - d ^ 2 := by nlinarith [hx.out]
          positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint1
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
          have : 0 ≤ x ^ 2 - d ^ 2 := by nlinarith [hx.out]
          positivity),
      heq_real, ENNReal.ofReal_mul (by positivity)]
  -- Combine Steps 4b, 4c, 4d!
  rw [hsubst, hibp, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at htonelli
  have hmul_lhs : ENNReal.ofReal (β / Real.sqrt Real.pi) *
      (ENNReal.ofReal (Real.Gamma β * (2 : ℝ) ^ (2 * β)) *
        ∫⁻ T in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (T ^ (β - 1 / 2) * Real.exp (-(s ^ 2) * T - d ^ 2 / (4 * T)))) =
      ENNReal.ofReal (β / Real.sqrt Real.pi) *
      (ENNReal.ofReal (Real.sqrt Real.pi / s * (s / β)) *
        ∫⁻ x in Set.Ioi d, ENNReal.ofReal (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ β)) := by
    rw [htonelli]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hmul_lhs
  have hcancel : β / Real.sqrt Real.pi * (Real.sqrt Real.pi / s * (s / β)) = 1 := by
    field_simp [hβ0.ne', hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [hcancel, ENNReal.ofReal_one, one_mul] at hmul_lhs
  rw [← hmul_lhs]
  congr 2
  rw [Real.Gamma_add_one hβ0.ne']
  ring

/-! Section 5: Integration by Parts `k` Times on `H k r d` -/

private noncomputable def H (k r : ℕ) (d x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1),
    ((r.choose j : ℝ) *
      (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
      (∏ m ∈ Finset.range (r - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
      (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
      (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)))

private lemma H_zero (k : ℕ) {d x : ℝ} (hxd : d ≤ x) (hd : 0 ≤ d) :
    H k 0 d x = (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2) := by
  unfold H
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero, sub_zero,
    Nat.sub_zero]
  rw [← Real.mul_rpow (sub_nonneg.mpr hxd) (by linarith)]
  congr 1; ring

private lemma H_eq_formula {k : ℕ} {d x : ℝ} (hd : 0 ≤ d) (hxd : d ≤ x) :
    (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * H k k d x =
      hopVolumeFormula k d x := by
  unfold H hopVolumeFormula
  rw [if_neg (not_lt.mpr hxd)]
  have h2 : (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * (1 / 2 : ℝ) ^ k =
      Real.pi ^ k / ((3 * k + 1).factorial : ℝ) := by
    rw [mul_pow, one_div, inv_pow]; field_simp
  rw [← mul_assoc, h2, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : 0 ≤ x - d := sub_nonneg.mpr hxd
  have hadd : 0 ≤ x + d := by linarith
  have hsq : 0 ≤ x ^ 2 - d ^ 2 := by nlinarith
  have hpow1 : (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) =
      (x - d) ^ ((k : ℝ) / 2) * (x - d) ^ (k - j) := by
    have hsplit : (3 * k : ℝ) / 2 - (j : ℝ) = (k : ℝ) / 2 + ((k - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk]; ring
    rw [hsplit]
    rcases hsub.eq_or_lt with h0 | hpos
    · rw [← h0]
      by_cases hk0 : k = 0
      · subst hk0
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst hj0; simp
      · have h1 : (k : ℝ) / 2 + ((k - j : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (k : ℝ) / 2 ≠ 0 := by positivity
        rw [Real.zero_rpow h1, Real.zero_rpow h2, zero_mul]
    · rw [Real.rpow_add hpos, Real.rpow_natCast]
  have hpow2 : (x + d) ^ ((3 * k : ℝ) / 2 - ((k - j : ℕ) : ℝ)) =
      (x + d) ^ ((k : ℝ) / 2) * (x + d) ^ j := by
    have hsplit : (3 * k : ℝ) / 2 - ((k - j : ℕ) : ℝ) = (k : ℝ) / 2 + (j : ℝ) := by
      rw [Nat.cast_sub hjk]; ring
    rw [hsplit]
    rcases hadd.eq_or_lt with h0 | hpos
    · rw [← h0]
      by_cases hk0 : k = 0
      · subst hk0
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst hj0; simp
      · have h1 : (k : ℝ) / 2 + (j : ℝ) ≠ 0 := by positivity
        have h2 : (k : ℝ) / 2 ≠ 0 := by positivity
        rw [Real.zero_rpow h1, Real.zero_rpow h2, zero_mul]
    · rw [Real.rpow_add hpos, Real.rpow_natCast]
  have hsqrt : (Real.sqrt (x ^ 2 - d ^ 2)) ^ k =
      (x - d) ^ ((k : ℝ) / 2) * (x + d) ^ ((k : ℝ) / 2) := by
    rw [← Real.mul_rpow hsub hadd, show (x - d) * (x + d) = x ^ 2 - d ^ 2 by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul hsq]
    congr 1; ring
  rw [hpow1, hpow2, hsqrt]
  ring

private lemma hasDerivAt_H {k r : ℕ} {d x : ℝ} (hd : 0 ≤ d) (hxd : d < x) :
    HasDerivAt (H k r d) (H k (r + 1) d x) x := by
  have hsub : 0 < x - d := sub_pos.mpr hxd
  have hadd : 0 < x + d := by linarith
  unfold H
  -- Differentiate each summand
  let a (j : ℕ) : ℝ := ∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))
  let term (j : ℕ) (t : ℝ) : ℝ :=
    (r.choose j : ℝ) * a j * a (r - j) *
      (t - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
      (t + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ))
  let dterm1 (j : ℕ) : ℝ :=
    (r.choose j : ℝ) * a (j + 1) * a (r - j) *
      (x - d) ^ ((3 * k : ℝ) / 2 - ((j + 1 : ℕ) : ℝ)) *
      (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ))
  let dterm2 (j : ℕ) : ℝ :=
    (r.choose j : ℝ) * a j * a (r - j + 1) *
      (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
      (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j + 1 : ℕ) : ℝ))
  have hterm : ∀ j ∈ Finset.range (r + 1),
      HasDerivAt (term j) ((1 / 2 : ℝ) * (dterm1 j + dterm2 j)) x := by
    intro j _
    have h1 : HasDerivAt (fun t : ℝ => (t - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)))
        (((3 * k : ℝ) / 2 - (j : ℝ)) * (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ) - 1)) x := by
      have ha : HasDerivAt (fun t : ℝ => t - d) 1 x := (hasDerivAt_id x).sub_const d
      simpa using ha.rpow_const (p := (3 * k : ℝ) / 2 - (j : ℝ)) (Or.inl hsub.ne')
    have h2 : HasDerivAt (fun t : ℝ => (t + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)))
        (((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) * (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ) - 1)) x := by
      have ha : HasDerivAt (fun t : ℝ => t + d) 1 x := (hasDerivAt_id x).add_const d
      simpa using ha.rpow_const (p := (3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) (Or.inl hadd.ne')
    have hmul := (h1.mul h2).const_mul ((r.choose j : ℝ) * a j * a (r - j))
    have hfn : term j = fun t => ((r.choose j : ℝ) * a j * a (r - j)) *
        ((t - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) * (t + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ))) := by
      ext t; dsimp only [term]; ring
    have hd_eq : ((r.choose j : ℝ) * a j * a (r - j)) *
        ((((3 * k : ℝ) / 2 - (j : ℝ)) * (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ) - 1)) *
          (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) +
         (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
          (((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) * (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ) - 1))) =
        (1 / 2 : ℝ) * (dterm1 j + dterm2 j) := by
      dsimp only [dterm1, dterm2, a]
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have he1 : (3 * k : ℝ) / 2 - ((j + 1 : ℕ) : ℝ) = (3 * k : ℝ) / 2 - (j : ℝ) - 1 := by
        push_cast; ring
      have he2 : (3 * k : ℝ) / 2 - ((r - j + 1 : ℕ) : ℝ) = (3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ) - 1 := by
        push_cast; ring
      rw [he1, he2]
      ring
    rw [hfn, ← hd_eq]
    exact hmul
  have hsum := (HasDerivAt.sum hterm).const_mul ((1 / 2 : ℝ) ^ r)
  have hfn_sum : (fun t : ℝ => (1 / 2 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1),
      ((r.choose j : ℝ) *
        (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
        (∏ m ∈ Finset.range (r - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
        (t - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
        (t + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)))) =
      (fun t => (1 / 2 : ℝ) ^ r * (∑ j ∈ Finset.range (r + 1), term j) t) := by
    ext t; simp only [Finset.sum_apply]; rfl
  have hd_sum : (1 / 2 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1), (1 / 2 : ℝ) * (dterm1 j + dterm2 j) =
      (1 / 2 : ℝ) ^ (r + 1) * ∑ j ∈ Finset.range (r + 1 + 1),
        (((r + 1).choose j : ℝ) *
          (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (∏ m ∈ Finset.range (r + 1 - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
          (x + d) ^ ((3 * k : ℝ) / 2 - ((r + 1 - j : ℕ) : ℝ))) := by
    symm
    rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ, Finset.sum_add_distrib]
    congr 1
    let g (j : ℕ) : ℝ :=
      a j * a (r + 1 - j) *
        (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
        (x + d) ^ ((3 * k : ℝ) / 2 - ((r + 1 - j : ℕ) : ℝ))
    have hlhs : ∑ j ∈ Finset.range (r + 1 + 1),
        ((r + 1).choose j : ℝ) * g j =
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * g (j + 1)) +
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * g j) := by
      have hA : ∑ j ∈ Finset.range (r + 1 + 1), ((r + 1).choose j : ℝ) * g j =
          (∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : ℝ) * g (j + 1)) + g (r + 1) + g 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
      have hB : ∑ j ∈ Finset.range r, ((r + 1).choose (j + 1) : ℝ) * g (j + 1) =
          (∑ j ∈ Finset.range r, (r.choose j : ℝ) * g (j + 1)) +
          (∑ j ∈ Finset.range r, (r.choose (j + 1) : ℝ) * g (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      have hC : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * g (j + 1) =
          (∑ j ∈ Finset.range r, (r.choose j : ℝ) * g (j + 1)) + g (r + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul]
      have hD : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * g j =
          (∑ j ∈ Finset.range r, (r.choose (j + 1) : ℝ) * g (j + 1)) + g 0 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      linarith
    have hL : ∑ j ∈ Finset.range (r + 1 + 1),
        ((r + 1).choose j : ℝ) *
          (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (∏ m ∈ Finset.range (r + 1 - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
          (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
          (x + d) ^ ((3 * k : ℝ) / 2 - ((r + 1 - j : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (r + 1 + 1), ((r + 1).choose j : ℝ) * g j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [g, a]; ring
    rw [hL, hlhs]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [g, dterm1]
      have : r + 1 - (j + 1) = r - j := Nat.succ_sub_succ_eq_sub r j
      rw [this]; ring
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [g, dterm2]
      have : r + 1 - j = r - j + 1 := Nat.sub_add_comm hjr
      rw [this]; ring
  rw [hfn_sum, ← hd_sum]
  exact hsum

private lemma H_eval_d {k r : ℕ} (hr : r < k) (d : ℝ) : H k r d d = 0 := by
  unfold H
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero (fun j hj => ?_)
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (0 : ℝ) < (3 * k : ℝ) / 2 - (j : ℝ) := by
    have : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
    have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr
    linarith
  rw [sub_self, Real.zero_rpow hexp.ne']
  ring

private lemma continuousOn_H {k r : ℕ} (hr : r ≤ k) (d : ℝ) :
    ContinuousOn (H k r d) (Set.Ici d) := by
  unfold H
  refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum _ fun j hj => ?_)
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he1 : (0 : ℝ) ≤ (3 * k : ℝ) / 2 - (j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hjr hr)
    linarith
  have he2 : (0 : ℝ) ≤ (3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ) := by
    have : (r - j : ℕ) ≤ k := le_trans (Nat.sub_le r j) hr
    have : ((r - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
  · exact ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) (fun _ _ => Or.inr he1)
  · exact ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) (fun _ _ => Or.inr he2)

private lemma H_poly_bound {k r : ℕ} (hr : r ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ d, |H k r d x| ≤ C * (x + d + 1) ^ (3 * k) := by
  let a (j : ℕ) : ℝ := ∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))
  let C : ℝ := (1 / 2 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1), |(r.choose j : ℝ) * a j * a (r - j)|
  refine ⟨C, by dsimp [C]; positivity, fun x hx => ?_⟩
  unfold H
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ r)]
  dsimp only [C]
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he1 : (0 : ℝ) ≤ (3 * k : ℝ) / 2 - (j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hjr hr)
    linarith
  have he2 : (0 : ℝ) ≤ (3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ) := by
    have : (r - j : ℕ) ≤ k := le_trans (Nat.sub_le r j) hr
    have : ((r - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hsub_nn : 0 ≤ x - d := sub_nonneg.mpr hx
  have hadd_nn : 0 ≤ x + d := by linarith
  have hbase : 1 ≤ x + d + 1 := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hsub_nn _),
    abs_of_nonneg (Real.rpow_nonneg hadd_nn _)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) ≤ (x + d + 1) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) :=
    Real.rpow_le_rpow hsub_nn (by linarith) he1
  have h2 : (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) ≤
      (x + d + 1) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) :=
    Real.rpow_le_rpow hadd_nn (by linarith) he2
  calc (x - d) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) * (x + d) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ))
      ≤ (x + d + 1) ^ ((3 * k : ℝ) / 2 - (j : ℝ)) *
        (x + d + 1) ^ ((3 * k : ℝ) / 2 - ((r - j : ℕ) : ℝ)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hadd_nn _) (Real.rpow_nonneg (by linarith) _)
    _ = (x + d + 1) ^ ((3 * k : ℝ) - (r : ℝ)) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        rw [Nat.cast_sub hjr]; ring
    _ ≤ (x + d + 1) ^ ((3 * k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase (by linarith [Nat.cast_nonneg (α := ℝ) r])
    _ = (x + d + 1) ^ (3 * k) := by
        rw [← Real.rpow_natCast]; push_cast; rfl

private lemma integrableOn_exp_mul_H {k r : ℕ} (hr : r ≤ k) {d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x) * H k r d x) (Set.Ioi d) := by
  obtain ⟨C, hC, hbd⟩ := H_poly_bound hr hd
  have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * x)) (Set.Ioi d) :=
    exp_neg_integrableOn_Ioi d (by positivity)
  have hlo : (fun x : ℝ => (x + d + 1) ^ (3 * k)) =o[atTop] (fun x : ℝ => Real.exp ((s / 2) * x)) := by
    have h1 := isLittleO_pow_exp_pos_mul_atTop (3 * k) (show 0 < s / 2 by positivity)
    have hshift : Tendsto (fun x : ℝ => x + d + 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds |>.atTop_add tendsto_const_nhds
    have h2 := h1.comp_tendsto hshift
    refine h2.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound (Real.exp (s / 2 * (d + 1))) (Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
  set M := max R d + 1
  have hMd : d < M := by dsimp [M]; linarith [le_max_right R d]
  have hI1 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * H k r d x) (Set.Ioo d M) :=
    ((Continuous.continuousOn (by fun_prop)).mul ((continuousOn_H hr d).mono Set.Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hI2 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * H k r d x) (Set.Ici M) := by
    refine (IntegrableOn.mono_set (hdom.const_mul C) (Set.Ici_subset_Ioi.mpr hMd)).mono' ?_ ?_
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_H hr d).mono (Set.Ici_subset_Ici.mpr hMd.le))).aestronglyMeasurable measurableSet_Ici
    · refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
      have hxM : M ≤ x := hx
      have hxR : R ≤ x := by
        have : R ≤ M := by dsimp [M]; linarith [le_max_left R d]
        linarith
      have hxd : d ≤ x := le_trans hMd.le hx
      have hb := hR x hxR
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _),
        abs_of_pos (Real.exp_pos _), one_mul] at hb
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-s * x) * |H k r d x|
          ≤ Real.exp (-s * x) * (C * (x + d + 1) ^ (3 * k)) :=
            mul_le_mul_of_nonneg_left (hbd x hxd) (Real.exp_pos _).le
        _ ≤ Real.exp (-s * x) * (C * Real.exp (s / 2 * x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC) (Real.exp_pos _).le
        _ = C * Real.exp (-(s / 2) * x) := by rw [← mul_assoc, mul_comm _ C, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hunion : Set.Ioi d = Set.Ioo d M ∪ Set.Ici M := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      by_cases h : x < M
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (not_lt.mp h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_lt_of_le hMd hx
  rw [hunion]
  exact hI1.union hI2

private lemma integral_laplace_H_eq {k : ℕ} (r : ℕ) (hr : r ≤ k) {d s : ℝ} (hd : 0 ≤ d) (hs : 0 < s) :
    ∫ x in Set.Ioi d, Real.exp (-s * x) * H k r d x =
      s ^ r * ∫ x in Set.Ioi d, Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2) := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [H_zero k hx.le hd]
  | succ r ih =>
    have hr_lt : r < k := hr
    have hint_r := integrableOn_exp_mul_H hr_lt.le hd hs
    have hint_r1 := integrableOn_exp_mul_H hr hd hs
    have hderiv : ∀ x ∈ Set.Ioi d,
        HasDerivAt (fun t : ℝ => Real.exp (-s * t) * H k r d t)
          (Real.exp (-s * x) * H k (r + 1) d x - s * (Real.exp (-s * x) * H k r d x)) x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * x) * (-s)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-s)).exp
      have h2 := hasDerivAt_H (k := k) (r := r) hd hx
      have hval : Real.exp (-s * x) * (-s) * H k r d x + Real.exp (-s * x) * H k (r + 1) d x =
          Real.exp (-s * x) * H k (r + 1) d x - s * (Real.exp (-s * x) * H k r d x) := by ring
      rw [← hval]
      exact h1.mul h2
    have hcont : ContinuousWithinAt (fun t : ℝ => Real.exp (-s * t) * H k r d t) (Set.Ici d) d :=
      ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_H hr_lt.le d)) d Set.self_mem_Ici
    have htend : Tendsto (fun t : ℝ => Real.exp (-s * t) * H k r d t) atTop (𝓝 0) := by
      obtain ⟨C, hC, hbd⟩ := H_poly_bound hr_lt.le hd
      have hlo : (fun x : ℝ => (x + d + 1) ^ (3 * k)) =o[atTop] (fun x : ℝ => Real.exp (s * x)) := by
        have h1 := isLittleO_pow_exp_pos_mul_atTop (3 * k) hs
        have hshift : Tendsto (fun x : ℝ => x + d + 1) atTop atTop :=
          tendsto_id.atTop_add tendsto_const_nhds |>.atTop_add tendsto_const_nhds
        refine (h1.comp_tendsto hshift).trans_isBigO ?_
        refine Asymptotics.IsBigO.of_bound (Real.exp (s * (d + 1))) (Eventually.of_forall fun x => ?_)
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
          ← Real.exp_add]
        exact le_of_eq (by congr 1; ring)
      have ht0 : Tendsto (fun t : ℝ => C * ((t + d + 1) ^ (3 * k) / Real.exp (s * t))) atTop (𝓝 0) := by
        simpa using hlo.tendsto_div_nhds_zero.const_mul C
      refine squeeze_zero_norm' ?_ ht0
      filter_upwards [Filter.eventually_ge_atTop d] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, Real.exp_neg]
      calc (Real.exp (s * t))⁻¹ * |H k r d t|
          ≤ (Real.exp (s * t))⁻¹ * (C * (t + d + 1) ^ (3 * k)) :=
            mul_le_mul_of_nonneg_left (hbd t ht) (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = C * ((t + d + 1) ^ (3 * k) / Real.exp (s * t)) := by ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
      (hint_r1.sub (hint_r.const_mul s)) htend
    rw [H_eval_d hr_lt d, mul_zero, sub_zero,
      integral_sub hint_r1 (hint_r.const_mul s), integral_const_mul] at hftc
    have heq : ∫ x in Set.Ioi d, Real.exp (-s * x) * H k (r + 1) d x =
        s * ∫ x in Set.Ioi d, Real.exp (-s * x) * H k r d x := by linarith
    rw [heq, ih hr_lt.le, pow_succ]
    ring

/-! Section 6: Polynomial Bound, Right-Continuity, and Laplace Inversion -/

private lemma hopVolumeFormula_nonneg (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (L : ℝ) :
    0 ≤ hopVolumeFormula k d L := by
  unfold hopVolumeFormula
  split_ifs with h
  · exact le_rfl
  · have hL : d ≤ L := not_lt.mp h
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hp1 : 0 ≤ ∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ)) := by
      refine Finset.prod_nonneg fun m hm => ?_
      have : m < k := lt_of_lt_of_le (Finset.mem_range.mp hm) hjk
      have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast this.le
      linarith
    have hp2 : 0 ≤ ∏ m ∈ Finset.range (k - j), ((3 * k : ℝ) - 2 * (m : ℝ)) := by
      refine Finset.prod_nonneg fun m hm => ?_
      have : m < k := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.sub_le k j)
      have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast this.le
      linarith
    have hsub : 0 ≤ L - d := sub_nonneg.mpr hL
    have hadd : 0 ≤ L + d := by linarith
    positivity

private lemma hopVolume_le_box (k : ℕ) (p q : Plane) {L : ℝ} (hL : 0 ≤ L) :
    hopVolume k p q L ≤ ENNReal.ofReal ((4 * L ^ 2) ^ k) := by
  have hvisit : ∀ (xs : Fin k → Plane) (i : Fin k), dist p (xs i) ≤ pathLength k p q xs := by
    intro xs
    induction k generalizing p with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [pathLength]
        linarith [pathLength_nonneg k (xs 0) q (fun j => xs j.succ)]
      | succ i =>
        rw [pathLength]
        have h1 := ih (xs 0) (fun j => xs j.succ) i
        linarith [dist_triangle p (xs 0) (xs i.succ)]
  let B : Set Plane := {y : Plane | y 0 ∈ Set.Icc (p 0 - L) (p 0 + L) ∧ y 1 ∈ Set.Icc (p 1 - L) (p 1 + L)}
  have hsub : {xs : Fin k → Plane | pathLength k p q xs ≤ L} ⊆ Set.univ.pi (fun _ : Fin k => B) := by
    intro xs hxs i _
    have hd : dist p (xs i) ≤ L := le_trans (hvisit xs i) hxs
    have hcoord : ∀ j : Fin 2, |xs i j - p j| ≤ L := by
      intro j
      have h1 : |xs i j - p j| = ‖(xs i - p) j‖ := by simp [Real.norm_eq_abs]
      have h2 : ‖(xs i - p) j‖ ≤ ‖xs i - p‖ := PiLp.norm_apply_le (xs i - p) j
      rw [← dist_eq_norm, dist_comm] at h2
      linarith
    have h0 := abs_le.mp (hcoord 0)
    have h1 := abs_le.mp (hcoord 1)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvolB : volume B = ENNReal.ofReal (4 * L ^ 2) := by
    let e : Plane ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasurePreserving e volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))
    have hpre : B = e ⁻¹' (Set.Icc (p 0 - L) (p 0 + L) ×ˢ Set.Icc (p 1 - L) (p 1 + L)) := rfl
    rw [hpre, he.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  calc hopVolume k p q L
      ≤ volume (Set.univ.pi (fun _ : Fin k => B)) := measure_mono hsub
    _ = ENNReal.ofReal (4 * L ^ 2) ^ k := by rw [volume_pi_pi]; simp [hvolB]
    _ = ENNReal.ofReal ((4 * L ^ 2) ^ k) := (ENNReal.ofReal_pow (by positivity) k).symm

private lemma hopVolume_ne_top (k : ℕ) (p q : Plane) (L : ℝ) : hopVolume k p q L ≠ ⊤ := by
  have h1 : hopVolume k p q L ≤ hopVolume k p q (max L 0) :=
    measure_mono (fun xs hxs => le_trans hxs (le_max_left L 0))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h1.trans (hopVolume_le_box k p q (le_max_right L 0)))

private lemma hopVolume_mono (k : ℕ) (p q : Plane) : Monotone (hopVolume k p q) :=
  fun _ _ hab => measure_mono (fun _ h => le_trans h hab)

private lemma hopVolume_toReal_mono (k : ℕ) (p q : Plane) :
    Monotone (fun L => (hopVolume k p q L).toReal) :=
  fun _ _ hab => ENNReal.toReal_mono (hopVolume_ne_top k p q _) (hopVolume_mono k p q hab)

private lemma hopVolume_toReal_rightContinuous (k : ℕ) (p q : Plane) (L : ℝ) :
    ContinuousWithinAt (fun x => (hopVolume k p q x).toReal) (Set.Ici L) L := by
  have hseq : Tendsto (fun n : ℕ => hopVolume k p q (L + 1 / ((n : ℝ) + 1))) atTop (𝓝 (hopVolume k p q L)) := by
    let S (n : ℕ) : Set (Fin k → Plane) := {xs | pathLength k p q xs ≤ L + 1 / ((n : ℝ) + 1)}
    have hmeas : ∀ n, NullMeasurableSet (S n) volume := fun n =>
      (measurableSet_le (measurable_pathLength k p q) measurable_const).nullMeasurableSet
    have hanti : Antitone S := by
      intro m n hmn xs hxs
      have hxs' : pathLength k p q xs ≤ L + 1 / ((n : ℝ) + 1) := hxs
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      show pathLength k p q xs ≤ L + 1 / ((m : ℝ) + 1)
      linarith
    have hfin : ∃ n, volume (S n) ≠ ⊤ := ⟨0, hopVolume_ne_top k p q _⟩
    have hinter : (⋂ n, S n) = {xs | pathLength k p q xs ≤ L} := by
      ext xs
      simp only [Set.mem_iInter, Set.mem_setOf_eq, S]
      constructor
      · intro h
        by_contra hgt
        push_neg at hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        linarith [h n]
      · intro h n
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have ht := tendsto_measure_iInter_atTop hmeas hanti hfin
    rwa [hinter] at ht
  have hseq_real : Tendsto (fun n : ℕ => (hopVolume k p q (L + 1 / ((n : ℝ) + 1))).toReal)
      atTop (𝓝 (hopVolume k p q L).toReal) :=
    (ENNReal.continuousAt_toReal (hopVolume_ne_top k p q L)).tendsto.comp hseq
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq_real) ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx hdist => ?_⟩
  have hxL : L ≤ x := hx
  have hx_lt : x < L + 1 / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxL)] at hdist
    linarith
  have hle1 : (hopVolume k p q L).toReal ≤ (hopVolume k p q x).toReal :=
    hopVolume_toReal_mono k p q hxL
  have hle2 : (hopVolume k p q x).toReal ≤ (hopVolume k p q (L + 1 / ((N : ℝ) + 1))).toReal :=
    hopVolume_toReal_mono k p q hx_lt.le
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hopVolume_toReal_mono k p q (by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity])))] at hN0
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

private lemma continuous_hopVolumeFormula {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 ≤ d) :
    Continuous (hopVolumeFormula k d) := by
  have hpiece : ∀ x, hopVolumeFormula k d x =
      if x ≤ d then 0 else
        Real.pi ^ k / ((3 * k + 1).factorial : ℝ) * (Real.sqrt (x ^ 2 - d ^ 2)) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) *
              (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
              (∏ m ∈ Finset.range (k - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
              (x - d) ^ (k - j) * (x + d) ^ j) := by
    intro x
    unfold hopVolumeFormula
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.le h2
    · have hx : x = d := le_antisymm h2 (not_lt.mp h1)
      subst hx
      simp [zero_pow hk.ne']
    · rfl
  have hfun : hopVolumeFormula k d = fun x =>
      if x ≤ d then 0 else
        Real.pi ^ k / ((3 * k + 1).factorial : ℝ) * (Real.sqrt (x ^ 2 - d ^ 2)) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) *
              (∏ m ∈ Finset.range j, ((3 * k : ℝ) - 2 * (m : ℝ))) *
              (∏ m ∈ Finset.range (k - j), ((3 * k : ℝ) - 2 * (m : ℝ))) *
              (x - d) ^ (k - j) * (x + d) ^ j) := funext hpiece
  rw [hfun]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun x hx => ?_)
  · refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
    · exact (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const)).pow k
    · exact continuous_finset_sum _ fun j _ => by fun_prop
  · subst hx; simp [zero_pow hk.ne']

private lemma laplace_hopVolume_eq_laplace_formula {k : ℕ} (hk : 0 < k) (p q : Plane) {s : ℝ} (hs : 0 < s) :
    ∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * (hopVolume k p q L).toReal =
      ∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * hopVolumeFormula k (dist p q) L := by
  set d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  have hβ : (1 : ℝ) ≤ (3 * k : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  -- Compare the two lintegrals
  have hlint1 := lintegral_laplace_hopVolume k hs p q
  have hlint2 := lintegral_laplace_sq_sub_rpow (β := (3 * k : ℝ) / 2) hβ hd hs
  -- Simplify (3k/2) - 1/2 = (3k-1)/2
  have hexp_eq : (3 * k : ℝ) / 2 - 1 / 2 = (3 * (k : ℝ) - 1) / 2 := by ring
  rw [hexp_eq] at hlint2
  -- Legendre duplication formula
  have hleg := Real.Gamma_mul_Gamma_add_half ((3 * k : ℝ) / 2 + 1)
  have h2s : 2 * ((3 * k : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hhalf : (3 * k : ℝ) / 2 + 1 + 1 / 2 = 3 * (k + 1 : ℝ) / 2 := by ring
  rw [h2s, Real.Gamma_nat_eq_factorial, hhalf] at hleg
  have hG1_pos : 0 < Real.Gamma ((3 * k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG2_pos : 0 < Real.Gamma (3 * (k + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : (0 : ℝ) < ((3 * k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hC1_eq : (2 * Real.pi) ^ (k + 1) * s ^ k / (4 * Real.pi * Real.Gamma (3 * (k + 1 : ℝ) / 2)) =
      ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k) *
        (Real.Gamma ((3 * k : ℝ) / 2 + 1) / Real.sqrt Real.pi * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2))) := by
    have hpow2 : (2 : ℝ) ^ (1 - (((3 * k + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2)) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : 1 - (((3 * k + 1 : ℕ) : ℝ) + 1) + 2 * ((3 * k : ℝ) / 2) = -1 := by push_cast; ring
      rw [this, Real.rpow_neg_one, one_div]
    have hleg' : Real.Gamma ((3 * k : ℝ) / 2 + 1) * Real.Gamma (3 * (k + 1 : ℝ) / 2) *
        (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2)) =
        ((3 * k + 1).factorial : ℝ) * (1 / 2) * Real.sqrt Real.pi := by
      calc Real.Gamma ((3 * k : ℝ) / 2 + 1) * Real.Gamma (3 * (k + 1 : ℝ) / 2) *
            (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2))
          = ((3 * k + 1).factorial : ℝ) * (2 : ℝ) ^ (1 - (((3 * k + 1 : ℕ) : ℝ) + 1)) *
              Real.sqrt Real.pi * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2)) := by rw [hleg]
        _ = ((3 * k + 1).factorial : ℝ) *
              ((2 : ℝ) ^ (1 - (((3 * k + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2))) *
              Real.sqrt Real.pi := by ring
        _ = ((3 * k + 1).factorial : ℝ) * (1 / 2) * Real.sqrt Real.pi := by rw [hpow2]
    have hG1_eq : Real.Gamma ((3 * k : ℝ) / 2 + 1) * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2)) =
        ((3 * k + 1).factorial : ℝ) * (1 / 2) * Real.sqrt Real.pi / Real.Gamma (3 * (k + 1 : ℝ) / 2) := by
      rw [eq_div_iff hG2_pos.ne']
      linarith [hleg']
    calc (2 * Real.pi) ^ (k + 1) * s ^ k / (4 * Real.pi * Real.Gamma (3 * (k + 1 : ℝ) / 2))
        = (2 * Real.pi) ^ k * (2 * Real.pi) * s ^ k / (4 * Real.pi * Real.Gamma (3 * (k + 1 : ℝ) / 2)) := by
          rw [pow_succ]
      _ = ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k) *
          ((((3 * k + 1).factorial : ℝ) * (1 / 2) * Real.sqrt Real.pi / Real.Gamma (3 * (k + 1 : ℝ) / 2)) /
            Real.sqrt Real.pi) := by
          field_simp [Real.pi_pos.ne', hG2_pos.ne', hfac_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
          ring
      _ = ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k) *
          (Real.Gamma ((3 * k : ℝ) / 2 + 1) / Real.sqrt Real.pi * (2 : ℝ) ^ (2 * ((3 * k : ℝ) / 2))) := by
          rw [← hG1_eq]; ring
  have hlint_eq :
      ∫⁻ L in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * L)) * hopVolume k p q L =
      ENNReal.ofReal ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k) *
        ∫⁻ x in Set.Ioi d, ENNReal.ofReal (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2)) := by
    rw [hlint1, hC1_eq, ENNReal.ofReal_mul (by positivity), mul_assoc, ← hlint2]
  -- Convert RHS lintegral to Bochner integral of H k k d, hence hopVolumeFormula
  have hint_H0 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2)) (Set.Ioi d) := by
    have h := integrableOn_exp_mul_H (k := k) (r := 0) (Nat.zero_le k) hd hs
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [H_zero k hx.le hd]
  have hint_Hk := integrableOn_exp_mul_H (k := k) (r := k) le_rfl hd hs
  have hR_int :
      ENNReal.ofReal ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k) *
        ∫⁻ x in Set.Ioi d, ENNReal.ofReal (Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2)) =
      ENNReal.ofReal (∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * hopVolumeFormula k d L) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_H0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith [hx.out]) _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hibp := integral_laplace_H_eq (k := k) k le_rfl hd hs
    have h1 : (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * s ^ k *
        ∫ x in Set.Ioi d, Real.exp (-s * x) * (x ^ 2 - d ^ 2) ^ ((3 * k : ℝ) / 2) =
        ∫ x in Set.Ioi d, Real.exp (-s * x) * hopVolumeFormula k d x := by
      rw [mul_assoc, ← hibp, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [← H_eq_formula hd hx.le]; ring
    rw [h1]
    have hsplit : Set.Ioi (0 : ℝ) = (Set.Ioi 0 ∩ Set.Iic d) ∪ Set.Ioi d := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic]
      constructor
      · intro hx
        by_cases h : x ≤ d
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (not_le.mp h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_le_of_lt hd hx
    have hint_F_Ioid : IntegrableOn (fun L : ℝ => Real.exp (-s * L) * hopVolumeFormula k d L) (Set.Ioi d) := by
      refine IntegrableOn.congr_fun (hint_Hk.const_mul ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ)))
        (fun x hx => ?_) measurableSet_Ioi
      rw [← H_eq_formula hd hx.le]; ring
    have hint_F_low : IntegrableOn (fun L : ℝ => Real.exp (-s * L) * hopVolumeFormula k d L) (Set.Ioi 0 ∩ Set.Iic d) :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (continuous_hopVolumeFormula hk hd).continuousOn).integrableOn_Icc.mono_set
        (fun x ⟨h1, h2⟩ => ⟨h1.le, h2⟩)
    have hlow_zero : ∫ L in Set.Ioi 0 ∩ Set.Iic d, Real.exp (-s * L) * hopVolumeFormula k d L = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun L hL => ?_)
      have hle : L ≤ d := hL.2
      rcases hle.eq_or_lt with rfl | hlt
      · unfold hopVolumeFormula
        rw [if_neg (lt_irrefl _)]
        simp [zero_pow hk.ne']
      · unfold hopVolumeFormula
        rw [if_pos hlt, mul_zero]
    have hU := setIntegral_union (μ := volume) (s := Set.Ioi 0 ∩ Set.Iic d) (t := Set.Ioi d)
      (f := fun L : ℝ => Real.exp (-s * L) * hopVolumeFormula k d L)
      (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (Set.mem_Iic.mp h1.2) (Set.mem_Ioi.mp h2))
      measurableSet_Ioi hint_F_low hint_F_Ioid
    rw [← hsplit, hlow_zero, zero_add] at hU
    exact hU.symm
  -- Convert LHS lintegral to Bochner integral of hopVolume.toReal
  have hint_V : IntegrableOn (fun L : ℝ => Real.exp (-s * L) * (hopVolume k p q L).toReal) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun L : ℝ => Real.exp (-(s / 2) * L)) (Set.Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 (by positivity)
    have hlo : (fun L : ℝ => L ^ (2 * k)) =o[atTop] (fun L : ℝ => Real.exp ((s / 2) * L)) :=
      isLittleO_pow_exp_pos_mul_atTop (2 * k) (by positivity)
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
    set M := max R 1
    have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right R 1)
    have hmeas_V : Measurable (fun L : ℝ => (hopVolume k p q L).toReal) :=
      (hopVolume_toReal_mono k p q).measurable
    have hI1 : IntegrableOn (fun L : ℝ => Real.exp (-s * L) * (hopVolume k p q L).toReal) (Set.Ioo 0 M) := by
      refine (integrableOn_const (C := (4 * M ^ 2) ^ k) (hs := measure_Ioo_lt_top.ne)).mono' ?_ ?_
      · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hmeas_V).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioo (fun L hL => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
        have hexp1 : Real.exp (-s * L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hL.1])
        have hvol : (hopVolume k p q L).toReal ≤ (4 * M ^ 2) ^ k := by
          have h1 := hopVolume_le_box k p q hL.1.le
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rw [ENNReal.toReal_ofReal (by positivity)] at h2
          exact h2.trans (pow_le_pow_left₀ (by positivity) (by nlinarith [hL.1, hL.2]) k)
        calc Real.exp (-s * L) * (hopVolume k p q L).toReal
            ≤ 1 * (4 * M ^ 2) ^ k := mul_le_mul hexp1 hvol ENNReal.toReal_nonneg zero_le_one
          _ = (4 * M ^ 2) ^ k := one_mul _
    have hI2 : IntegrableOn (fun L : ℝ => Real.exp (-s * L) * (hopVolume k p q L).toReal) (Set.Ici M) := by
      refine (IntegrableOn.mono_set (hdom.const_mul ((4 : ℝ) ^ k)) (Set.Ici_subset_Ioi.mpr hM0)).mono' ?_ ?_
      · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hmeas_V).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ici (fun L hL => ?_)
        have hL0 : 0 < L := lt_of_lt_of_le hM0 hL
        have hLR : R ≤ L := le_trans (le_max_left R 1) hL
        have hvol : (hopVolume k p q L).toReal ≤ (4 : ℝ) ^ k * L ^ (2 * k) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hopVolume_le_box k p q hL0.le)
          rw [ENNReal.toReal_ofReal (by positivity), mul_pow, ← pow_mul] at h1
          exact h1
        have hb := hR L hLR
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0.le _),
          abs_of_pos (Real.exp_pos _), one_mul] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
        calc Real.exp (-s * L) * (hopVolume k p q L).toReal
            ≤ Real.exp (-s * L) * ((4 : ℝ) ^ k * Real.exp (s / 2 * L)) :=
              mul_le_mul_of_nonneg_left (hvol.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (Real.exp_pos _).le
          _ = (4 : ℝ) ^ k * Real.exp (-(s / 2) * L) := by
              rw [← mul_assoc, mul_comm _ ((4 : ℝ) ^ k), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 M ∪ Set.Ici M := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hx
        by_cases h : x < M
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr (not_lt.mp h)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_lt_of_le hM0 hx
    rw [hunion]
    exact hI1.union hI2
  have hL_int :
      ENNReal.ofReal (∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * (hopVolume k p q L).toReal) =
      ∫⁻ L in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * L)) * hopVolume k p q L := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_V
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ =>
        mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun L _ => ?_)
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hopVolume_ne_top k p q L)]
  have hofReal :
      ENNReal.ofReal (∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * (hopVolume k p q L).toReal) =
      ENNReal.ofReal (∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * hopVolumeFormula k d L) := by
    rw [hL_int, hlint_eq, hR_int]
  have hnn1 : 0 ≤ ∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * (hopVolume k p q L).toReal :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hnn2 : 0 ≤ ∫ L in Set.Ioi (0 : ℝ), Real.exp (-s * L) * hopVolumeFormula k d L :=
    setIntegral_nonneg measurableSet_Ioi fun L _ => mul_nonneg (Real.exp_pos _).le (hopVolumeFormula_nonneg k hd L)
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hofReal

/-! Section 7: Elementary Weierstrass Laplace Inversion -/

private lemma eq_of_laplace_eq {f g : ℝ → ℝ}
    (hf_rc : ∀ x ≥ 0, ContinuousWithinAt f (Set.Ici x) x)
    (hg_rc : ∀ x ≥ 0, ContinuousWithinAt g (Set.Ici x) x)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hbd : ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x ≥ 0, |f x - g x| ≤ C * (x + 1) ^ N)
    (hf_int : ∀ s : ℝ, 0 < s → IntegrableOn (fun x : ℝ => Real.exp (-s * x) * f x) (Set.Ioi 0))
    (hg_int : ∀ s : ℝ, 0 < s → IntegrableOn (fun x : ℝ => Real.exp (-s * x) * g x) (Set.Ioi 0))
    (hlap : ∀ s : ℝ, 0 < s →
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * f x =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x) * g x) :
    ∀ x ≥ 0, f x = g x := by
  obtain ⟨C, N, hC, hbd⟩ := hbd
  let h : ℝ → ℝ := fun x => f x - g x
  let φ : ℝ → ℝ := fun u => if u ≤ 0 then 0 else u * h (-Real.log u)
  -- First show φ is bounded on (0, 1)
  have hφ_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, |φ u| ≤ B := by
    have hlo : (fun x : ℝ => (x + 1) ^ N) =o[atTop] (fun x : ℝ => Real.exp x) := by
      have h1 := Real.isLittleO_pow_exp_atTop (n := N)
      have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      refine (h1.comp_tendsto hshift).trans_isBigO ?_
      refine Asymptotics.IsBigO.of_bound (Real.exp 1) (Eventually.of_forall fun x => ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        ← Real.exp_add, add_comm]
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
    set M := max R 0
    refine ⟨C * max ((M + 1) ^ N) 1, by positivity, fun u hu => ?_⟩
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hx0 : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le)
    have hφu : φ u = u * h (-Real.log u) := by dsimp [φ]; rw [if_neg (not_le.mpr hu0)]
    rw [hφu, abs_mul, abs_of_pos hu0]
    by_cases hM : -Real.log u ≤ M
    · calc u * |h (-Real.log u)|
          ≤ 1 * (C * (-Real.log u + 1) ^ N) :=
            mul_le_mul hu1.le (hbd _ hx0) (abs_nonneg _) zero_le_one
        _ ≤ C * (M + 1) ^ N := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) N) hC
        _ ≤ C * max ((M + 1) ^ N) 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hC
    · have hRle : R ≤ -Real.log u := le_trans (le_max_left R 0) (le_of_not_ge hM)
      have hb := hR (-Real.log u) hRle
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _),
        abs_of_pos (Real.exp_pos _), one_mul] at hb
      have hexp : Real.exp (-Real.log u) = u⁻¹ := by rw [Real.exp_neg, Real.exp_log hu0]
      rw [hexp] at hb
      calc u * |h (-Real.log u)|
          ≤ u * (C * u⁻¹) := mul_le_mul_of_nonneg_left ((hbd _ hx0).trans (mul_le_mul_of_nonneg_left hb hC)) hu0.le
        _ = C * 1 := by field_simp [hu0.ne']
        _ ≤ C * max ((M + 1) ^ N) 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hC
  obtain ⟨B, hB, hφB⟩ := hφ_bd
  have hφ_meas : Measurable φ := by
    dsimp only [φ, h]
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    exact measurable_id.mul ((hf_meas.sub hg_meas).comp (Real.measurable_log.neg))
  have hφ_int : IntegrableOn φ (Set.Ioo 0 1) := by
    refine (integrableOn_const (C := B) (hs := measure_Ioo_lt_top.ne)).mono' hφ_meas.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      rw [Real.norm_eq_abs]; exact hφB u hu
  -- Every moment ∫_{0}^1 u^n φ(u) du = 0
  have hmoment : ∀ n : ℕ, ∫ u in Set.Ioo (0 : ℝ) 1, u ^ n * φ u = 0 := by
    intro n
    have himg : (fun x : ℝ => Real.exp (-x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
      · rintro ⟨hu0, hu1⟩
        exact ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), by rw [neg_neg, Real.exp_log hu0]⟩
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) (Set.Ioi 0) x := by
      intro x _
      simpa using ((hasDerivAt_id x).neg.exp).hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) :=
      fun x _ y _ hxy => neg_inj.mp (Real.exp_injective hxy)
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u => u ^ n * φ u)
    rw [himg] at hchg
    rw [hchg]
    have hrew : ∫ x in Set.Ioi (0 : ℝ), |-Real.exp (-x)| • (Real.exp (-x) ^ n * φ (Real.exp (-x))) =
        ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-((n : ℝ) + 2) * x) * f x - Real.exp (-((n : ℝ) + 2) * x) * g x) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      have hpos : 0 < Real.exp (-x) := Real.exp_pos _
      rw [smul_eq_mul, abs_neg, abs_of_pos hpos]
      have hφx : φ (Real.exp (-x)) = Real.exp (-x) * (f x - g x) := by
        dsimp [φ, h]
        rw [if_neg (not_le.mpr hpos), Real.log_exp, neg_neg]
      rw [hφx, ← Real.exp_nat_mul]
      have hexp : Real.exp (-x) * Real.exp (↑n * -x) * Real.exp (-x) = Real.exp (-((n : ℝ) + 2) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-x) * (Real.exp (↑n * -x) * (Real.exp (-x) * (f x - g x)))
          = (Real.exp (-x) * Real.exp (↑n * -x) * Real.exp (-x)) * (f x - g x) := by ring
        _ = Real.exp (-((n : ℝ) + 2) * x) * f x - Real.exp (-((n : ℝ) + 2) * x) * g x := by
            rw [hexp]; ring
    rw [hrew]
    have hs : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [integral_sub (hf_int _ hs) (hg_int _ hs), hlap _ hs, sub_self]
  -- Every polynomial P has ∫_{0}^1 P(u) φ(u) du = 0
  have hpoly : ∀ P : Polynomial ℝ, ∫ u in Set.Ioo (0 : ℝ) 1, Polynomial.eval u P * φ u = 0 := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro p q hp hq
      have hint_poly : ∀ R : Polynomial ℝ, IntegrableOn (fun u => Polynomial.eval u R * φ u) (Set.Ioo 0 1) := by
        intro R
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn R.continuous.continuousOn
        refine (integrableOn_const (C := M * B) (hs := measure_Ioo_lt_top.ne)).mono'
          ((R.continuous.measurable.mul hφ_meas).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |Polynomial.eval u R| ≤ M := by
          simpa [Real.norm_eq_abs] using hM u (Set.Ioo_subset_Icc_self hu)
        exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      have hcongr : ∀ u, Polynomial.eval u (p + q) * φ u =
          Polynomial.eval u p * φ u + Polynomial.eval u q * φ u := by
        intro u; simp [add_mul]
      simp_rw [hcongr]
      rw [integral_add (hint_poly p) (hint_poly q), hp, hq, add_zero]
    · intro n a
      have hcongr : ∀ u, Polynomial.eval u (Polynomial.monomial n a) * φ u = a * (u ^ n * φ u) := by
        intro u; simp [Polynomial.eval_monomial]; ring
      simp_rw [hcongr]
      rw [integral_const_mul, hmoment n, mul_zero]
  -- Every continuous function ψ on [0, 1] has ∫_{0}^1 ψ(u) φ(u) du = 0
  have hcont_zero : ∀ ψ : ℝ → ℝ, Continuous ψ → ∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u = 0 := by
    intro ψ hψ
    by_contra hne
    have hpos_val : 0 < |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| := abs_pos.mpr hne
    set ε := |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| / (2 * (B + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ hψ.continuousOn ε hε
    have hint_diff : IntegrableOn (fun u => (ψ u - Polynomial.eval u P) * φ u) (Set.Ioo 0 1) := by
      refine (integrableOn_const (C := ε * B) (hs := measure_Ioo_lt_top.ne)).mono'
        (((hψ.measurable.sub P.continuous.measurable).mul hφ_meas).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ψ u - Polynomial.eval u P| ≤ ε := by
        rw [abs_sub_comm]; exact (hP u (Set.Ioo_subset_Icc_self hu)).le
      exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) hε.le
    have hint_ψ : IntegrableOn (fun u => ψ u * φ u) (Set.Ioo 0 1) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ.continuousOn
      refine (integrableOn_const (C := M * B) (hs := measure_Ioo_lt_top.ne)).mono'
        ((hψ.measurable.mul hφ_meas).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ψ u| ≤ M := by simpa [Real.norm_eq_abs] using hM u (Set.Ioo_subset_Icc_self hu)
      exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    have hint_P : IntegrableOn (fun u => Polynomial.eval u P * φ u) (Set.Ioo 0 1) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn P.continuous.continuousOn
      refine (integrableOn_const (C := M * B) (hs := measure_Ioo_lt_top.ne)).mono'
        ((P.continuous.measurable.mul hφ_meas).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Polynomial.eval u P| ≤ M := by simpa [Real.norm_eq_abs] using hM u (Set.Ioo_subset_Icc_self hu)
      exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) (le_trans (abs_nonneg _) h1)
    have heq : ∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u =
        ∫ u in Set.Ioo (0 : ℝ) 1, (ψ u - Polynomial.eval u P) * φ u := by
      have hsub : ∀ u, (ψ u - Polynomial.eval u P) * φ u = ψ u * φ u - Polynomial.eval u P * φ u :=
        fun u => sub_mul _ _ _
      simp_rw [hsub]
      rw [integral_sub hint_ψ hint_P, hpoly P, sub_zero]
    have hle : |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| ≤ ε * B := by
      rw [heq]
      calc |∫ u in Set.Ioo (0 : ℝ) 1, (ψ u - Polynomial.eval u P) * φ u|
          ≤ ∫ u in Set.Ioo (0 : ℝ) 1, |(ψ u - Polynomial.eval u P) * φ u| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, (ε * B : ℝ) := by
            refine setIntegral_mono_on hint_diff.abs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo (fun u hu => ?_)
            rw [abs_mul]
            have h1 : |ψ u - Polynomial.eval u P| ≤ ε := by
              rw [abs_sub_comm]; exact (hP u (Set.Ioo_subset_Icc_self hu)).le
            exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) hε.le
        _ = ε * B := by simp [Real.volume_Ioo]
    have hlt : ε * B < |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| := by
      dsimp only [ε]
      have h1 : B / (2 * (B + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| / (2 * (B + 1)) * B
          = |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| * (B / (2 * (B + 1))) := by ring
        _ < |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| * 1 := mul_lt_mul_of_pos_left h1 hpos_val
        _ = |∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u| := mul_one _
    linarith
  -- Now deduce f x = g x for all x ≥ 0 using right-continuity + quadratic bump function
  intro x0 hx0
  by_contra hne
  have hh_ne : h x0 ≠ 0 := sub_ne_zero.mpr hne
  -- Work with sign sgn ∈ {1, -1} so sgn * h x0 > 0
  set sgn : ℝ := if 0 < h x0 then 1 else -1
  have hsgn_pos : 0 < sgn * h x0 := by
    dsimp [sgn]; split_ifs with hp
    · linarith
    · have hlt : h x0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hh_ne
      linarith
  have hh_rc : ContinuousWithinAt h (Set.Ici x0) x0 := (hf_rc x0 hx0).sub (hg_rc x0 hx0)
  obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousWithinAt_iff.mp hh_rc) (sgn * h x0 / 2) (by positivity)
  set u0 : ℝ := Real.exp (-x0)
  set a : ℝ := Real.exp (-(x0 + δ / 2))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < u0 := Real.exp_lt_exp.mpr (by linarith)
  have hu0_le : u0 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let ψ : ℝ → ℝ := fun u => sgn * max 0 ((u - a) * (u0 - u))
  have hψ_cont : Continuous ψ := by
    dsimp [ψ]; fun_prop
  have hzero := hcont_zero ψ hψ_cont
  -- Show ψ u * φ u ≥ 0 on (0, 1) and strictly positive on (a, u0)
  have hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ψ u * φ u := by
    intro u hu
    dsimp only [ψ]
    by_cases hmem : u ∈ Set.Ioo a u0
    · have hmax : max 0 ((u - a) * (u0 - u)) = (u - a) * (u0 - u) :=
        max_eq_right (mul_nonneg (sub_nonneg.mpr hmem.1.le) (sub_nonneg.mpr hmem.2.le))
      rw [hmax]
      have hφu : φ u = u * h (-Real.log u) := by dsimp [φ]; rw [if_neg (not_le.mpr hu.1)]
      rw [hφu]
      have hx_ge : x0 ≤ -Real.log u := by
        have h1 : Real.log u ≤ Real.log u0 := Real.log_le_log hu.1 hmem.2.le
        rw [Real.log_exp] at h1; linarith
      have hx_lt : -Real.log u < x0 + δ := by
        have h1 : Real.log a < Real.log u := Real.log_lt_log ha_pos hmem.1
        rw [Real.log_exp] at h1; linarith
      have hdist : dist (-Real.log u) x0 < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]; linarith
      have hclose := hδ_prop hx_ge hdist
      rw [Real.dist_eq] at hclose
      have hsh_pos : sgn * h x0 / 2 ≤ sgn * h (-Real.log u) := by
        have h1 : |sgn * (h (-Real.log u) - h x0)| < sgn * h x0 / 2 := by
          rw [abs_mul]
          have : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [this, one_mul]; exact hclose
        have h2 := (abs_lt.mp h1).1
        linarith
      have : sgn * ((u - a) * (u0 - u)) * (u * h (-Real.log u)) =
          ((u - a) * (u0 - u) * u) * (sgn * h (-Real.log u)) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hmem.1.le) (sub_nonneg.mpr hmem.2.le)) hu.1.le) (by linarith)
    · have hprod_le : (u - a) * (u0 - u) ≤ 0 := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hmem
        rcases hmem with hle | hge
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hge)
      rw [max_eq_left hprod_le, mul_zero, zero_mul]
  have hint_ψφ : IntegrableOn (fun u => ψ u * φ u) (Set.Ioo 0 1) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ_cont.continuousOn
    refine (integrableOn_const (C := M * B) (hs := measure_Ioo_lt_top.ne)).mono'
      ((hψ_cont.measurable.mul hφ_meas).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |ψ u| ≤ M := by simpa [Real.norm_eq_abs] using hM u (Set.Ioo_subset_Icc_self hu)
    exact mul_le_mul h1 (hφB u hu) (abs_nonneg _) (le_trans (abs_nonneg _) h1)
  -- Lower bound on middle subinterval [a + (u0-a)/4, u0 - (u0-a)/4]
  set m1 : ℝ := a + (u0 - a) / 4
  set m2 : ℝ := u0 - (u0 - a) / 4
  have hm_lt : m1 < m2 := by dsimp [m1, m2]; linarith
  have hm_sub : Set.Ioo m1 m2 ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro u hu
    dsimp [m1, m2] at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set c0 : ℝ := ((u0 - a) / 4) ^ 2 * a * (sgn * h x0 / 2)
  have hc0 : 0 < c0 := by positivity
  have hlow : c0 * (m2 - m1) ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u := by
    calc c0 * (m2 - m1)
        = ∫ _ in Set.Ioo m1 m2, c0 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          ring
      _ ≤ ∫ u in Set.Ioo m1 m2, ψ u * φ u := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hint_ψφ.mono_set hm_sub) measurableSet_Ioo (fun u hu => ?_)
          have hua : a < u := by dsimp [m1] at hu; linarith [hu.1]
          have huu0 : u < u0 := by dsimp [m2] at hu; linarith [hu.2]
          have hu0_pos : 0 < u := lt_trans ha_pos hua
          have hmax : max 0 ((u - a) * (u0 - u)) = (u - a) * (u0 - u) :=
            max_eq_right (mul_nonneg (sub_nonneg.mpr hua.le) (sub_nonneg.mpr huu0.le))
          dsimp only [ψ]
          rw [hmax]
          have hφu : φ u = u * h (-Real.log u) := by dsimp [φ]; rw [if_neg (not_le.mpr hu0_pos)]
          rw [hφu]
          have hx_ge : x0 ≤ -Real.log u := by
            have h1 : Real.log u ≤ Real.log u0 := Real.log_le_log hu0_pos huu0.le
            rw [Real.log_exp] at h1; linarith
          have hx_lt : -Real.log u < x0 + δ := by
            have h1 : Real.log a < Real.log u := Real.log_lt_log ha_pos hua
            rw [Real.log_exp] at h1; linarith
          have hdist : dist (-Real.log u) x0 < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]; linarith
          have hclose := hδ_prop hx_ge hdist
          rw [Real.dist_eq] at hclose
          have hsh_pos : sgn * h x0 / 2 ≤ sgn * h (-Real.log u) := by
            have h1 : |sgn * (h (-Real.log u) - h x0)| < sgn * h x0 / 2 := by
              rw [abs_mul]
              have : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
              rw [this, one_mul]; exact hclose
            have h2 := (abs_lt.mp h1).1
            linarith
          have h1 : (u0 - a) / 4 ≤ u - a := by dsimp [m1] at hu; linarith [hu.1]
          have h2 : (u0 - a) / 4 ≤ u0 - u := by dsimp [m2] at hu; linarith [hu.2]
          have hprod : ((u0 - a) / 4) ^ 2 ≤ (u - a) * (u0 - u) := by
            rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by linarith)
          have hprod2 : ((u0 - a) / 4) ^ 2 * a ≤ (u - a) * (u0 - u) * u :=
            mul_le_mul hprod hua.le ha_pos.le (by positivity)
          have hrew : sgn * ((u - a) * (u0 - u)) * (u * h (-Real.log u)) =
              ((u - a) * (u0 - u) * u) * (sgn * h (-Real.log u)) := by ring
          rw [hrew]
          exact mul_le_mul hprod2 hsh_pos (by positivity) (by positivity)
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, ψ u * φ u :=
          setIntegral_mono_set hint_ψφ
            (ae_restrict_of_forall_mem measurableSet_Ioo hnn)
            (Eventually.of_forall hm_sub)
  have hpos_low : 0 < c0 * (m2 - m1) := mul_pos hc0 (sub_pos.mpr hm_lt)
  linarith

/-! Section 8: Putting Everything Together -/

lemma hopVolume_eq_formula (k : ℕ) (p q : Plane) (L : ℝ) :
    hopVolume k p q L = ENNReal.ofReal (hopVolumeFormula k (dist p q) L) := by
  by_cases hk : k = 0
  · subst hk
    unfold hopVolume hopVolumeFormula
    by_cases hL : L < dist p q
    · rw [if_pos hL, ENNReal.ofReal_zero]
      have hempty : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = ∅ := by
        ext xs; simp [pathLength, not_le.mpr hL]
      rw [hempty, measure_empty]
    · rw [if_neg hL]
      have huniv : {xs : Fin 0 → Plane | pathLength 0 p q xs ≤ L} = Set.univ := by
        ext xs; simp [pathLength, not_lt.mp hL]
      rw [huniv]
      change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) Set.univ = _
      rw [Measure.pi_univ, Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
      simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  set d := dist p q
  have hd : 0 ≤ d := dist_nonneg
  by_cases hL : L < 0
  · have hLd : L < d := lt_of_lt_of_le hL hd
    unfold hopVolumeFormula
    rw [if_pos hLd, ENNReal.ofReal_zero]
    unfold hopVolume
    have hempty : {xs : Fin k → Plane | pathLength k p q xs ≤ L} = ∅ := by
      ext xs
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hL (pathLength_nonneg k p q xs)
    rw [hempty, measure_empty]
  push_neg at hL
  have hreal : (hopVolume k p q L).toReal = hopVolumeFormula k d L := by
    refine eq_of_laplace_eq
      (fun x _ => hopVolume_toReal_rightContinuous k p q x)
      (fun x _ => (continuous_hopVolumeFormula hk_pos hd).continuousAt.continuousWithinAt)
      (hopVolume_toReal_mono k p q).measurable
      (continuous_hopVolumeFormula hk_pos hd).measurable
      ?_ ?_ ?_ (fun s hs => laplace_hopVolume_eq_laplace_formula hk_pos p q hs) L hL
    · -- Polynomial bound on |V(x) - F(x)|
      obtain ⟨C1, hC1, hHbd⟩ := H_poly_bound (k := k) (r := k) le_rfl hd
      set C2 := (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * C1 * (d + 1) ^ (3 * k)
      refine ⟨(4 : ℝ) ^ k + C2, 3 * k, by positivity, fun x hx => ?_⟩
      have hV : |(hopVolume k p q x).toReal| ≤ (4 : ℝ) ^ k * (x + 1) ^ (3 * k) := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hopVolume_le_box k p q hx)
        rw [ENNReal.toReal_ofReal (by positivity), mul_pow, ← pow_mul] at h1
        have h2 : x ^ (2 * k) ≤ (x + 1) ^ (2 * k) := pow_le_pow_left₀ hx (by linarith) _
        have h3 : (x + 1) ^ (2 * k) ≤ (x + 1) ^ (3 * k) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      have hF : |hopVolumeFormula k d x| ≤ C2 * (x + 1) ^ (3 * k) := by
        by_cases hxd : x < d
        · unfold hopVolumeFormula
          rw [if_pos hxd, abs_zero]
          positivity
        · push_neg at hxd
          rw [← H_eq_formula hd hxd, abs_mul, abs_of_nonneg (by positivity)]
          have h1 := hHbd x hxd
          have hxd_le : x + d + 1 ≤ (d + 1) * (x + 1) := by nlinarith
          have hpow : (x + d + 1) ^ (3 * k) ≤ (d + 1) ^ (3 * k) * (x + 1) ^ (3 * k) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hxd_le _
          dsimp only [C2]
          calc (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * |H k k d x|
              ≤ (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * (C1 * (x + d + 1) ^ (3 * k)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * (C1 * ((d + 1) ^ (3 * k) * (x + 1) ^ (3 * k))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC1) (by positivity)
            _ = (2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ) * C1 * (d + 1) ^ (3 * k) * (x + 1) ^ (3 * k) := by
                ring
      calc |(hopVolume k p q x).toReal - hopVolumeFormula k d x|
          ≤ |(hopVolume k p q x).toReal| + |hopVolumeFormula k d x| := abs_sub _ _
        _ ≤ (4 : ℝ) ^ k * (x + 1) ^ (3 * k) + C2 * (x + 1) ^ (3 * k) := add_le_add hV hF
        _ = ((4 : ℝ) ^ k + C2) * (x + 1) ^ (3 * k) := by ring
    · -- IntegrableOn for V
      intro s hs
      have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * x)) (Set.Ioi 0) :=
        exp_neg_integrableOn_Ioi 0 (by positivity)
      have hlo : (fun x : ℝ => x ^ (2 * k)) =o[atTop] (fun x : ℝ => Real.exp ((s / 2) * x)) :=
        isLittleO_pow_exp_pos_mul_atTop (2 * k) (by positivity)
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
      set M := max R 1
      have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right R 1)
      have hmeas_V : Measurable (fun L : ℝ => (hopVolume k p q L).toReal) :=
        (hopVolume_toReal_mono k p q).measurable
      have hI1 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (hopVolume k p q x).toReal) (Set.Ioo 0 M) := by
        refine (integrableOn_const (C := (4 * M ^ 2) ^ k) (hs := measure_Ioo_lt_top.ne)).mono'
          (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hmeas_V).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
        have hexp1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
        have hvol : (hopVolume k p q x).toReal ≤ (4 * M ^ 2) ^ k := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hopVolume_le_box k p q hx.1.le)
          rw [ENNReal.toReal_ofReal (by positivity)] at h1
          exact h1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith [hx.1, hx.2]) k)
        calc Real.exp (-s * x) * (hopVolume k p q x).toReal
            ≤ 1 * (4 * M ^ 2) ^ k := mul_le_mul hexp1 hvol ENNReal.toReal_nonneg zero_le_one
          _ = (4 * M ^ 2) ^ k := one_mul _
      have hI2 : IntegrableOn (fun x : ℝ => Real.exp (-s * x) * (hopVolume k p q x).toReal) (Set.Ici M) := by
        refine (IntegrableOn.mono_set (hdom.const_mul ((4 : ℝ) ^ k)) (Set.Ici_subset_Ioi.mpr hM0)).mono'
          (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul hmeas_V).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ici (fun x hx => ?_)
        have hx0 : 0 < x := lt_of_lt_of_le hM0 hx
        have hxR : R ≤ x := le_trans (le_max_left R 1) hx
        have hvol : (hopVolume k p q x).toReal ≤ (4 : ℝ) ^ k * x ^ (2 * k) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hopVolume_le_box k p q hx0.le)
          rw [ENNReal.toReal_ofReal (by positivity), mul_pow, ← pow_mul] at h1
          exact h1
        have hb := hR x hxR
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0.le _),
          abs_of_pos (Real.exp_pos _), one_mul] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
        calc Real.exp (-s * x) * (hopVolume k p q x).toReal
            ≤ Real.exp (-s * x) * ((4 : ℝ) ^ k * Real.exp (s / 2 * x)) :=
              mul_le_mul_of_nonneg_left (hvol.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (Real.exp_pos _).le
          _ = (4 : ℝ) ^ k * Real.exp (-(s / 2) * x) := by
              rw [← mul_assoc, mul_comm _ ((4 : ℝ) ^ k), mul_assoc, ← Real.exp_add]; congr 2; ring
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 M ∪ Set.Ici M := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hx
          by_cases h : x < M
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (not_lt.mp h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact lt_of_lt_of_le hM0 hx
      rw [hunion]; exact hI1.union hI2
    · -- IntegrableOn for F
      intro s hs
      have hsplit : Set.Ioi (0 : ℝ) = (Set.Ioi 0 ∩ Set.Iic d) ∪ Set.Ioi d := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · intro hx
          by_cases h : x ≤ d
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr (not_le.mp h)
        · rintro (⟨hx, _⟩ | hx)
          · exact hx
          · exact lt_of_le_of_lt hd hx
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · exact ((Continuous.continuousOn (by fun_prop)).mul
          (continuous_hopVolumeFormula hk_pos hd).continuousOn).integrableOn_Icc.mono_set
          (fun x ⟨h1, h2⟩ => ⟨h1.le, h2⟩)
      · refine IntegrableOn.congr_fun ((integrableOn_exp_mul_H (k := k) (r := k) le_rfl hd hs).const_mul
          ((2 * Real.pi) ^ k / ((3 * k + 1).factorial : ℝ)))
          (fun x hx => ?_) measurableSet_Ioi
        rw [← H_eq_formula hd hx.le]; ring
  rw [← hreal, ENNReal.ofReal_toReal (hopVolume_ne_top k p q L)]

end OMA.P_mo_263861_c3

theorem OMA.solution : type_of% @OMA.S_mo_263861_c3.main := by
  refine ⟨fun p q L hL => ?_, fun k p q L => OMA.P_mo_263861_c3.hopVolume_eq_formula k p q L⟩
  rw [OMA.P_mo_263861_c3.hopVolume_eq_formula 2 p q L]
  congr 1
  unfold OMA.S_mo_263861_c3.hopVolumeFormula
  rw [if_neg (not_lt.mpr hL)]
  have hsq : Real.sqrt (L ^ 2 - dist p q ^ 2) ^ 2 = L ^ 2 - dist p q ^ 2 :=
    Real.sq_sqrt (by nlinarith [dist_nonneg (x := p) (y := q)])
  rw [hsq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Finset.prod_range_succ,
    Finset.prod_empty, Nat.factorial, Nat.choose]
  norm_num
  ring
