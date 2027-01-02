import OMAStatements.S_mo_331719_c3

/-!
Disproof of `OMA.S_mo_331719_c3.main` (MathOverflow 331719).

We show that the conjectured universal bound fails in dimension `n = 2`.
1. Any holomorphic map `F : ℂ² → ℂ²` with `F(0) = 0` and `dF(0) = I₂` satisfying
   the conjectured approximation bound for all `D > 0` and `ε > 0` must be surjective:
   orthogonality on circles via Cauchy integral formula for derivatives, together with
   Cauchy integral estimates and the Banach fixed-point theorem, forces every ball
   `closedBall 0 (D / 4)` into the range of `F`.
2. We construct an explicit Fatou-Bieberbach map `F : ℂ² → ℂ²` (injective, entire,
   `F(0) = 0`, `dF(0) = I₂`) as the global linearization of an attracting polynomial
   automorphism `H` of `ℂ²` with `H(0) = 0`, `dH(0) = (1/2) I₂`, and a second fixed
   point `p1 = (1, 1)`. The image of `F` omits `p1`, so `F` is not surjective.
-/

open scoped Topology BigOperators
open Metric Filter Set Complex

namespace OMA.P_mo_331719_c3

abbrev E := EuclideanSpace ℂ (Fin 2)

/-! Part 1: Conjecture implies surjectivity -/

lemma sq_integral_le_two_pi_mul_integral_sq (α : ℝ → ℝ) (hα : Continuous α) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), α θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (α θ) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set I := ∫ θ in (0 : ℝ)..(2 * Real.pi), α θ
  set c := I / (2 * Real.pi)
  have h_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (α θ - c) ^ 2 := by
    apply intervalIntegral.integral_nonneg h2pi.le
    intro θ _
    positivity
  have h_int_sq : IntervalIntegrable (fun θ => (α θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hα.pow 2).intervalIntegrable _ _
  have h_int_a : IntervalIntegrable α MeasureTheory.volume 0 (2 * Real.pi) :=
    hα.intervalIntegrable _ _
  have h_int_c : IntervalIntegrable (fun _ : ℝ => c ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have h_expand : (fun θ => (α θ - c) ^ 2) = fun θ => ((α θ) ^ 2 - (2 * c) * α θ) + c ^ 2 := by
    ext θ; ring
  rw [h_expand, intervalIntegral.integral_add (h_int_sq.sub (h_int_a.const_mul (2 * c))) h_int_c,
    intervalIntegral.integral_sub h_int_sq (h_int_a.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h_nonneg
  simp only [sub_zero, smul_eq_mul] at h_nonneg
  have hc_mul : 2 * Real.pi * c = I := mul_div_cancel₀ I h2pi.ne'
  nlinarith [sq_nonneg c]

lemma circle_orthogonality (f : ℂ → ℂ) (c : ℂ) (D : ℝ) (hD : 0 < D)
    (hf : Differentiable ℂ f) (hfd : deriv f 0 = c) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 D θ)‖ ^ 2 =
      (2 * Real.pi) * (‖c‖ ^ 2 * D ^ 2) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 D θ) - c * circleMap 0 D θ‖ ^ 2 := by
  let u : ℂ → ℂ := fun z => f z - c * z
  have hu : Differentiable ℂ u := hf.sub (differentiable_id.const_mul c)
  have hud : deriv u 0 = 0 := by
    have h1 : HasDerivAt f c 0 := by rw [← hfd]; exact (hf 0).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => c * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    exact (h1.sub h2).deriv.trans (sub_self c)
  have hci : (∮ z in C(0, D), (1 / (z - 0) ^ 2) • u z) = 0 := by
    rw [hu.differentiableOn.deriv_eq_smul_circleIntegral hD, hud, smul_zero]
  have hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), (circleMap 0 D θ)⁻¹ * u (circleMap 0 D θ) = 0 := by
    rw [circleIntegral] at hci
    have h_eq : (fun θ : ℝ => deriv (circleMap 0 D) θ • ((1 / (circleMap 0 D θ - 0) ^ 2) • u (circleMap 0 D θ))) =
        fun θ : ℝ => Complex.I * ((circleMap 0 D θ)⁻¹ * u (circleMap 0 D θ)) := by
      ext θ
      have hw : circleMap 0 D θ ≠ 0 := by
        simpa using circleMap_ne_center hD.ne' (c := (0 : ℂ)) (θ := θ)
      rw [deriv_circleMap]
      simp only [smul_eq_mul, sub_zero, one_div]
      field_simp [hw]
    rw [h_eq, intervalIntegral.integral_const_mul] at hci
    exact (mul_eq_zero.mp hci).resolve_left Complex.I_ne_zero
  have h_cross : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)).re = 0 := by
    have h_eq : (fun θ : ℝ => starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)) =
        fun θ : ℝ => (starRingEnd ℂ c * (D : ℂ) ^ 2) * ((circleMap 0 D θ)⁻¹ * u (circleMap 0 D θ)) := by
      ext θ
      have hw : circleMap 0 D θ ≠ 0 := by
        simpa using circleMap_ne_center hD.ne' (c := (0 : ℂ)) (θ := θ)
      have hconj : starRingEnd ℂ (circleMap 0 D θ) * circleMap 0 D θ = (D : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hD]
        push_cast; ring
      have hconj' : starRingEnd ℂ (circleMap 0 D θ) = (D : ℂ) ^ 2 * (circleMap 0 D θ)⁻¹ := by
        calc starRingEnd ℂ (circleMap 0 D θ)
            = starRingEnd ℂ (circleMap 0 D θ) * circleMap 0 D θ * (circleMap 0 D θ)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
          _ = (D : ℂ) ^ 2 * (circleMap 0 D θ)⁻¹ := by rw [hconj]
      rw [map_mul, hconj']
      ring
    have h_cont : Continuous (fun θ : ℝ => starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)) := by
      have hc1 : Continuous (circleMap 0 D) := continuous_circleMap 0 D
      exact (Complex.continuous_conj.comp (continuous_const.mul hc1)).mul (hu.continuous.comp hc1)
    have h_comm := Complex.reCLM.intervalIntegral_comp_comm (h_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    change ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.reCLM (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)) = 0
    rw [h_comm, h_eq, intervalIntegral.integral_const_mul, hI, mul_zero, map_zero]
  have h_pt : ∀ θ : ℝ, ‖f (circleMap 0 D θ)‖ ^ 2 =
      (‖c‖ ^ 2 * D ^ 2 + ‖u (circleMap 0 D θ)‖ ^ 2) +
        2 * (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)).re := by
    intro θ
    set w := circleMap 0 D θ
    have hfw : f w = c * w + u w := by simp [u]
    rw [hfw, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have h1 : Complex.normSq (c * w) = ‖c‖ ^ 2 * D ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, mul_pow, norm_circleMap_zero, abs_of_pos hD]
    have h2 : Complex.normSq (u w) = ‖u w‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have h3 : (c * w * starRingEnd ℂ (u w)).re = (starRingEnd ℂ (c * w) * u w).re := by
      rw [← Complex.conj_re (c * w * starRingEnd ℂ (u w)), map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    linarith
  have hc_u : Continuous (fun θ : ℝ => ‖u (circleMap 0 D θ)‖ ^ 2) :=
    ((hu.continuous.comp (continuous_circleMap 0 D)).norm).pow 2
  have hc_cr : Continuous (fun θ : ℝ => (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)).re) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_const.mul (continuous_circleMap 0 D))).mul
      (hu.continuous.comp (continuous_circleMap 0 D)))
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 D θ)‖ ^ 2
      = ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((‖c‖ ^ 2 * D ^ 2 + ‖u (circleMap 0 D θ)‖ ^ 2) +
            2 * (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)).re) := by
        congr 1; ext θ; exact h_pt θ
    _ = (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖c‖ ^ 2 * D ^ 2 + ‖u (circleMap 0 D θ)‖ ^ 2)) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * (starRingEnd ℂ (c * circleMap 0 D θ) * u (circleMap 0 D θ)).re :=
        intervalIntegral.integral_add ((intervalIntegrable_const).add (hc_u.intervalIntegrable _ _))
          ((hc_cr.const_mul 2).intervalIntegrable _ _)
    _ = (2 * Real.pi) * (‖c‖ ^ 2 * D ^ 2) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u (circleMap 0 D θ)‖ ^ 2 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hc_u.intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h_cross]
        simp [smul_eq_mul]

lemma pointwise_sq_le_circle_l2 (u : ℂ → ℂ) (D : ℝ) (z : ℂ) (hD : 0 < D) (hz : ‖z‖ ≤ D / 2)
    (hu : Differentiable ℂ u) :
    ‖u z‖ ^ 2 ≤ (4 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u (circleMap 0 D θ)‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hz_ball : z ∈ Metric.ball (0 : ℂ) D := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hci := hu.differentiableOn.circleIntegral_sub_inv_smul hz_ball
  have h_norm : 2 * Real.pi * ‖u z‖ ≤ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u (circleMap 0 D θ)‖ := by
    have hlhs : ‖(2 * Real.pi * Complex.I : ℂ) • u z‖ = 2 * Real.pi * ‖u z‖ := by
      simp [abs_of_pos Real.pi_pos]
    rw [← hlhs, ← hci, circleIntegral]
    have h_bd : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖deriv (circleMap 0 D) θ • ((circleMap 0 D θ - z)⁻¹ • u (circleMap 0 D θ))‖ ≤
          2 * ‖u (circleMap 0 D θ)‖ := by
      intro θ _
      rw [deriv_circleMap]
      simp only [smul_eq_mul, norm_mul, norm_inv, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hD]
      have hsub : D / 2 ≤ ‖circleMap 0 D θ - z‖ := by
        have htri := norm_sub_norm_le (circleMap 0 D θ) z
        rw [norm_circleMap_zero, abs_of_pos hD] at htri
        linarith
      have hpos : 0 < ‖circleMap 0 D θ - z‖ := by linarith
      have hdiv : D * ‖circleMap 0 D θ - z‖⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg (u (circleMap 0 D θ)))
    have h_cont_rhs : Continuous (fun θ : ℝ => 2 * ‖u (circleMap 0 D θ)‖) :=
      continuous_const.mul (hu.continuous.comp (continuous_circleMap 0 D)).norm
    have h_le1 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 D) θ • ((circleMap 0 D θ - z)⁻¹ • u (circleMap 0 D θ))‖ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * ‖u (circleMap 0 D θ)‖ :=
      intervalIntegral.norm_integral_le_of_norm_le h2pi.le
        (Filter.Eventually.of_forall h_bd) (h_cont_rhs.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at h_le1
    exact h_le1
  have hsq1 : (2 * Real.pi * ‖u z‖) ^ 2 ≤ (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u (circleMap 0 D θ)‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_norm 2
  have hsq2 := sq_integral_le_two_pi_mul_integral_sq (fun θ => ‖u (circleMap 0 D θ)‖)
    ((hu.continuous.comp (continuous_circleMap 0 D)).norm)
  have h_key : (2 * Real.pi) ^ 2 * ‖u z‖ ^ 2 ≤ 4 * (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖u (circleMap 0 D θ)‖ ^ 2 := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h2pi]
  nlinarith

lemma norm_sub_id_le_on_half_ball (g : E → E) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε)
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hgd0 : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ E)
    (hg_bd : ∀ x : E, ‖x‖ = D → ‖g x‖ ≤ D + ε) :
    ∀ x : E, ‖x‖ ≤ D / 2 → ‖g x - x‖ ≤ 2 * Real.sqrt (2 * D * ε + ε ^ 2) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; rw [hg0, sub_zero, norm_zero]; positivity
  · set r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    set v : E := ((r : ℂ)⁻¹) • x
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    have hx_eq : (r : ℂ) • v = x := by
      simp [v, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let fj : Fin 2 → ℂ → ℂ := fun j t => g (t • v) j
    let uj : Fin 2 → ℂ → ℂ := fun j t => fj j t - v j * t
    have hfj_diff : ∀ j, Differentiable ℂ (fj j) := fun j =>
      ((EuclideanSpace.proj j).differentiable.comp (hg.comp (differentiable_id.smul_const v)))
    have hfjd : ∀ j, deriv (fj j) 0 = v j := fun j => by
      have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      have h2 : HasFDerivAt g (ContinuousLinearMap.id ℂ E) ((0 : ℂ) • v) := by
        rw [zero_smul, ← hgd0]; exact (hg 0).hasFDerivAt
      let pj : E →L[ℂ] ℂ := EuclideanSpace.proj j
      have h3 : HasFDerivAt pj pj (g ((0 : ℂ) • v)) := pj.hasFDerivAt
      have h4 := (h3.comp ((0 : ℂ) • v) h2).comp_hasDerivAt 0 h1
      simpa [fj, pj, Function.comp_def] using h4.deriv
    have h_ortho : ∀ j, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fj j (circleMap 0 D θ)‖ ^ 2 =
        (2 * Real.pi) * (‖v j‖ ^ 2 * D ^ 2) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 :=
      fun j => circle_orthogonality (fj j) (v j) D hD (hfj_diff j) (hfjd j)
    have h_pt : ∀ j, ‖uj j (r : ℂ)‖ ^ 2 ≤
        (4 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
      intro j
      apply pointwise_sq_le_circle_l2 (uj j) D (r : ℂ) hD
      · rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hx
      · exact (hfj_diff j).sub (differentiable_id.const_mul (v j))
    have h_sum_pt : ‖g x - x‖ ^ 2 ≤
        (4 / (2 * Real.pi)) * ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin 2, ‖(g x - x) j‖ ^ 2
          = ∑ j : Fin 2, ‖uj j (r : ℂ)‖ ^ 2 := by
            congr 1; ext j; simp [uj, fj, ← hx_eq, mul_comm]
        _ ≤ ∑ j : Fin 2, (4 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => h_pt j
        _ = (4 / (2 * Real.pi)) * ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
            rw [Finset.mul_sum]
    have h_sum_f : ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fj j (circleMap 0 D θ)‖ ^ 2 ≤
        (2 * Real.pi) * (D + ε) ^ 2 := by
      have h_int_f : ∀ j : Fin 2, IntervalIntegrable (fun θ => ‖fj j (circleMap 0 D θ)‖ ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        fun j => (((hfj_diff j).continuous.comp (continuous_circleMap 0 D)).norm.pow 2).intervalIntegrable _ _
      rw [← intervalIntegral.integral_finsetSum (fun j _ => h_int_f j)]
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin 2, ‖fj j (circleMap 0 D θ)‖ ^ 2
          = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 D θ • v)‖ ^ 2 := by
            congr 1; ext θ; rw [EuclideanSpace.norm_sq_eq]
        _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (D + ε) ^ 2 := by
            apply intervalIntegral.integral_mono_on h2pi.le
            · exact ((hg.continuous.comp ((continuous_circleMap 0 D).smul continuous_const)).norm.pow 2).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro θ _
              have hnorm : ‖circleMap 0 D θ • v‖ = D := by
                rw [norm_smul, norm_circleMap_zero, abs_of_pos hD, hv_norm, mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd _ hnorm) 2
        _ = (2 * Real.pi) * (D + ε) ^ 2 := by
            rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
    have h_sum_ortho : ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fj j (circleMap 0 D θ)‖ ^ 2 =
        (2 * Real.pi) * D ^ 2 + ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
      have hv_sq : ∑ j : Fin 2, ‖v j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv_norm]; norm_num
      calc ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fj j (circleMap 0 D θ)‖ ^ 2
          = ∑ j : Fin 2, ((2 * Real.pi) * (‖v j‖ ^ 2 * D ^ 2) +
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2) := by
            congr 1; ext j; exact h_ortho j
        _ = (2 * Real.pi) * (∑ j : Fin 2, ‖v j‖ ^ 2) * D ^ 2 +
              ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
            congr 1; ext j; ring
        _ = (2 * Real.pi) * D ^ 2 +
              ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 := by
            rw [hv_sq, mul_one]
    have h_u_bd : ∑ j : Fin 2, ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖uj j (circleMap 0 D θ)‖ ^ 2 ≤
        (2 * Real.pi) * (2 * D * ε + ε ^ 2) := by linarith
    have h_sq_bd : ‖g x - x‖ ^ 2 ≤ 4 * (2 * D * ε + ε ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left h_u_bd (by positivity : (0 : ℝ) ≤ 4 / (2 * Real.pi))
      have hsimp : (4 / (2 * Real.pi)) * ((2 * Real.pi) * (2 * D * ε + ε ^ 2)) =
          4 * (2 * D * ε + ε ^ 2) := by field_simp [h2pi.ne']
      linarith
    have h_nonneg : 0 ≤ 2 * D * ε + ε ^ 2 := by positivity
    rw [show 4 * (2 * D * ε + ε ^ 2) = (2 * Real.sqrt (2 * D * ε + ε ^ 2)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt h_nonneg]; ring] at h_sq_bd
    nlinarith [norm_nonneg (g x - x), Real.sqrt_nonneg (2 * D * ε + ε ^ 2)]

lemma norm_fderiv_le_of_ball_bound (h : E → E) (x : E) (R δ : ℝ) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hh : Differentiable ℂ h) (hbd : ∀ y ∈ Metric.closedBall x R, ‖h y‖ ≤ δ) :
    ‖fderiv ℂ h x‖ ≤ δ / R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hδ hR.le)
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := ((‖v‖ : ℂ)⁻¹) • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvn.le, inv_mul_cancel₀ hvn.ne']
    let γ : ℂ → E := fun t => h (x + t • w)
    have hγ_diff : Differentiable ℂ γ :=
      hh.comp (differentiable_const x |>.add (differentiable_id.smul_const w))
    have hγ_d : HasDerivAt γ (fderiv ℂ h x w) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x
      have h2 : HasFDerivAt h (fderiv ℂ h x) (x + (0 : ℂ) • w) := by
        simpa using (hh x).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hγ_bd : ‖fderiv ℂ h x w‖ ≤ δ / R := by
      rw [← hγ_d.deriv]
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hγ_diff.diffContOnCl
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      apply hbd
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hz, hw_norm, mul_one]
    have hv_eq : v = (‖v‖ : ℂ) • w := by
      simp [w, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvn.ne')]
    calc ‖fderiv ℂ h x v‖
        = ‖fderiv ℂ h x ((‖v‖ : ℂ) • w)‖ := by rw [← hv_eq]
      _ = ‖v‖ * ‖fderiv ℂ h x w‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvn.le]
      _ ≤ ‖v‖ * (δ / R) := mul_le_mul_of_nonneg_left hγ_bd hvn.le
      _ = δ / R * ‖v‖ := mul_comm _ _

lemma conjecture_implies_surjective (F : E → E)
    (hF_diff : Differentiable ℂ F) (hF0 : F 0 = 0)
    (hFd0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E)
    (hconj : ∀ D ε : ℝ, 0 < D → 0 < ε →
      ∃ φ : E → E, (∃ ψ : E → E, Differentiable ℂ φ ∧ Differentiable ℂ ψ ∧
        φ ∘ ψ = id ∧ ψ ∘ φ = id ∧ φ 0 = 0 ∧ fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ E) ∧
        (⨆ x : {x : E // ‖x‖ = D}, ‖F (φ x)‖) < D + ε) :
    Function.Surjective F := by
  intro y
  set D : ℝ := 4 * ‖y‖ + 4
  have hD : 0 < D := by positivity
  set ε : ℝ := D / 2000
  have hε : 0 < ε := by positivity
  obtain ⟨φ, ⟨ψ, hφ_diff, _, _, _, hφ0, hφd0⟩, hsup⟩ := hconj D ε hD hε
  set g : E → E := F ∘ φ
  have hg_diff : Differentiable ℂ g := hF_diff.comp hφ_diff
  have hg0 : g 0 = 0 := by simp [g, hφ0, hF0]
  have hgd0 : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ E := by
    have h1 : HasFDerivAt φ (ContinuousLinearMap.id ℂ E) 0 := by
      rw [← hφd0]; exact (hφ_diff 0).hasFDerivAt
    have h2 : HasFDerivAt F (ContinuousLinearMap.id ℂ E) (φ 0) := by
      rw [hφ0, ← hFd0]; exact (hF_diff 0).hasFDerivAt
    simpa using (h2.comp 0 h1).fderiv
  have hg_bd : ∀ x : E, ‖x‖ = D → ‖g x‖ ≤ D + ε := by
    intro x hx
    have h_bdd : BddAbove (Set.range (fun z : {z : E // ‖z‖ = D} => ‖g z‖)) := by
      have hcomp : IsCompact (Metric.sphere (0 : E) D) := isCompact_sphere 0 D
      have h_eq : Set.range (fun z : {z : E // ‖z‖ = D} => ‖g z‖) =
          (fun z : E => ‖g z‖) '' Metric.sphere (0 : E) D := by
        ext r; simp
      rw [h_eq]
      exact (hcomp.image hg_diff.continuous.norm).bddAbove
    have hle : ‖F (φ x)‖ ≤ ⨆ z : {z : E // ‖z‖ = D}, ‖F (φ z)‖ :=
      le_ciSup h_bdd ⟨x, hx⟩
    change ‖F (φ x)‖ ≤ D + ε
    linarith
  set h : E → E := fun x => g x - x
  have hh_diff : Differentiable ℂ h := hg_diff.sub differentiable_id
  set δ : ℝ := 2 * Real.sqrt (2 * D * ε + ε ^ 2)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hh_bd : ∀ x : E, ‖x‖ ≤ D / 2 → ‖h x‖ ≤ δ :=
    norm_sub_id_le_on_half_ball g D ε hD hε hg_diff hg0 hgd0 hg_bd
  have hδ_small : δ ≤ D / 12 := by
    have hsq : 4 * (2 * D * ε + ε ^ 2) ≤ (D / 12) ^ 2 := by
      dsimp [ε]; nlinarith
    have h1 : 0 ≤ 2 * D * ε + ε ^ 2 := by positivity
    have h2 : δ ^ 2 ≤ (D / 12) ^ 2 := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt h1]; linarith
    nlinarith
  set S : Set E := Metric.closedBall (0 : E) (D / 3)
  have h_deriv_bd : ∀ x ∈ S, ‖fderiv ℂ h x‖ ≤ 1 / 2 := by
    intro x hx
    have h_fderiv : ‖fderiv ℂ h x‖ ≤ δ / (D / 6) := by
      apply norm_fderiv_le_of_ball_bound h x (D / 6) δ (by positivity) hδ_nonneg hh_diff
      intro z hz
      apply hh_bd
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ D / 6 + D / 3 := add_le_add hz hx
        _ = D / 2 := by ring
    have h_le : δ / (D / 6) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < D / 6)]
      linarith
    linarith
  set T : E → E := fun x => y - h x
  have hT_maps : Set.MapsTo T S S := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hx2 : ‖x‖ ≤ D / 2 := by linarith
    have hhx : ‖h x‖ ≤ D / 12 := (hh_bd x hx2).trans hδ_small
    calc ‖y - h x‖ ≤ ‖y‖ + ‖h x‖ := norm_sub_le _ _
      _ ≤ D / 4 + D / 12 := by dsimp [D]; linarith
      _ = D / 3 := by ring
  have hT_contr : ContractingWith (1 / 2 : NNReal) (hT_maps.restrict T S S) := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x₁ x₂
    change dist (T x₁.1) (T x₂.1) ≤ (1 / 2 : ℝ) * dist x₁.1 x₂.1
    have hsub : T x₁.1 - T x₂.1 = -(h x₁.1 - h x₂.1) := by simp [T]
    rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]
    have hlip := (convex_closedBall (0 : E) (D / 3)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hh_diff z) h_deriv_bd x₂.2 x₁.2
    simpa [dist_eq_norm] using hlip
  have h0S : (0 : E) ∈ S := by rw [Metric.mem_closedBall, dist_zero_right, norm_zero]; positivity
  have hS_comp : IsComplete S := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, _, hfix, _, _⟩ := hT_contr.exists_fixedPoint' hS_comp hT_maps h0S (edist_ne_top 0 (T 0))
  refine ⟨φ x, ?_⟩
  have hTx : y - (g x - x) = x := hfix
  have hgx : g x = y := by
    calc g x = x + (g x - x) := by abel
      _ = (y - (g x - x)) + (g x - x) := by rw [hTx]
      _ = y := by abel
  exact hgx

/-! Part 2: Explicit Fatou-Bieberbach map on ℂ² -/

noncomputable def H (x : E) : E :=
  WithLp.toLp 2 ![(1 / 2 : ℂ) * x 0 + (1 / 8 : ℂ) * (x 1 + (x 0) ^ 2) ^ 2,
                  (1 / 2 : ℂ) * x 1 + (1 / 2 : ℂ) * (x 0) ^ 2]

def Hinv (u : E) : E :=
  WithLp.toLp 2 ![(2 : ℂ) * u 0 - (u 1) ^ 2,
                  (2 : ℂ) * u 1 - ((2 : ℂ) * u 0 - (u 1) ^ 2) ^ 2]

def p1 : E := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]

lemma H_apply_0 (x : E) : H x 0 = (1 / 2 : ℂ) * x 0 + (1 / 8 : ℂ) * (x 1 + (x 0) ^ 2) ^ 2 := rfl
lemma H_apply_1 (x : E) : H x 1 = (1 / 2 : ℂ) * x 1 + (1 / 2 : ℂ) * (x 0) ^ 2 := rfl
lemma Hinv_apply_0 (u : E) : Hinv u 0 = (2 : ℂ) * u 0 - (u 1) ^ 2 := rfl
lemma Hinv_apply_1 (u : E) : Hinv u 1 = (2 : ℂ) * u 1 - ((2 : ℂ) * u 0 - (u 1) ^ 2) ^ 2 := rfl

lemma Hinv_H (x : E) : Hinv (H x) = x := by
  ext i; fin_cases i
  · simp [Hinv_apply_0, H_apply_0, H_apply_1]; ring
  · simp [Hinv_apply_1, H_apply_0, H_apply_1]; ring

lemma H_Hinv (u : E) : H (Hinv u) = u := by
  ext i; fin_cases i
  · simp [H_apply_0, Hinv_apply_0, Hinv_apply_1]; ring
  · simp [H_apply_1, Hinv_apply_0, Hinv_apply_1]; ring

lemma H_zero : H 0 = 0 := by
  ext i; fin_cases i <;> simp [H_apply_0, H_apply_1]

lemma H_p1 : H p1 = p1 := by
  ext i; fin_cases i
  · simp [H_apply_0, p1]; norm_num
  · simp [H_apply_1, p1]; norm_num

lemma norm_p1_ge_one : (1 : ℝ) ≤ ‖p1‖ := by
  have h : ‖p1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p1]; norm_num
  nlinarith [norm_nonneg p1]

lemma contDiff_toLp2 {f0 f1 : E → ℂ} (h0 : ContDiff ℂ ⊤ f0) (h1 : ContDiff ℂ ⊤ f1) :
    ContDiff ℂ ⊤ (fun x : E => WithLp.toLp 2 ![f0 x, f1 x]) := by
  let e : (Fin 2 → ℂ) ≃L[ℂ] E := (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv
  change ContDiff ℂ ⊤ (fun x => e ![f0 x, f1 x])
  refine e.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

lemma H_contDiff : ContDiff ℂ ⊤ H := by
  let p0 : E →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p1' : E →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : ContDiff ℂ ⊤ (fun x : E => x 0) := p0.contDiff
  have h1 : ContDiff ℂ ⊤ (fun x : E => x 1) := p1'.contDiff
  exact contDiff_toLp2
    ((contDiff_const.mul h0).add (contDiff_const.mul ((h1.add (h0.pow 2)).pow 2)))
    ((contDiff_const.mul h1).add (contDiff_const.mul (h0.pow 2)))

lemma Hinv_contDiff : ContDiff ℂ ⊤ Hinv := by
  let p0 : E →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p1' : E →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : ContDiff ℂ ⊤ (fun x : E => x 0) := p0.contDiff
  have h1 : ContDiff ℂ ⊤ (fun x : E => x 1) := p1'.contDiff
  exact contDiff_toLp2
    ((contDiff_const.mul h0).sub (h1.pow 2))
    ((contDiff_const.mul h1).sub (((contDiff_const.mul h0).sub (h1.pow 2)).pow 2))

lemma H_diff : Differentiable ℂ H := H_contDiff.differentiable (by simp)
lemma Hinv_diff : Differentiable ℂ Hinv := Hinv_contDiff.differentiable (by simp)

lemma H_iter_contDiff (k : ℕ) : ContDiff ℂ ⊤ (H^[k]) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih => simpa [Function.iterate_succ] using ih.comp H_contDiff

lemma Hinv_iter_diff (k : ℕ) : Differentiable ℂ (Hinv^[k]) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih => simpa [Function.iterate_succ] using ih.comp Hinv_diff

lemma H_rem_bound (x : E) (hx : ‖x‖ ≤ 1) : ‖H x - (1 / 2 : ℂ) • x‖ ≤ ‖x‖ ^ 2 := by
  have hx0 : ‖x 0‖ ≤ ‖x‖ := by
    have := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two] at this
    nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
  have hx1 : ‖x 1‖ ≤ ‖x‖ := by
    have := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two] at this
    nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg x]
  have h0 : ‖(H x - (1 / 2 : ℂ) • x) 0‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    have heq : (H x - (1 / 2 : ℂ) • x) 0 = (1 / 8 : ℂ) * (x 1 + (x 0) ^ 2) ^ 2 := by
      simp [H_apply_0]
    rw [heq, norm_mul, norm_pow]
    have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    rw [h18]
    have hsum : ‖x 1 + (x 0) ^ 2‖ ≤ 2 * ‖x‖ := by
      calc ‖x 1 + (x 0) ^ 2‖ ≤ ‖x 1‖ + ‖(x 0) ^ 2‖ := norm_add_le _ _
        _ = ‖x 1‖ + ‖x 0‖ ^ 2 := by rw [norm_pow]
        _ ≤ ‖x‖ + ‖x‖ ^ 2 := add_le_add hx1 (pow_le_pow_left₀ (norm_nonneg _) hx0 2)
        _ ≤ 2 * ‖x‖ := by nlinarith [norm_nonneg x]
    have hsq : ‖x 1 + (x 0) ^ 2‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith
  have h1 : ‖(H x - (1 / 2 : ℂ) • x) 1‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    have heq : (H x - (1 / 2 : ℂ) • x) 1 = (1 / 2 : ℂ) * (x 0) ^ 2 := by
      simp [H_apply_1]
    rw [heq, norm_mul, norm_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    have hsq : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx0 2
    nlinarith
  have hsq : ‖H x - (1 / 2 : ℂ) • x‖ ^ 2 ≤ (‖x‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg ((H x - (1 / 2 : ℂ) • x) 0), norm_nonneg ((H x - (1 / 2 : ℂ) • x) 1)]
  nlinarith [norm_nonneg (H x - (1 / 2 : ℂ) • x), sq_nonneg ‖x‖]

lemma H_contr (x : E) (hx : ‖x‖ ≤ 1 / 8) : ‖H x‖ ≤ (5 / 8 : ℝ) * ‖x‖ := by
  have hrem := H_rem_bound x (by linarith)
  have htri : ‖H x‖ ≤ ‖(1 / 2 : ℂ) • x‖ + ‖H x - (1 / 2 : ℂ) • x‖ := by
    simpa [add_sub_cancel] using norm_add_le ((1 / 2 : ℂ) • x) (H x - (1 / 2 : ℂ) • x)
  have hsmul : ‖(1 / 2 : ℂ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
    rw [norm_smul]; norm_num
  nlinarith [norm_nonneg x]

lemma H_iter_bound (k : ℕ) (x : E) (hx : ‖x‖ ≤ 1 / 8) :
    ‖H^[k] x‖ ≤ (5 / 8 : ℝ) ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hle18 : ‖H^[k] x‖ ≤ 1 / 8 := by
      have hpow : (5 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [norm_nonneg x]
    calc ‖H (H^[k] x)‖ ≤ (5 / 8 : ℝ) * ‖H^[k] x‖ := H_contr _ hle18
      _ ≤ (5 / 8 : ℝ) * ((5 / 8 : ℝ) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (5 / 8 : ℝ) ^ (k + 1) * ‖x‖ := by ring

noncomputable def ψTerm (k : ℕ) (x : E) : E :=
  ((2 : ℂ) ^ (k + 1)) • (H (H^[k] x) - (1 / 2 : ℂ) • H^[k] x)

noncomputable def ψSeq (N : ℕ) (x : E) : E :=
  ((2 : ℂ) ^ N) • H^[N] x

noncomputable def Ψ (x : E) : E := x + ∑' k : ℕ, ψTerm k x

lemma ψSeq_eq_sum (N : ℕ) (x : E) :
    ψSeq N x = x + ∑ k ∈ Finset.range N, ψTerm k x := by
  induction N with
  | zero => simp [ψSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    dsimp [ψSeq, ψTerm]
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', smul_sub, smul_smul]
    have h2 : (2 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) = (2 : ℂ) ^ N := by ring
    rw [h2]
    abel

lemma ψTerm_contDiff (k : ℕ) : ContDiff ℂ ⊤ (ψTerm k) := by
  have hk := H_iter_contDiff k
  exact ((H_contDiff.comp hk).sub (hk.const_smul (1 / 2 : ℂ))).const_smul ((2 : ℂ) ^ (k + 1))

lemma ψSeq_contDiff (N : ℕ) : ContDiff ℂ ⊤ (ψSeq N) :=
  (H_iter_contDiff N).const_smul ((2 : ℂ) ^ N)

lemma ψTerm_bound (k : ℕ) (x : E) (hx : ‖x‖ ≤ 1 / 8) :
    ‖ψTerm k x‖ ≤ 2 * ‖x‖ ^ 2 * (25 / 32 : ℝ) ^ k := by
  have hk := H_iter_bound k x hx
  have hle1 : ‖H^[k] x‖ ≤ 1 := by
    have hpow : (5 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg x]
  have hrem := H_rem_bound (H^[k] x) hle1
  dsimp [ψTerm]
  rw [norm_smul, norm_pow]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hsq : ‖H^[k] x‖ ^ 2 ≤ ((5 / 8 : ℝ) ^ k * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hk 2
  calc (2 : ℝ) ^ (k + 1) * ‖H (H^[k] x) - (1 / 2 : ℂ) • H^[k] x‖
      ≤ (2 : ℝ) ^ (k + 1) * ‖H^[k] x‖ ^ 2 := mul_le_mul_of_nonneg_left hrem (by positivity)
    _ ≤ (2 : ℝ) ^ (k + 1) * ((5 / 8 : ℝ) ^ k * ‖x‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * ‖x‖ ^ 2 * (25 / 32 : ℝ) ^ k := by
        rw [mul_pow, ← pow_mul, pow_succ, show (5 / 8 : ℝ) ^ (k * 2) = ((5 / 8 : ℝ) ^ 2) ^ k by
          rw [← pow_mul, mul_comm]]
        rw [show (2 : ℝ) ^ k * 2 * (((5 / 8 : ℝ) ^ 2) ^ k * ‖x‖ ^ 2) =
            2 * ‖x‖ ^ 2 * ((2 : ℝ) * (5 / 8 : ℝ) ^ 2) ^ k by rw [mul_pow]; ring]
        norm_num

lemma ψTerm_unif_bound (k : ℕ) (x : E) (hx : x ∈ Metric.closedBall (0 : E) (1 / 8)) :
    ‖ψTerm k x‖ ≤ (1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have h1 := ψTerm_bound k x hx
  have hsq : ‖x‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hpow : 0 ≤ (25 / 32 : ℝ) ^ k := by positivity
  nlinarith

lemma summable_geom_25_32 : Summable (fun k : ℕ => (25 / 32 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma ψSeq_tendstoUniformlyOn :
    TendstoUniformlyOn ψSeq Ψ atTop (Metric.closedBall (0 : E) (1 / 8)) := by
  have hsum : Summable (fun k : ℕ => (1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k) :=
    summable_geom_25_32.mul_left _
  have h1 := tendstoUniformlyOn_tsum_nat hsum (fun k x hx => ψTerm_unif_bound k x hx)
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 ε hε] with N hN x hx
  rw [ψSeq_eq_sum]
  dsimp [Ψ]
  simpa [dist_eq_norm] using hN x hx

lemma Ψ_zero : Ψ 0 = 0 := by
  have h1 : ∀ N, ψSeq N 0 = 0 := by
    intro N; dsimp [ψSeq]
    have hiter : H^[N] 0 = 0 := by
      induction N with
      | zero => rfl
      | succ N ih => rw [Function.iterate_succ_apply', ih, H_zero]
    rw [hiter, smul_zero]
  have h2 := ψSeq_tendstoUniformlyOn.tendsto_at (by simp : (0 : E) ∈ Metric.closedBall (0 : E) (1 / 8))
  simp_rw [h1] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

lemma Ψ_sub_id_bound (x : E) (hx : ‖x‖ ≤ 1 / 8) : ‖Ψ x - x‖ ≤ 10 * ‖x‖ ^ 2 := by
  have hsum : Summable (fun k : ℕ => 2 * ‖x‖ ^ 2 * (25 / 32 : ℝ) ^ k) :=
    summable_geom_25_32.mul_left _
  have h_eq : Ψ x - x = ∑' k : ℕ, ψTerm k x := by simp [Ψ]
  rw [h_eq]
  calc ‖∑' k : ℕ, ψTerm k x‖
      ≤ ∑' k : ℕ, ‖ψTerm k x‖ := norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ψTerm_bound k x hx))
    _ ≤ ∑' k : ℕ, (2 * ‖x‖ ^ 2 * (25 / 32 : ℝ) ^ k) :=
        Summable.tsum_le_tsum (fun k => ψTerm_bound k x hx)
          (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ψTerm_bound k x hx)) hsum
    _ = 2 * ‖x‖ ^ 2 * (1 - (25 / 32 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 10 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]

lemma Ψ_hasFDerivAt_zero : HasFDerivAt Ψ (ContinuousLinearMap.id ℂ E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, Ψ_zero, sub_zero, ContinuousLinearMap.id_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (1 / 8) (c / 10), lt_min (by norm_num) (by positivity), ?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  have h1 : ‖x‖ ≤ 1 / 8 := (lt_min_iff.mp hx).1.le
  have h2 : ‖x‖ < c / 10 := (lt_min_iff.mp hx).2
  calc ‖Ψ x - x‖ ≤ 10 * ‖x‖ ^ 2 := Ψ_sub_id_bound x h1
    _ = (10 * ‖x‖) * ‖x‖ := by ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

lemma Ψ_conj_H (x : E) (hx : ‖x‖ ≤ 1 / 8) : Ψ (H x) = (1 / 2 : ℂ) • Ψ x := by
  have hHx : ‖H x‖ ≤ 1 / 8 := by
    have := H_contr x hx; linarith [norm_nonneg x]
  have h1 : Tendsto (fun N => ψSeq N (H x)) atTop (𝓝 (Ψ (H x))) :=
    ψSeq_tendstoUniformlyOn.tendsto_at (by rw [Metric.mem_closedBall, dist_zero_right]; exact hHx)
  have h2 : Tendsto (fun N => (1 / 2 : ℂ) • ψSeq (N + 1) x) atTop (𝓝 ((1 / 2 : ℂ) • Ψ x)) :=
    ((ψSeq_tendstoUniformlyOn.tendsto_at (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)).comp
      (tendsto_add_atTop_nat 1)).const_smul (1 / 2 : ℂ)
  have heq : (fun N => ψSeq N (H x)) = (fun N => (1 / 2 : ℂ) • ψSeq (N + 1) x) := by
    funext N
    dsimp [ψSeq]
    rw [smul_smul]
    congr 1; ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma Ψ_contDiffAt_zero : ContDiffAt ℂ 1 Ψ 0 := by
  rw [contDiffAt_one_iff]
  let L : E → (E →L[ℂ] E) := fun x => ContinuousLinearMap.id ℂ E + ∑' k : ℕ, fderiv ℂ (ψTerm k) x
  refine ⟨L, Metric.ball (0 : E) (1 / 16), Metric.ball_mem_nhds 0 (by norm_num), ?_, ?_⟩
  · have hfderiv_bd : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : E) (1 / 16),
        ‖fderiv ℂ (ψTerm k) x‖ ≤ (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k := by
      intro k x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hbd := norm_fderiv_le_of_ball_bound (ψTerm k) x (1 / 16) ((1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k)
        (by norm_num) (by positivity) ((ψTerm_contDiff k).differentiable (by simp))
      have hsub : ∀ y ∈ Metric.closedBall x (1 / 16), ‖ψTerm k y‖ ≤ (1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k := by
        intro y hy
        apply ψTerm_unif_bound k y
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 / 16 + 1 / 16 := by linarith
          _ = 1 / 8 := by norm_num
      calc ‖fderiv ℂ (ψTerm k) x‖ ≤ ((1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k) / (1 / 16) := hbd hsub
        _ = (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k := by ring
    have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k) :=
      summable_geom_25_32.mul_left _
    have hunif := tendstoUniformlyOn_tsum_nat hsum hfderiv_bd
    have hcont_sum : ContinuousOn (fun x => ∑' k : ℕ, fderiv ℂ (ψTerm k) x) (Metric.ball (0 : E) (1 / 16)) := by
      apply hunif.continuousOn
      exact Filter.Frequently.of_forall fun N =>
        (continuous_finsetSum _ fun k _ => ((ψTerm_contDiff k).continuous_fderiv (by simp))).continuousOn
    exact continuousOn_const.add hcont_sum
  · have hfderiv_bd : ∀ k : ℕ, ∀ x ∈ Metric.ball (0 : E) (1 / 16),
        ‖fderiv ℂ (ψTerm k) x‖ ≤ (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k := by
      intro k x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hbd := norm_fderiv_le_of_ball_bound (ψTerm k) x (1 / 16) ((1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k)
        (by norm_num) (by positivity) ((ψTerm_contDiff k).differentiable (by simp))
      have hsub : ∀ y ∈ Metric.closedBall x (1 / 16), ‖ψTerm k y‖ ≤ (1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k := by
        intro y hy
        apply ψTerm_unif_bound k y
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ 1 / 16 + 1 / 16 := by linarith
          _ = 1 / 8 := by norm_num
      calc ‖fderiv ℂ (ψTerm k) x‖ ≤ ((1 / 32 : ℝ) * (25 / 32 : ℝ) ^ k) / (1 / 16) := hbd hsub
        _ = (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k := by ring
    have hsum : Summable (fun k : ℕ => (1 / 2 : ℝ) * (25 / 32 : ℝ) ^ k) :=
      summable_geom_25_32.mul_left _
    have hunif_sum := tendstoUniformlyOn_tsum_nat hsum hfderiv_bd
    have hunif_L : TendstoUniformlyOn (fun N x => fderiv ℂ (ψSeq N) x) L atTop (Metric.ball (0 : E) (1 / 16)) := by
      have heq : ∀ N x, fderiv ℂ (ψSeq N) x =
          ContinuousLinearMap.id ℂ E + ∑ k ∈ Finset.range N, fderiv ℂ (ψTerm k) x := by
        intro N x
        have h1 : HasFDerivAt (fun y => y + ∑ k ∈ Finset.range N, ψTerm k y)
            (ContinuousLinearMap.id ℂ E + ∑ k ∈ Finset.range N, fderiv ℂ (ψTerm k) x) x := by
          apply (hasFDerivAt_id x).add
          exact HasFDerivAt.fun_sum (fun k _ => ((ψTerm_contDiff k).differentiable (by simp) x).hasFDerivAt)
        have h2 : ψSeq N = fun y => y + ∑ k ∈ Finset.range N, ψTerm k y := by
          funext y; exact ψSeq_eq_sum N y
        rw [h2]
        exact h1.fderiv
      rw [Metric.tendstoUniformlyOn_iff] at hunif_sum ⊢
      intro ε hε
      filter_upwards [hunif_sum ε hε] with N hN x hx
      rw [heq N x]
      dsimp [L]
      simpa [dist_eq_norm] using hN x hx
    intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif_L
      (fun N y _ => ((ψSeq_contDiff N).differentiable (by simp) y).hasFDerivAt)
      (fun y hy => ψSeq_tendstoUniformlyOn.tendsto_at (by
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [Metric.mem_closedBall, dist_zero_right]; linarith))
      hx

lemma exists_local_inverse_Ψ :
    ∃ (Φ : E → E) (δ : ℝ), 0 < δ ∧
      Φ 0 = 0 ∧
      HasStrictFDerivAt Φ (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ w : E, ‖w‖ < δ → Ψ (Φ w) = w) ∧
      (∀ w : E, ‖w‖ < δ → DifferentiableAt ℂ Φ w) ∧
      (∀ w : E, ‖w‖ < δ → ‖Φ w‖ < 1 / 8) ∧
      (∀ w : E, ‖w‖ < δ → H (Φ w) = Φ ((1 / 2 : ℂ) • w)) := by
  have hΨ_c1 : ContDiffAt ℂ 1 Ψ 0 := Ψ_contDiffAt_zero
  have hΨ_d0 : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) 0 := Ψ_hasFDerivAt_zero
  have hΨ_strict : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) 0 :=
    hΨ_c1.hasStrictFDerivAt' hΨ_d0 one_ne_zero
  let Φ : E → E := hΨ_c1.localInverse hΨ_d0 one_ne_zero
  have hΦ_eq : Φ = hΨ_strict.localInverse Ψ (ContinuousLinearEquiv.refl ℂ E) 0 := rfl
  have hΦ_c1 : ContDiffAt ℂ 1 Φ 0 := by
    simpa [Ψ_zero] using hΨ_c1.to_localInverse hΨ_d0 one_ne_zero
  have hΦ_0 : Φ 0 = 0 := by
    simpa [Ψ_zero] using hΨ_c1.localInverse_apply_image hΨ_d0 one_ne_zero
  have hΦ_strict : HasStrictFDerivAt Φ (ContinuousLinearMap.id ℂ E) 0 := by
    simpa [Ψ_zero, hΦ_eq] using hΨ_strict.to_localInverse
  have hΦ_right : ∀ᶠ w in 𝓝 (0 : E), Ψ (Φ w) = w := by
    simpa [Ψ_zero, hΦ_eq] using hΨ_strict.eventually_right_inverse
  have hΦ_left : ∀ᶠ x in 𝓝 (0 : E), Φ (Ψ x) = x := by
    simpa [hΦ_eq] using hΨ_strict.eventually_left_inverse
  have hΦ_diff_ev : ∀ᶠ w in 𝓝 (0 : E), DifferentiableAt ℂ Φ w := by
    filter_upwards [hΦ_c1.eventually (by simp)] with w hw
    exact hw.differentiableAt one_ne_zero
  have hΦ_cont : ContinuousAt Φ 0 := hΦ_strict.continuousAt
  obtain ⟨r, hr_pos, hr_left⟩ := Metric.eventually_nhds_iff.mp hΦ_left
  have hr' : 0 < min r (1 / 8) := lt_min hr_pos (by norm_num)
  have hΦ_small_ev : ∀ᶠ w in 𝓝 (0 : E), ‖Φ w‖ < min r (1 / 8) := by
    have h1 : Tendsto Φ (𝓝 (0 : E)) (𝓝 (0 : E)) := by
      simpa [hΦ_0] using hΦ_cont.tendsto
    exact (h1.eventually (Metric.ball_mem_nhds 0 hr')).mono fun w hw => by
      simpa [Metric.mem_ball, dist_zero_right] using hw
  have h_all : ∀ᶠ w in 𝓝 (0 : E),
      Ψ (Φ w) = w ∧ DifferentiableAt ℂ Φ w ∧ ‖Φ w‖ < min r (1 / 8) :=
    hΦ_right.and (hΦ_diff_ev.and hΦ_small_ev)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_all
  refine ⟨Φ, δ, hδ_pos, hΦ_0, hΦ_strict, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact (hδ (by rwa [dist_zero_right])).1
  · intro w hw; exact (hδ (by rwa [dist_zero_right])).2.1
  · intro w hw; exact (lt_min_iff.mp (hδ (by rwa [dist_zero_right])).2.2).2
  · intro w hw
    have hw' : dist w 0 < δ := by rwa [dist_zero_right]
    have ⟨hR, _, hS⟩ := hδ hw'
    have hΦ_18 : ‖Φ w‖ ≤ 1 / 8 := (lt_min_iff.mp hS).2.le
    have hΦ_r : ‖Φ w‖ < r := (lt_min_iff.mp hS).1
    have hHΦ_r : ‖H (Φ w)‖ < r := by
      have h1 := H_contr (Φ w) hΦ_18
      nlinarith [norm_nonneg (Φ w)]
    have h_left_H : Φ (Ψ (H (Φ w))) = H (Φ w) := hr_left (by rwa [dist_zero_right])
    rw [Ψ_conj_H (Φ w) hΦ_18, hR] at h_left_H
    exact h_left_H.symm

lemma exists_fatou_bieberbach :
    ∃ F : E → E, Differentiable ℂ F ∧ Function.Injective F ∧ F 0 = 0 ∧
      fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E ∧ ¬ Function.Surjective F := by
  obtain ⟨Φ, δ, hδ_pos, hΦ_0, hΦ_strict, hΦ_right, hΦ_diff, hΦ_small, hΦ_conj⟩ :=
    exists_local_inverse_Ψ
  have hex : ∀ z : E, ∃ m : ℕ, ‖((2 : ℂ)⁻¹ ^ m) • z‖ < δ := by
    intro z
    have ht : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * ‖z‖) atTop (𝓝 (0 * ‖z‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ‖z‖
    rw [zero_mul] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hδ_pos)).exists
    refine ⟨m, ?_⟩
    rw [norm_smul, norm_pow, norm_inv]
    simpa [one_div] using hm
  classical
  let k : E → ℕ := fun z => Nat.find (hex z)
  let F : E → E := fun z => Hinv^[k z] (Φ (((2 : ℂ)⁻¹ ^ k z) • z))
  have hstep : ∀ z : E, ∀ m : ℕ, ‖((2 : ℂ)⁻¹ ^ m) • z‖ < δ →
      Hinv^[m + 1] (Φ (((2 : ℂ)⁻¹ ^ (m + 1)) • z)) = Hinv^[m] (Φ (((2 : ℂ)⁻¹ ^ m) • z)) := by
    intro z m hm
    have heq : ((2 : ℂ)⁻¹ ^ (m + 1)) • z = (1 / 2 : ℂ) • (((2 : ℂ)⁻¹ ^ m) • z) := by
      rw [smul_smul]; congr 1; ring
    rw [heq, ← hΦ_conj _ hm, Function.iterate_succ_apply, Hinv_H]
  have hstep_le : ∀ z : E, ∀ m n : ℕ, m ≤ n → ‖((2 : ℂ)⁻¹ ^ m) • z‖ < δ →
      Hinv^[n] (Φ (((2 : ℂ)⁻¹ ^ n) • z)) = Hinv^[m] (Φ (((2 : ℂ)⁻¹ ^ m) • z)) := by
    intro z m n hmn hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      have hmd : ‖((2 : ℂ)⁻¹ ^ (m + d)) • z‖ < δ := by
        rw [norm_smul, norm_pow, norm_inv] at hm ⊢
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2] at hm ⊢
        have hpow : ((2 : ℝ)⁻¹) ^ (m + d) ≤ ((2 : ℝ)⁻¹) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right m d)
        nlinarith [norm_nonneg z]
      rw [← add_assoc, hstep z (m + d) hmd, ih]
  have hF_eq : ∀ z : E, ∀ m : ℕ, ‖((2 : ℂ)⁻¹ ^ m) • z‖ < δ →
      F z = Hinv^[m] (Φ (((2 : ℂ)⁻¹ ^ m) • z)) := by
    intro z m hm
    have hkz : ‖((2 : ℂ)⁻¹ ^ k z) • z‖ < δ := Nat.find_spec (hex z)
    dsimp [F]
    cases le_total (k z) m with
    | inl hle => exact (hstep_le z (k z) m hle hkz).symm
    | inr hle => exact hstep_le z m (k z) hle hm
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · -- Differentiable ℂ F
    intro z
    obtain ⟨m, hm⟩ := hex z
    let g : E → E := fun w => Hinv^[m] (Φ (((2 : ℂ)⁻¹ ^ m) • w))
    have hU : IsOpen {w : E | ‖((2 : ℂ)⁻¹ ^ m) • w‖ < δ} :=
      isOpen_lt ((continuous_id.const_smul ((2 : ℂ)⁻¹ ^ m)).norm) continuous_const
    have hEq : F =ᶠ[𝓝 z] g := by
      filter_upwards [hU.mem_nhds hm] with w hw
      exact hF_eq w m hw
    have hg_diff : DifferentiableAt ℂ g z := by
      have h1 : DifferentiableAt ℂ (fun w : E => ((2 : ℂ)⁻¹ ^ m) • w) z :=
        (differentiable_id.const_smul ((2 : ℂ)⁻¹ ^ m)) z
      have h2 : DifferentiableAt ℂ Φ (((2 : ℂ)⁻¹ ^ m) • z) := hΦ_diff _ hm
      exact ((Hinv_iter_diff m) _).comp z (h2.comp z h1)
    exact hg_diff.congr_of_eventuallyEq hEq
  · -- Injective F
    intro z₁ z₂ hFz
    obtain ⟨m₁, hm₁⟩ := hex z₁
    obtain ⟨m₂, hm₂⟩ := hex z₂
    set m := max m₁ m₂
    have h1 : ‖((2 : ℂ)⁻¹ ^ m) • z₁‖ < δ := by
      rw [norm_smul, norm_pow, norm_inv] at hm₁ ⊢
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2] at hm₁ ⊢
      have hpow : ((2 : ℝ)⁻¹) ^ m ≤ ((2 : ℝ)⁻¹) ^ m₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      nlinarith [norm_nonneg z₁]
    have h2 : ‖((2 : ℂ)⁻¹ ^ m) • z₂‖ < δ := by
      rw [norm_smul, norm_pow, norm_inv] at hm₂ ⊢
      have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2'] at hm₂ ⊢
      have hpow : ((2 : ℝ)⁻¹) ^ m ≤ ((2 : ℝ)⁻¹) ^ m₂ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      nlinarith [norm_nonneg z₂]
    rw [hF_eq z₁ m h1, hF_eq z₂ m h2] at hFz
    have hHinv_inj : Function.Injective (Hinv^[m]) :=
      (Function.LeftInverse.injective H_Hinv).iterate m
    have hΦ_eq_pts : Φ (((2 : ℂ)⁻¹ ^ m) • z₁) = Φ (((2 : ℂ)⁻¹ ^ m) • z₂) := hHinv_inj hFz
    have hΨ1 := hΦ_right _ h1
    have hΨ2 := hΦ_right _ h2
    have hsc : ((2 : ℂ)⁻¹ ^ m) • z₁ = ((2 : ℂ)⁻¹ ^ m) • z₂ := by
      rw [← hΨ1, hΦ_eq_pts, hΨ2]
    have hc : ((2 : ℂ)⁻¹ ^ m) ≠ 0 := pow_ne_zero m (inv_ne_zero (by norm_num))
    exact smul_right_injective E hc hsc
  · -- F 0 = 0
    have h0 : ‖((2 : ℂ)⁻¹ ^ 0) • (0 : E)‖ < δ := by simpa using hδ_pos
    rw [hF_eq 0 0 h0]; simp [hΦ_0]
  · -- fderiv ℂ F 0 = id
    have hEq : F =ᶠ[𝓝 (0 : E)] Φ := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hw0 : ‖((2 : ℂ)⁻¹ ^ 0) • w‖ < δ := by simpa using hw
      simpa using hF_eq w 0 hw0
    rw [hEq.fderiv_eq]
    exact hΦ_strict.hasFDerivAt.fderiv
  · -- ¬ Surjective F
    intro hsurj
    obtain ⟨z, hz⟩ := hsurj p1
    obtain ⟨m, hm⟩ := hex z
    rw [hF_eq z m hm] at hz
    have hiter_cancel : ∀ n : ℕ, ∀ u : E, H^[n] (Hinv^[n] u) = u := by
      intro n
      induction n with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, H_Hinv]
    have hiter_p1 : ∀ n : ℕ, H^[n] p1 = p1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, H_p1]
    have hΦ_eq_p1 : Φ (((2 : ℂ)⁻¹ ^ m) • z) = p1 := by
      have := congr_arg (H^[m]) hz
      rwa [hiter_cancel m, hiter_p1 m] at this
    have h18 : ‖p1‖ < 1 / 8 := by
      rw [← hΦ_eq_p1]
      exact hΦ_small _ hm
    linarith [norm_p1_ge_one]

end OMA.P_mo_331719_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331719_c3.main) := by
  intro hmain
  obtain ⟨F, hF_diff, hF_inj, hF0, hFd0, hF_nsurj⟩ := OMA.P_mo_331719_c3.exists_fatou_bieberbach
  have hconj := hmain 2 (by norm_num) F hF_diff hF_inj hF0 hFd0
  exact hF_nsurj (OMA.P_mo_331719_c3.conjecture_implies_surjective F hF_diff hF0 hFd0 hconj)
