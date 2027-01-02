import OMAStatements.S_mo_438749_c3

/-!
Proof of `OMA.S_mo_438749_c3.main`.
Uses the same ratio-test setup for `besselCoeff` and evenness of `K_ν` as `mo-438749-c2`, and
proves the explicit Cauchy-product recursion and exact radius of unconditional convergence
`convRadius ν` via 1D Cauchy power-series estimates for `Q^n / P^(n+1)` and absolute Cauchy
products on closed polydiscs.
-/

open OMA.S_mo_438749_c3 Filter Topology

namespace OMA.P_mo_438749_c3

noncomputable section

private lemma abs_ne_int {ν : ℝ} (hν : ∀ k : ℤ, ν ≠ (k : ℝ)) (k : ℤ) : |ν| ≠ (k : ℝ) := by
  intro hk
  rcases le_total 0 ν with h | h
  · exact hν k ((abs_of_nonneg h).symm.trans hk)
  · apply hν (-k)
    rw [Int.cast_neg, ← hk]
    simp [abs_of_nonpos h]

private lemma gamma_one_sub_ne_zero {a : ℝ} (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    Real.Gamma (1 - a) ≠ 0 := by
  apply Real.Gamma_ne_zero
  intro m hm
  apply ha ((m : ℤ) + 1)
  push_cast
  linarith

private lemma normP_zero {a : ℝ} (ha : ∀ k : ℤ, a ≠ (k : ℝ)) : normP a 0 = 1 := by
  unfold normP besselCoeff
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
  rw [show -a + 1 = 1 - a by ring]
  exact mul_inv_cancel₀ (gamma_one_sub_ne_zero ha)

private lemma normQ_zero_ne_zero {a : ℝ} (ha_pos : 0 < a) (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    normQ a 0 ≠ 0 := by
  unfold normQ besselCoeff
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
  refine mul_ne_zero (gamma_one_sub_ne_zero ha) (inv_ne_zero ?_)
  exact (Real.Gamma_pos_of_pos (by linarith)).ne'

private lemma besselK_eq_abs (ν x : ℝ) : besselK ν x = besselK |ν| x := by
  rcases le_total 0 ν with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    unfold besselK
    rw [neg_neg, neg_mul, Real.sin_neg]
    ring

private lemma summable_besselCoeff_mul_pow_norm (s : ℝ) (r : ℝ) :
    Summable (fun k : ℕ => ‖(besselCoeff s k : ℂ)‖ * r ^ k) := by
  suffices h : Summable (fun k : ℕ => |besselCoeff s k| * |r| ^ k) by
    refine Summable.of_norm_bounded h (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 - s) (2 * |r| + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN1 : 1 - s < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 * |r| + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hns : 2 ≤ (n : ℝ) + s + 1 := by linarith
  have hstep : besselCoeff s (n + 1) = (((n : ℝ) + 1) * ((n : ℝ) + s + 1))⁻¹ * besselCoeff s n := by
    unfold besselCoeff
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show (n : ℝ) + 1 + s + 1 = ((n : ℝ) + s + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith : (n : ℝ) + s + 1 ≠ 0)]
    simp only [mul_inv_rev]
    ring
  have hden_pos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + s + 1) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_pow, abs_pow,
    abs_abs, hstep, abs_mul, abs_of_pos (inv_pos.mpr hden_pos), pow_succ]
  have hrew : (((n : ℝ) + 1) * ((n : ℝ) + s + 1))⁻¹ * |besselCoeff s n| * (|r| ^ n * |r|) =
      ((((n : ℝ) + 1) * ((n : ℝ) + s + 1))⁻¹ * |r|) * (|besselCoeff s n| * |r| ^ n) := by ring
  rw [hrew]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
  rw [inv_mul_eq_div, div_le_iff₀ hden_pos]
  have h2r : 2 * |r| ≤ (n : ℝ) + 1 := by linarith
  have hmul : (1 / 2 : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + s + 1)) ≥ (n : ℝ) + 1 := by nlinarith
  linarith

private lemma summable_normP_mul_pow (a : ℝ) (z : ℂ) :
    Summable (fun k : ℕ => ‖(normP a k : ℂ) * z ^ k‖) := by
  have h := (summable_besselCoeff_mul_pow_norm (-a) ‖z‖).mul_left |Real.Gamma (1 - a)|
  refine h.congr (fun k => ?_)
  simp [normP, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

private lemma summable_normQ_mul_pow (a : ℝ) (z : ℂ) :
    Summable (fun k : ℕ => ‖(normQ a k : ℂ) * z ^ k‖) := by
  have h := (summable_besselCoeff_mul_pow_norm a ‖z‖).mul_left |Real.Gamma (1 - a)|
  refine h.congr (fun k => ?_)
  simp [normQ, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

private lemma hasFPowerSeriesOnBall_seriesP (a : ℝ) :
    HasFPowerSeriesOnBall (seriesP a)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (normP a k : ℂ))) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (normP a k : ℂ))
  have hrad : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    have h := summable_normP_mul_pow a (r : ℂ)
    refine h.congr (fun k => ?_)
    simp [p, abs_of_nonneg r.coe_nonneg]
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hsum_eq : p.sum = seriesP a := by
    funext z
    simp [FormalMultilinearSeries.sum, p, seriesP, mul_comm]
  rwa [hsum_eq] at hp

private lemma hasFPowerSeriesOnBall_seriesQ (a : ℝ) :
    HasFPowerSeriesOnBall (seriesQ a)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (normQ a k : ℂ))) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (normQ a k : ℂ))
  have hrad : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    have h := summable_normQ_mul_pow a (r : ℂ)
    refine h.congr (fun k => ?_)
    simp [p, abs_of_nonneg r.coe_nonneg]
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hsum_eq : p.sum = seriesQ a := by
    funext z
    simp [FormalMultilinearSeries.sum, p, seriesQ, mul_comm]
  rwa [hsum_eq] at hp

private lemma differentiable_seriesP (a : ℝ) : Differentiable ℂ (seriesP a) := by
  rw [← differentiableOn_univ]
  simpa using (hasFPowerSeriesOnBall_seriesP a).differentiableOn

private lemma differentiable_seriesQ (a : ℝ) : Differentiable ℂ (seriesQ a) := by
  rw [← differentiableOn_univ]
  simpa using (hasFPowerSeriesOnBall_seriesQ a).differentiableOn

private lemma seriesP_zero {a : ℝ} (ha : ∀ k : ℤ, a ≠ (k : ℝ)) : seriesP a 0 = 1 := by
  unfold seriesP
  rw [tsum_eq_single 0]
  · simp [normP_zero ha]
  · intro k hk
    simp [zero_pow hk]

private lemma seriesQ_zero (a : ℝ) : seriesQ a 0 = (normQ a 0 : ℂ) := by
  unfold seriesQ
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

private lemma besselK_eq_seriesPQ {ν x : ℝ} (hν : ∀ k : ℤ, ν ≠ (k : ℝ)) (hx : 0 < x) :
    (besselK ν x : ℂ) =
      (((Real.Gamma |ν| / 2 * (x / 2) ^ (-|ν|)) : ℝ) : ℂ) *
        (seriesP |ν| (((x / 2) ^ 2 : ℝ) : ℂ) -
          (((x / 2) ^ (2 * |ν|) : ℝ) : ℂ) * seriesQ |ν| (((x / 2) ^ 2 : ℝ) : ℂ)) := by
  rw [besselK_eq_abs]
  set a := |ν|
  have ha : ∀ k : ℤ, a ≠ (k : ℝ) := abs_ne_int hν
  have hg1 : Real.Gamma (1 - a) ≠ 0 := gamma_one_sub_ne_zero ha
  have href : Real.Gamma a * Real.Gamma (1 - a) = Real.pi / Real.sin (Real.pi * a) :=
    Real.Gamma_mul_Gamma_one_sub a
  have hpi : Real.pi / (2 * Real.sin (a * Real.pi)) =
      (Real.Gamma a / 2) * Real.Gamma (1 - a) := by
    rw [mul_comm a Real.pi]
    have h1 : Real.pi / (2 * Real.sin (Real.pi * a)) =
        (Real.pi / Real.sin (Real.pi * a)) / 2 := by ring
    rw [h1, ← href]
    ring
  have hx2 : 0 < x / 2 := by positivity
  have hpow : (x / 2) ^ a = (x / 2) ^ (-a) * (x / 2) ^ (2 * a) := by
    rw [← Real.rpow_add hx2]
    congr 1
    ring
  have hP_real : (seriesP a (((x / 2) ^ 2 : ℝ) : ℂ)) =
      ((Real.Gamma (1 - a) * ∑' n : ℕ, besselCoeff (-a) n * ((x / 2) ^ 2) ^ n : ℝ) : ℂ) := by
    unfold seriesP normP
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    congr 1
    ext k
    push_cast
    ring
  have hQ_real : (seriesQ a (((x / 2) ^ 2 : ℝ) : ℂ)) =
      ((Real.Gamma (1 - a) * ∑' n : ℕ, besselCoeff a n * ((x / 2) ^ 2) ^ n : ℝ) : ℂ) := by
    unfold seriesQ normQ
    rw [← tsum_mul_left, Complex.ofReal_tsum]
    congr 1
    ext k
    push_cast
    ring
  rw [hP_real, hQ_real]
  unfold besselK besselI
  rw [hpi, hpow]
  push_cast
  ring

private def convSet (a : ℝ) : Set ℝ :=
  {x : ℝ | 0 < x ∧
    ∀ z : ℂ, ‖z‖ ≤ (x / 2) ^ 2 → (x / 2) ^ (2 * a) * ‖seriesQ a z‖ < ‖seriesP a z‖}

private lemma convSet_nonempty {a : ℝ} (ha_pos : 0 < a) (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    (convSet a).Nonempty := by
  have hcP : Continuous (fun z : ℂ => ‖seriesP a z‖) := (differentiable_seriesP a).continuous.norm
  have hcQ : Continuous (fun z : ℂ => ‖seriesQ a z‖) := (differentiable_seriesQ a).continuous.norm
  have hP0 : (1 / 2 : ℝ) < ‖seriesP a 0‖ := by
    rw [seriesP_zero ha, norm_one]; norm_num
  have hQ0 : ‖seriesQ a 0‖ < ‖seriesQ a 0‖ + 1 := by linarith
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, (1 / 2 : ℝ) < ‖seriesP a z‖ :=
    hcP.continuousAt.eventually (lt_mem_nhds hP0)
  have h2 : ∀ᶠ z : ℂ in 𝓝 0, ‖seriesQ a z‖ < ‖seriesQ a 0‖ + 1 :=
    hcQ.continuousAt.eventually (gt_mem_nhds hQ0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  have hM_pos : 0 < ‖seriesQ a 0‖ + 1 := by positivity
  let M := ‖seriesQ a 0‖ + 1
  have hu : Tendsto (fun x : ℝ => (x / 2) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun x : ℝ => (x / 2) ^ 2) 0 by fun_prop).tendsto
  have hv : Tendsto (fun x : ℝ => (x / 2) ^ (2 * a)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : (2 : ℝ) * a ≠ 0)] using
      (((continuous_id.continuousAt (x := (0 : ℝ))).div_const 2).rpow_const
        (p := 2 * a) (.inr (by positivity))).tendsto
  have hx1 := hu.eventually (gt_mem_nhds hδ)
  have hx2 := (hv.mul_const M).eventually
    (gt_mem_nhds (show (0 : ℝ) * M < 1 / 2 by norm_num))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp (hx1.and hx2)
  refine ⟨ε / 2, by positivity, ?_⟩
  have hmem : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨hu_lt, hv_lt⟩ := hε' hmem
  intro z hz
  have hz' : dist z 0 < δ := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hz hu_lt
  obtain ⟨hzP, hzQ⟩ := hball hz'
  calc
    (ε / 2 / 2) ^ (2 * a) * ‖seriesQ a z‖
        ≤ (ε / 2 / 2) ^ (2 * a) * M := by
          exact mul_le_mul_of_nonneg_left hzQ.le (by positivity)
    _ < 1 / 2 := hv_lt
    _ < ‖seriesP a z‖ := hzP

private lemma convSet_bddAbove {a : ℝ} (ha_pos : 0 < a) (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    BddAbove (convSet a) := by
  have hq0_pos : 0 < ‖seriesQ a 0‖ := by
    rw [seriesQ_zero, Complex.norm_real]
    exact norm_pos_iff.mpr (normQ_zero_ne_zero ha_pos ha)
  refine ⟨2 * (‖seriesQ a 0‖⁻¹) ^ (1 / (2 * a)), ?_⟩
  intro x hx
  have hx0 : (x / 2) ^ (2 * a) * ‖seriesQ a 0‖ < ‖seriesP a 0‖ :=
    hx.2 0 (by rw [norm_zero]; positivity)
  rw [seriesP_zero ha, norm_one] at hx0
  have hlt : (x / 2) ^ (2 * a) < ‖seriesQ a 0‖⁻¹ := by
    rw [← one_div, lt_div_iff₀ hq0_pos]
    linarith
  have hpow : x / 2 ≤ (‖seriesQ a 0‖⁻¹) ^ (1 / (2 * a)) := by
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x / 2) _) hlt.le
      (by positivity : (0 : ℝ) ≤ 1 / (2 * a))
    rw [← Real.rpow_mul (by linarith [hx.1] : (0 : ℝ) ≤ x / 2),
      mul_one_div_cancel (by positivity : (2 : ℝ) * a ≠ 0), Real.rpow_one] at hle
    exact hle
  linarith

private lemma convSet_widen {a x : ℝ} (hx : x ∈ convSet a) :
    ∃ R₁ R₂ : ℝ, (x / 2) ^ 2 < R₁ ∧ (x / 2) ^ (2 * a) < R₂ ∧
      ∀ z : ℂ, ‖z‖ ≤ R₁ → R₂ * ‖seriesQ a z‖ < ‖seriesP a z‖ := by
  set u := (x / 2) ^ 2
  set v := (x / 2) ^ (2 * a)
  have hcP : Continuous (fun z : ℂ => ‖seriesP a z‖) := (differentiable_seriesP a).continuous.norm
  have hcQ : Continuous (fun z : ℂ => ‖seriesQ a z‖) := (differentiable_seriesQ a).continuous.norm
  have hU_open : IsOpen {z : ℂ | v * ‖seriesQ a z‖ < ‖seriesP a z‖} :=
    isOpen_lt (continuous_const.mul hcQ) hcP
  have hK_sub : Metric.closedBall (0 : ℂ) u ⊆ {z : ℂ | v * ‖seriesQ a z‖ < ‖seriesP a z‖} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hx.2 z hz
  obtain ⟨ε, hε_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) u).exists_thickening_subset_open hU_open hK_sub
  set R₁ := u + ε / 2
  have hR₁_gt : u < R₁ := by dsimp [R₁]; linarith
  have hK1_sub : Metric.closedBall (0 : ℂ) R₁ ⊆ {z : ℂ | v * ‖seriesQ a z‖ < ‖seriesP a z‖} := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hzu : ‖z‖ ≤ u
    · refine ⟨z, ?_, by simpa using hε_pos⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hzu
    · push Not at hzu
      have hz_ne : ‖z‖ ≠ 0 := (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ u) hzu).ne'
      let y : ℂ := ((u / ‖z‖ : ℝ) : ℂ) * z
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        simp only [y, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (div_nonneg (show 0 ≤ u by positivity) (norm_nonneg z)),
          div_mul_cancel₀ _ hz_ne]
      · have hsub : z - y = ((1 - u / ‖z‖ : ℝ) : ℂ) * z := by
          simp only [y]; push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : 0 ≤ 1 - u / ‖z‖ := by
          rw [sub_nonneg, div_le_one (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ u) hzu)]
          exact hzu.le
        rw [abs_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ hz_ne]
        have hz' : ‖z‖ ≤ u + ε / 2 := hz
        linarith
  have hK1_ne : (Metric.closedBall (0 : ℂ) R₁).Nonempty :=
    Metric.nonempty_closedBall.mpr (by positivity)
  have hcDiff : Continuous (fun z : ℂ => ‖seriesP a z‖ - v * ‖seriesQ a z‖) :=
    hcP.sub (continuous_const.mul hcQ)
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_closedBall (0 : ℂ) R₁).exists_isMinOn hK1_ne hcDiff.continuousOn
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    (isCompact_closedBall (0 : ℂ) R₁).exists_isMaxOn hK1_ne hcQ.continuousOn
  set δ := ‖seriesP a z_min‖ - v * ‖seriesQ a z_min‖
  have hδ_pos : 0 < δ := sub_pos.mpr (hK1_sub hz_min_mem)
  set M := ‖seriesQ a z_max‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  set R₂ := v + δ / (2 * (M + 1))
  have hR₂_gt : v < R₂ := by
    have : 0 < δ / (2 * (M + 1)) := by positivity
    linarith
  refine ⟨R₁, R₂, hR₁_gt, hR₂_gt, ?_⟩
  intro z hz
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz
  have hdiff_ge : δ ≤ ‖seriesP a z‖ - v * ‖seriesQ a z‖ := hz_min hz_mem
  have hQ_le : ‖seriesQ a z‖ ≤ M := hz_max hz_mem
  have hstep : δ / (2 * (M + 1)) * ‖seriesQ a z‖ ≤ δ / 2 := by
    have h1 : ‖seriesQ a z‖ ≤ M + 1 := by linarith
    have h2 : δ / (2 * (M + 1)) * ‖seriesQ a z‖ ≤ δ / (2 * (M + 1)) * (M + 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : δ / (2 * (M + 1)) * (M + 1) = δ / 2 := by
      have : (M + 1) ≠ 0 := by linarith
      field_simp
    linarith
  have : R₂ * ‖seriesQ a z‖ = v * ‖seriesQ a z‖ + δ / (2 * (M + 1)) * ‖seriesQ a z‖ := by
    simp only [R₂]; ring
  linarith

private lemma convSet_exists_gt {a x : ℝ} (hx : x ∈ convSet a) :
    ∃ x' : ℝ, x < x' ∧ x' ∈ convSet a := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hbound⟩ := convSet_widen hx
  have hu : ContinuousAt (fun t : ℝ => (t / 2) ^ 2) x :=
    ((continuous_id.continuousAt.div_const 2).pow 2)
  have hv : ContinuousAt (fun t : ℝ => (t / 2) ^ (2 * a)) x :=
    ((continuous_id.continuousAt.div_const 2).rpow_const
      (.inl (by linarith [hx.1] : x / 2 ≠ 0)))
  have h1 : ∀ᶠ t : ℝ in 𝓝 x, (t / 2) ^ 2 < R₁ := hu.eventually (gt_mem_nhds hR₁)
  have h2 : ∀ᶠ t : ℝ in 𝓝 x, (t / 2) ^ (2 * a) < R₂ := hv.eventually (gt_mem_nhds hR₂)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  refine ⟨x + ε / 2, by linarith, by linarith [hx.1], ?_⟩
  have hmem : dist (x + ε / 2) x < ε := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨hu', hv'⟩ := hε' hmem
  intro z hz
  have hz1 : ‖z‖ ≤ R₁ := le_trans hz hu'.le
  calc
    ((x + ε / 2) / 2) ^ (2 * a) * ‖seriesQ a z‖
        ≤ R₂ * ‖seriesQ a z‖ := mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _)
    _ < ‖seriesP a z‖ := hbound z hz1

private lemma mem_convSet_of_lt_sSup {a x : ℝ} (ha_pos : 0 < a) (ha : ∀ k : ℤ, a ≠ (k : ℝ))
    (hx0 : 0 < x) (hx : x < sSup (convSet a)) : x ∈ convSet a := by
  obtain ⟨y, hy_mem, hxy⟩ := exists_lt_of_lt_csSup (convSet_nonempty ha_pos ha) hx
  refine ⟨hx0, fun z hz => ?_⟩
  have hu : (x / 2) ^ 2 ≤ (y / 2) ^ 2 := by nlinarith
  have hv : (x / 2) ^ (2 * a) ≤ (y / 2) ^ (2 * a) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  calc
    (x / 2) ^ (2 * a) * ‖seriesQ a z‖
        ≤ (y / 2) ^ (2 * a) * ‖seriesQ a z‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ < ‖seriesP a z‖ := hy_mem.2 z (le_trans hz hu)

private lemma not_mem_convSet_of_sSup_le {a x : ℝ} (ha_pos : 0 < a) (ha : ∀ k : ℤ, a ≠ (k : ℝ))
    (hx : sSup (convSet a) ≤ x) : x ∉ convSet a := by
  intro hmem
  obtain ⟨x', hxx', hx'_mem⟩ := convSet_exists_gt hmem
  have hle : x' ≤ sSup (convSet a) := le_csSup (convSet_bddAbove ha_pos ha) hx'_mem
  linarith

private lemma eq_zero_of_hasSum_pow_zero {e : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ z : ℂ, ‖z‖ < r → Summable (fun k : ℕ => ‖e k * z ^ k‖))
    (hzero : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k : ℕ => e k * z ^ k) 0) :
    ∀ k : ℕ, e k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set s := r / 2
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < r := by dsimp [s]; linarith
    have hsum_s : Summable (fun m : ℕ => ‖e (k + 1 + m)‖ * s ^ m) := by
      have h1 := hs (s : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]; exact hs_lt)
      have h2 := (summable_nat_add_iff (k + 1)).mpr h1
      have h3 : Summable (fun m : ℕ => (‖e (k + 1 + m)‖ * s ^ m) * s ^ (k + 1)) := by
        refine h2.congr (fun m => ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
          add_comm m (k + 1), pow_add]
        ring
      have h4 := h3.mul_right ((s ^ (k + 1))⁻¹)
      refine h4.congr (fun m => ?_)
      have hsp : s ^ (k + 1) ≠ 0 := pow_ne_zero _ hs_pos.ne'
      field_simp
    set C := ∑' m : ℕ, ‖e (k + 1 + m)‖ * s ^ m
    have hC_nonneg : 0 ≤ C := tsum_nonneg (fun m => by positivity)
    have hle : ∀ t : ℝ, 0 < t → t ≤ s → ‖e k‖ ≤ t * C := by
      intro t ht_pos ht_le
      have ht_lt : ‖(t : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        linarith
      have hhz := hzero (t : ℂ) ht_lt
      have hst := hs (t : ℂ) ht_lt
      have hshift : HasSum (fun m : ℕ => e (k + m) * (t : ℂ) ^ (k + m)) 0 := by
        have hdrop : (∑ i ∈ Finset.range k, e i * (t : ℂ) ^ i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [ih i (Finset.mem_range.mp hi), zero_mul]
        have hsum_eq : (∑' m : ℕ, e (k + m) * (t : ℂ) ^ (k + m)) = 0 := by
          have hsplit := hst.of_norm.sum_add_tsum_nat_add k
          rw [hdrop, zero_add, hhz.tsum_eq] at hsplit
          simpa [add_comm] using hsplit
        have hsm : Summable (fun m : ℕ => e (k + m) * (t : ℂ) ^ (k + m)) := by
          simpa [add_comm] using (summable_nat_add_iff k).mpr hst.of_norm
        rw [← hsum_eq]
        exact hsm.hasSum
      have htail_sum : Summable (fun m : ℕ => e (k + 1 + m) * (t : ℂ) ^ m) := by
        apply Summable.of_norm_bounded hsum_s
        intro m
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (norm_nonneg _)
      have hsplit1 : e k * (t : ℂ) ^ k +
          (∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ (k + 1 + m)) = 0 := by
        have h1 := hshift.summable.tsum_eq_zero_add
        rw [hshift.tsum_eq, add_zero] at h1
        have h2 : (∑' m : ℕ, e (k + (m + 1)) * (t : ℂ) ^ (k + (m + 1))) =
            ∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ (k + 1 + m) := by
          congr 1; ext m
          have hidx : k + (m + 1) = k + 1 + m := by omega
          rw [hidx]
        rw [← h2]
        exact h1.symm
      have hfac : (∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ (k + 1 + m)) =
          (t : ℂ) ^ k * ((t : ℂ) * ∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext m
        rw [pow_add, pow_add, pow_one]
        ring
      rw [hfac] at hsplit1
      have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      have hek_eq : e k = -((t : ℂ) * ∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ m) := by
        have hmul0 : (t : ℂ) ^ k * (e k + (t : ℂ) * ∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ m) = 0 := by
          linear_combination hsplit1
        have hsum0 := (mul_eq_zero.mp hmul0).resolve_left htk_ne
        exact eq_neg_of_add_eq_zero_left hsum0
      rw [hek_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      calc
        ‖∑' m : ℕ, e (k + 1 + m) * (t : ℂ) ^ m‖
            ≤ ∑' m : ℕ, ‖e (k + 1 + m) * (t : ℂ) ^ m‖ := norm_tsum_le_tsum_norm htail_sum.norm
        _ ≤ C := by
            apply htail_sum.norm.tsum_le_tsum _ hsum_s
            intro m
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_le m) (norm_nonneg _)
    by_contra hne
    have hpos : 0 < ‖e k‖ := norm_pos_iff.mpr hne
    let t := min s (‖e k‖ / (2 * (C + 1)))
    have ht_pos : 0 < t := lt_min hs_pos (by positivity)
    have ht_le : t ≤ s := min_le_left _ _
    have ht_le2 : t ≤ ‖e k‖ / (2 * (C + 1)) := min_le_right _ _
    have h1 := hle t ht_pos ht_le
    have h2 : t * C ≤ ‖e k‖ / (2 * (C + 1)) * (C + 1) := by
      calc
        t * C ≤ (‖e k‖ / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right ht_le2 hC_nonneg
        _ ≤ (‖e k‖ / (2 * (C + 1))) * (C + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ‖e k‖ / (2 * (C + 1)) * (C + 1) = ‖e k‖ / 2 := by
      have : C + 1 ≠ 0 := by linarith
      field_simp
    linarith

private lemma cauchy_product_hasSum {a b : ℕ → ℂ} {z A B : ℂ}
    (ha : HasSum (fun k => a k * z ^ k) A) (ha_n : Summable (fun k => ‖a k * z ^ k‖))
    (hb : HasSum (fun k => b k * z ^ k) B) (hb_n : Summable (fun k => ‖b k * z ^ k‖)) :
    HasSum (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * z ^ k) (A * B) ∧
    Summable (fun k : ℕ => ‖(∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * z ^ k‖) := by
  let f : ℕ → ℂ := fun k => a k * z ^ k
  let g : ℕ → ℂ := fun k => b k * z ^ k
  have hsm : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    summable_mul_of_summable_norm (f := f) (g := g) ha_n hb_n
  have hprod : HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (A * B) := by
    have hval : (∑' p : ℕ × ℕ, f p.1 * g p.2) = A * B := by
      rw [← tsum_mul_tsum_of_summable_norm (f := f) (g := g) ha_n hb_n, ha.tsum_eq, hb.tsum_eq]
    rw [← hval]
    exact hsm.hasSum
  have hfib := hprod.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + p.2)
  have hfib_eq : ∀ k : ℕ,
      (∑' p : (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {k}, f p.1.1 * g p.1.2) =
      (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * z ^ k := by
    intro k
    let e : Fin (k + 1) ≃ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {k} :=
      { toFun := fun i => ⟨(i.1, k - i.1), by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega⟩
        invFun := fun p => ⟨p.1.1, by
          have hp := p.2
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
          omega⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun p => by
          have hp := p.2
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
          apply Subtype.ext
          ext
          · rfl
          · dsimp; omega }
    rw [← e.tsum_eq, tsum_fintype]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun i => f i * g (k - i)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [f, g]
    rw [show a i * z ^ i * (b (k - i) * z ^ (k - i)) = a i * b (k - i) * (z ^ i * z ^ (k - i)) by ring,
      ← pow_add, Nat.add_sub_of_le hik]
  have hmain : HasSum (fun k : ℕ => (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * z ^ k) (A * B) :=
    hfib.congr_fun (fun k => (hfib_eq k).symm)
  refine ⟨hmain, ?_⟩
  have hprod_n : Summable (fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖) :=
    summable_mul_of_summable_norm (f := fun i => ‖f i‖) (g := fun j => ‖g j‖)
      (by simp only [norm_norm]; exact ha_n) (by simp only [norm_norm]; exact hb_n)
  have hfib_n := hprod_n.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 + p.2)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hfib_n.summable
  let e : Fin (k + 1) ≃ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {k} :=
    { toFun := fun i => ⟨(i.1, k - i.1), by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega⟩
      invFun := fun p => ⟨p.1.1, by
        have hp := p.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        omega⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun p => by
        have hp := p.2
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        apply Subtype.ext
        ext
        · rfl
        · dsimp; omega }
  rw [← e.tsum_eq, tsum_fintype]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖f i‖ * ‖g (k - i)‖), Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp [f, g]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    show ‖z‖ ^ k = ‖z‖ ^ i * ‖z‖ ^ (k - i) by rw [← pow_add, Nat.add_sub_of_le hik]]
  linarith [le_refl (‖a i‖ * ‖b (k - i)‖ * (‖z‖ ^ i * ‖z‖ ^ (k - i)))]

private lemma cauchy_series_extract {f : ℂ → ℂ} {r₁ : NNReal} {B : ℝ}
    (hr₁ : 0 < r₁)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 r₁))
    (hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (r₁ : ℝ), ‖f z‖ ≤ B) :
    let c : ℕ → ℂ := fun m => cauchyPowerSeries f 0 r₁ m (fun _ => 1)
    (∀ m : ℕ, ‖c m‖ ≤ B * ((r₁ : ℝ)⁻¹) ^ m) ∧
    (∀ z : ℂ, ‖z‖ < (r₁ : ℝ) →
      HasSum (fun m : ℕ => c m * z ^ m) (f z) ∧
      Summable (fun m : ℕ => ‖c m * z ^ m‖)) := by
  intro c
  have hnorm_le : ∀ m : ℕ, ‖c m‖ ≤ B * ((r₁ : ℝ)⁻¹) ^ m := by
    intro m
    have h1 : ‖c m‖ ≤ ‖cauchyPowerSeries f 0 (r₁ : ℝ) m‖ := by
      have := (cauchyPowerSeries f 0 (r₁ : ℝ) m).le_opNorm (fun _ : Fin m => (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at this
      exact this
    have h2 := norm_cauchyPowerSeries_le f 0 (r₁ : ℝ) m
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcont : ContinuousOn (fun θ : ℝ => ‖f (circleMap 0 (r₁ : ℝ) θ)‖) (Set.uIcc 0 (2 * Real.pi)) := by
      have hsub : ∀ θ : ℝ, circleMap 0 (r₁ : ℝ) θ ∈ Metric.closedBall (0 : ℂ) (r₁ : ℝ) := fun θ =>
        Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 r₁.coe_nonneg θ)
      refine (hf.continuousOn.norm.comp (continuous_circleMap 0 (r₁ : ℝ)).continuousOn ?_)
      intro θ _
      rw [closure_ball (0 : ℂ) (NNReal.coe_ne_zero.mpr hr₁.ne')]
      exact hsub θ
    have hint : IntervalIntegrable (fun θ : ℝ => ‖f (circleMap 0 (r₁ : ℝ) θ)‖)
        MeasureTheory.volume 0 (2 * Real.pi) := hcont.intervalIntegrable
    have hmono : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 (r₁ : ℝ) θ)‖) ≤
        ∫ _θ in (0 : ℝ)..2 * Real.pi, B := by
      apply intervalIntegral.integral_mono_on h2pi hint intervalIntegrable_const
      intro θ _
      exact hbound _ (circleMap_mem_sphere 0 r₁.coe_nonneg θ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hdiv : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 (r₁ : ℝ) θ)‖) ≤ B := by
      have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
      rwa [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at this
    have hr1_abs : |(r₁ : ℝ)| = (r₁ : ℝ) := abs_of_nonneg r₁.coe_nonneg
    rw [hr1_abs] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hdiv (by positivity)))
  refine ⟨hnorm_le, fun z hz => ?_⟩
  have hps := hf.hasFPowerSeriesOnBall hr₁
  have hmem : z ∈ Metric.eball (0 : ℂ) (r₁ : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast hz
  have hhs := hps.hasSum hmem
  rw [zero_add] at hhs
  have hterm : ∀ m : ℕ, cauchyPowerSeries f 0 (r₁ : ℝ) m (fun _ => z) = c m * z ^ m := by
    intro m
    have h1 : (fun _ : Fin m => z) = (fun _ : Fin m => z • (1 : ℂ)) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [c, Finset.prod_const, mul_comm]
  refine ⟨hhs.congr_fun (fun m => (hterm m).symm), ?_⟩
  have hgeo : Summable (fun m : ℕ => B * (‖z‖ / (r₁ : ℝ)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one (NNReal.coe_pos.mpr hr₁)).mpr hz)).mul_left B
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeo
  rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv, ← inv_pow, ← mul_assoc]
  have h1 := mul_le_mul_of_nonneg_right (hnorm_le m) (pow_nonneg (norm_nonneg z) m)
  linarith [show B * ((r₁ : ℝ)⁻¹) ^ m * ‖z‖ ^ m = B * ‖z‖ ^ m * ((r₁ : ℝ)⁻¹) ^ m by ring]

private lemma forward_hasSum {ν x : ℝ} (hν : ∀ k : ℤ, ν ≠ (k : ℝ))
    (hx_pos : 0 < x) (hx_mem : x ∈ convSet |ν|) :
    HasSum (fun p : ℕ × ℕ ↦
      recipCoeff ν p.1 p.2 * (x / 2) ^ |ν| *
        ((x / 2) ^ 2) ^ p.1 * ((x / 2) ^ (2 * |ν|)) ^ p.2)
      (besselK ν x)⁻¹ := by
  set a := |ν|
  have ha_pos : 0 < a := abs_pos.mpr (by simpa using hν 0)
  have ha : ∀ k : ℤ, a ≠ (k : ℝ) := abs_ne_int hν
  set u := (x / 2) ^ 2
  set v := (x / 2) ^ (2 * a)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  obtain ⟨R₁, R₂, hR₁_gt, hR₂_gt, hR_bound⟩ := convSet_widen hx_mem
  have hR₁_pos : 0 < R₁ := lt_trans hu_pos hR₁_gt
  have hR₂_pos : 0 < R₂ := lt_trans hv_pos hR₂_gt
  let r₁ : NNReal := ⟨(u + R₁) / 2, by linarith⟩
  have hr₁_pos : (0 : NNReal) < r₁ := by exact_mod_cast (by linarith : (0 : ℝ) < (u + R₁) / 2)
  have hu_lt_r₁ : u < (r₁ : ℝ) := by change (x / 2) ^ 2 < ((x / 2) ^ 2 + R₁) / 2; linarith
  have hr₁_lt_R₁ : (r₁ : ℝ) < R₁ := by change ((x / 2) ^ 2 + R₁) / 2 < R₁; linarith
  have hP_ne_ball : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₁ : ℝ), seriesP a z ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hlt := hR_bound z (hz.trans hr₁_lt_R₁.le)
    intro h0
    rw [h0, norm_zero] at hlt
    linarith [mul_nonneg hR₂_pos.le (norm_nonneg (seriesQ a z))]
  have hP_min : ∃ δP > 0, ∀ z ∈ Metric.closedBall (0 : ℂ) (r₁ : ℝ), δP ≤ ‖seriesP a z‖ := by
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_closedBall (0 : ℂ) (r₁ : ℝ)).exists_isMinOn
        (Metric.nonempty_closedBall.mpr r₁.coe_nonneg)
        (differentiable_seriesP a).continuous.norm.continuousOn
    exact ⟨‖seriesP a z₀‖, norm_pos_iff.mpr (hP_ne_ball z₀ hz₀_mem), fun z hz => hz₀_min hz⟩
  obtain ⟨δP, hδP_pos, hδP_le⟩ := hP_min
  set M := δP⁻¹
  have hM_pos : 0 < M := inv_pos.mpr hδP_pos
  let h : ℕ → ℂ → ℂ := fun n z => (seriesQ a z) ^ n / (seriesP a z) ^ (n + 1)
  have hh_diff : ∀ n : ℕ, DiffContOnCl ℂ (h n) (Metric.ball 0 (r₁ : ℝ)) := by
    intro n
    have hdiff_cl : DifferentiableOn ℂ (h n) (Metric.closedBall 0 (r₁ : ℝ)) := by
      intro z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((differentiable_seriesQ a z).pow n).div
        ((differentiable_seriesP a z).pow (n + 1)) (pow_ne_zero _ (hP_ne_ball z hz)))
    refine ⟨hdiff_cl.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) (NNReal.coe_ne_zero.mpr hr₁_pos.ne')]
    exact hdiff_cl.continuousOn
  have hh_bound : ∀ n : ℕ, ∀ z ∈ Metric.sphere (0 : ℂ) (r₁ : ℝ),
      ‖h n z‖ ≤ M * (R₂⁻¹) ^ n := by
    intro n z hz
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) (r₁ : ℝ) := Metric.sphere_subset_closedBall hz
    have hz_le : ‖z‖ ≤ R₁ := by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      linarith
    have hP_pos : 0 < ‖seriesP a z‖ := norm_pos_iff.mpr (hP_ne_ball z hz_cl)
    have h1 : ‖seriesP a z‖⁻¹ ≤ M := inv_anti₀ hδP_pos (hδP_le z hz_cl)
    have h2 : ‖seriesQ a z‖ / ‖seriesP a z‖ ≤ R₂⁻¹ := by
      rw [div_le_iff₀ hP_pos]
      have hlt := hR_bound z hz_le
      have := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hR₂_pos.le)
      rwa [inv_mul_cancel_left₀ hR₂_pos.ne'] at this
    dsimp [h]
    rw [norm_div, norm_pow, norm_pow, pow_succ, ← div_div, ← div_pow, div_eq_mul_inv, mul_comm]
    exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) hM_pos.le
  let α : ℕ → ℕ → ℂ := fun n m => cauchyPowerSeries (h n) 0 (r₁ : ℝ) m (fun _ => 1)
  have hα_ext : ∀ n : ℕ,
      (∀ m : ℕ, ‖α n m‖ ≤ M * (R₂⁻¹) ^ n * ((r₁ : ℝ)⁻¹) ^ m) ∧
      (∀ z : ℂ, ‖z‖ < (r₁ : ℝ) →
        HasSum (fun m : ℕ => α n m * z ^ m) (h n z) ∧
        Summable (fun m : ℕ => ‖α n m * z ^ m‖)) :=
    fun n => cauchy_series_extract hr₁_pos (hh_diff n) (hh_bound n)
  have hα_eq : ∀ n m : ℕ, α n m = (recipNormCoeff a m n : ℂ) := by
    intro n
    induction n with
    | zero =>
      have hP0_id : ∀ z : ℂ, ‖z‖ < (r₁ : ℝ) → seriesP a z * h 0 z = 1 := by
        intro z hz
        dsimp [h]
        have hPz : seriesP a z ≠ 0 := hP_ne_ball z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le)
        simp [hPz]
      have hprod_rel : ∀ m : ℕ,
          (∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α 0 (m - i)) =
          (if m = 0 then (1 : ℂ) else 0) := by
        have hdiff_zero : ∀ z : ℂ, ‖z‖ < (r₁ : ℝ) →
            HasSum (fun m : ℕ =>
              ((∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α 0 (m - i)) -
                (if m = 0 then (1 : ℂ) else 0)) * z ^ m) 0 ∧
            Summable (fun m : ℕ =>
              ‖((∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α 0 (m - i)) -
                (if m = 0 then (1 : ℂ) else 0)) * z ^ m‖) := by
          intro z hz
          have hP_hs : HasSum (fun k => (normP a k : ℂ) * z ^ k) (seriesP a z) :=
            (summable_normP_mul_pow a z).of_norm.hasSum
          obtain ⟨h0_hs, h0_n⟩ := (hα_ext 0).2 z hz
          obtain ⟨hcp, hcp_n⟩ := cauchy_product_hasSum hP_hs (summable_normP_mul_pow a z) h0_hs h0_n
          rw [hP0_id z hz] at hcp
          have h1_hs : HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) * z ^ m) 1 := by
            have : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) 1 :=
              hasSum_ite_eq (0 : ℕ) (1 : ℂ)
            refine this.congr_fun (fun m => ?_)
            split_ifs with hm
            · subst hm; simp
            · simp
          have h1_n : Summable (fun m : ℕ => ‖(if m = 0 then (1 : ℂ) else 0) * z ^ m‖) :=
            h1_hs.summable.norm
          refine ⟨?_, ?_⟩
          · have hsub := hcp.sub h1_hs
            rw [sub_self] at hsub
            exact hsub.congr_fun (fun m => by ring)
          · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hcp_n.add h1_n)
            rw [sub_mul]
            exact norm_sub_le _ _
        have he0 := eq_zero_of_hasSum_pow_zero (NNReal.coe_pos.mpr hr₁_pos)
          (fun z hz => (hdiff_zero z hz).2) (fun z hz => (hdiff_zero z hz).1)
        intro m
        exact sub_eq_zero.mp (he0 m)
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        cases m with
        | zero =>
          have h0 := hprod_rel 0
          simp [normP_zero ha] at h0
          simpa [recipNormCoeff] using h0
        | succ m =>
          have hm1 := hprod_rel (m + 1)
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hm1
          rw [Finset.sum_range_succ'] at hm1
          simp only [Nat.sub_zero, normP_zero ha, Complex.ofReal_one, one_mul] at hm1
          have hαm : α 0 (m + 1) =
              - ∑ i ∈ Finset.range (m + 1), (normP a (i + 1) : ℂ) * α 0 (m - i) := by
            have : α 0 (m + 1) + ∑ i ∈ Finset.range (m + 1), (normP a (i + 1) : ℂ) * α 0 (m + 1 - (i + 1)) = 0 := by
              linear_combination hm1
            have hsub : ∀ i, m + 1 - (i + 1) = m - i := fun i => by omega
            simp only [hsub] at this
            exact eq_neg_of_add_eq_zero_left this
          rw [hαm, recipNormCoeff]
          push_cast
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [ihm (m - i) (by omega)]
    | succ n ihn =>
      have hPn_id : ∀ z : ℂ, ‖z‖ < (r₁ : ℝ) → seriesP a z * h (n + 1) z = seriesQ a z * h n z := by
        intro z hz
        dsimp [h]
        have hPz : seriesP a z ≠ 0 := hP_ne_ball z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.le)
        rw [pow_succ (seriesQ a z) n, pow_succ (seriesP a z) (n + 1)]
        field_simp [hPz]
      have hprod_rel : ∀ m : ℕ,
          (∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α (n + 1) (m - i)) =
          (∑ i ∈ Finset.range (m + 1), (normQ a i : ℂ) * α n (m - i)) := by
        have hdiff_zero : ∀ z : ℂ, ‖z‖ < (r₁ : ℝ) →
            HasSum (fun m : ℕ =>
              ((∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α (n + 1) (m - i)) -
                (∑ i ∈ Finset.range (m + 1), (normQ a i : ℂ) * α n (m - i))) * z ^ m) 0 ∧
            Summable (fun m : ℕ =>
              ‖((∑ i ∈ Finset.range (m + 1), (normP a i : ℂ) * α (n + 1) (m - i)) -
                (∑ i ∈ Finset.range (m + 1), (normQ a i : ℂ) * α n (m - i))) * z ^ m‖) := by
          intro z hz
          have hP_hs : HasSum (fun k => (normP a k : ℂ) * z ^ k) (seriesP a z) :=
            (summable_normP_mul_pow a z).of_norm.hasSum
          have hQ_hs : HasSum (fun k => (normQ a k : ℂ) * z ^ k) (seriesQ a z) :=
            (summable_normQ_mul_pow a z).of_norm.hasSum
          obtain ⟨h1_hs, h1_n⟩ := (hα_ext (n + 1)).2 z hz
          obtain ⟨h0_hs, h0_n⟩ := (hα_ext n).2 z hz
          obtain ⟨hcp1, hcp1_n⟩ := cauchy_product_hasSum hP_hs (summable_normP_mul_pow a z) h1_hs h1_n
          obtain ⟨hcp0, hcp0_n⟩ := cauchy_product_hasSum hQ_hs (summable_normQ_mul_pow a z) h0_hs h0_n
          rw [hPn_id z hz] at hcp1
          refine ⟨?_, ?_⟩
          · have hsub := hcp1.sub hcp0
            rw [sub_self] at hsub
            exact hsub.congr_fun (fun m => by ring)
          · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hcp1_n.add hcp0_n)
            rw [sub_mul]
            exact norm_sub_le _ _
        have he0 := eq_zero_of_hasSum_pow_zero (NNReal.coe_pos.mpr hr₁_pos)
          (fun z hz => (hdiff_zero z hz).2) (fun z hz => (hdiff_zero z hz).1)
        intro m
        exact sub_eq_zero.mp (he0 m)
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        cases m with
        | zero =>
          have h0 := hprod_rel 0
          simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, normP_zero ha,
            Complex.ofReal_one, one_mul] at h0
          rw [h0, ihn 0, recipNormCoeff]
          push_cast; rfl
        | succ m =>
          have hm1 := hprod_rel (m + 1)
          rw [Finset.sum_range_succ' (fun i => (normP a i : ℂ) * α (n + 1) (m + 1 - i)) (m + 1)] at hm1
          simp only [Nat.sub_zero, normP_zero ha, Complex.ofReal_one, one_mul] at hm1
          have hsub : ∀ i, m + 1 - (i + 1) = m - i := fun i => by omega
          simp only [hsub] at hm1
          have hαm : α (n + 1) (m + 1) =
              (∑ i ∈ Finset.range (m + 2), (normQ a i : ℂ) * α n (m + 1 - i)) -
              (∑ i ∈ Finset.range (m + 1), (normP a (i + 1) : ℂ) * α (n + 1) (m - i)) := by
            linear_combination hm1
          rw [hαm, recipNormCoeff]
          push_cast
          congr 1
          · apply Finset.sum_congr rfl
            intro i _
            rw [ihn (m + 1 - i)]
          · apply Finset.sum_congr rfl
            intro i hi
            rw [ihm (m - i) (by omega)]
  have hsum_norm : Summable (fun p : ℕ × ℕ =>
      ‖(recipNormCoeff a p.1 p.2 : ℂ) * (u : ℂ) ^ p.1 * (v : ℂ) ^ p.2‖) := by
    have hgu : Summable (fun m : ℕ => (u / (r₁ : ℝ)) ^ m) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one (NNReal.coe_pos.mpr hr₁_pos)).mpr hu_lt_r₁)
    have hgv : Summable (fun n : ℕ => (v / R₂) ^ n) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one hR₂_pos).mpr hR₂_gt)
    have hprod_g : Summable (fun p : ℕ × ℕ => M * ((u / (r₁ : ℝ)) ^ p.1 * (v / R₂) ^ p.2)) :=
      (summable_mul_of_summable_norm
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)] using hgu)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)] using hgv)).mul_left M
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hprod_g
    rw [← hα_eq p.2 p.1, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu_pos, abs_of_pos hv_pos]
    have h1 := (hα_ext p.2).1 p.1
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hu_pos.le p.1))
      (pow_nonneg hv_pos.le p.2)
    have heq : M * (R₂⁻¹) ^ p.2 * ((r₁ : ℝ)⁻¹) ^ p.1 * u ^ p.1 * v ^ p.2 =
        M * ((u / (r₁ : ℝ)) ^ p.1 * (v / R₂) ^ p.2) := by
      rw [div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
      ring
    linarith
  have hrow : ∀ n : ℕ,
      HasSum (fun m : ℕ => (recipNormCoeff a m n : ℂ) * (u : ℂ) ^ m * (v : ℂ) ^ n)
        (h n (u : ℂ) * (v : ℂ) ^ n) := by
    intro n
    have hu_lt : ‖(u : ℂ)‖ < (r₁ : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      exact hu_lt_r₁
    have hhs := ((hα_ext n).2 (u : ℂ) hu_lt).1.mul_right ((v : ℂ) ^ n)
    refine hhs.congr_fun (fun m => ?_)
    rw [← hα_eq n m]
  have hPu_ne : seriesP a (u : ℂ) ≠ 0 :=
    hP_ne_ball (u : ℂ) (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu_pos]; exact hu_lt_r₁.le)
  have hratio_lt : ‖seriesQ a (u : ℂ) / seriesP a (u : ℂ) * (v : ℂ)‖ < 1 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos,
      div_mul_eq_mul_div, mul_comm, div_lt_one (norm_pos_iff.mpr hPu_ne)]
    exact hx_mem.2 (u : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos])
  have hcol : HasSum (fun n : ℕ => h n (u : ℂ) * (v : ℂ) ^ n)
      ((seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ))⁻¹) := by
    have hgeo := (hasSum_geometric_of_norm_lt_one hratio_lt).mul_left (seriesP a (u : ℂ))⁻¹
    have hval : (seriesP a (u : ℂ))⁻¹ * (1 - seriesQ a (u : ℂ) / seriesP a (u : ℂ) * (v : ℂ))⁻¹ =
        (seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ))⁻¹ := by
      have hne1 : seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ) ≠ 0 := by
        intro h0
        have h1 : seriesP a (u : ℂ) = (v : ℂ) * seriesQ a (u : ℂ) := sub_eq_zero.mp h0
        have h2 := hx_mem.2 (u : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos])
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos] at h2
        exact lt_irrefl _ h2
      field_simp [hPu_ne, hne1]
    rw [hval] at hgeo
    refine hgeo.congr_fun (fun n => ?_)
    dsimp [h]
    rw [mul_pow, div_pow, pow_succ]
    field_simp [hPu_ne]
  let e : (Σ _ : ℕ, ℕ) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, m⟩ => (m, n)
      invFun := fun ⟨m, n⟩ => ⟨n, m⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdouble_C : HasSum (fun p : ℕ × ℕ => (recipNormCoeff a p.1 p.2 : ℂ) * (u : ℂ) ^ p.1 * (v : ℂ) ^ p.2)
      ((seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ))⁻¹) := by
    have hsig := hcol.sigma_of_hasSum hrow (e.summable_iff.mpr hsum_norm.of_norm)
    exact (e.hasSum_iff).mp hsig
  have hK_eq := besselK_eq_seriesPQ hν hx_pos
  have hdenom_ne : seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ) ≠ 0 := by
    intro h0
    have h1 : seriesP a (u : ℂ) = (v : ℂ) * seriesQ a (u : ℂ) := sub_eq_zero.mp h0
    have h2 := hx_mem.2 (u : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos])
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos] at h2
    exact lt_irrefl _ h2
  have hinv_C : (((besselK ν x)⁻¹ : ℝ) : ℂ) =
      (((2 / Real.Gamma a) * (x / 2) ^ a : ℝ) : ℂ) *
        (seriesP a (u : ℂ) - (v : ℂ) * seriesQ a (u : ℂ))⁻¹ := by
    rw [Complex.ofReal_inv, hK_eq]
    have hxpow_inv : ((x / 2) ^ (-a) : ℝ)⁻¹ = (x / 2) ^ a := by
      rw [Real.rpow_neg (by positivity), inv_inv]
    rw [mul_inv_rev, mul_comm _ (((Real.Gamma a / 2 * (x / 2) ^ (-a)) : ℝ) : ℂ)⁻¹]
    congr 1
    rw [← Complex.ofReal_inv, mul_inv_rev, inv_div, hxpow_inv]
    push_cast
    ring
  have hfinal_C : HasSum (fun p : ℕ × ℕ =>
      ((recipCoeff ν p.1 p.2 * (x / 2) ^ a * u ^ p.1 * v ^ p.2 : ℝ) : ℂ))
      (((besselK ν x)⁻¹ : ℝ) : ℂ) := by
    rw [hinv_C]
    refine (hdouble_C.mul_left (((2 / Real.Gamma a) * (x / 2) ^ a : ℝ) : ℂ)).congr_fun (fun p => ?_)
    unfold recipCoeff
    push_cast
    ring
  exact Complex.hasSum_ofReal.mp hfinal_C

private lemma recipNormCoeff_cauchy_eq {a : ℝ} (ha : ∀ k : ℤ, a ≠ (k : ℝ)) :
    (∀ m : ℕ, (∑ i ∈ Finset.range (m + 2), normP a i * recipNormCoeff a (m + 1 - i) 0) = 0) ∧
    (∀ m n : ℕ,
      (∑ i ∈ Finset.range (m + 1), normP a i * recipNormCoeff a (m - i) (n + 1)) -
      (∑ i ∈ Finset.range (m + 1), normQ a i * recipNormCoeff a (m - i) n) = 0) := by
  refine ⟨fun m => ?_, fun m n => ?_⟩
  · rw [Finset.sum_range_succ', Nat.sub_zero, normP_zero ha, one_mul, recipNormCoeff]
    have hsub : ∀ i, m + 1 - (i + 1) = m - i := fun i => by omega
    simp only [hsub]
    ring
  · cases m with
    | zero =>
      simp [normP_zero ha, recipNormCoeff]
    | succ m =>
      rw [Finset.sum_range_succ' (fun i => normP a i * recipNormCoeff a (m + 1 - i) (n + 1)) (m + 1),
        Nat.sub_zero, normP_zero ha, one_mul, recipNormCoeff]
      have hsub : ∀ i, m + 1 - (i + 1) = m - i := fun i => by omega
      simp only [hsub]
      ring

private lemma summable_implies_mem_convSet {ν x : ℝ} (hν : ∀ k : ℤ, ν ≠ (k : ℝ))
    (hx_pos : 0 < x)
    (hs : Summable (fun p : ℕ × ℕ ↦
      recipCoeff ν p.1 p.2 * (x / 2) ^ |ν| *
        ((x / 2) ^ 2) ^ p.1 * ((x / 2) ^ (2 * |ν|)) ^ p.2)) :
    x ∈ convSet |ν| := by
  set a := |ν|
  have ha_pos : 0 < a := abs_pos.mpr (by simpa using hν 0)
  have ha : ∀ k : ℤ, a ≠ (k : ℝ) := abs_ne_int hν
  set u := (x / 2) ^ 2
  set v := (x / 2) ^ (2 * a)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have hscale_ne : (2 / Real.Gamma a) * (x / 2) ^ a ≠ 0 := by
    have h1 : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
    have h2 : 0 < (x / 2) ^ a := Real.rpow_pos_of_pos (by positivity) a
    positivity
  have hS_real : Summable (fun p : ℕ × ℕ => recipNormCoeff a p.1 p.2 * u ^ p.1 * v ^ p.2) := by
    have h1 := hs.mul_left ((2 / Real.Gamma a) * (x / 2) ^ a)⁻¹
    refine h1.congr (fun p => ?_)
    unfold recipCoeff
    have : ((2 / Real.Gamma a) * (x / 2) ^ a)⁻¹ *
        ((2 / Real.Gamma a) * recipNormCoeff a p.1 p.2 * (x / 2) ^ a * u ^ p.1 * v ^ p.2) =
        (((2 / Real.Gamma a) * (x / 2) ^ a)⁻¹ * ((2 / Real.Gamma a) * (x / 2) ^ a)) *
        (recipNormCoeff a p.1 p.2 * u ^ p.1 * v ^ p.2) := by ring
    rw [this, inv_mul_cancel₀ hscale_ne, one_mul]
  have hS_norm : Summable (fun p : ℕ × ℕ => |recipNormCoeff a p.1 p.2| * u ^ p.1 * v ^ p.2) := by
    refine hS_real.norm.congr (fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hu_pos p.1),
      abs_of_pos (pow_pos hv_pos p.2)]
  have hno_zero : ∀ z w : ℂ, ‖z‖ ≤ u → ‖w‖ ≤ v → seriesP a z - w * seriesQ a z ≠ 0 := by
    intro z w hz hw
    let G_term : ℕ × ℕ → ℂ := fun p => (recipNormCoeff a p.1 p.2 : ℂ) * z ^ p.1 * w ^ p.2
    have hG_norm : Summable (fun p : ℕ × ℕ => ‖G_term p‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hS_norm
      dsimp [G_term]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz p.1) (abs_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg w) hw p.2) (by positivity) (by positivity)
    let A_term : ℕ ⊕ ℕ → ℂ :=
      Sum.elim (fun i => (normP a i : ℂ) * z ^ i) (fun i => -(w * ((normQ a i : ℂ) * z ^ i)))
    have hA_hs : HasSum A_term (seriesP a z - w * seriesQ a z) := by
      rw [sub_eq_add_neg]
      apply HasSum.sum
      · exact (summable_normP_mul_pow a z).of_norm.hasSum
      · exact ((summable_normQ_mul_pow a z).of_norm.hasSum.mul_left w).neg
    have hA_norm : Summable (fun s : ℕ ⊕ ℕ => ‖A_term s‖) := by
      apply Summable.sum
      · exact summable_normP_mul_pow a z
      · refine ((summable_normQ_mul_pow a z).mul_left ‖w‖).congr (fun i => ?_)
        simp [A_term]
    have hprod := hA_hs.mul hG_norm.of_norm.hasSum (summable_mul_of_summable_norm hA_norm hG_norm)
    let deg2 : (ℕ ⊕ ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun q =>
      match q.1 with
      | .inl i => (i + q.2.1, q.2.2)
      | .inr i => (i + q.2.1, q.2.2 + 1)
    have hfib := hprod.tsum_fiberwise deg2
    obtain ⟨hcauchy0, hcauchyn⟩ := recipNormCoeff_cauchy_eq ha
    have hfib_val : ∀ p : ℕ × ℕ,
        (∑' q : deg2 ⁻¹' {p}, A_term q.1.1 * G_term q.1.2) = if p = (0, 0) then 1 else 0 := by
      rintro ⟨m, n⟩
      cases n with
      | zero =>
        cases m with
        | zero =>
          let e : Unit ≃ deg2 ⁻¹' {(0, 0)} :=
            { toFun := fun _ => ⟨(.inl 0, (0, 0)), rfl⟩
              invFun := fun _ => ()
              left_inv := fun _ => rfl
              right_inv := fun q => by
                rcases q with ⟨⟨s, ⟨m', n'⟩⟩, hq⟩
                cases s with
                | inl i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  have hi : i = 0 := by omega
                  have hm' : m' = 0 := by omega
                  have hn' : n' = 0 := by omega
                  subst hi; subst hm'; subst hn'; rfl
                | inr i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  omega }
          rw [← e.tsum_eq, tsum_fintype]
          simp [e, A_term, G_term, normP_zero ha, recipNormCoeff]
        | succ m =>
          let e : Fin (m + 2) ≃ deg2 ⁻¹' {(m + 1, 0)} :=
            { toFun := fun i => ⟨(.inl i.1, (m + 1 - i.1, 0)), by
                simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq, and_true]
                omega⟩
              invFun := fun q => ⟨match q.1.1 with | .inl i => i | .inr i => i, by
                rcases q with ⟨⟨s, ⟨m', n'⟩⟩, hq⟩
                cases s with
                | inl i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  dsimp; omega
                | inr i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  omega⟩
              left_inv := fun i => by ext; rfl
              right_inv := fun q => by
                rcases q with ⟨⟨s, ⟨m', n'⟩⟩, hq⟩
                cases s with
                | inl i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  have hm' : m' = m + 1 - i := by omega
                  have hn' : n' = 0 := by omega
                  subst hm'; subst hn'; rfl
                | inr i =>
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                  omega }
          rw [← e.tsum_eq, tsum_fintype]
          have hne : ((m + 1, 0) : ℕ × ℕ) ≠ (0, 0) := by simp
          rw [if_neg hne]
          have h1 : (∑ i : Fin (m + 2), A_term (e i).1.1 * G_term (e i).1.2) =
              ((∑ i ∈ Finset.range (m + 2), normP a i * recipNormCoeff a (m + 1 - i) 0 : ℝ) : ℂ) *
                z ^ (m + 1) := by
            dsimp only [e, Equiv.coe_fn_mk]
            rw [Fin.sum_univ_eq_sum_range (fun i => A_term (.inl i) * G_term (m + 1 - i, 0))]
            push_cast
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            dsimp [A_term, G_term]
            rw [pow_zero, mul_one,
              show (normP a i : ℂ) * z ^ i * ((recipNormCoeff a (m + 1 - i) 0 : ℂ) * z ^ (m + 1 - i)) =
                (normP a i : ℂ) * (recipNormCoeff a (m + 1 - i) 0 : ℂ) * (z ^ i * z ^ (m + 1 - i)) by ring,
              ← pow_add, Nat.add_sub_of_le him]
          rw [h1, hcauchy0 m, Complex.ofReal_zero, zero_mul]
      | succ n =>
        let e : Fin (m + 1) ⊕ Fin (m + 1) ≃ deg2 ⁻¹' {(m, n + 1)} :=
          { toFun := fun x => match x with
              | .inl i => ⟨(.inl i.1, (m - i.1, n + 1)), by
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq, and_true]
                  omega⟩
              | .inr i => ⟨(.inr i.1, (m - i.1, n)), by
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq, and_true]
                  omega⟩
            invFun := fun q =>
              match hq1 : q.1.1 with
              | .inl i => .inl ⟨i, by
                  have hq := q.2
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, hq1, Prod.mk.injEq] at hq
                  omega⟩
              | .inr i => .inr ⟨i, by
                  have hq := q.2
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, hq1, Prod.mk.injEq] at hq
                  omega⟩
            left_inv := fun x => by cases x <;> rfl
            right_inv := fun q => by
              rcases q with ⟨⟨s, ⟨m', n'⟩⟩, hq⟩
              cases s with
              | inl i =>
                simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                have hm' : m' = m - i := by omega
                have hn' : n' = n + 1 := by omega
                subst hm'; subst hn'; rfl
              | inr i =>
                simp only [Set.mem_preimage, Set.mem_singleton_iff, deg2, Prod.mk.injEq] at hq
                have hm' : m' = m - i := by omega
                have hn' : n' = n := by omega
                subst hm'; subst hn'; rfl }
        rw [← e.tsum_eq, tsum_fintype, Fintype.sum_sum_type]
        have hne : ((m, n + 1) : ℕ × ℕ) ≠ (0, 0) := by simp
        rw [if_neg hne]
        have h1 : (∑ i : Fin (m + 1), A_term (e (.inl i)).1.1 * G_term (e (.inl i)).1.2) =
            ((∑ i ∈ Finset.range (m + 1), normP a i * recipNormCoeff a (m - i) (n + 1) : ℝ) : ℂ) *
              z ^ m * w ^ (n + 1) := by
          dsimp only [e, Equiv.coe_fn_mk]
          rw [Fin.sum_univ_eq_sum_range (fun i => A_term (.inl i) * G_term (m - i, n + 1))]
          push_cast
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          dsimp [A_term, G_term]
          rw [show (normP a i : ℂ) * z ^ i * ((recipNormCoeff a (m - i) (n + 1) : ℂ) * z ^ (m - i) * w ^ (n + 1)) =
              (normP a i : ℂ) * (recipNormCoeff a (m - i) (n + 1) : ℂ) * (z ^ i * z ^ (m - i)) * w ^ (n + 1) by ring,
            ← pow_add, Nat.add_sub_of_le him]
        have h2 : (∑ i : Fin (m + 1), A_term (e (.inr i)).1.1 * G_term (e (.inr i)).1.2) =
            -(((∑ i ∈ Finset.range (m + 1), normQ a i * recipNormCoeff a (m - i) n : ℝ) : ℂ) *
              z ^ m * w ^ (n + 1)) := by
          dsimp only [e, Equiv.coe_fn_mk]
          rw [Fin.sum_univ_eq_sum_range (fun i => A_term (.inr i) * G_term (m - i, n))]
          push_cast
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          dsimp [A_term, G_term]
          rw [pow_succ w n,
            show -(w * ((normQ a i : ℂ) * z ^ i)) * ((recipNormCoeff a (m - i) n : ℂ) * z ^ (m - i) * w ^ n) =
              -((normQ a i : ℂ) * (recipNormCoeff a (m - i) n : ℂ) * (z ^ i * z ^ (m - i)) * (w ^ n * w)) by ring,
            ← pow_add, Nat.add_sub_of_le him]
        rw [h1, h2]
        have hc := hcauchyn m n
        have hcC : ((∑ i ∈ Finset.range (m + 1), normP a i * recipNormCoeff a (m - i) (n + 1) : ℝ) : ℂ) -
            ((∑ i ∈ Finset.range (m + 1), normQ a i * recipNormCoeff a (m - i) n : ℝ) : ℂ) = 0 := by
          exact_mod_cast hc
        linear_combination hcC * (z ^ m * w ^ (n + 1))
    have h1 : HasSum (fun p : ℕ × ℕ => if p = (0, 0) then (1 : ℂ) else 0)
        ((seriesP a z - w * seriesQ a z) * ∑' p, G_term p) :=
      hfib.congr_fun (fun p => (hfib_val p).symm)
    have h2 : HasSum (fun p : ℕ × ℕ => if p = (0, 0) then (1 : ℂ) else 0) 1 :=
      hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℂ)
    have heq1 : (seriesP a z - w * seriesQ a z) * ∑' p, G_term p = 1 :=
      h1.unique h2
    intro h0
    rw [h0, zero_mul] at heq1
    exact zero_ne_one heq1
  refine ⟨hx_pos, fun z hz => ?_⟩
  by_contra hnot
  push Not at hnot
  by_cases hQz : seriesQ a z = 0
  · rw [hQz, norm_zero, mul_zero] at hnot
    have hPz : seriesP a z = 0 := norm_le_zero_iff.mp hnot
    exact hno_zero z 0 hz (by rw [norm_zero]; positivity) (by simp [hPz, hQz])
  · let w := seriesP a z / seriesQ a z
    have hw : ‖w‖ ≤ v := by
      dsimp [w]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hQz)]
      simpa [v, mul_comm] using hnot
    have h0 : seriesP a z - w * seriesQ a z = 0 := by
      dsimp [w]
      rw [div_mul_cancel₀ _ hQz, sub_self]
    exact hno_zero z w hz hw h0

end

end OMA.P_mo_438749_c3

theorem OMA.solution : type_of% @OMA.S_mo_438749_c3.main := by
  intro ν _ hν
  have ha_pos : 0 < |ν| := abs_pos.mpr (by simpa using hν 0)
  have ha : ∀ k : ℤ, |ν| ≠ (k : ℝ) := OMA.P_mo_438749_c3.abs_ne_int hν
  have hR_pos : 0 < convRadius ν := by
    obtain ⟨x₀, hx₀⟩ := OMA.P_mo_438749_c3.convSet_nonempty ha_pos ha
    exact lt_of_lt_of_le hx₀.1 (le_csSup (OMA.P_mo_438749_c3.convSet_bddAbove ha_pos ha) hx₀)
  refine ⟨hR_pos, ?_, ?_⟩
  · intro x hx0 hxr
    have hmem : x ∈ OMA.P_mo_438749_c3.convSet |ν| :=
      OMA.P_mo_438749_c3.mem_convSet_of_lt_sSup ha_pos ha hx0 hxr
    exact OMA.P_mo_438749_c3.forward_hasSum hν hx0 hmem
  · intro x hxr hs
    have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hxr
    have hmem : x ∈ OMA.P_mo_438749_c3.convSet |ν| :=
      OMA.P_mo_438749_c3.summable_implies_mem_convSet hν hx_pos hs
    exact OMA.P_mo_438749_c3.not_mem_convSet_of_sSup_le ha_pos ha hxr hmem
