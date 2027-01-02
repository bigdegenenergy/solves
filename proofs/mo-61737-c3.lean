import OMAStatements.S_mo_61737_c3

/-!
Proof of OMA.S_mo_61737_c3.main.

The cusp distance, cusp collar agreement, cusp collar formula, and half-plane unique-differentiability
lemmas are adapted from mo-61737-c2. All remaining parts (naive y-derivative, one-point conformal
compactification obstruction, funnel boundary defining function, cusp collapsing versus funnel
divergence on M, and the complete analysis of the model (0, ∞) × S¹ under inversion t = 1/x)
are proved here.
-/

open OMA.S_mo_61737_c3 Set Metric Filter Topology
open scoped UpperHalfPlane ContDiff

namespace OMA.P_mo_61737_c3

variable {M : Type} [MetricSpace M]

/-! Part 1a–1b: Cusp distance and circle compactification (adapted from mo-61737-c2) -/

lemma cusp_depth (S : Surface M) (z : ℍ) (hz : S.Y ≤ z.im) :
    infDist (S.c.proj z) S.K = Real.log z.im - Real.log S.Y := by
  let b := point z.re S.Y S.pos
  have hb : S.c.proj b ∈ S.K := (S.cuspRim b le_rfl).2 rfl
  apply le_antisymm
  · calc
      _ ≤ dist (S.c.proj z) (S.c.proj b) := infDist_le_dist_of_mem hb
      _ ≤ dist z b := S.c.short z b
      _ = _ := by
        rw [UpperHalfPlane.dist_of_re_eq (show z.re = b.re from rfl), Real.dist_eq]
        exact abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log S.pos hz))
  · apply (le_infDist ⟨_, hb⟩).2
    intro p hp
    obtain ⟨w, rfl, hw⟩ := S.c.liftMin z p
    have hY : w.im ≤ S.Y := by
      by_contra! h
      exact h.ne' ((S.cuspRim w h.le).1 hp)
    calc
      _ ≤ Real.log z.im - Real.log w.im :=
        sub_le_sub_left (Real.log_le_log w.im_pos hY) _
      _ ≤ dist (Real.log z.im) (Real.log w.im) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      _ ≤ dist z w := UpperHalfPlane.dist_log_im_le z w
      _ = _ := hw

lemma cusp_rho_formula (S : Surface M) (z : ℍ) (hz : S.Y ≤ z.im) :
    rho S (S.c.proj z) = S.Y / z.im := by
  unfold rho
  rw [cusp_depth S z hz, neg_sub, Real.exp_sub, Real.exp_log S.pos, Real.exp_log z.im_pos]

lemma cusp_agrees (S : Surface M) (z : ℍ) (hz : S.Y ≤ z.im) :
    collar S z.re (1 / z.im) = rho S (S.c.proj z) := by
  have ht := one_div_pos.mpr z.im_pos
  unfold collar cuspPoint
  rw [dif_pos ht]
  let w := point (AddCircle.equivIco 1 0 (z.re : Angle)).val (1 / (1 / z.im))
    (one_div_pos.mpr ht)
  have hw : w.im = z.im := one_div_one_div _
  exact congrArg (rho S) ((S.cuspFibres w z (hz.trans hw.ge) hz).2
    ⟨AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (z.re : Angle)), hw⟩)

lemma cusp_formula (S : Surface M) (θ : Angle) (t : ℝ) (ht : 0 ≤ t) (htY : t ≤ 1 / S.Y) :
    collar S θ t = S.Y * t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [collar]
  let z := point (AddCircle.equivIco 1 0 θ).val (1 / t) (one_div_pos.mpr h)
  have hz : S.Y ≤ z.im := by
    change S.Y ≤ 1 / t
    simpa only [one_div_one_div] using one_div_le_one_div_of_le h htY
  unfold collar cuspPoint
  rw [dif_pos h]
  rw [cusp_rho_formula S z hz]
  change S.Y / (1 / t) = S.Y * t
  simp

lemma unique_half : UniqueDiffOn ℝ half := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear 0
  · refine ⟨(0, 1), mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1), 0 < q.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h.mono fun _ hq => hq.le

lemma unique_modelHalf : UniqueDiffOn ℝ modelHalf := by
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0
  · refine ⟨(1, 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (1, 0), 0 < q.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h.mono fun _ hq => hq.le

lemma naive_y_deriv (S : Surface M) :
    (∀ y : ℝ, S.Y ≤ y → HasDerivAt (fun u : ℝ => S.Y / u) (-S.Y / y ^ 2) y) ∧
    Tendsto (fun y : ℝ => -S.Y / y ^ 2) atTop (𝓝 0) := by
  constructor
  · intro y hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le S.pos hy).ne'
    have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy0
    have h2 := h1.const_mul S.Y
    have hfun : (fun u : ℝ => S.Y / u) = (fun u : ℝ => S.Y * u⁻¹) := by
      ext u; exact div_eq_mul_inv S.Y u
    have hd : -S.Y / y ^ 2 = S.Y * -(y ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]; ring
    rw [hfun, hd]
    exact h2
  · have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h0 : Tendsto (fun y : ℝ => (-S.Y) * (y ^ 2)⁻¹) atTop (𝓝 ((-S.Y) * 0)) :=
      (tendsto_inv_atTop_zero.comp hsq).const_mul (-S.Y)
    simpa [div_eq_mul_inv] using h0

/-! Part 1c: One-point conformal compactification obstruction -/

lemma exp_diskLift (w : ℂ) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    Complex.exp (2 * Real.pi * Complex.I * (diskLift w hw0 hw1 : ℂ)) = w := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have hcoe : (diskLift w hw0 hw1 : ℂ) =
      ↑(Complex.arg w / (2 * Real.pi)) + ↑(-Real.log ‖w‖ / (2 * Real.pi)) * Complex.I := by
    simpa [diskLift, point] using (Complex.re_add_im (diskLift w hw0 hw1 : ℂ)).symm
  have hmul : 2 * (Real.pi : ℂ) * Complex.I * (diskLift w hw0 hw1 : ℂ) =
      ↑(Real.log ‖w‖) + ↑(Complex.arg w) * Complex.I := by
    rw [hcoe]
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ↑(Complex.arg w / (2 * Real.pi)) =
        ↑(Complex.arg w) * Complex.I := by
      push_cast; field_simp [hpi]
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (↑(-Real.log ‖w‖ / (2 * Real.pi)) * Complex.I) =
        ↑(Real.log ‖w‖) := by
      push_cast
      calc
        2 * (Real.pi : ℂ) * Complex.I * (-(↑(Real.log ‖w‖)) / (2 * ↑Real.pi) * Complex.I)
            = (2 * (Real.pi : ℂ)) * (-(↑(Real.log ‖w‖)) / (2 * ↑Real.pi)) *
                (Complex.I * Complex.I) := by ring
        _ = -(↑(Real.log ‖w‖)) * (-1) := by rw [Complex.I_mul_I]; field_simp [hpi]
        _ = ↑(Real.log ‖w‖) := by ring
    rw [mul_add, h1, h2, add_comm]
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw0)]
  exact Complex.norm_mul_exp_arg_mul_I w

lemma diskRho_formula (S : Surface M) (w : ℂ) (hw0 : 0 < ‖w‖)
    (hwY : ‖w‖ ≤ Real.exp (-(2 * Real.pi * S.Y))) :
    diskRho S w = 2 * Real.pi * S.Y / (-Real.log ‖w‖) := by
  have hwne : w ≠ 0 := norm_pos_iff.mp hw0
  have hlt1 : ‖w‖ < 1 := by
    refine lt_of_le_of_lt hwY ?_
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.two_pi_pos, S.pos]
  unfold diskRho
  rw [dif_pos ⟨hwne, hlt1⟩]
  have hlog : Real.log ‖w‖ ≤ -(2 * Real.pi * S.Y) := by
    have := Real.log_le_log hw0 hwY
    simpa [Real.log_exp] using this
  have him : S.Y ≤ (diskLift w hwne hlt1).im := by
    change S.Y ≤ -Real.log ‖w‖ / (2 * Real.pi)
    rw [le_div_iff₀ Real.two_pi_pos]
    linarith
  rw [cusp_rho_formula S (diskLift w hwne hlt1) him]
  change S.Y / (-Real.log ‖w‖ / (2 * Real.pi)) = 2 * Real.pi * S.Y / (-Real.log ‖w‖)
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi]

lemma diskRho_continuousAt_zero (S : Surface M) : ContinuousAt (diskRho S) 0 := by
  rw [ContinuousAt]
  have h0 : diskRho S 0 = 0 := by simp [diskRho]
  rw [h0]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let R : ℝ := min (Real.exp (-(2 * Real.pi * S.Y))) (Real.exp (-(2 * Real.pi * S.Y / ε)))
  have hR : 0 < R := lt_min (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨R, hR, ?_⟩
  intro w hw
  rw [dist_zero_right] at hw ⊢
  by_cases hw0 : w = 0
  · subst hw0; simpa [diskRho] using hε
  have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi * S.Y)) := (lt_of_lt_of_le hw (min_le_left _ _)).le
  have hw2 : ‖w‖ < Real.exp (-(2 * Real.pi * S.Y / ε)) := lt_of_lt_of_le hw (min_le_right _ _)
  rw [diskRho_formula S w hnpos hw1]
  have hlog : Real.log ‖w‖ < -(2 * Real.pi * S.Y / ε) := by
    have := Real.log_lt_log hnpos hw2
    simpa [Real.log_exp] using this
  have hden : 2 * Real.pi * S.Y / ε < -Real.log ‖w‖ := by linarith
  have hnum : 0 < 2 * Real.pi * S.Y := mul_pos Real.two_pi_pos S.pos
  have hdenpos : 0 < -Real.log ‖w‖ := lt_trans (div_pos hnum hε) hden
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hnum hdenpos), div_lt_iff₀ hdenpos]
  have hmul := (div_lt_iff₀ hε).mp hden
  linarith

lemma diskRho_not_differentiableAt_zero (S : Surface M) : ¬ DifferentiableAt ℝ (diskRho S) 0 := by
  intro hdiff
  obtain ⟨L, hL⟩ := hdiff
  have hreal : HasDerivAt (fun t : ℝ => diskRho S (t : ℂ)) (L 1) 0 := by
    have hL' : HasFDerivAt (diskRho S) L (Complex.ofRealCLM 0) := by simpa using hL
    have hcomp := hL'.comp (0 : ℝ) (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)))
    have h1 : HasDerivAt (fun t : ℝ => diskRho S (t : ℂ)) ((L.comp Complex.ofRealCLM) 1) 0 :=
      hcomp.hasDerivAt
    simpa [Complex.ofRealCLM_apply] using h1
  have hlim : Tendsto (fun t : ℝ => (diskRho S (t : ℂ) - diskRho S 0) / t) (𝓝[>] 0) (𝓝 (L 1)) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hreal
    have hsub : Tendsto (slope (fun t : ℝ => diskRho S (t : ℂ)) 0) (𝓝[>] 0) (𝓝 (L 1)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field]
  have hmul_log : Tendsto (fun t : ℝ => -(Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have h2 : Tendsto (fun t : ℝ => -(Real.log t * t ^ (1 : ℝ))) (𝓝[>] 0) (𝓝 (-0)) := h1.neg
    rw [neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.rpow_one]
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < -(Real.log t * t) := by
    have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht ht1
    have ht' : 0 < t := ht
    have hlogneg : Real.log t < 0 := Real.log_neg ht' ht1
    nlinarith
  have hinv_top : Tendsto (fun t : ℝ => (-(Real.log t * t))⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul_log hpos_ev)
  have htop : Tendsto (fun t : ℝ => (diskRho S (t : ℂ) - diskRho S 0) / t) (𝓝[>] 0) atTop := by
    have hc : 0 < 2 * Real.pi * S.Y := mul_pos Real.two_pi_pos S.pos
    have hmul : Tendsto (fun t : ℝ => (2 * Real.pi * S.Y) * (-(Real.log t * t))⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc hinv_top
    refine hmul.congr' ?_
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.exp (-(2 * Real.pi * S.Y)) :=
      nhdsWithin_le_nhds (gt_mem_nhds (Real.exp_pos _))
    filter_upwards [self_mem_nhdsWithin, hle] with t ht hte
    have ht' : 0 < t := ht
    have h0 : diskRho S 0 = 0 := by simp [diskRho]
    have hnorm : ‖(t : ℂ)‖ = t := by simp [Complex.norm_real, abs_of_pos ht']
    rw [h0, sub_zero, diskRho_formula S (t : ℂ) (by rw [hnorm]; exact ht') (by rw [hnorm]; exact hte.le),
      hnorm]
    ring
  exact not_tendsto_atTop_of_tendsto_nhds hlim htop

/-! Part 1d: Funnel boundary defining function on M -/

lemma funnel_depth (S : Surface M) (z : ℍ) (hz : 0 ≤ z.re) :
    infDist (S.f.proj z) S.K = Real.arsinh (z.re / z.im) := by
  let R : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hR2 : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [z.im_pos]
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  have hRsq : R ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt hR2.le
  have hcosh_arsinh : Real.cosh (Real.arsinh (z.re / z.im)) = R / z.im := by
    rw [Real.cosh_arsinh]
    have him : 0 < z.im := z.im_pos
    have h1 : 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 := by
      field_simp [him.ne']; ring
    rw [h1, Real.sqrt_div (le_of_lt hR2), Real.sqrt_sq him.le]
  have harsinh_nn : 0 ≤ Real.arsinh (z.re / z.im) :=
    Real.arsinh_nonneg_iff.mpr (div_nonneg hz z.im_pos.le)
  let b := point 0 R hR
  have hb : S.f.proj b ∈ S.K := (S.funnelRim b le_rfl).2 rfl
  apply le_antisymm
  · calc
      _ ≤ dist (S.f.proj z) (S.f.proj b) := infDist_le_dist_of_mem hb
      _ ≤ dist z b := S.f.short z b
      _ = Real.arsinh (z.re / z.im) := by
        have hce : Real.cosh (dist z b) = Real.cosh (Real.arsinh (z.re / z.im)) := by
          rw [UpperHalfPlane.cosh_dist', hcosh_arsinh]
          change ((z.re - 0) ^ 2 + z.im ^ 2 + R ^ 2) / (2 * z.im * R) = R / z.im
          rw [sub_zero, hRsq]
          have him : z.im ≠ 0 := z.im_pos.ne'
          field_simp [him, hR.ne']
          ring_nf
          nlinarith [hRsq]
        have hle1 := Real.cosh_le_cosh.mp hce.le
        have hle2 := Real.cosh_le_cosh.mp hce.ge
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg harsinh_nn] at hle1 hle2
        exact le_antisymm hle1 hle2
  · apply (le_infDist ⟨_, hb⟩).2
    intro p hp
    obtain ⟨w, rfl, hw⟩ := S.f.liftMin z p
    have hwre : w.re ≤ 0 := by
      by_contra! h
      exact h.ne' ((S.funnelRim w h.le).1 hp)
    rw [← hw]
    have hcosh_le : Real.cosh (Real.arsinh (z.re / z.im)) ≤ Real.cosh (dist z w) := by
      rw [hcosh_arsinh, UpperHalfPlane.cosh_dist']
      have hden : 0 < 2 * z.im * w.im := by positivity [z.im_pos, w.im_pos]
      rw [div_le_div_iff₀ z.im_pos hden]
      have hsq : z.re ^ 2 ≤ (z.re - w.re) ^ 2 := by nlinarith
      have hamgm : 2 * R * w.im ≤ R ^ 2 + w.im ^ 2 := by nlinarith [sq_nonneg (R - w.im)]
      nlinarith [hRsq, z.im_pos, hsq, hamgm]
    have habs := Real.cosh_le_cosh.mp hcosh_le
    rwa [abs_of_nonneg harsinh_nn, abs_of_nonneg dist_nonneg] at habs

lemma funnel_rho_formula (S : Surface M) (z : ℍ) (hz : 0 ≤ z.re) :
    rho S (S.f.proj z) = z.im / (Real.sqrt (z.re ^ 2 + z.im ^ 2) + z.re) := by
  unfold rho
  rw [funnel_depth S z hz, Real.exp_neg, Real.exp_arsinh]
  have him : 0 < z.im := z.im_pos
  have h1 : 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 := by
    field_simp [him.ne']; ring
  have h2 : Real.sqrt (1 + (z.re / z.im) ^ 2) = Real.sqrt (z.re ^ 2 + z.im ^ 2) / z.im := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq him.le]
  rw [h2]
  have hsum : 0 < Real.sqrt (z.re ^ 2 + z.im ^ 2) + z.re := by
    have hpos : 0 < Real.sqrt (z.re ^ 2 + z.im ^ 2) := Real.sqrt_pos.mpr (by nlinarith [him])
    linarith
  field_simp [him.ne', hsum.ne']
  ring

lemma funnel_agrees (S : Surface M) (z : ℍ) (hz : 0 ≤ z.re) :
    funnelCollar S (Real.log (Real.sqrt (z.re ^ 2 + z.im ^ 2)) / Real.log S.scale)
      (z.im / (Real.sqrt (z.re ^ 2 + z.im ^ 2) + z.re)) = rho S (S.f.proj z) := by
  let R : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hR2 : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [z.im_pos]
  have hR : 0 < R := Real.sqrt_pos.mpr hR2
  have hRsq : R ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt hR2.le
  have hsum : 0 < R + z.re := by linarith
  let s : ℝ := z.im / (R + z.re)
  have hs : 0 < s := div_pos z.im_pos hsum
  unfold funnelCollar funnelPoint
  rw [dif_pos hs]
  let φ0 : ℝ := Real.log R / Real.log S.scale
  let a : ℝ := (AddCircle.equivIco 1 0 (φ0 : Angle)).val
  have ha_coe : (a : Angle) = (φ0 : Angle) :=
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (φ0 : Angle))
  have hsub : a - φ0 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples (1 : ℝ))).mp ha_coe
  obtain ⟨n, hn⟩ := hsub
  have ha_eq : a = φ0 + (n : ℝ) := by
    have : (n : ℝ) = a - φ0 := by simpa [zsmul_eq_mul] using hn
    linarith
  have hscale_pos : 0 < S.scale := lt_trans zero_lt_one S.expanding
  have hlog_pos : 0 < Real.log S.scale := Real.log_pos S.expanding
  have hrpow : S.scale ^ a = S.scale ^ n * R := by
    rw [ha_eq, Real.rpow_add hscale_pos, Real.rpow_intCast]
    have hφ : S.scale ^ φ0 = R := by
      rw [Real.rpow_def_of_pos hscale_pos]
      have : Real.log S.scale * φ0 = Real.log R := by
        dsimp [φ0]; field_simp [hlog_pos.ne']
      rw [this, Real.exp_log hR]
    rw [hφ, mul_comm]
  have h1ps2 : 1 + s ^ 2 = 2 * R / (R + z.re) := by
    dsimp [s]
    field_simp [hsum.ne']
    nlinarith [hRsq]
  have h1ms2 : 1 - s ^ 2 = 2 * z.re / (R + z.re) := by
    dsimp [s]
    field_simp [hsum.ne']
    nlinarith [hRsq]
  have hu_eq : (1 - s ^ 2) / (1 + s ^ 2) = z.re / R := by
    rw [h1ms2, h1ps2]
    field_simp [hsum.ne', hR.ne']
  have hy_eq : 2 * s / (1 + s ^ 2) = z.im / R := by
    rw [h1ps2]
    dsimp [s]
    field_simp [hsum.ne', hR.ne']
  let w : ℍ := point (S.scale ^ a * ((1 - s ^ 2) / (1 + s ^ 2)))
    (S.scale ^ a * (2 * s / (1 + s ^ 2)))
    (mul_pos (Real.rpow_pos_of_pos hscale_pos _) (div_pos (mul_pos two_pos hs) (by positivity)))
  have hwre : w.re = S.scale ^ n * z.re := by
    change S.scale ^ a * ((1 - s ^ 2) / (1 + s ^ 2)) = S.scale ^ n * z.re
    rw [hrpow, hu_eq]; field_simp [hR.ne']
  have hwim : w.im = S.scale ^ n * z.im := by
    change S.scale ^ a * (2 * s / (1 + s ^ 2)) = S.scale ^ n * z.im
    rw [hrpow, hy_eq]; field_simp [hR.ne']
  have hwre_nn : 0 ≤ w.re := by
    rw [hwre]
    exact mul_nonneg (zpow_nonneg hscale_pos.le n) hz
  have hproj : S.f.proj w = S.f.proj z := by
    symm
    exact (S.funnelFibres z w hz hwre_nn).2 ⟨n, hwre, hwim⟩
  exact congrArg (rho S) hproj

lemma funnel_formula (S : Surface M) (φ : Angle) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    funnelCollar S φ s = s := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp [funnelCollar]
  unfold funnelCollar funnelPoint
  rw [dif_pos hpos]
  let R : ℝ := S.scale ^ (AddCircle.equivIco 1 0 φ).val
  have hR : 0 < R := Real.rpow_pos_of_pos (lt_trans zero_lt_one S.expanding) _
  have hden : 0 < 1 + s ^ 2 := by positivity
  let u : ℝ := R * ((1 - s ^ 2) / (1 + s ^ 2))
  let y : ℝ := R * (2 * s / (1 + s ^ 2))
  have hy : 0 < y := mul_pos hR (div_pos (mul_pos two_pos hpos) hden)
  have hu_nn : 0 ≤ u := mul_nonneg hR.le (div_nonneg (by nlinarith) hden.le)
  rw [funnel_rho_formula S (point u y hy) hu_nn]
  change y / (Real.sqrt (u ^ 2 + y ^ 2) + u) = s
  have hsq : u ^ 2 + y ^ 2 = R ^ 2 := by
    dsimp [u, y]
    field_simp [hden.ne']
    ring
  rw [hsq, Real.sqrt_sq hR.le]
  dsimp [u, y]
  field_simp [hden.ne', hR.ne']
  ring

lemma funnel_chart_deriv (S : Surface M) (x : ℝ) :
    funnelChartRho S (x, 0) = 0 ∧
    HasFDerivWithinAt (funnelChartRho S) (normalForm 1) half (x, 0) ∧
    fderivWithin ℝ (funnelChartRho S) half (x, 0) ≠ 0 := by
  have heq : ∀ q ∈ half, q.2 ≤ 1 → funnelChartRho S q = normalForm 1 q := by
    intro q hq hq1
    change funnelCollar S q.1 q.2 = 1 * q.2
    rw [one_mul]
    exact funnel_formula S q.1 q.2 hq hq1
  have hx : (x, (0 : ℝ)) ∈ half := le_refl (0 : ℝ)
  have hd : HasFDerivWithinAt (funnelChartRho S) (normalForm 1) half (x, 0) := by
    apply (normalForm 1).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq _ (heq _ hx zero_le_one)
    have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, (0 : ℝ)), q.2 < 1 :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with q hq hq1
    exact heq q hq hq1.le
  refine ⟨by simp [funnelChartRho, funnelCollar], hd, ?_⟩
  rw [hd.fderivWithin (unique_half _ hx)]
  intro h
  have he := DFunLike.congr_fun h (0, 1)
  norm_num [normalForm] at he

/-! Part 1e: Cusp collapsing versus funnel divergence on M -/

lemma cusp_dist_le (S : Surface M) (θ₁ θ₂ : Angle) (t : ℝ) (ht : 0 < t) (htY : t ≤ 1 / S.Y) :
    dist (cuspPoint S θ₁ t ht) (cuspPoint S θ₂ t ht) ≤ t / 2 := by
  let a₁ : ℝ := (AddCircle.equivIco 1 0 θ₁).val
  let a₂ : ℝ := (AddCircle.equivIco 1 0 θ₂).val
  have ha₁ : a₁ ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco 1 0 θ₁).property
  have ha₂ : a₂ ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco 1 0 θ₂).property
  have hshift : ∃ n : ℤ, |a₁ - (a₂ + (n : ℝ))| ≤ 1 / 2 := by
    by_cases h1 : a₁ - a₂ ≤ 1 / 2
    · by_cases h2 : -(1 / 2 : ℝ) ≤ a₁ - a₂
      · exact ⟨0, by rw [Int.cast_zero, add_zero, abs_le]; exact ⟨h2, h1⟩⟩
      · refine ⟨-1, ?_⟩
        rw [Int.cast_neg, Int.cast_one, abs_le]
        constructor <;> linarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
    · refine ⟨1, ?_⟩
      rw [Int.cast_one, abs_le]
      constructor <;> linarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
  obtain ⟨n, hn⟩ := hshift
  let y : ℝ := 1 / t
  have hy : 0 < y := one_div_pos.mpr ht
  have hyY : S.Y ≤ y := by
    dsimp [y]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le ht htY
  let z₁ : ℍ := point a₁ y hy
  let z₂ : ℍ := point a₂ y hy
  let z₂' : ℍ := point (a₂ + (n : ℝ)) y hy
  have hcoe : ((a₂ + (n : ℝ) : ℝ) : Angle) = (a₂ : Angle) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨n, ?_⟩
    simp [zsmul_eq_mul]
  have hproj : S.c.proj z₂' = S.c.proj z₂ :=
    (S.cuspFibres z₂' z₂ hyY hyY).2 ⟨hcoe, rfl⟩
  unfold cuspPoint
  change dist (S.c.proj z₁) (S.c.proj z₂) ≤ t / 2
  rw [← hproj]
  calc
    dist (S.c.proj z₁) (S.c.proj z₂') ≤ dist z₁ z₂' := S.c.short z₁ z₂'
    _ ≤ dist (z₁ : ℂ) (z₂' : ℂ) / Real.sqrt (z₁.im * z₂'.im) :=
      UpperHalfPlane.dist_le_dist_coe_div_sqrt z₁ z₂'
    _ = |a₁ - (a₂ + (n : ℝ))| * t := by
      have hcd : dist (z₁ : ℂ) (z₂' : ℂ) = |a₁ - (a₂ + (n : ℝ))| := by
        rw [Complex.dist_eq]
        have hsub : (z₁ : ℂ) - (z₂' : ℂ) = ((a₁ - (a₂ + (n : ℝ)) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [z₁, z₂', point]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hsq : Real.sqrt (z₁.im * z₂'.im) = y := by
        change Real.sqrt (y * y) = y
        exact Real.sqrt_mul_self hy.le
      rw [hcd, hsq]
      dsimp [y]
      field_simp [ht.ne']
    _ ≤ (1 / 2) * t := mul_le_mul_of_nonneg_right hn ht.le
    _ = t / 2 := by ring

lemma cusp_dist_tendsto_zero (S : Surface M) (θ₁ θ₂ : Angle) :
    Tendsto (fun t : ℝ => if h : 0 < t then dist (cuspPoint S θ₁ t h) (cuspPoint S θ₂ t h) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
      (continuous_id.div_const 2).continuousAt.tendsto
    rw [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [dif_pos ht']
    exact dist_nonneg
  · have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / S.Y :=
      nhdsWithin_le_nhds (gt_mem_nhds (one_div_pos.mpr S.pos))
    filter_upwards [self_mem_nhdsWithin, hle] with t ht htY
    have ht' : 0 < t := ht
    rw [dif_pos ht']
    exact cusp_dist_le S θ₁ θ₂ t ht' htY.le

lemma funnel_angle_gap {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Ico (0 : ℝ) 1) (ha₂ : a₂ ∈ Ico (0 : ℝ) 1)
    (hane : a₁ ≠ a₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ |a₁ - (a₂ + (n : ℝ))| := by
  have habs_pos : 0 < |a₁ - a₂| := abs_pos.mpr (sub_ne_zero.mpr hane)
  have habs_lt1 : |a₁ - a₂| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
  refine ⟨min |a₁ - a₂| (1 - |a₁ - a₂|), lt_min habs_pos (sub_pos.mpr habs_lt1), ?_⟩
  intro n
  have hδ1 : min |a₁ - a₂| (1 - |a₁ - a₂|) ≤ |a₁ - a₂| := min_le_left _ _
  have hδ2 : min |a₁ - a₂| (1 - |a₁ - a₂|) ≤ 1 - |a₁ - a₂| := min_le_right _ _
  by_cases hn0 : n = 0
  · subst hn0; simp [hδ1]
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : a₁ - (a₂ + ((1 : ℤ) : ℝ)) = (a₁ - a₂) - 1 := by push_cast; ring
    have h2 : |(a₁ - a₂) - 1| = 1 - (a₁ - a₂) := by
      rw [abs_of_neg (by linarith [(abs_lt.mp habs_lt1).2])]; ring
    rw [h1, h2]
    linarith [le_abs_self (a₁ - a₂)]
  by_cases hnm1 : n = -1
  · subst hnm1
    have h1 : a₁ - (a₂ + ((-1 : ℤ) : ℝ)) = (a₁ - a₂) + 1 := by push_cast; ring
    have h2 : |(a₁ - a₂) + 1| = (a₁ - a₂) + 1 :=
      abs_of_pos (by linarith [(abs_lt.mp habs_lt1).1])
    rw [h1, h2]
    linarith [neg_le_abs (a₁ - a₂)]
  have hge2 : (2 : ℤ) ≤ |n| := by
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hn2 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hge2
  have hle : |(n : ℝ)| ≤ |a₁ - a₂| + |a₁ - (a₂ + (n : ℝ))| := by
    calc |(n : ℝ)| = |(a₁ - a₂) - (a₁ - (a₂ + (n : ℝ)))| := by congr 1; ring
    _ ≤ |a₁ - a₂| + |a₁ - (a₂ + (n : ℝ))| := abs_sub _ _
  linarith

lemma funnel_ratio_sq_ge {scale δ t R₁ R' : ℝ} (hscale : 1 < scale) (hδ : 0 < δ)
    (hR₁ : 0 < R₁) (hR' : 0 < R') (ht : δ ≤ |t|) (hratio : R₁ / R' = scale ^ t) :
    (scale ^ (δ / 2) - scale ^ (-(δ / 2))) ^ 2 ≤ (R₁ - R') ^ 2 / (R₁ * R') := by
  have hscale_pos : 0 < scale := lt_trans zero_lt_one hscale
  have h1 : (R₁ - R') ^ 2 / (R₁ * R') = R₁ / R' + R' / R₁ - 2 := by
    field_simp [hR₁.ne', hR'.ne']; ring
  have h3 : R' / R₁ = scale ^ (-t) := by
    rw [Real.rpow_neg hscale_pos.le, ← hratio, inv_div]
  have h2 : (scale ^ (t / 2) - scale ^ (-(t / 2))) ^ 2 = scale ^ t + scale ^ (-t) - 2 := by
    have hmul : scale ^ (t / 2) * scale ^ (-(t / 2)) = 1 := by
      rw [← Real.rpow_add hscale_pos]; simp
    have hsq1 : (scale ^ (t / 2)) ^ 2 = scale ^ t := by
      rw [sq, ← Real.rpow_add hscale_pos]; congr 1; ring
    have hsq2 : (scale ^ (-(t / 2))) ^ 2 = scale ^ (-t) := by
      rw [sq, ← Real.rpow_add hscale_pos]; congr 1; ring
    nlinarith [hmul, hsq1, hsq2]
  rw [h1, hratio, h3, ← h2]
  have hsym : (scale ^ (t / 2) - scale ^ (-(t / 2))) ^ 2 =
      (scale ^ (|t| / 2) - scale ^ (-(|t| / 2))) ^ 2 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]
    · rw [abs_of_neg ht0]; ring_nf
  rw [hsym]
  have hmono1 : scale ^ (δ / 2) ≤ scale ^ (|t| / 2) :=
    Real.rpow_le_rpow_of_exponent_le hscale.le (by linarith)
  have hmono2 : scale ^ (-(|t| / 2)) ≤ scale ^ (-(δ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hscale.le (by linarith)
  have hpos_d : 0 ≤ scale ^ (δ / 2) - scale ^ (-(δ / 2)) := by
    have := Real.rpow_le_rpow_of_exponent_le hscale.le (show -(δ / 2) ≤ δ / 2 by linarith)
    linarith
  nlinarith

lemma funnel_dist_lower_bound (S : Surface M) (φ₁ φ₂ : Angle)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ n : ℤ, δ ≤ |(AddCircle.equivIco 1 0 φ₁).val - ((AddCircle.equivIco 1 0 φ₂).val + (n : ℝ))|)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.log (min (1 / (2 * s)) (1 + (S.scale ^ (δ / 2) - S.scale ^ (-(δ / 2))) ^ 2 / (8 * s ^ 2))) ≤
      dist (funnelPoint S φ₁ s hs) (funnelPoint S φ₂ s hs) := by
  have hscale_pos : 0 < S.scale := lt_trans zero_lt_one S.expanding
  set a₁ : ℝ := (AddCircle.equivIco 1 0 φ₁).val
  set a₂ : ℝ := (AddCircle.equivIco 1 0 φ₂).val
  set c : ℝ := (S.scale ^ (δ / 2) - S.scale ^ (-(δ / 2))) ^ 2
  have hc_pos : 0 < c := by
    have hlt : S.scale ^ (-(δ / 2)) < S.scale ^ (δ / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt S.expanding (by linarith)
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  set R₁ : ℝ := S.scale ^ a₁
  set R₂ : ℝ := S.scale ^ a₂
  have hR₁ : 0 < R₁ := Real.rpow_pos_of_pos hscale_pos _
  have hR₂ : 0 < R₂ := Real.rpow_pos_of_pos hscale_pos _
  have hden : 0 < 1 + s ^ 2 := by positivity
  set cs : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  set sn : ℝ := 2 * s / (1 + s ^ 2)
  have hcs_pos : 0 < cs := div_pos (by nlinarith) hden
  have hsn_pos : 0 < sn := div_pos (mul_pos two_pos hs) hden
  have htrig : cs ^ 2 + sn ^ 2 = 1 := by
    change ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + (2 * s / (1 + s ^ 2)) ^ 2 = 1
    field_simp [hden.ne']
    ring
  set z₁ : ℍ := point (R₁ * cs) (R₁ * sn) (mul_pos hR₁ hsn_pos)
  set z₂ : ℍ := point (R₂ * cs) (R₂ * sn) (mul_pos hR₂ hsn_pos)
  have hz1_eq : funnelPoint S φ₁ s hs = S.f.proj z₁ := rfl
  have hz2_eq : funnelPoint S φ₂ s hs = S.f.proj z₂ := rfl
  rw [hz1_eq, hz2_eq]
  obtain ⟨w, hwproj, hwdist⟩ := S.f.liftMin z₁ (S.f.proj z₂)
  rw [← hwdist]
  have hcosh_ge : min (1 / (2 * s)) (1 + c / (8 * s ^ 2)) ≤ Real.cosh (dist z₁ w) := by
    by_cases hwre : w.re ≤ 0
    · refine le_trans (min_le_left _ _) ?_
      rw [UpperHalfPlane.cosh_dist']
      have hdenw : 0 < 2 * z₁.im * w.im := by positivity [z₁.im_pos, w.im_pos]
      have hsn_le : sn ≤ 2 * s := div_le_self (by positivity) (by nlinarith)
      have h1 : 1 / (2 * s) ≤ 1 / sn := one_div_le_one_div_of_le hsn_pos hsn_le
      have h2 : 1 / sn ≤ ((z₁.re - w.re) ^ 2 + z₁.im ^ 2 + w.im ^ 2) / (2 * z₁.im * w.im) := by
        rw [div_le_div_iff₀ hsn_pos hdenw]
        have hz1re : z₁.re = R₁ * cs := rfl
        have hz1im : z₁.im = R₁ * sn := rfl
        have hz1sq : z₁.re ^ 2 + z₁.im ^ 2 = R₁ ^ 2 := by
          rw [hz1re, hz1im]; linear_combination R₁ ^ 2 * htrig
        have hzre : z₁.re ^ 2 ≤ (z₁.re - w.re) ^ 2 := by
          have : 0 ≤ z₁.re := by rw [hz1re]; exact mul_nonneg hR₁.le hcs_pos.le
          nlinarith
        have hamgm : 2 * R₁ * w.im ≤ R₁ ^ 2 + w.im ^ 2 := by nlinarith [sq_nonneg (R₁ - w.im)]
        nlinarith [hsn_pos, hR₁, w.im_pos, hz1sq, hzre, hamgm, hz1im]
      exact le_trans h1 h2
    · push Not at hwre
      refine le_trans (min_le_right _ _) ?_
      have hz2re : 0 ≤ z₂.re := mul_nonneg hR₂.le hcs_pos.le
      obtain ⟨n, hwnre, hwnim⟩ := (S.funnelFibres z₂ w hz2re hwre.le).1 hwproj.symm
      set R' : ℝ := S.scale ^ n * R₂
      have hR' : 0 < R' := mul_pos (zpow_pos hscale_pos n) hR₂
      have hratio_eq : R₁ / R' = S.scale ^ (a₁ - (a₂ + (n : ℝ))) := by
        change S.scale ^ a₁ / (S.scale ^ n * S.scale ^ a₂) = S.scale ^ (a₁ - (a₂ + (n : ℝ)))
        rw [← Real.rpow_intCast S.scale n, ← Real.rpow_add hscale_pos, ← Real.rpow_sub hscale_pos]
        congr 1; ring
      have hdiff_sq : c ≤ (R₁ - R') ^ 2 / (R₁ * R') :=
        funnel_ratio_sq_ge S.expanding hδ hR₁ hR' (hgap n) hratio_eq
      rw [UpperHalfPlane.cosh_dist']
      have hrew : ((z₁.re - w.re) ^ 2 + z₁.im ^ 2 + w.im ^ 2) / (2 * z₁.im * w.im) =
          1 + ((z₁.re - w.re) ^ 2 + (z₁.im - w.im) ^ 2) / (2 * z₁.im * w.im) := by
        field_simp [z₁.im_pos.ne', w.im_pos.ne']; ring
      rw [hrew]
      have hz1re : z₁.re = R₁ * cs := rfl
      have hz1im : z₁.im = R₁ * sn := rfl
      have hz2re_eq : z₂.re = R₂ * cs := rfl
      have hz2im_eq : z₂.im = R₂ * sn := rfl
      have hwre' : w.re = R' * cs := by rw [hwnre, hz2re_eq]; ring
      have hwim' : w.im = R' * sn := by rw [hwnim, hz2im_eq]; ring
      have hnum : (z₁.re - w.re) ^ 2 + (z₁.im - w.im) ^ 2 = (R₁ - R') ^ 2 := by
        rw [hz1re, hz1im, hwre', hwim']
        linear_combination (R₁ - R') ^ 2 * htrig
      have hden' : 2 * z₁.im * w.im = 2 * (R₁ * R') * sn ^ 2 := by
        rw [hz1im, hwim']; ring
      rw [hnum, hden']
      have hsn_le : sn ≤ 2 * s := div_le_self (by positivity) (by nlinarith only [sq_nonneg s])
      have hsn2_le : 2 * sn ^ 2 ≤ 8 * s ^ 2 := by
        have hsq : sn ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hsn_pos.le hsn_le 2
        linarith only [hsq, show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
      have hfrac : c / (8 * s ^ 2) ≤ (R₁ - R') ^ 2 / (2 * (R₁ * R') * sn ^ 2) := by
        calc
          c / (8 * s ^ 2) ≤ c / (2 * sn ^ 2) :=
            div_le_div_of_nonneg_left hc_pos.le (by positivity) hsn2_le
          _ ≤ ((R₁ - R') ^ 2 / (R₁ * R')) / (2 * sn ^ 2) :=
            div_le_div_of_nonneg_right hdiff_sq (by positivity)
          _ = (R₁ - R') ^ 2 / (2 * (R₁ * R') * sn ^ 2) := by
            field_simp [hR₁.ne', hR'.ne', hsn_pos.ne']
      exact add_le_add (le_refl 1) hfrac
  have hcosh_le_exp : Real.cosh (dist z₁ w) ≤ Real.exp (dist z₁ w) := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-dist z₁ w) ≤ Real.exp (dist z₁ w) :=
      Real.exp_le_exp.mpr (by linarith [dist_nonneg (x := z₁) (y := w)])
    linarith
  have hmin_pos : 0 < min (1 / (2 * s)) (1 + c / (8 * s ^ 2)) :=
    lt_min (by positivity) (by positivity)
  calc
    Real.log (min (1 / (2 * s)) (1 + c / (8 * s ^ 2))) ≤ Real.log (Real.exp (dist z₁ w)) :=
      Real.log_le_log hmin_pos (le_trans hcosh_ge hcosh_le_exp)
    _ = dist z₁ w := Real.log_exp _

lemma funnel_dist_tendsto_atTop (S : Surface M) (φ₁ φ₂ : Angle) (hne : φ₁ ≠ φ₂) :
    Tendsto (fun s : ℝ => if h : 0 < s then dist (funnelPoint S φ₁ s h) (funnelPoint S φ₂ s h) else 0)
      (𝓝[>] 0) atTop := by
  have ha₁ : (AddCircle.equivIco 1 0 φ₁).val ∈ Ico (0 : ℝ) 1 := by
    simpa using (AddCircle.equivIco 1 0 φ₁).property
  have ha₂ : (AddCircle.equivIco 1 0 φ₂).val ∈ Ico (0 : ℝ) 1 := by
    simpa using (AddCircle.equivIco 1 0 φ₂).property
  have hane : (AddCircle.equivIco 1 0 φ₁).val ≠ (AddCircle.equivIco 1 0 φ₂).val := by
    intro heq
    apply hne
    have h1 : ((AddCircle.equivIco 1 0 φ₁).val : Angle) = φ₁ :=
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := φ₁)
    have h2 : ((AddCircle.equivIco 1 0 φ₂).val : Angle) = φ₂ :=
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := φ₂)
    rw [← h1, ← h2, heq]
  obtain ⟨δ, hδ, hgap⟩ := funnel_angle_gap ha₁ ha₂ hane
  let c : ℝ := (S.scale ^ (δ / 2) - S.scale ^ (-(δ / 2))) ^ 2
  have hc_pos : 0 < c := by
    have hlt : S.scale ^ (-(δ / 2)) < S.scale ^ (δ / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt S.expanding (by linarith)
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  have ht1 : Tendsto (fun s : ℝ => 1 / (2 * s)) (𝓝[>] 0) atTop := by
    have h2s : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun s : ℝ => 2 * s) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.tendsto
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        exact mul_pos two_pos hs'
    exact (Tendsto.inv_tendsto_nhdsGT_zero h2s).congr fun s => (one_div (2 * s)).symm
  have ht2 : Tendsto (fun s : ℝ => 1 + c / (8 * s ^ 2)) (𝓝[>] 0) atTop := by
    have h8s2 : Tendsto (fun s : ℝ => 8 * s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun s : ℝ => 8 * s ^ 2) (𝓝 (0 : ℝ)) (𝓝 (8 * 0 ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).continuousAt.tendsto
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        exact mul_pos (by norm_num) (sq_pos_of_pos hs')
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero h8s2
    have hmul : Tendsto (fun s : ℝ => c * (8 * s ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc_pos hinv
    have hadd : Tendsto (fun s : ℝ => c * (8 * s ^ 2)⁻¹ + 1) (𝓝[>] 0) atTop :=
      Tendsto.atTop_add hmul tendsto_const_nhds
    refine hadd.congr fun s => ?_
    rw [add_comm, div_eq_mul_inv]
  have hmin_top : Tendsto (fun s : ℝ => min (1 / (2 * s)) (1 + c / (8 * s ^ 2)))
      (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [Filter.tendsto_atTop.mp ht1 B, Filter.tendsto_atTop.mp ht2 B] with s h1 h2
    exact le_min h1 h2
  have hlog_top : Tendsto (fun s : ℝ => Real.log (min (1 / (2 * s)) (1 + c / (8 * s ^ 2))))
      (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hmin_top
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog_top
  have hlt1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt1] with s hs hs1
  have hs' : 0 < s := hs
  rw [dif_pos hs']
  exact funnel_dist_lower_bound S φ₁ φ₂ hδ hgap hs' hs1

/-! Part 2: Model (0, ∞) × S¹ with g = (dx² + dθ²)/x² -/

lemma modelInv_contDiffOn : ContDiffOn ℝ ∞ modelInv modelOpen := by
  have hfst : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1)⁻¹) modelOpen :=
    ContDiffOn.inv contDiff_fst.contDiffOn (fun p hp => hp.ne')
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2) modelOpen := contDiff_snd.contDiffOn
  have hprod := hfst.prodMk hsnd
  refine hprod.congr ?_
  intro p _
  simp [modelInv]

lemma modelInv_hasFDerivAt (q : ℝ × ℝ) (hq : q ∈ modelOpen) :
    HasFDerivAt modelInv (modelInvDeriv q.1) q := by
  have hq0 : q.1 ≠ 0 := hq.ne'
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(q.1 ^ 2)⁻¹) q.1 := hasDerivAt_inv hq0
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => 1 / p.1)
      ((-(1 / q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    have hcomp : HasFDerivAt (fun p : ℝ × ℝ => (p.1)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(q.1 ^ 2)⁻¹)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      hinv.hasFDerivAt.comp q (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hfun : (fun p : ℝ × ℝ => 1 / p.1) = (fun p : ℝ × ℝ => (p.1)⁻¹) := by
      ext p; exact one_div p.1
    have hmap : (-(1 / q.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (ContinuousLinearMap.toSpanSingleton ℝ (-(q.1 ^ 2)⁻¹)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      ext <;> simp [one_div]
    rw [hfun, hmap]
    exact hcomp
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact hfst.prodMk hsnd

lemma cuspChartMetric_eq (q : ℝ × ℝ) (hq : q ∈ modelOpen) (v w : ℝ × ℝ) :
    cuspChartMetric q v w = v.1 * w.1 / q.1 ^ 2 + q.1 ^ 2 * (v.2 * w.2) := by
  unfold cuspChartMetric modelMetric
  rw [(modelInv_hasFDerivAt q hq).fderiv]
  have hq0 : q.1 ≠ 0 := hq.ne'
  simp [modelInv, modelInvDeriv]
  field_simp [hq0]

lemma sliceLength_eq (x : ℝ) (hx : 0 < x) : sliceLength x = 1 / x := by
  unfold sliceLength modelMetric
  simp only [mul_zero, zero_add, mul_one, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hx.le]

lemma stripArea_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : stripArea a b = 1 / a - 1 / b := by
  unfold stripArea
  have hcongr : EqOn
      (fun x : ℝ => Real.sqrt (modelMetric x (1, 0) (1, 0) * modelMetric x (0, 1) (0, 1) -
        modelMetric x (1, 0) (0, 1) ^ 2))
      (fun x : ℝ => x ^ (-2 : ℤ))
      (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    unfold modelMetric
    simp only [mul_one, mul_zero, add_zero, zero_add, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    rw [Real.sqrt_mul_self (div_nonneg zero_le_one (sq_nonneg x))]
    rw [zpow_neg, zpow_two, one_div, sq]
  rw [intervalIntegral.integral_congr hcongr]
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    intro hmem
    linarith [hmem.1]
  rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := (lt_of_lt_of_le ha hab).ne'
  norm_num
  field_simp [ha0, hb0]
  ring

end OMA.P_mo_61737_c3

open OMA.P_mo_61737_c3

theorem OMA.solution : type_of% @OMA.S_mo_61737_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: geometrically finite hyperbolic surface M = C ∪ K ∪ F
    intro M inst S
    have heq_cusp : ∀ q ∈ half, q.2 ≤ 1 / S.Y → chartRho S q = normalForm S.Y q :=
      fun q hq ht => cusp_formula S q.1 q.2 hq ht
    refine ⟨
      fun z hz => ⟨cusp_depth S z hz, cusp_rho_formula S z hz, cusp_agrees S z hz⟩,
      naive_y_deriv S,
      cusp_formula S,
      ⟨normalForm S.Y, (normalForm S.Y).contDiff, heq_cusp⟩,
      ?_,
      ⟨exp_diskLift, diskRho_formula S, diskRho_continuousAt_zero S,
        diskRho_not_differentiableAt_zero S⟩,
      ⟨fun z hz => ⟨funnel_depth S z hz, funnel_rho_formula S z hz, funnel_agrees S z hz⟩,
        funnel_formula S, funnel_chart_deriv S⟩,
      ⟨fun θ₁ θ₂ => ⟨cusp_dist_le S θ₁ θ₂, cusp_dist_tendsto_zero S θ₁ θ₂⟩,
        funnel_dist_tendsto_atTop S⟩⟩
    intro x
    have hp : 0 < 1 / S.Y := one_div_pos.mpr S.pos
    have hx : (x, (0 : ℝ)) ∈ half := le_refl (0 : ℝ)
    have hd : HasFDerivWithinAt (chartRho S) (normalForm S.Y) half (x, 0) := by
      apply (normalForm S.Y).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq _
        (heq_cusp _ hx hp.le)
      have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, (0 : ℝ)), q.2 < 1 / S.Y :=
        continuous_snd.continuousAt.eventually (gt_mem_nhds hp)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with q hq ht
      exact heq_cusp q hq ht.le
    refine ⟨by simp [chartRho, collar], hd, ?_⟩
    rw [hd.fderivWithin (unique_half _ hx)]
    intro h
    have he := DFunLike.congr_fun h (0, 1)
    exact S.pos.ne' (by simpa [normalForm] using he)
  · -- Part 2a: smooth inversion and 1/x as a cusp BDF
    have hcusp_eq : ∀ q ∈ modelHalf, modelCuspBdfChart q = q.1 := by
      intro q hq
      have hq' : 0 ≤ q.1 := hq
      rcases hq'.eq_or_lt with h0 | hpos
      · unfold modelCuspBdfChart
        rw [if_neg (by linarith), h0]
      · unfold modelCuspBdfChart modelInvBdf modelInv
        rw [if_pos hpos]
        exact one_div_one_div q.1
    refine ⟨modelInv_contDiffOn, ?_, ?_, ?_, hcusp_eq,
      ⟨radialForm, radialForm.contDiff, hcusp_eq⟩, ?_⟩
    · intro p hp
      have hp' : 0 < p.1 := hp
      exact ⟨one_div_pos.mpr hp', by simp [modelInv]⟩
    · intro p _
      simp [modelInvBdf, modelFunnelBdf, modelInv]
    · intro θ
      have hθ : ((0 : ℝ), θ) ∈ modelHalf := le_refl (0 : ℝ)
      have hd : HasFDerivWithinAt modelFunnelBdf radialForm modelHalf (0, θ) :=
        radialForm.hasFDerivAt.hasFDerivWithinAt
      refine ⟨rfl, hd, ?_⟩
      rw [hd.fderivWithin (unique_modelHalf _ hθ)]
      intro h
      have he := DFunLike.congr_fun h (1, 0)
      norm_num [radialForm] at he
    · intro θ
      have hθ : ((0 : ℝ), θ) ∈ modelHalf := le_refl (0 : ℝ)
      have hd : HasFDerivWithinAt modelCuspBdfChart radialForm modelHalf (0, θ) := by
        apply radialForm.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq _ (hcusp_eq _ hθ)
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact hcusp_eq q hq
      refine ⟨by simp [modelCuspBdfChart], hd, ?_⟩
      rw [hd.fderivWithin (unique_modelHalf _ hθ)]
      intro h
      have he := DFunLike.congr_fun h (1, 0)
      norm_num [radialForm] at he
  · -- Part 2b: metric pullback and conformal rescaling comparison
    refine ⟨fun q hq => ⟨modelInv_hasFDerivAt q hq, cuspChartMetric_eq q hq⟩, ?_, ?_, ?_⟩
    · intro q hq hne
      rw [cuspChartMetric_eq q hq]
      unfold modelMetric
      simp only [mul_zero, zero_div, zero_add, mul_one]
      intro h
      have hqpos : 0 < q.1 := hq
      have hq4 : q.1 ^ 4 = 1 := by
        have hsqne : q.1 ^ 2 ≠ 0 := pow_ne_zero 2 hqpos.ne'
        have := (eq_div_iff hsqne).mp h
        linarith [show q.1 ^ 2 * q.1 ^ 2 = q.1 ^ 4 by ring]
      have hq2 : q.1 ^ 2 = 1 := by nlinarith [sq_nonneg (q.1 ^ 2 - 1), show q.1 ^ 4 = (q.1 ^ 2) ^ 2 by ring]
      rcases mul_eq_zero.mp (show (q.1 - 1) * (q.1 + 1) = 0 by linarith) with h1 | h2
      · exact hne (by linarith)
      · linarith
    · refine ⟨?_, ?_⟩
      · intro x hx v w
        unfold modelMetric rescaledFunnelMetric
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
        field_simp [hx2]
      · intro v hv
        unfold rescaledFunnelMetric
        by_contra hle
        push Not at hle
        have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        exact hv (Prod.ext h1 h2)
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro q hq v w
        rw [cuspChartMetric_eq q hq]
        unfold rescaledCuspMetric
        have hq0 : q.1 ≠ 0 := hq.ne'
        field_simp [hq0]
      · intro v w
        unfold rescaledCuspMetric
        exact contDiff_const.add ((contDiff_fst.pow 4).mul contDiff_const)
      · intro θ w
        simp [rescaledCuspMetric]
      · intro θ
        simp [rescaledCuspMetric]
      · intro θ
        constructor
        · have hcont : Tendsto (fun t : ℝ => t ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ 4)) :=
            ((continuous_pow 4).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcont
          refine hcont.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hq : (t, θ) ∈ modelOpen := ht
          rw [cuspChartMetric_eq (t, θ) hq]
          ring
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hq : (t, θ) ∈ modelOpen := ht
          rw [cuspChartMetric_eq (t, θ) hq]
          have ht0 : t ≠ 0 := ht.ne'
          field_simp [ht0]
          ring
  · -- Part 2c: horocycle circumference and hyperbolic area
    refine ⟨sliceLength_eq, ?_, ?_, ?_, stripArea_eq, ?_, ?_⟩
    · refine tendsto_inv_atTop_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [sliceLength_eq x hx, one_div]
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hid.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [sliceLength_eq (1 / t) (one_div_pos.mpr ht), one_div_one_div]
    · refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [sliceLength_eq x hx, one_div]
    · intro X hX
      have hlim : Tendsto (fun b : ℝ => 1 / X - b⁻¹) atTop (𝓝 (1 / X - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop X] with b hb
      rw [stripArea_eq X b hX hb]
      simp [one_div]
    · intro X hX
      have hlim : Tendsto (fun a : ℝ => a⁻¹ - 1 / X) (𝓝[>] (0 : ℝ)) atTop := by
        simpa [sub_eq_add_neg] using
          Tendsto.atTop_add (Tendsto.inv_tendsto_nhdsGT_zero tendsto_id)
            (tendsto_const_nhds (x := -(1 / X)))
      refine hlim.congr' ?_
      have hle : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < X :=
        nhdsWithin_le_nhds (gt_mem_nhds hX)
      filter_upwards [self_mem_nhdsWithin, hle] with a ha haX
      rw [stripArea_eq a X ha haX.le]
      simp [one_div]
