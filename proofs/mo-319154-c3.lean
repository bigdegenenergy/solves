import OMAStatements.S_mo_319154_c3

/-!
Proof of OMA.S_mo_319154_c3.main.

For every s > 1 and q > 2, we construct high-frequency, small-amplitude smooth
compactly supported wave packets
  u_{a,R}(x) = a (2πR)^{-s} cos(2πR x_1) χ(x)
from a fixed radial smooth bump χ ∈ C_c^∞(ℝ²).

In frequency space, Λ^s u_{a,R} has Fourier transform
  g(ξ) = (a/2) (|ξ|/R)^s (χ̂(ξ - R) + χ̂(ξ + R)).
Uniformly in R ≥ 1, all norms of order at most s (W^{s,q}, H^s, and L^∞(Λ^s u))
are O(a), while Plancherel gives
  ‖∇(Λ^s u_{a,R})‖_{L²}² ≥ K a² R²
for all sufficiently large R. Since q > 2, the pointwise chain rule gives
  |∇(|Λ^s u|^{q/2})|² = (q/2)² |Λ^s u|^{q-2} |∇(Λ^s u)|²
                     ≤ (q/2)² ‖Λ^s u‖_{L^∞}^{q-2} |∇(Λ^s u)|².
Choosing a > 0 small forces all lower-order norms at most δ and forces
C ‖∇(|Λ^s u|^{q/2})‖_{L²}² ≤ (1/2) ‖∇(Λ^s u)‖_{L²}², after which taking R large
drives ‖∇(Λ^s u)‖_{L²}² above 2 M.
-/

namespace OMA.P_mo_319154_c3

open MeasureTheory InnerProductSpace OMA.S_mo_319154_c3
open scoped FourierTransform ContDiff ComplexConjugate

/-! Section 1: Operator norm of a real functional on ℂ -/

private lemma norm_sq_clm_complex (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  let w : ℂ := ⟨L 1, L Complex.I⟩
  have hLw : ∀ z : ℂ, L z = ⟪w, z⟫_ℝ := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [w, Complex.inner]
  have hle : ‖L‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg w) (fun z => ?_)
    rw [hLw z, Real.norm_eq_abs]
    exact abs_real_inner_le_norm w z
  have hge : ‖w‖ ≤ ‖L‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg L
    · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      have h1 : ‖w‖ ^ 2 ≤ ‖L‖ * ‖w‖ := by
        calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
          _ = L w := (hLw w).symm
          _ ≤ |L w| := le_abs_self _
          _ = ‖L w‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L‖ * ‖w‖ := L.le_opNorm w
      nlinarith
  have heq : ‖L‖ = ‖w‖ := le_antisymm hle hge
  rw [heq, Complex.sq_norm, Complex.normSq_apply]
  simp [w, sq]

/-! Section 2: Derivative and density of |v|^(q/2) for q > 2 -/

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ => |x| ^ p)
      (p * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (p - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnot : ¬ (0 ≤ t) := not_le.mpr ht
    rw [if_neg hnot]
    have hneg : 0 < -t := neg_pos.mpr ht
    have h1 : HasDerivAt (fun x : ℝ => (-x) ^ p)
        ((p * (-t) ^ (p - 1)) * (-1)) t := by
      have hd := Real.hasDerivAt_rpow_const (p := p) (x := -t) (Or.inl (ne_of_gt hneg))
      exact hd.comp t (hasDerivAt_neg t)
    have hev : (fun x : ℝ => |x| ^ p) =ᶠ[nhds t] (fun x : ℝ => (-x) ^ p) := by
      filter_upwards [gt_mem_nhds ht] with x hx
      rw [abs_of_neg hx]
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]
    ring
  · simp only [le_refl, ↓reduceIte, abs_zero, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hp)),
      mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsub : 0 < p - 1 := sub_pos.mpr hp
    have htend : Filter.Tendsto (fun t : ℝ => |t| ^ (p - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => |t| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ => Or.inr (le_of_lt hsub))
      have h0 : |(0 : ℝ)| ^ (p - 1) = (0 : ℝ) := by
        simp [Real.zero_rpow (ne_of_gt hsub)]
      have ht0 : Filter.Tendsto (fun t : ℝ => |t| ^ (p - 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (|(0 : ℝ)| ^ (p - 1))) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht0
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 0 := hx
    have habs : 0 < |x| := abs_pos.mpr hne
    simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      norm_mul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    have h1 : |x|⁻¹ * |x| ^ p = |x| ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add habs]
      ring_nf
    exact le_of_eq h1
  · rw [if_pos (le_of_lt ht)]
    have h1 : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (p := p) (x := t) (Or.inl (ne_of_gt ht))
    have hev : (fun x : ℝ => |x| ^ p) =ᶠ[nhds t] (fun x : ℝ => x ^ p) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      rw [abs_of_pos hx]
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]
    ring

private lemma density_powerAbs {q : ℝ} (hq : 2 < q) {v : ℂ → ℝ} (hv : Differentiable ℝ v) :
    Differentiable ℝ (powerAbs q v) ∧
    ∀ x, density (powerAbs q v) x = (q / 2) ^ 2 * |v x| ^ (q - 2) * density v x := by
  have hp : 1 < q / 2 := by linarith
  have hhas : ∀ x, HasFDerivAt (powerAbs q v)
      (((q / 2) * (if 0 ≤ v x then (1 : ℝ) else -1) * |v x| ^ (q / 2 - 1)) • fderiv ℝ v x) x := by
    intro x
    exact (hasDerivAt_abs_rpow hp (v x)).comp_hasFDerivAt x (hv x).hasFDerivAt
  refine ⟨fun x => (hhas x).differentiableAt, fun x => ?_⟩
  unfold density
  rw [(hhas x).fderiv, norm_smul, mul_pow, Real.norm_eq_abs]
  have hsign : |(if 0 ≤ v x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  have habs_sq : (|(q / 2) * (if 0 ≤ v x then (1 : ℝ) else -1) * |v x| ^ (q / 2 - 1)|) ^ 2 =
      (q / 2) ^ 2 * |v x| ^ (q - 2) := by
    rw [abs_mul, abs_mul, hsign, mul_one, mul_pow, sq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_two (|v x| ^ (q / 2 - 1)), ← Real.rpow_mul (abs_nonneg _)]
    congr 2
    ring
  rw [habs_sq]

/-! Section 3: L1 ∩ L2 Plancherel and derivative energy identity for 𝓕⁻ -/

private lemma integral_norm_sq_eq_sq_norm_toLp {f : ℂ → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [MeasureTheory.Lp.norm_toLp f hf,
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hnn' : 0 ≤ (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hnn _
  rw [ENNReal.toReal_ofReal hnn', ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  congr 1
  ext x
  exact (Real.rpow_two ‖f x‖).symm

private lemma plancherel_inv {h : ℂ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    MemLp (𝓕⁻ h) 2 ∧ ∫ x, ‖𝓕⁻ h x‖ ^ 2 = ∫ ξ, ‖h ξ‖ ^ 2 := by
  let H : Lp ℂ 2 (volume : Measure ℂ) := h2.toLp h
  let F : Lp ℂ 2 (volume : Measure ℂ) := 𝓕⁻ H
  have hcont : Continuous (𝓕⁻ h) := by
    have : 𝓕⁻ h = fun w => 𝓕 h (-w) := funext (Real.fourierInv_eq_fourier_neg h)
    rw [this]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1).comp continuous_neg
  have hF_ae : (F : ℂ → ℂ) =ᵐ[volume] 𝓕⁻ h := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp F).locallyIntegrable (by norm_num)) hcont.locallyIntegrable (fun φ hφs hφc => ?_)
    let φc : SchwartzMap ℂ ℂ :=
      (hφc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφs)
    have hL : ∫ x, φ x • (F : ℂ → ℂ) x = Lp.toTemperedDistribution F φc := by
      rw [Lp.toTemperedDistribution_apply]
      rfl
    have hR : Lp.toTemperedDistribution F φc = ∫ ξ, (𝓕⁻ φc ξ) • h ξ := by
      change Lp.toTemperedDistribution (𝓕⁻ H) φc = _
      rw [← Lp.fourierInv_toTemperedDistribution_eq H,
        TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with ξ hξ
      rw [hξ]
    have hFlip : ∫ ξ, (𝓕⁻ φc ξ) • h ξ = ∫ x, φc x • (𝓕⁻ h x) := by
      have hφ1 : Integrable (φc : ℂ → ℂ) := φc.integrable
      have h1' : ∫ ξ, (𝓕⁻ (φc : ℂ → ℂ) ξ) • h ξ = ∫ x, (φc : ℂ → ℂ) x • (𝓕⁻ h x) := by
        have hself := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
          (L := -(innerSL ℝ (E := ℂ)).toLinearMap₁₂)
          Real.continuous_fourierChar ((innerSL ℝ (E := ℂ)).continuous₂.neg) hφ1 h1
        have hflipL : (-(innerSL ℝ (E := ℂ)).toLinearMap₁₂).flip =
            -(innerSL ℝ (E := ℂ)).toLinearMap₁₂ := by
          ext u v; simp [real_inner_comm]
        rw [hflipL] at hself
        have hdef : ∀ (f : ℂ → ℂ) (w : ℂ),
            VectorFourier.fourierIntegral Real.fourierChar volume
              (-(innerSL ℝ).toLinearMap₁₂) f w = 𝓕⁻ f w := by
          intro f w
          rw [Real.fourierInv_eq, VectorFourier.fourierIntegral]
          congr 1; ext v; simp
        simp_rw [hdef] at hself
        exact hself
      rw [← h1']
      congr 1; ext ξ
      rw [SchwartzMap.fourierInv_coe φc]
    rw [hL, hR, hFlip]
    rfl
  have hmem : MemLp (𝓕⁻ h) 2 := (Lp.memLp F).ae_eq hF_ae
  refine ⟨hmem, ?_⟩
  have hnorm : ‖F‖ = ‖H‖ := by
    have hinv : 𝓕 F = H := by
      change 𝓕 (𝓕⁻ H) = H
      exact FourierInvPair.fourier_fourierInv_eq H
    rw [← hinv, MeasureTheory.Lp.norm_fourier_eq]
  have h1eq : ∫ x, ‖𝓕⁻ h x‖ ^ 2 = ∫ x, ‖(F : ℂ → ℂ) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hF_ae] with x hx
    rw [hx]
  have h2eq : ∫ x, ‖(F : ℂ → ℂ) x‖ ^ 2 = ‖F‖ ^ 2 := by
    have h := integral_norm_sq_eq_sq_norm_toLp (Lp.memLp F)
    simpa [Lp.toLp_coeFn] using h
  rw [h1eq, h2eq, hnorm, integral_norm_sq_eq_sq_norm_toLp h2]

private lemma fderiv_fourierInv_real {h : ℂ → ℂ} (hcont : Continuous h)
    (h1 : Integrable h)
    (h1' : Integrable (fun ξ => ‖ξ‖ * ‖h ξ‖))
    (h2' : MemLp (fun ξ => ‖ξ‖ * ‖h ξ‖) 2)
    (hreal : ∀ x, (𝓕⁻ h x).im = 0) :
    let v : ℂ → ℝ := fun x => (𝓕⁻ h x).re
    Differentiable ℝ v ∧
    Integrable (density v) ∧
    ∫ x, density v x = ∫ ξ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖h ξ‖ ^ 2 := by
  intro v
  have hfn : 𝓕⁻ h = (𝓕 h) ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg h)
  have hF : ∀ x, HasFDerivAt (𝓕⁻ h)
      ((𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) h) (-x)).comp
        (-ContinuousLinearMap.id ℝ ℂ)) x := by
    intro x
    rw [hfn]
    exact (Real.hasFDerivAt_fourier h1 h1' (-x)).comp x (hasFDerivAt_id x).neg
  have hv_diff : Differentiable ℝ v :=
    fun x => (Complex.reCLM.hasFDerivAt.comp x (hF x)).differentiableAt
  have hF_real : 𝓕⁻ h = fun x => Complex.ofRealCLM (v x) := by
    funext x
    apply Complex.ext
    · simp [v]
    · simp [hreal x]
  have hsmul_cont : Continuous (VectorFourier.fourierSMulRight (innerSL ℝ) h) := by
    have h1c : Continuous (fun ξ : ℂ =>
        (innerSL ℝ ξ).smulRight ((-(2 * Real.pi * Complex.I)) * h ξ)) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℂ) (F := ℂ)).continuous.comp
        ((innerSL ℝ).continuous.prodMk (continuous_const.mul hcont))
    have heq : VectorFourier.fourierSMulRight (innerSL ℝ) h =
        fun ξ : ℂ => (innerSL ℝ ξ).smulRight ((-(2 * Real.pi * Complex.I)) * h ξ) := by
      funext ξ
      apply ContinuousLinearMap.ext
      intro m
      simp only [VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, Complex.real_smul]
      ring
    rw [heq]
    exact h1c
  have hsmul_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) h) := by
    refine (h1'.const_mul (2 * Real.pi)).mono' hsmul_cont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun ξ => ?_)
    rw [VectorFourier.norm_fourierSMulRight]
    have hin : ‖innerSL ℝ ξ‖ ≤ ‖ξ‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) (fun w => by
        rw [innerSL_apply_apply, Real.norm_eq_abs]
        exact abs_real_inner_le_norm ξ w)
    have h1 : (2 * Real.pi) * ‖innerSL ℝ ξ‖ * ‖h ξ‖ ≤ (2 * Real.pi) * ‖ξ‖ * ‖h ξ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin (by positivity)) (norm_nonneg _)
    linarith
  have hdir : ∀ m : ℂ, ‖m‖ = 1 →
      Integrable (fun x => (fderiv ℝ v x m) ^ 2) ∧
      ∫ x, (fderiv ℝ v x m) ^ 2 =
        ∫ ξ, (2 * Real.pi * ⟪ξ, m⟫_ℝ) ^ 2 * ‖h ξ‖ ^ 2 := by
    intro m hm
    let gm : ℂ → ℂ := fun ξ => VectorFourier.fourierSMulRight (innerSL ℝ) h ξ m
    have hgm_cont : Continuous gm := hsmul_cont.clm_apply continuous_const
    have hgm_norm : ∀ ξ, ‖gm ξ‖ = (2 * Real.pi) * |⟪ξ, m⟫_ℝ| * ‖h ξ‖ := by
      intro ξ
      dsimp only [gm]
      rw [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply, norm_smul, norm_smul,
        norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      ring
    have hgm_le : ∀ ξ, ‖gm ξ‖ ≤ (2 * Real.pi) * (‖ξ‖ * ‖h ξ‖) := by
      intro ξ
      rw [hgm_norm ξ]
      have hab : |⟪ξ, m⟫_ℝ| ≤ ‖ξ‖ := by
        calc |⟪ξ, m⟫_ℝ| ≤ ‖ξ‖ * ‖m‖ := abs_real_inner_le_norm ξ m
          _ = ‖ξ‖ := by rw [hm, mul_one]
      have hnn : 0 ≤ (2 * Real.pi) * ‖h ξ‖ := by positivity
      nlinarith
    have hgm1 : Integrable gm :=
      (h1'.const_mul (2 * Real.pi)).mono' hgm_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hgm_le)
    have hgm2 : MemLp gm 2 :=
      (h2'.const_mul (2 * Real.pi)).mono' hgm_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hgm_le)
    obtain ⟨hFgm2, hplanch⟩ := plancherel_inv hgm1 hgm2
    have hpt : ∀ x, (fderiv ℝ v x m) ^ 2 = ‖𝓕⁻ gm x‖ ^ 2 := by
      intro x
      have h1d : fderiv ℝ (𝓕⁻ h) x = Complex.ofRealCLM.comp (fderiv ℝ v x) := by
        have hcomp : HasFDerivAt (fun y => Complex.ofRealCLM (v y))
            (Complex.ofRealCLM.comp (fderiv ℝ v x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x (hv_diff x).hasFDerivAt
        rw [hF_real]
        exact hcomp.fderiv
      have h2d : fderiv ℝ (𝓕⁻ h) x m = -(𝓕⁻ gm x) := by
        rw [(hF x).fderiv]
        simp only [ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, map_neg]
        congr 1
        rw [Real.fourierInv_eq_fourier_neg]
        exact Real.fourierIntegral_continuousLinearMap_apply' (L := innerSL ℝ) hsmul_int
      have h3d : ‖Complex.ofRealCLM (fderiv ℝ v x m)‖ = |fderiv ℝ v x m| := by
        simp [Complex.norm_real]
      have h4d : |fderiv ℝ v x m| = ‖𝓕⁻ gm x‖ := by
        rw [← h3d, ← ContinuousLinearMap.comp_apply, ← h1d, h2d, norm_neg]
      rw [← sq_abs, h4d]
    have hint : Integrable (fun x => (fderiv ℝ v x m) ^ 2) := by
      simp_rw [hpt]
      exact hFgm2.norm.integrable_sq
    refine ⟨hint, ?_⟩
    simp_rw [hpt]
    rw [hplanch]
    congr 1
    ext ξ
    rw [hgm_norm ξ]
    rw [mul_pow, mul_pow, sq_abs]
    ring
  obtain ⟨hint1, heq1⟩ := hdir 1 (by simp)
  obtain ⟨hintI, heqI⟩ := hdir Complex.I (by simp)
  have hdens : ∀ x, density v x = (fderiv ℝ v x 1) ^ 2 + (fderiv ℝ v x Complex.I) ^ 2 :=
    fun x => norm_sq_clm_complex (fderiv ℝ v x)
  have hdens_eq : density v = fun x => (fderiv ℝ v x 1) ^ 2 + (fderiv ℝ v x Complex.I) ^ 2 :=
    funext hdens
  have hint_dens : Integrable (density v) := by
    rw [hdens_eq]
    exact hint1.add hintI
  refine ⟨hv_diff, hint_dens, ?_⟩
  simp_rw [hdens]
  rw [integral_add hint1 hintI, heq1, heqI]
  have hint1_rhs : Integrable (fun ξ => (2 * Real.pi * ⟪ξ, (1 : ℂ)⟫_ℝ) ^ 2 * ‖h ξ‖ ^ 2) := by
    have hsq : Integrable (fun ξ => (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖h ξ‖) ^ 2) :=
      (h2'.integrable_sq).const_mul ((2 * Real.pi) ^ 2)
    refine hsq.mono' ?_ (Filter.Eventually.of_forall (fun ξ => ?_))
    · exact (((((innerSL ℝ).continuous.clm_apply continuous_const).const_mul _).pow 2).mul
        (hcont.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hre : ⟪ξ, (1 : ℂ)⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have := abs_real_inner_le_norm ξ (1 : ℂ)
        simp only [norm_one, mul_one] at this
        nlinarith [sq_abs ⟪ξ, (1 : ℂ)⟫_ℝ, abs_nonneg ⟪ξ, (1 : ℂ)⟫_ℝ, norm_nonneg ξ]
      have hnn : 0 ≤ (2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2 := by positivity
      calc (2 * Real.pi * ⟪ξ, (1 : ℂ)⟫_ℝ) ^ 2 * ‖h ξ‖ ^ 2
          = ((2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2) * ⟪ξ, (1 : ℂ)⟫_ℝ ^ 2 := by ring
        _ ≤ ((2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hre hnn
        _ = (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖h ξ‖) ^ 2 := by ring
  have hintI_rhs : Integrable (fun ξ => (2 * Real.pi * ⟪ξ, Complex.I⟫_ℝ) ^ 2 * ‖h ξ‖ ^ 2) := by
    have hsq : Integrable (fun ξ => (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖h ξ‖) ^ 2) :=
      (h2'.integrable_sq).const_mul ((2 * Real.pi) ^ 2)
    refine hsq.mono' ?_ (Filter.Eventually.of_forall (fun ξ => ?_))
    · exact (((((innerSL ℝ).continuous.clm_apply continuous_const).const_mul _).pow 2).mul
        (hcont.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have him : ⟪ξ, Complex.I⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have := abs_real_inner_le_norm ξ Complex.I
        simp only [Complex.norm_I, mul_one] at this
        nlinarith [sq_abs ⟪ξ, Complex.I⟫_ℝ, abs_nonneg ⟪ξ, Complex.I⟫_ℝ, norm_nonneg ξ]
      have hnn : 0 ≤ (2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2 := by positivity
      calc (2 * Real.pi * ⟪ξ, Complex.I⟫_ℝ) ^ 2 * ‖h ξ‖ ^ 2
          = ((2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2) * ⟪ξ, Complex.I⟫_ℝ ^ 2 := by ring
        _ ≤ ((2 * Real.pi) ^ 2 * ‖h ξ‖ ^ 2) * ‖ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left him hnn
        _ = (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖h ξ‖) ^ 2 := by ring
  rw [← integral_add hint1_rhs hintI_rhs]
  congr 1
  ext ξ
  have h1c : ⟪ξ, (1 : ℂ)⟫_ℝ = ξ.re := by simp [Complex.inner]
  have hIc : ⟪ξ, Complex.I⟫_ℝ = ξ.im := by simp [Complex.inner]
  have hsq : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [h1c, hIc]
  calc (2 * Real.pi * ξ.re) ^ 2 * ‖h ξ‖ ^ 2 + (2 * Real.pi * ξ.im) ^ 2 * ‖h ξ‖ ^ 2
      = (2 * Real.pi) ^ 2 * (ξ.re ^ 2 + ξ.im ^ 2) * ‖h ξ‖ ^ 2 := by ring
    _ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖h ξ‖ ^ 2 := by rw [hsq]
    _ = (2 * Real.pi * ‖ξ‖) ^ 2 * ‖h ξ‖ ^ 2 := by ring

/-! Section 4: Fixed radial smooth bump and its Fourier transform -/

private def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def chi (x : ℂ) : ℝ := bump x

private noncomputable def chiS : SchwartzMap ℂ ℂ :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private noncomputable def chiHat : SchwartzMap ℂ ℂ := 𝓕 chiS

private lemma chi_even (x : ℂ) : chi (-x) = chi x := bump.neg x

private lemma chiHat_apply (ξ : ℂ) : chiHat ξ = 𝓕 (fun x : ℂ => (chi x : ℂ)) ξ := rfl

private lemma chiHat_even (ξ : ℂ) : chiHat (-ξ) = chiHat ξ := by
  rw [chiHat_apply, chiHat_apply, Real.fourier_eq, Real.fourier_eq]
  have h := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℂ))
    (fun x : ℂ => Real.fourierChar (-⟪x, -ξ⟫_ℝ) • (chi x : ℂ))
  rw [← h]
  congr 1
  ext x
  simp [chi_even]

private lemma fourierInv_im_eq_zero_of_even_real {g : ℂ → ℂ}
    (heven : ∀ ξ, g (-ξ) = g ξ) (hreal : ∀ ξ, (g ξ).im = 0) (x : ℂ) :
    (𝓕⁻ g x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, Real.fourierInv_eq, ← integral_conj]
  have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℂ))
    (fun ξ : ℂ => Real.fourierChar ⟪ξ, x⟫_ℝ • g ξ)
  rw [← hneg]
  congr 1
  ext ξ
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply]
  have hg : conj (g ξ) = g ξ := Complex.conj_eq_iff_im.mpr (hreal ξ)
  rw [hg, heven ξ, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal, inner_neg_left, map_ofNat]
  ring

private lemma chiHat_im_eq_zero (ξ : ℂ) : (chiHat ξ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, chiHat_apply, Real.fourier_eq, ← integral_conj]
  have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℂ))
    (fun x : ℂ => Real.fourierChar (-⟪x, ξ⟫_ℝ) • (chi x : ℂ))
  rw [← hneg]
  congr 1
  ext x
  simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply,
    Complex.conj_ofReal, chi_even]
  rw [← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal, inner_neg_left, map_ofNat]
  ring

private lemma chiHat_zero_re_pos : 0 < (chiHat 0).re := by
  have h0 : chiHat 0 = ((∫ x : ℂ, chi x : ℝ) : ℂ) := by
    rw [chiHat_apply, Real.fourier_eq]
    have hpt : ∀ x : ℂ, Real.fourierChar (-⟪x, (0 : ℂ)⟫_ℝ) • (chi x : ℂ) =
        Complex.ofRealCLM (chi x) := by
      intro x
      rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
      rfl
    simp_rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm
      (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)
  rw [h0, Complex.ofReal_re]
  refine bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    bump.hasCompactSupport (fun x => bump.nonneg) (x := 0) ?_
  have h1 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [chi, h1]

private lemma schwartz_poly_integrable (n : ℕ) :
    Integrable (fun ζ : ℂ => (1 + ‖ζ‖) ^ n * ‖chiHat ζ‖) := by
  have h0 : Integrable (fun ζ : ℂ => ‖ζ‖ ^ 0 * ‖chiHat ζ‖) := chiHat.integrable_pow_mul volume 0
  have hn : Integrable (fun ζ : ℂ => ‖ζ‖ ^ n * ‖chiHat ζ‖) := chiHat.integrable_pow_mul volume n
  have hdom : Integrable (fun ζ : ℂ => (2 : ℝ) ^ n * (‖ζ‖ ^ 0 * ‖chiHat ζ‖ + ‖ζ‖ ^ n * ‖chiHat ζ‖)) :=
    (h0.add hn).const_mul ((2 : ℝ) ^ n)
  refine hdom.mono' (((continuous_const.add continuous_norm).pow n).mul chiHat.continuous.norm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖ζ‖) ^ n ≤ (2 : ℝ) ^ n * (1 + ‖ζ‖ ^ n) := by
    have hmax : 1 + ‖ζ‖ ≤ 2 * max 1 ‖ζ‖ := by
      have := le_max_left (1 : ℝ) ‖ζ‖
      have := le_max_right (1 : ℝ) ‖ζ‖
      linarith
    have h1 : (1 + ‖ζ‖) ^ n ≤ (2 * max 1 ‖ζ‖) ^ n :=
      pow_le_pow_left₀ (by positivity) hmax n
    rw [mul_pow] at h1
    have h2 : (max (1 : ℝ) ‖ζ‖) ^ n ≤ 1 + ‖ζ‖ ^ n := by
      rcases le_total 1 ‖ζ‖ with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg ζ) n]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h3 : (1 + ‖ζ‖) ^ n * ‖chiHat ζ‖ ≤ ((2 : ℝ) ^ n * (1 + ‖ζ‖ ^ n)) * ‖chiHat ζ‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  simpa [pow_zero, one_mul, mul_add, add_mul, mul_assoc] using h3

private lemma schwartz_poly_memLp2 (n : ℕ) :
    MemLp (fun ζ : ℂ => (1 + ‖ζ‖) ^ n * ‖chiHat ζ‖) 2 := by
  obtain ⟨C₀, hC₀, hbd⟩ := chiHat.decay 0 0
  have hbd' : ∀ ζ : ℂ, ‖chiHat ζ‖ ≤ C₀ := by
    intro ζ
    have := hbd ζ
    simpa [iteratedFDeriv_zero_eq_comp] using this
  have hint2 : Integrable (fun ζ : ℂ => ((1 + ‖ζ‖) ^ n * ‖chiHat ζ‖) ^ 2) := by
    refine ((schwartz_poly_integrable (2 * n)).const_mul C₀).mono'
      ((((continuous_const.add continuous_norm).pow n).mul chiHat.continuous.norm).pow 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ((1 + ‖ζ‖) ^ n * ‖chiHat ζ‖) ^ 2 =
        ‖chiHat ζ‖ * ((1 + ‖ζ‖) ^ (2 * n) * ‖chiHat ζ‖) := by
      rw [mul_pow, ← pow_mul, mul_comm n 2]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hbd' ζ) (by positivity)
  refine (memLp_two_iff_integrable_sq_norm
    (((continuous_const.add continuous_norm).pow n).mul chiHat.continuous.norm).aestronglyMeasurable).mpr ?_
  refine hint2.congr (Filter.Eventually.of_forall (fun ζ => ?_))
  dsimp only
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-! Section 5: Wave packet construction and Fourier formula -/

private noncomputable def wave (a R s : ℝ) (x : ℂ) : ℝ :=
  a * (2 * Real.pi * R) ^ (-s) * Real.cos (2 * Real.pi * R * x.re) * chi x

private lemma wave_smooth (a R s : ℝ) : ContDiff ℝ ∞ (wave a R s) := by
  have hcos : ContDiff ℝ ∞ (fun x : ℂ => Real.cos (2 * Real.pi * R * x.re)) :=
    Real.contDiff_cos.comp (contDiff_const.mul Complex.reCLM.contDiff)
  exact ((contDiff_const.mul hcos).mul bump.contDiff)

private lemma wave_compact (a R s : ℝ) : HasCompactSupport (wave a R s) :=
  bump.hasCompactSupport.mul_left

private lemma fourier_wave (a R s : ℝ) (ξ : ℂ) :
    𝓕 (fun y : ℂ => (wave a R s y : ℂ)) ξ =
      ((a * (2 * Real.pi * R) ^ (-s) / 2 : ℝ) : ℂ) * (chiHat (ξ - R) + chiHat (ξ + R)) := by
  rw [Real.fourier_eq]
  have hpt : ∀ y : ℂ,
      Real.fourierChar (-⟪y, ξ⟫_ℝ) • (wave a R s y : ℂ) =
        ((a * (2 * Real.pi * R) ^ (-s) / 2 : ℝ) : ℂ) *
          (Real.fourierChar (-⟪y, ξ - (R : ℂ)⟫_ℝ) • (chi y : ℂ) +
           Real.fourierChar (-⟪y, ξ + (R : ℂ)⟫_ℝ) • (chi y : ℂ)) := by
    intro y
    have hinner : ⟪y, (R : ℂ)⟫_ℝ = R * y.re := by
      simp [Complex.inner, mul_comm]
    have hcos : (Real.cos (2 * Real.pi * R * y.re) : ℂ) =
        ((Real.fourierChar ⟪y, (R : ℂ)⟫_ℝ : ℂ) + (Real.fourierChar (-⟪y, (R : ℂ)⟫_ℝ) : ℂ)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, Real.fourierChar_apply, Real.fourierChar_apply, hinner]
      push_cast
      congr 1
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hmul1 : (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (Real.fourierChar ⟪y, (R : ℂ)⟫_ℝ : ℂ) =
        (Real.fourierChar (-⟪y, ξ - (R : ℂ)⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      push_cast
      ring
    have hmul2 : (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (Real.fourierChar (-⟪y, (R : ℂ)⟫_ℝ) : ℂ) =
        (Real.fourierChar (-⟪y, ξ + (R : ℂ)⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_add]
      congr 1
      rw [inner_add_right]
      push_cast
      ring
    simp only [wave, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, hcos]
    push_cast
    calc (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) *
          ((a : ℂ) * ((2 * Real.pi * R) ^ (-s) : ℝ) *
            (((Real.fourierChar ⟪y, (R : ℂ)⟫_ℝ : ℂ) + (Real.fourierChar (-⟪y, (R : ℂ)⟫_ℝ) : ℂ)) / 2) *
            (chi y : ℂ))
        = ((a : ℂ) * ((2 * Real.pi * R) ^ (-s) : ℝ) / 2) *
          (((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (Real.fourierChar ⟪y, (R : ℂ)⟫_ℝ : ℂ)) * (chi y : ℂ) +
           ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * (Real.fourierChar (-⟪y, (R : ℂ)⟫_ℝ) : ℂ)) * (chi y : ℂ)) := by
            ring
      _ = ((a : ℂ) * ((2 * Real.pi * R) ^ (-s) : ℝ) / 2) *
          ((Real.fourierChar (-⟪y, ξ - (R : ℂ)⟫_ℝ) : ℂ) * (chi y : ℂ) +
           (Real.fourierChar (-⟪y, ξ + (R : ℂ)⟫_ℝ) : ℂ) * (chi y : ℂ)) := by
            rw [hmul1, hmul2]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint_shift : ∀ w : ℂ, Integrable (fun y : ℂ => Real.fourierChar (-⟪y, w⟫_ℝ) • (chi y : ℂ)) := by
    intro w
    have hcont : Continuous (fun y : ℂ => Real.fourierChar (-⟪y, w⟫_ℝ) • (chi y : ℂ)) :=
      (Real.continuous_fourierChar.comp
        ((innerSL ℝ).continuous.clm_apply continuous_const).neg).smul
        (Complex.continuous_ofReal.comp bump.continuous)
    have hsupp : HasCompactSupport (fun y : ℂ => Real.fourierChar (-⟪y, w⟫_ℝ) • (chi y : ℂ)) :=
      (bump.hasCompactSupport.comp_left Complex.ofReal_zero).smul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_add (hint_shift (ξ - R)) (hint_shift (ξ + R))]
  congr 1

private noncomputable def freqG (a R s : ℝ) (ξ : ℂ) : ℂ :=
  ((2 * Real.pi * ‖ξ‖) ^ s : ℝ) • 𝓕 (fun y : ℂ => (wave a R s y : ℂ)) ξ

private lemma freqG_eq {a R s : ℝ} (hR : 0 < R) (ξ : ℂ) :
    freqG a R s ξ = (((a / 2) * (‖ξ‖ / R) ^ s : ℝ) : ℂ) * (chiHat (ξ - R) + chiHat (ξ + R)) := by
  unfold freqG
  rw [fourier_wave, Complex.real_smul]
  rw [← mul_assoc]
  congr 1
  norm_cast
  have h2piR : 0 < 2 * Real.pi * R := by positivity
  have hpow : (2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * R) ^ (-s) = (‖ξ‖ / R) ^ s := by
    rw [Real.rpow_neg (le_of_lt h2piR), ← div_eq_mul_inv,
      ← Real.div_rpow (by positivity) (le_of_lt h2piR)]
    congr 1
    field_simp
  calc (2 * Real.pi * ‖ξ‖) ^ s * (a * (2 * Real.pi * R) ^ (-s) / 2)
      = (a / 2) * ((2 * Real.pi * ‖ξ‖) ^ s * (2 * Real.pi * R) ^ (-s)) := by ring
    _ = (a / 2) * (‖ξ‖ / R) ^ s := by rw [hpow]

private lemma freqG_even {a R s : ℝ} (hR : 0 < R) (ξ : ℂ) :
    freqG a R s (-ξ) = freqG a R s ξ := by
  rw [freqG_eq hR, freqG_eq hR, norm_neg]
  congr 1
  have h1 : chiHat (-ξ - R) = chiHat (ξ + R) := by
    rw [← chiHat_even (ξ + R)]
    congr 1; ring
  have h2 : chiHat (-ξ + R) = chiHat (ξ - R) := by
    rw [← chiHat_even (ξ - R)]
    congr 1; ring
  rw [h1, h2, add_comm]

private lemma freqG_im_eq_zero {a R s : ℝ} (hR : 0 < R) (ξ : ℂ) :
    (freqG a R s ξ).im = 0 := by
  rw [freqG_eq hR]
  simp [Complex.mul_im, chiHat_im_eq_zero]

private lemma freqG_continuous {a R s : ℝ} (hs : 0 < s) (hR : 0 < R) :
    Continuous (freqG a R s) := by
  have heq : freqG a R s = fun ξ =>
      (((a / 2) * (‖ξ‖ / R) ^ s : ℝ) : ℂ) * (chiHat (ξ - R) + chiHat (ξ + R)) :=
    funext (freqG_eq hR)
  rw [heq]
  have h1 : Continuous (fun ξ : ℂ => (a / 2) * (‖ξ‖ / R) ^ s) :=
    continuous_const.mul ((continuous_norm.div_const R).rpow_const (fun _ => Or.inr (le_of_lt hs)))
  have h2 : Continuous (fun ξ : ℂ => chiHat (ξ - R) + chiHat (ξ + R)) :=
    (chiHat.continuous.comp (continuous_id.sub continuous_const)).add
      (chiHat.continuous.comp (continuous_id.add continuous_const))
  exact (Complex.continuous_ofReal.comp h1).mul h2

private lemma norm_div_le_one_add_sub {R : ℝ} (hR : 1 ≤ R) (ξ : ℂ) :
    ‖ξ‖ / R ≤ 1 + ‖ξ - R‖ := by
  have hRpos : 0 < R := by linarith
  have htri : ‖ξ‖ ≤ ‖ξ - R‖ + R := by
    have h1 : ‖ξ‖ = ‖(ξ - (R : ℂ)) + (R : ℂ)‖ := by ring_nf
    rw [h1]
    calc ‖(ξ - (R : ℂ)) + (R : ℂ)‖ ≤ ‖ξ - (R : ℂ)‖ + ‖(R : ℂ)‖ := norm_add_le _ _
      _ = ‖ξ - (R : ℂ)‖ + R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  rw [div_le_iff₀ hRpos]
  nlinarith [norm_nonneg (ξ - (R : ℂ))]

private lemma norm_div_le_one_add_add {R : ℝ} (hR : 1 ≤ R) (ξ : ℂ) :
    ‖ξ‖ / R ≤ 1 + ‖ξ + R‖ := by
  have h := norm_div_le_one_add_sub hR (-ξ)
  rw [norm_neg] at h
  have h2 : ‖-ξ - (R : ℂ)‖ = ‖ξ + (R : ℂ)‖ := by
    rw [← norm_neg]; congr 1; ring
  rwa [h2] at h

private lemma rpow_le_pow_ceil {s x : ℝ} (_hs : 0 < s) (hx : 1 ≤ x) :
    x ^ s ≤ x ^ (Nat.ceil s) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil s)

/-! Section 6: Main theorem proof -/

set_option maxHeartbeats 800000 in
private lemma main_proof :
    ∀ s q : ℝ, 1 < s → 2 < q →
    ∀ C M δ : ℝ, 0 ≤ C → 0 < δ →
    ∃ u : ℂ → ℝ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      Differentiable ℝ (lambdaS s u) ∧
      Differentiable ℝ (powerAbs q (lambdaS s u)) ∧
      Integrable (fun x => |u x| ^ q) ∧
      Integrable (fun x => |lambdaS s u x| ^ q) ∧
      Integrable (fun x => |u x| ^ 2) ∧
      Integrable (fun x => |lambdaS s u x| ^ 2) ∧
      Integrable (density (lambdaS s u)) ∧
      Integrable (density (powerAbs q (lambdaS s u))) ∧
      wsNorm s q u ≤ δ ∧
      wsNorm s 2 u ≤ δ ∧
      (∀ x, |lambdaS s u x| ≤ δ) ∧
      C * (∫ x, density (powerAbs q (lambdaS s u)) x) + M <
        ∫ x, density (lambdaS s u) x := by
  intro s q hs hq C M δ hC hδ
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < q := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  let k : ℕ := Nat.ceil s
  let w₁ : ℂ → ℝ := fun ζ => (1 + ‖ζ‖) ^ k * ‖chiHat ζ‖
  let w₂ : ℂ → ℝ := fun ζ => (1 + ‖ζ‖) ^ (k + 1) * ‖chiHat ζ‖
  have hw₁_int : Integrable w₁ := schwartz_poly_integrable k
  have hw₁_mem2 : MemLp w₁ 2 := schwartz_poly_memLp2 k
  have hw₂_int : Integrable w₂ := schwartz_poly_integrable (k + 1)
  have hw₂_mem2 : MemLp w₂ 2 := schwartz_poly_memLp2 (k + 1)
  let I₁ : ℝ := ∫ ζ, w₁ ζ
  let I₂ : ℝ := ∫ ζ, (w₁ ζ) ^ 2
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg (fun ζ => by positivity)
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg (fun ζ => sq_nonneg _)
  let M₁ : ℝ := I₁ + 1
  let M₂ : ℝ := I₂ + 1
  have hM₁ : 0 < M₁ := by linarith
  have hM₂ : 0 < M₂ := by linarith
  have hchi_int_q : Integrable (fun x : ℂ => |chi x| ^ q) := by
    have hcont : Continuous (fun x : ℂ => |chi x| ^ q) :=
      bump.continuous.abs.rpow_const (fun _ => Or.inr (le_of_lt hq0))
    have hsupp : HasCompactSupport (fun x : ℂ => |chi x| ^ q) :=
      bump.hasCompactSupport.comp_left (g := fun t : ℝ => |t| ^ q) (by simp [Real.zero_rpow (ne_of_gt hq0)])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hchi_int_2 : Integrable (fun x : ℂ => |chi x| ^ (2 : ℝ)) := by
    have hcont : Continuous (fun x : ℂ => |chi x| ^ (2 : ℝ)) :=
      bump.continuous.abs.rpow_const (fun _ => Or.inr (by norm_num))
    have hsupp : HasCompactSupport (fun x : ℂ => |chi x| ^ (2 : ℝ)) :=
      bump.hasCompactSupport.comp_left (g := fun t : ℝ => |t| ^ (2 : ℝ)) (by simp)
    exact hcont.integrable_of_hasCompactSupport hsupp
  let Nq : ℝ := lpNorm q chi + (M₁ ^ (q - 2) * M₂) ^ (1 / q) + 1
  let N₂ : ℝ := lpNorm 2 chi + M₂ ^ ((1 : ℝ) / 2) + 1
  have hlp_nn : ∀ (p : ℝ) (f : ℂ → ℝ), 0 ≤ lpNorm p f := fun p f =>
    Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hNq : 0 < Nq := by
    have := hlp_nn q chi
    have : 0 ≤ (M₁ ^ (q - 2) * M₂) ^ (1 / q) := Real.rpow_nonneg (by positivity) _
    linarith
  have hN₂ : 0 < N₂ := by
    have := hlp_nn 2 chi
    have : 0 ≤ M₂ ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hM₂) _
    linarith
  -- Choose a > 0 small enough for all lower-order norm bounds and dissipation ratio ≤ 1/2
  let a_diss : ℝ := (1 / (2 * (C * (q / 2) ^ 2 + 1))) ^ (1 / (q - 2)) / M₁
  have ha_diss : 0 < a_diss := by
    have hden : 0 < 2 * (C * (q / 2) ^ 2 + 1) := by positivity
    exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hden) _) hM₁
  let a : ℝ := min (min (δ / M₁) (δ / Nq)) (min (δ / N₂) a_diss)
  have ha : 0 < a := by
    refine lt_min (lt_min (div_pos hδ hM₁) (div_pos hδ hNq)) (lt_min (div_pos hδ hN₂) ha_diss)
  have ha_M1 : a * M₁ ≤ δ := by
    have hle : a ≤ δ / M₁ := (min_le_left _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right hle (le_of_lt hM₁)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hM₁))
  have ha_Nq : a * Nq ≤ δ := by
    have hle : a ≤ δ / Nq := (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right hle (le_of_lt hNq)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hNq))
  have ha_N2 : a * N₂ ≤ δ := by
    have hle : a ≤ δ / N₂ := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right hle (le_of_lt hN₂)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hN₂))
  have ha_diss_le : C * (q / 2) ^ 2 * (a * M₁) ^ (q - 2) ≤ 1 / 2 := by
    have hle : a * M₁ ≤ (1 / (2 * (C * (q / 2) ^ 2 + 1))) ^ (1 / (q - 2)) := by
      have h1 : a ≤ a_diss := (min_le_right _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right h1 (le_of_lt hM₁)).trans_eq (div_mul_cancel₀ _ (ne_of_gt hM₁))
    have hpow : (a * M₁) ^ (q - 2) ≤ 1 / (2 * (C * (q / 2) ^ 2 + 1)) := by
      calc (a * M₁) ^ (q - 2)
          ≤ ((1 / (2 * (C * (q / 2) ^ 2 + 1))) ^ (1 / (q - 2))) ^ (q - 2) :=
            Real.rpow_le_rpow (by positivity) hle (le_of_lt hqm2)
        _ = (1 / (2 * (C * (q / 2) ^ 2 + 1))) ^ ((1 / (q - 2)) * (q - 2)) := by
            rw [← Real.rpow_mul (by positivity)]
        _ = 1 / (2 * (C * (q / 2) ^ 2 + 1)) := by
            rw [one_div_mul_cancel (ne_of_gt hqm2), Real.rpow_one]
    have hcoeff : 0 ≤ C * (q / 2) ^ 2 := by positivity
    calc C * (q / 2) ^ 2 * (a * M₁) ^ (q - 2)
        ≤ C * (q / 2) ^ 2 * (1 / (2 * (C * (q / 2) ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hpow hcoeff
      _ ≤ (C * (q / 2) ^ 2 + 1) * (1 / (2 * (C * (q / 2) ^ 2 + 1))) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp
  -- Prepare lower bound parameters from chiHat
  let c₀ : ℝ := (chiHat 0).re
  have hc₀ : 0 < c₀ := chiHat_zero_re_pos
  have hcont_re : Continuous (fun ζ : ℂ => (chiHat ζ).re) :=
    Complex.continuous_re.comp chiHat.continuous
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousAt_iff.mp hcont_re.continuousAt (c₀ / 2) (by linarith)
  let r₀ : ℝ := min r₁ (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min hr₁ (by norm_num)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_right _ _
  have hball_re : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, c₀ / 2 ≤ (chiHat ζ).re := by
    intro ζ hζ
    have hlt : dist ζ 0 < r₁ := (Metric.mem_ball.mp hζ).trans_le (min_le_left _ _)
    have hdist : dist (chiHat ζ).re c₀ < c₀ / 2 := hr₁_ball hlt
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith
  obtain ⟨Cdec, hCdec, hdec⟩ := chiHat.decay 1 0
  have hdec' : ∀ ζ : ℂ, ‖ζ‖ * ‖chiHat ζ‖ ≤ Cdec := by
    intro ζ
    have := hdec ζ
    simpa [iteratedFDeriv_zero_eq_comp] using this
  let R₀ : ℝ := max 2 (4 * Cdec / c₀)
  have hR₀_ge2 : 2 ≤ R₀ := le_max_left _ _
  have hmu_pos : 0 < (volume : Measure ℂ).real (Metric.ball (0 : ℂ) r₀) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume 0 hr₀_pos))
      (ne_of_lt (measure_ball_lt_top))
  let K : ℝ := (volume : Measure ℂ).real (Metric.ball (0 : ℂ) r₀) *
    (Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2)
  have hK : 0 < K := by positivity
  let R : ℝ := max R₀ (Real.sqrt ((2 * (|M| + 1)) / K) + 1)
  have hR_geR0 : R₀ ≤ R := le_max_left _ _
  have hR_ge2 : 2 ≤ R := hR₀_ge2.trans hR_geR0
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_big : 2 * M < K * R ^ 2 := by
    have h1 : Real.sqrt ((2 * (|M| + 1)) / K) < R := by
      have : Real.sqrt ((2 * (|M| + 1)) / K) + 1 ≤ R := le_max_right _ _
      linarith
    have h2 : (2 * (|M| + 1)) / K < R ^ 2 := by
      have hsq : (Real.sqrt ((2 * (|M| + 1)) / K)) ^ 2 < R ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg ((2 * (|M| + 1)) / K)]) h1
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h3 : 2 * (|M| + 1) < K * R ^ 2 := (div_lt_iff₀' hK).mp h2
    linarith [le_abs_self M]
  -- Now set u := wave a R s and verify all properties!
  let u : ℂ → ℝ := wave a R s
  let g : ℂ → ℂ := freqG a R s
  let v : ℂ → ℝ := lambdaS s u
  have hv_def : v = fun x => (𝓕⁻ g x).re := rfl
  have hg_cont : Continuous g := freqG_continuous hs0 hR_pos
  have hg_real : ∀ x, (𝓕⁻ g x).im = 0 :=
    fourierInv_im_eq_zero_of_even_real (freqG_even hR_pos) (freqG_im_eq_zero hR_pos)
  have hg_bound : ∀ ξ : ℂ, ‖g ξ‖ ≤ (a / 2) * (w₁ (ξ - R) + w₁ (ξ + R)) := by
    intro ξ
    dsimp only [g]
    rw [freqG_eq hR_pos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have htri : ‖chiHat (ξ - R) + chiHat (ξ + R)‖ ≤ ‖chiHat (ξ - R)‖ + ‖chiHat (ξ + R)‖ :=
      norm_add_le _ _
    have hsub : (‖ξ‖ / R) ^ s ≤ (1 + ‖ξ - R‖) ^ k :=
      (Real.rpow_le_rpow (by positivity) (norm_div_le_one_add_sub hR_ge1 ξ) (le_of_lt hs0)).trans
        (rpow_le_pow_ceil hs0 (by linarith [norm_nonneg (ξ - (R : ℂ))]))
    have hadd : (‖ξ‖ / R) ^ s ≤ (1 + ‖ξ + R‖) ^ k :=
      (Real.rpow_le_rpow (by positivity) (norm_div_le_one_add_add hR_ge1 ξ) (le_of_lt hs0)).trans
        (rpow_le_pow_ceil hs0 (by linarith [norm_nonneg (ξ + (R : ℂ))]))
    calc (a / 2) * (‖ξ‖ / R) ^ s * ‖chiHat (ξ - R) + chiHat (ξ + R)‖
        ≤ (a / 2) * (‖ξ‖ / R) ^ s * (‖chiHat (ξ - R)‖ + ‖chiHat (ξ + R)‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (a / 2) * ((‖ξ‖ / R) ^ s * ‖chiHat (ξ - R)‖ + (‖ξ‖ / R) ^ s * ‖chiHat (ξ + R)‖) := by
          ring
      _ ≤ (a / 2) * ((1 + ‖ξ - R‖) ^ k * ‖chiHat (ξ - R)‖ + (1 + ‖ξ + R‖) ^ k * ‖chiHat (ξ + R)‖) := by
          gcongr
      _ = (a / 2) * (w₁ (ξ - R) + w₁ (ξ + R)) := rfl
  have hg1_dom : Integrable (fun ξ : ℂ => (a / 2) * (w₁ (ξ - R) + w₁ (ξ + R))) :=
    ((hw₁_int.comp_sub_right (R : ℂ)).add (hw₁_int.comp_add_right (R : ℂ))).const_mul (a / 2)
  have hg1 : Integrable g :=
    hg1_dom.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bound)
  have hg1_norm_le : ∫ ξ, ‖g ξ‖ ≤ a * I₁ := by
    calc ∫ ξ, ‖g ξ‖
        ≤ ∫ ξ, (a / 2) * (w₁ (ξ - R) + w₁ (ξ + R)) :=
          integral_mono hg1.norm hg1_dom hg_bound
      _ = (a / 2) * ((∫ ξ, w₁ (ξ - R)) + (∫ ξ, w₁ (ξ + R))) := by
          rw [integral_const_mul,
            integral_add (hw₁_int.comp_sub_right (R : ℂ)) (hw₁_int.comp_add_right (R : ℂ))]
      _ = (a / 2) * (I₁ + I₁) := by
          rw [MeasureTheory.integral_sub_right_eq_self, MeasureTheory.integral_add_right_eq_self]
      _ = a * I₁ := by ring
  have hg2_dom : MemLp (fun ξ : ℂ => (a / 2) * (w₁ (ξ - R) + w₁ (ξ + R))) 2 := by
    have hsub2 : MemLp (fun ξ : ℂ => w₁ (ξ - R)) 2 :=
      hw₁_mem2.comp_measurePreserving (measurePreserving_sub_right volume (R : ℂ))
    have hadd2 : MemLp (fun ξ : ℂ => w₁ (ξ + R)) 2 :=
      hw₁_mem2.comp_measurePreserving (measurePreserving_add_right volume (R : ℂ))
    exact (hsub2.add hadd2).const_mul (a / 2)
  have hg2 : MemLp g 2 :=
    hg2_dom.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall hg_bound)
  have hg2_norm_le : ∫ ξ, ‖g ξ‖ ^ 2 ≤ a ^ 2 * I₂ := by
    have hsq_bound : ∀ ξ : ℂ, ‖g ξ‖ ^ 2 ≤ (a ^ 2 / 2) * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2) := by
      intro ξ
      have h1 := hg_bound ξ
      have h2 : ‖g ξ‖ ^ 2 ≤ ((a / 2) * (w₁ (ξ - R) + w₁ (ξ + R))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (w₁ (ξ - R) + w₁ (ξ + R)) ^ 2 ≤ 2 * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2) := by
        nlinarith [sq_nonneg (w₁ (ξ - R) - w₁ (ξ + R))]
      calc ‖g ξ‖ ^ 2 ≤ (a / 2) ^ 2 * (w₁ (ξ - R) + w₁ (ξ + R)) ^ 2 := by linarith [mul_pow (a / 2) (w₁ (ξ - R) + w₁ (ξ + R)) 2]
        _ ≤ (a / 2) ^ 2 * (2 * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (a ^ 2 / 2) * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2) := by ring
    have hw₁_sq : Integrable (fun ζ : ℂ => (w₁ ζ) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using hw₁_mem2.integrable_sq
    have hdom_sq : Integrable (fun ξ : ℂ => (a ^ 2 / 2) * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2)) :=
      ((hw₁_sq.comp_sub_right (R : ℂ)).add (hw₁_sq.comp_add_right (R : ℂ))).const_mul (a ^ 2 / 2)
    calc ∫ ξ, ‖g ξ‖ ^ 2
        ≤ ∫ ξ, (a ^ 2 / 2) * ((w₁ (ξ - R)) ^ 2 + (w₁ (ξ + R)) ^ 2) :=
          integral_mono hg2.norm.integrable_sq hdom_sq hsq_bound
      _ = (a ^ 2 / 2) * ((∫ ξ, (w₁ (ξ - R)) ^ 2) + (∫ ξ, (w₁ (ξ + R)) ^ 2)) := by
          rw [integral_const_mul,
            integral_add (hw₁_sq.comp_sub_right (R : ℂ)) (hw₁_sq.comp_add_right (R : ℂ))]
      _ = (a ^ 2 / 2) * (I₂ + I₂) := by
          rw [MeasureTheory.integral_sub_right_eq_self (fun ζ => (w₁ ζ) ^ 2),
            MeasureTheory.integral_add_right_eq_self (fun ζ => (w₁ ζ) ^ 2)]
      _ = a ^ 2 * I₂ := by ring
  -- Weighted integrability ‖ξ‖ * ‖g ξ‖ in L1 and L2
  have hwg_bound : ∀ ξ : ℂ, ‖ξ‖ * ‖g ξ‖ ≤ (a * R / 2) * (w₂ (ξ - R) + w₂ (ξ + R)) := by
    intro ξ
    have h1 := hg_bound ξ
    have hsub_xi : ‖ξ‖ ≤ R * (1 + ‖ξ - R‖) := by
      have := norm_div_le_one_add_sub hR_ge1 ξ
      rwa [div_le_iff₀ hR_pos, mul_comm] at this
    have hadd_xi : ‖ξ‖ ≤ R * (1 + ‖ξ + R‖) := by
      have := norm_div_le_one_add_add hR_ge1 ξ
      rwa [div_le_iff₀ hR_pos, mul_comm] at this
    calc ‖ξ‖ * ‖g ξ‖
        ≤ ‖ξ‖ * ((a / 2) * (w₁ (ξ - R) + w₁ (ξ + R))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (a / 2) * (‖ξ‖ * w₁ (ξ - R) + ‖ξ‖ * w₁ (ξ + R)) := by ring
      _ ≤ (a / 2) * ((R * (1 + ‖ξ - R‖)) * w₁ (ξ - R) + (R * (1 + ‖ξ + R‖)) * w₁ (ξ + R)) := by
          gcongr
      _ = (a * R / 2) * (w₂ (ξ - R) + w₂ (ξ + R)) := by
          simp only [w₁, w₂, pow_succ]
          ring
  have hwg_cont : Continuous (fun ξ : ℂ => ‖ξ‖ * ‖g ξ‖) :=
    continuous_norm.mul hg_cont.norm
  have hwg1 : Integrable (fun ξ : ℂ => ‖ξ‖ * ‖g ξ‖) := by
    have hdom : Integrable (fun ξ : ℂ => (a * R / 2) * (w₂ (ξ - R) + w₂ (ξ + R))) :=
      ((hw₂_int.comp_sub_right (R : ℂ)).add (hw₂_int.comp_add_right (R : ℂ))).const_mul (a * R / 2)
    refine hdom.mono' hwg_cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun ξ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hwg_bound ξ
  have hwg2 : MemLp (fun ξ : ℂ => ‖ξ‖ * ‖g ξ‖) 2 := by
    have hsub2 : MemLp (fun ξ : ℂ => w₂ (ξ - R)) 2 :=
      hw₂_mem2.comp_measurePreserving (measurePreserving_sub_right volume (R : ℂ))
    have hadd2 : MemLp (fun ξ : ℂ => w₂ (ξ + R)) 2 :=
      hw₂_mem2.comp_measurePreserving (measurePreserving_add_right volume (R : ℂ))
    have hdom : MemLp (fun ξ : ℂ => (a * R / 2) * (w₂ (ξ - R) + w₂ (ξ + R))) 2 :=
      (hsub2.add hadd2).const_mul (a * R / 2)
    refine hdom.mono' hwg_cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun ξ => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hwg_bound ξ
  -- L∞, L2, Lq bounds on v = lambdaS s u
  have hv_linf : ∀ x : ℂ, |v x| ≤ a * M₁ := by
    intro x
    have h1 : |v x| ≤ ‖𝓕⁻ g x‖ := Complex.abs_re_le_norm (𝓕⁻ g x)
    have h2 : ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
      rw [Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext ξ
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Real.fourierChar_apply,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    calc |v x| ≤ ∫ ξ, ‖g ξ‖ := h1.trans h2
      _ ≤ a * I₁ := hg1_norm_le
      _ ≤ a * M₁ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (le_of_lt ha)
  have hv_linf_delta : ∀ x : ℂ, |v x| ≤ δ := fun x => (hv_linf x).trans ha_M1
  obtain ⟨hFg2, hFg_planch⟩ := plancherel_inv hg1 hg2
  have hv_eq_norm : ∀ x, |v x| = ‖𝓕⁻ g x‖ := by
    intro x
    have : 𝓕⁻ g x = ((v x : ℝ) : ℂ) := Complex.ext rfl (by simp [hg_real x])
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hv_int2 : Integrable (fun x => |v x| ^ (2 : ℝ)) := by
    have : (fun x => |v x| ^ (2 : ℝ)) = fun x => ‖𝓕⁻ g x‖ ^ 2 := by
      ext x; rw [hv_eq_norm, Real.rpow_two]
    rw [this]
    exact hFg2.norm.integrable_sq
  have hv_l2_sq : ∫ x, |v x| ^ (2 : ℝ) ≤ a ^ 2 * M₂ := by
    have heq : ∫ x, |v x| ^ (2 : ℝ) = ∫ x, ‖𝓕⁻ g x‖ ^ 2 := by
      congr 1; ext x; rw [hv_eq_norm, Real.rpow_two]
    rw [heq, hFg_planch]
    exact hg2_norm_le.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg a))
  have hv_intq : Integrable (fun x => |v x| ^ q) := by
    have hcont_v : Continuous v := by
      have hFn : 𝓕⁻ g = fun w => 𝓕 g (-w) := funext (Real.fourierInv_eq_fourier_neg g)
      have hc : Continuous (𝓕⁻ g) := by
        rw [hFn]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hg1).comp continuous_neg
      exact Complex.continuous_re.comp hc
    refine (hv_int2.const_mul ((a * M₁) ^ (q - 2))).mono'
      (hcont_v.abs.rpow_const (fun _ => Or.inr (le_of_lt hq0))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hv0 : |v x| = 0
    · rw [hv0, Real.zero_rpow (ne_of_gt hq0)]
      positivity
    · have hvpos : 0 < |v x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0)
      have hsplit : |v x| ^ q = |v x| ^ (q - 2) * |v x| ^ (2 : ℝ) := by
        rw [← Real.rpow_add hvpos]; ring_nf
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hv_linf x) (le_of_lt hqm2))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hv_lq_pow : ∫ x, |v x| ^ q ≤ a ^ q * (M₁ ^ (q - 2) * M₂) := by
    have hpt : ∀ x, |v x| ^ q ≤ (a * M₁) ^ (q - 2) * |v x| ^ (2 : ℝ) := by
      intro x
      by_cases hv0 : |v x| = 0
      · rw [hv0, Real.zero_rpow (ne_of_gt hq0)]; positivity
      · have hvpos : 0 < |v x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0)
        have hsplit : |v x| ^ q = |v x| ^ (q - 2) * |v x| ^ (2 : ℝ) := by
          rw [← Real.rpow_add hvpos]; ring_nf
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (hv_linf x) (le_of_lt hqm2))
          (Real.rpow_nonneg (abs_nonneg _) _)
    calc ∫ x, |v x| ^ q
        ≤ ∫ x, (a * M₁) ^ (q - 2) * |v x| ^ (2 : ℝ) :=
          integral_mono hv_intq (hv_int2.const_mul _) hpt
      _ = (a * M₁) ^ (q - 2) * ∫ x, |v x| ^ (2 : ℝ) := integral_const_mul _ _
      _ ≤ (a * M₁) ^ (q - 2) * (a ^ 2 * M₂) :=
          mul_le_mul_of_nonneg_left hv_l2_sq (by positivity)
      _ = (a ^ (q - 2) * a ^ (2 : ℝ)) * (M₁ ^ (q - 2) * M₂) := by
          rw [Real.mul_rpow (le_of_lt ha) (le_of_lt hM₁), Real.rpow_two]
          ring
      _ = a ^ q * (M₁ ^ (q - 2) * M₂) := by
          rw [← Real.rpow_add ha]; ring_nf
  -- L2 and Lq bounds on u itself
  have hu_le : ∀ x, |u x| ≤ a * |chi x| := by
    intro x
    have h2piR : 1 ≤ 2 * Real.pi * R := by
      have := Real.pi_gt_three
      nlinarith
    have hpow : (2 * Real.pi * R) ^ (-s) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      have h1 : (1 : ℝ) ≤ (2 * Real.pi * R) ^ s := Real.one_le_rpow h2piR (le_of_lt hs0)
      exact inv_le_one_of_one_le₀ h1
    have hcos : |Real.cos (2 * Real.pi * R * x.re)| ≤ 1 := Real.abs_cos_le_one _
    simp only [u, wave, abs_mul, abs_of_pos ha,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < 2 * Real.pi * R) (-s))]
    calc a * (2 * Real.pi * R) ^ (-s) * |Real.cos (2 * Real.pi * R * x.re)| * |chi x|
        ≤ a * 1 * 1 * |chi x| := by gcongr
      _ = a * |chi x| := by ring
  have hu_intq : Integrable (fun x => |u x| ^ q) := by
    refine (hchi_int_q.const_mul (a ^ q)).mono'
      (((wave_smooth a R s).continuous.abs.rpow_const (fun _ => Or.inr (le_of_lt hq0)))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hu_le x) (le_of_lt hq0)
  have hu_int2 : Integrable (fun x => |u x| ^ (2 : ℝ)) := by
    refine (hchi_int_2.const_mul (a ^ (2 : ℝ))).mono'
      (((wave_smooth a R s).continuous.abs.rpow_const (fun _ => Or.inr (by norm_num)))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hu_le x) (by norm_num)
  have hlp_u_q : S_mo_319154_c3.lpNorm q u ≤ a * S_mo_319154_c3.lpNorm q chi := by
    unfold S_mo_319154_c3.lpNorm
    have h1 : ∫ x, |u x| ^ q ≤ a ^ q * ∫ x, |chi x| ^ q := by
      rw [← integral_const_mul]
      refine integral_mono hu_intq (hchi_int_q.const_mul (a ^ q)) (fun x => ?_)
      rw [← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hu_le x) (le_of_lt hq0)
    calc (∫ x, |u x| ^ q) ^ (1 / q)
        ≤ (a ^ q * ∫ x, |chi x| ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
            h1 (by positivity)
      _ = (a ^ q) ^ (1 / q) * (∫ x, |chi x| ^ q) ^ (1 / q) :=
          Real.mul_rpow (by positivity) (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
      _ = a * (∫ x, |chi x| ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (le_of_lt ha), mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
  have hlp_u_2 : S_mo_319154_c3.lpNorm 2 u ≤ a * S_mo_319154_c3.lpNorm 2 chi := by
    unfold S_mo_319154_c3.lpNorm
    have h1 : ∫ x, |u x| ^ (2 : ℝ) ≤ a ^ (2 : ℝ) * ∫ x, |chi x| ^ (2 : ℝ) := by
      rw [← integral_const_mul]
      refine integral_mono hu_int2 (hchi_int_2.const_mul (a ^ (2 : ℝ))) (fun x => ?_)
      rw [← Real.mul_rpow (le_of_lt ha) (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hu_le x) (by norm_num)
    calc (∫ x, |u x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (a ^ (2 : ℝ) * ∫ x, |chi x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
            h1 (by positivity)
      _ = (a ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ x, |chi x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          Real.mul_rpow (by positivity) (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
      _ = a * (∫ x, |chi x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [← Real.rpow_mul (le_of_lt ha)]; norm_num
  have hlp_v_q : S_mo_319154_c3.lpNorm q v ≤ a * (M₁ ^ (q - 2) * M₂) ^ (1 / q) := by
    unfold S_mo_319154_c3.lpNorm
    calc (∫ x, |v x| ^ q) ^ (1 / q)
        ≤ (a ^ q * (M₁ ^ (q - 2) * M₂)) ^ (1 / q) :=
          Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
            hv_lq_pow (by positivity)
      _ = (a ^ q) ^ (1 / q) * (M₁ ^ (q - 2) * M₂) ^ (1 / q) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = a * (M₁ ^ (q - 2) * M₂) ^ (1 / q) := by
          rw [← Real.rpow_mul (le_of_lt ha), mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
  have hlp_v_2 : S_mo_319154_c3.lpNorm 2 v ≤ a * M₂ ^ ((1 : ℝ) / 2) := by
    unfold S_mo_319154_c3.lpNorm
    calc (∫ x, |v x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (a ^ 2 * M₂) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _))
            hv_l2_sq (by positivity)
      _ = (a ^ 2) ^ (1 / (2 : ℝ)) * M₂ ^ (1 / (2 : ℝ)) :=
          Real.mul_rpow (sq_nonneg a) (le_of_lt hM₂)
      _ = a * M₂ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_two a, ← Real.rpow_mul (le_of_lt ha)]; norm_num
  have hws_q : wsNorm s q u ≤ δ := by
    unfold wsNorm
    calc lpNorm q u + lpNorm q v
        ≤ a * lpNorm q chi + a * (M₁ ^ (q - 2) * M₂) ^ (1 / q) := add_le_add hlp_u_q hlp_v_q
      _ = a * (lpNorm q chi + (M₁ ^ (q - 2) * M₂) ^ (1 / q)) := by ring
      _ ≤ a * Nq := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (le_of_lt ha)
      _ ≤ δ := ha_Nq
  have hws_2 : wsNorm s 2 u ≤ δ := by
    unfold wsNorm
    calc lpNorm 2 u + lpNorm 2 v
        ≤ a * lpNorm 2 chi + a * M₂ ^ ((1 : ℝ) / 2) := add_le_add hlp_u_2 hlp_v_2
      _ = a * (lpNorm 2 chi + M₂ ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ a * N₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (le_of_lt ha)
      _ ≤ δ := ha_N2
  -- Gradient energy identity and dissipation bound
  obtain ⟨hv_diff, hdv_int, hdv_eq⟩ := fderiv_fourierInv_real hg_cont hg1 hwg1 hwg2 hg_real
  change Differentiable ℝ v at hv_diff
  change Integrable (density v) at hdv_int
  change ∫ x, density v x = ∫ ξ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 at hdv_eq
  obtain ⟨hp_diff, hdp_eq⟩ := density_powerAbs hq hv_diff
  have hdp_bound : ∀ x, density (powerAbs q v) x ≤
      (q / 2) ^ 2 * (a * M₁) ^ (q - 2) * density v x := by
    intro x
    rw [hdp_eq x]
    have hpow : |v x| ^ (q - 2) ≤ (a * M₁) ^ (q - 2) :=
      Real.rpow_le_rpow (abs_nonneg _) (hv_linf x) (le_of_lt hqm2)
    have hdv_nn : 0 ≤ density v x := sq_nonneg _
    have hq2_nn : 0 ≤ (q / 2) ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hq2_nn) hdv_nn
  have hdp_int : Integrable (density (powerAbs q v)) := by
    have hmeas : AEStronglyMeasurable (density (powerAbs q v)) volume := by
      have heq : density (powerAbs q v) =
          fun x => (q / 2) ^ 2 * |v x| ^ (q - 2) * density v x := funext hdp_eq
      rw [heq]
      exact (continuous_const.mul
        (hv_diff.continuous.abs.rpow_const (fun _ => Or.inr (le_of_lt hqm2)))).aestronglyMeasurable.mul
        hdv_int.aestronglyMeasurable
    refine (hdv_int.const_mul ((q / 2) ^ 2 * (a * M₁) ^ (q - 2))).mono' hmeas
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdp_bound x
  have hdp_le : ∫ x, density (powerAbs q v) x ≤
      (q / 2) ^ 2 * (a * M₁) ^ (q - 2) * ∫ x, density v x := by
    rw [← integral_const_mul]
    exact integral_mono hdp_int (hdv_int.const_mul _) hdp_bound
  -- Lower bound on ∫ density v x via ball around R
  have hT_lower : K * R ^ 2 ≤ ∫ x, density v x := by
    rw [hdv_eq]
    have hintegrand_int : Integrable (fun ξ : ℂ => (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2) := by
      have : (fun ξ : ℂ => (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2) =
          fun ξ => (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖g ξ‖) ^ 2 := by
        ext ξ; ring
      rw [this]
      exact (hwg2.integrable_sq).const_mul _
    have hset_le : ∫ ξ in Metric.ball (R : ℂ) r₀, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 ≤
        ∫ ξ, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 :=
      setIntegral_le_integral hintegrand_int (Filter.Eventually.of_forall (fun _ => by positivity))
    have hball_pt : ∀ ξ ∈ Metric.ball (R : ℂ) r₀,
        (Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2) * R ^ 2 ≤
          (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 := by
      intro ξ hξ
      have hdist : ‖ξ - (R : ℂ)‖ < r₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hξ
      have hsub_mem : ξ - (R : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hdist
      have hre1 : c₀ / 2 ≤ (chiHat (ξ - R)).re := hball_re (ξ - R) hsub_mem
      have hnorm_add : R₀ ≤ ‖ξ + (R : ℂ)‖ := by
        have h1 : ‖(2 * R : ℂ)‖ ≤ ‖ξ + (R : ℂ)‖ + ‖(R : ℂ) - ξ‖ := by
          have : (2 * R : ℂ) = (ξ + (R : ℂ)) + ((R : ℂ) - ξ) := by ring
          rw [this]
          exact norm_add_le _ _
        have h2 : ‖(2 * R : ℂ)‖ = 2 * R := by
          have : (2 * R : ℂ) = ((2 * R : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h3 : ‖(R : ℂ) - ξ‖ = ‖ξ - (R : ℂ)‖ := norm_sub_rev _ _
        linarith
      have hnorm_chi2 : ‖chiHat (ξ + R)‖ ≤ c₀ / 4 := by
        have hR0_pos : 0 < R₀ := by linarith
        have hge : 4 * Cdec / c₀ ≤ ‖ξ + (R : ℂ)‖ := (le_max_right 2 _).trans hnorm_add
        have hpos_z : 0 < ‖ξ + (R : ℂ)‖ := lt_of_lt_of_le hR0_pos hnorm_add
        have h1 := hdec' (ξ + (R : ℂ))
        rw [div_le_iff₀ hc₀] at hge
        have h2 : ‖ξ + (R : ℂ)‖ * (4 * ‖chiHat (ξ + R)‖) ≤ ‖ξ + (R : ℂ)‖ * c₀ := by linarith
        have h3 : 4 * ‖chiHat (ξ + R)‖ ≤ c₀ := le_of_mul_le_mul_left h2 hpos_z
        linarith
      have hre2 : -(c₀ / 4) ≤ (chiHat (ξ + R)).re := by
        have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm_chi2)
        linarith
      have hsum_norm : c₀ / 4 ≤ ‖chiHat (ξ - R) + chiHat (ξ + R)‖ := by
        calc c₀ / 4 ≤ (chiHat (ξ - R)).re + (chiHat (ξ + R)).re := by linarith
          _ = (chiHat (ξ - R) + chiHat (ξ + R)).re := by simp
          _ ≤ |(chiHat (ξ - R) + chiHat (ξ + R)).re| := le_abs_self _
          _ ≤ ‖chiHat (ξ - R) + chiHat (ξ + R)‖ := Complex.abs_re_le_norm _
      have hxi_norm : R / 2 ≤ ‖ξ‖ := by
        have h1 : ‖(R : ℂ)‖ ≤ ‖ξ‖ + ‖(R : ℂ) - ξ‖ := by
          have : (R : ℂ) = ξ + ((R : ℂ) - ξ) := by ring
          conv_lhs => rw [this]
          exact norm_add_le _ _
        have h2 : ‖(R : ℂ)‖ = R := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
        have h3 : ‖(R : ℂ) - ξ‖ = ‖ξ - (R : ℂ)‖ := norm_sub_rev _ _
        linarith
      have hratio : (1 / 2 : ℝ) ^ s ≤ (‖ξ‖ / R) ^ s := by
        refine Real.rpow_le_rpow (by norm_num) ?_ (le_of_lt hs0)
        rw [le_div_iff₀ hR_pos]
        linarith
      have hg_low : (a / 2) * (1 / 2 : ℝ) ^ s * (c₀ / 4) ≤ ‖g ξ‖ := by
        dsimp only [g]
        rw [freqG_eq hR_pos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity))
          hsum_norm (by positivity) (by positivity)
      have h2pi_low : Real.pi * R ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_pos]
      have hsq1 : (Real.pi * R) ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2pi_low 2
      have hsq2 : ((a / 2) * (1 / 2 : ℝ) ^ s * (c₀ / 4)) ^ 2 ≤ ‖g ξ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hg_low 2
      calc (Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2) * R ^ 2
          = (Real.pi * R) ^ 2 * ((a / 2) * (1 / 2 : ℝ) ^ s * (c₀ / 4)) ^ 2 := by ring
        _ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 :=
            mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    have hconst_int : IntegrableOn
        (fun _ : ℂ => (Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2) * R ^ 2)
        (Metric.ball (R : ℂ) r₀) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hset_ge : K * R ^ 2 ≤
        ∫ ξ in Metric.ball (R : ℂ) r₀, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 := by
      calc K * R ^ 2
          = (volume : Measure ℂ).real (Metric.ball (R : ℂ) r₀) *
              ((Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2) * R ^ 2) := by
            have hvol : (volume : Measure ℂ).real (Metric.ball (R : ℂ) r₀) =
                (volume : Measure ℂ).real (Metric.ball (0 : ℂ) r₀) := by
              have hpre : Metric.ball (R : ℂ) r₀ =
                  (fun z : ℂ => z - (R : ℂ)) ⁻¹' Metric.ball (0 : ℂ) r₀ := by
                ext z
                simp [Metric.mem_ball, dist_eq_norm]
              rw [Measure.real, Measure.real, hpre]
              congr 1
              exact (measurePreserving_sub_right (volume : Measure ℂ) (R : ℂ)).measure_preimage
                measurableSet_ball.nullMeasurableSet
            rw [hvol]
            dsimp [K]
            ring
        _ = ∫ _ in Metric.ball (R : ℂ) r₀,
              (Real.pi ^ 2 * (a / 2) ^ 2 * ((1 / 2 : ℝ) ^ s) ^ 2 * (c₀ / 4) ^ 2) * R ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ξ in Metric.ball (R : ℂ) r₀, (2 * Real.pi * ‖ξ‖) ^ 2 * ‖g ξ‖ ^ 2 :=
            setIntegral_mono_on hconst_int hintegrand_int.integrableOn measurableSet_ball hball_pt
    exact hset_ge.trans hset_le
  -- Combine all inequalities!
  have hfinal : C * (∫ x, density (powerAbs q v) x) + M < ∫ x, density v x := by
    have hT_nn : 0 ≤ ∫ x, density v x := integral_nonneg (fun _ => sq_nonneg _)
    have hCD : C * (∫ x, density (powerAbs q v) x) ≤ (1 / 2) * ∫ x, density v x := by
      calc C * (∫ x, density (powerAbs q v) x)
          ≤ C * ((q / 2) ^ 2 * (a * M₁) ^ (q - 2) * ∫ x, density v x) :=
            mul_le_mul_of_nonneg_left hdp_le hC
        _ = (C * (q / 2) ^ 2 * (a * M₁) ^ (q - 2)) * ∫ x, density v x := by ring
        _ ≤ (1 / 2) * ∫ x, density v x := mul_le_mul_of_nonneg_right ha_diss_le hT_nn
    linarith
  have hu_int2_nat : Integrable (fun x => |u x| ^ (2 : ℕ)) := by
    simpa [Real.rpow_two] using hu_int2
  have hv_int2_nat : Integrable (fun x => |v x| ^ (2 : ℕ)) := by
    simpa [Real.rpow_two] using hv_int2
  exact ⟨u, wave_smooth a R s, wave_compact a R s, hv_diff, hp_diff,
    hu_intq, hv_intq, hu_int2_nat, hv_int2_nat, hdv_int, hdp_int,
    hws_q, hws_2, hv_linf_delta, hfinal⟩

end OMA.P_mo_319154_c3

theorem OMA.solution : type_of% @OMA.S_mo_319154_c3.main :=
  OMA.P_mo_319154_c3.main_proof
