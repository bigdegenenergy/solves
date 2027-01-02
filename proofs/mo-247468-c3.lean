import OMAStatements.S_mo_247468_c3
import Mathlib

/-!
Proof of `OMA.S_mo_247468_c3.main`.

Structure of the proof:
1. Elementary chi-squared MGF bound for `g^2 - 1` under `gaussianReal 0 1`.
2. Projection of `multivariateGaussian 0 S` along a unit vector `u` and
   two-sided Chernoff tail bound for `uᵀ (Ŝ - S) u`.
3. Volume-packing construction of a `1/4`-net on the unit sphere in `ℝ^d`
   of cardinality at most `9^d`.
4. Net-to-bilinear-form inequality for symmetric matrices via polarization.
5. Deterministic feasibility, unique optimality, and test-batch generalization
   bound `‖W Ŝ₂ - I‖_max ≤ 3 μ` on the good event.
6. Union bound over the net for both halves `sampleCov1` and `sampleCov2`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace OMA.P_mo_247468_c3

open OMA.S_mo_247468_c3

private instance instIsProbabilityMeasureSampleLaw (d n : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (sampleLaw d n S) := by
  unfold sampleLaw
  infer_instance

/-! ### Part 1: Elementary real inequalities and Gaussian square MGF -/

private lemma log_one_sub_add_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let f : ℝ → ℝ := fun x => x ^ 2 + x + Real.log (1 - x)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (2 * x + 1 + (-1) / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have h2 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have h3 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact (h1.add h2).add (h3.log h1x)
  have hcont : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) (1 / 2))) := by
    intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv f x := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
    rw [(hderiv x hx').deriv]
    have h1x : 0 < 1 - x := by linarith [hx'.2]
    have hnum : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx'.1 (by linarith [hx'.2])
    have heq : 2 * x + 1 + (-1) / (1 - x) = (x * (1 - 2 * x)) / (1 - x) := by
      field_simp [h1x.ne']
      ring
    rw [heq]
    exact div_nonneg hnum h1x.le
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnonneg
  have h0u : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0u
  dsimp only [f] at h0u
  linarith

private lemma log_one_add_ge {u : ℝ} (hu0 : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (1 / (1 + x) - 1 + x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have h := hsq.div_const 2
      rwa [mul_div_cancel_left₀ x (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact ((h1.log h1x).sub (hasDerivAt_id x)).add h2
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g x := by
    intro x hx
    have hx' : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
    rw [(hderiv x hx').deriv]
    have h1x : 0 < 1 + x := by linarith
    have heq : 1 / (1 + x) - 1 + x = x ^ 2 / (1 + x) := by
      field_simp [h1x.ne']
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg x) h1x.le
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have h0u : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0u
  dsimp only [g] at h0u
  linarith

private lemma exp_neg_div_sqrt_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Real.exp (-t) / Real.sqrt (1 - 2 * t) ≤ Real.exp (2 * t ^ 2) := by
  have ht1 : -(1 / 4 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht2 : t ≤ 1 / 4 := (abs_le.mp ht).2
  have hpos : 0 < 1 - 2 * t := by linarith
  have hsqrt : Real.sqrt (1 - 2 * t) = Real.exp ((1 / 2) * Real.log (1 - 2 * t)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    ring_nf
  rw [hsqrt, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  by_cases h0 : 0 ≤ t
  · have h := log_one_sub_add_le (u := 2 * t) (by linarith) (by linarith)
    linarith
  · push Not at h0
    have h := log_one_add_ge (u := -2 * t) (by linarith)
    have hring : 1 + -2 * t = 1 - 2 * t := by ring
    rw [hring] at h
    nlinarith

private lemma integrable_exp_mul_sq_sub_one_gaussianReal {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hb : 0 < (1 / 2 : ℝ) - t := by linarith [(abs_le.mp ht).2]
  have hbase : Integrable (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) - t) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb
  have hconst : Integrable (fun x : ℝ =>
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) *
      Real.exp (-((1 / 2 : ℝ) - t) * x ^ 2)) volume :=
    hbase.const_mul _
  refine hconst.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_comm (Real.exp (t * (x ^ 2 - 1)))]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma mgf_sq_sub_one_gaussianReal_le {t : ℝ} (ht : |t| ≤ 1 / 4) :
    mgf (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) t ≤ Real.exp (2 * t ^ 2) := by
  unfold mgf
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hb : 0 < (1 / 2 : ℝ) - t := by linarith [(abs_le.mp ht).2]
  have h12t : 0 < 1 - 2 * t := by linarith [(abs_le.mp ht).2]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (t * (x ^ 2 - 1))) =
      fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) *
        Real.exp (-((1 / 2 : ℝ) - t) * x ^ 2) := by
    ext x
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian ((1 / 2 : ℝ) - t)]
  have hsimp : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t) *
      Real.sqrt (Real.pi / (1 / 2 - t)) = Real.exp (-t) / Real.sqrt (1 - 2 * t) := by
    have hdiv : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
      field_simp [hb.ne', h12t.ne']
    rw [hdiv, Real.sqrt_div (by positivity)]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi, h12t.ne']
  rw [hsimp]
  exact exp_neg_div_sqrt_le ht

/-! ### Part 2: 1D Gaussian projection and single-direction Chernoff bound -/

private lemma map_inner_multivariateGaussian {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin d)) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => u.ofLp ⬝ᵥ x.ofLp)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) =
      gaussianReal 0 (u.ofLp ⬝ᵥ S *ᵥ u.ofLp).toNNReal := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) u
  have hLfun : (⇑L : EuclideanSpace ℝ (Fin d) → ℝ) = fun x => u.ofLp ⬝ᵥ x.ofLp := by
    ext x
    change inner ℝ u x = u.ofLp ⬝ᵥ x.ofLp
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have : IsGaussian μ := isGaussian_multivariateGaussian
  have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) L
  rw [hLfun] at hmap
  rw [hmap]
  have hmean : ∫ x, u.ofLp ⬝ᵥ x.ofLp ∂μ = 0 := by
    have hcomm : ∫ x, L x ∂μ = L (∫ x, x ∂μ) :=
      L.integral_comp_comm (IsGaussian.integrable_id (μ := μ))
    have hL : (∫ x, u.ofLp ⬝ᵥ x.ofLp ∂μ) = ∫ x, L x ∂μ := by
      simp only [← hLfun]
    rw [hL, hcomm, integral_id_multivariateGaussian, map_zero]
  have hvar : Var[fun x => u.ofLp ⬝ᵥ x.ofLp; μ] = u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
    rw [← hLfun]
    have h1 := covarianceBilinDual_self_eq_variance (μ := μ) (IsGaussian.memLp_two_id (μ := μ)) L
    have h2 := covarianceBilin_eq_covarianceBilinDual (μ := μ) u u
    have h3 := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
      hS.posSemidef u u
    have hLdual : (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin d))) u = L := rfl
    rw [hLdual] at h2
    linarith
  rw [hmean, hvar]

private lemma map_normalized_inner_multivariateGaussian {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u : EuclideanSpace ℝ (Fin d)) (hσ : 0 < u.ofLp ⬝ᵥ S *ᵥ u.ofLp) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) =>
      (Real.sqrt (u.ofLp ⬝ᵥ S *ᵥ u.ofLp))⁻¹ * (u.ofLp ⬝ᵥ x.ofLp))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) =
      gaussianReal 0 1 := by
  set σ2 := u.ofLp ⬝ᵥ S *ᵥ u.ofLp
  set c := (Real.sqrt σ2)⁻¹
  have hmeas_dot : Measurable (fun x : EuclideanSpace ℝ (Fin d) => u.ofLp ⬝ᵥ x.ofLp) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => u.ofLp ⬝ᵥ x.ofLp) := by
      have : (fun x : EuclideanSpace ℝ (Fin d) => u.ofLp ⬝ᵥ x.ofLp) =
          fun x => inner ℝ u x := by
        ext x
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm]
      rw [this]
      exact continuous_const.inner continuous_id
    exact hcont.measurable
  have hmul_meas : Measurable (fun y : ℝ => c * y) := measurable_const.mul measurable_id
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) => c * (u.ofLp ⬝ᵥ x.ofLp)) =
      (fun y : ℝ => c * y) ∘ (fun x => u.ofLp ⬝ᵥ x.ofLp) := rfl
  rw [hcomp, ← Measure.map_map hmul_meas hmeas_dot]
  rw [map_inner_multivariateGaussian hS u, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
    rw [Real.coe_toNNReal _ hσ.le, inv_pow, Real.sq_sqrt hσ.le]
    exact inv_mul_cancel₀ hσ.ne'

private lemma quadForm_sampleCov_subset {d n : ℕ}
    (ι : Fin n → Fin (2 * n))
    (X : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) (u : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.of fun j k =>
      (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) *ᵥ u =
    (∑ m : Fin n, (u ⬝ᵥ (X (ι m)).ofLp) ^ 2) / (n : ℝ) := by
  have hlhs : u ⬝ᵥ (Matrix.of fun j k =>
      (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) *ᵥ u =
      ∑ j : Fin d, ∑ k : Fin d, ∑ m : Fin n,
        u j * ((X (ι m)).ofLp j * (X (ι m)).ofLp k) * (n : ℝ)⁻¹ * u k := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, div_eq_mul_inv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hrhs : (∑ m : Fin n, (u ⬝ᵥ (X (ι m)).ofLp) ^ 2) / (n : ℝ) =
      ∑ m : Fin n, ∑ j : Fin d, ∑ k : Fin d,
        u j * ((X (ι m)).ofLp j * (X (ι m)).ofLp k) * (n : ℝ)⁻¹ * u k := by
    simp only [dotProduct, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hlhs, hrhs]
  calc ∑ j : Fin d, ∑ k : Fin d, ∑ m : Fin n,
          u j * ((X (ι m)).ofLp j * (X (ι m)).ofLp k) * (n : ℝ)⁻¹ * u k
      = ∑ j : Fin d, ∑ m : Fin n, ∑ k : Fin d,
          u j * ((X (ι m)).ofLp j * (X (ι m)).ofLp k) * (n : ℝ)⁻¹ * u k := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ m : Fin n, ∑ j : Fin d, ∑ k : Fin d,
          u j * ((X (ι m)).ofLp j * (X (ι m)).ofLp k) * (n : ℝ)⁻¹ * u k :=
        Finset.sum_comm

private lemma single_direction_tail {d n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {lmin lmax : ℝ} (hlmin : 0 < lmin)
    (hlower : ∀ v : Fin d → ℝ, lmin * (∑ i, (v i) ^ 2) ≤ v ⬝ᵥ S *ᵥ v)
    (hupper : ∀ v : Fin d → ℝ, v ⬝ᵥ S *ᵥ v ≤ lmax * (∑ i, (v i) ^ 2))
    (ι : Fin n → Fin (2 * n)) (hι : Function.Injective ι)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (sampleLaw d n S).real
      {X | ε * lmax < |u.ofLp ⬝ᵥ
        ((Matrix.of fun j k =>
          (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp|}
      ≤ 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  have husq : ∑ i : Fin d, (u.ofLp i) ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq u
    rw [hu, one_pow] at h
    simpa using h.symm
  set σ2 := u.ofLp ⬝ᵥ S *ᵥ u.ofLp
  have hσ_lo : lmin ≤ σ2 := by
    have := hlower u.ofLp
    rw [husq, mul_one] at this
    exact this
  have hσ_pos : 0 < σ2 := lt_of_lt_of_le hlmin hσ_lo
  have hσ_hi : σ2 ≤ lmax := by
    have := hupper u.ofLp
    rw [husq, mul_one] at this
    exact this
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hσ_pos hσ_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set c := (Real.sqrt σ2)⁻¹
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => c * (u.ofLp ⬝ᵥ x.ofLp)
  have hg_meas : Measurable g := by
    have hcont : Continuous g := by
      have : g = fun x => c * inner ℝ u x := by
        ext x
        simp only [g, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [this]
      exact continuous_const.mul (continuous_const.inner continuous_id)
    exact hcont.measurable
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (g x) ^ 2 - 1
  have hφ_meas : Measurable φ := (hg_meas.pow_const 2).sub measurable_const
  let Z : Fin n → (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun m X => φ (X (ι m))
  have hZ_meas : ∀ m : Fin n, Measurable (Z m) :=
    fun m => hφ_meas.comp (measurable_pi_apply (ι m))
  have hZ_indep : iIndepFun Z (sampleLaw d n S) := by
    have hpi : iIndepFun (fun (k : Fin (2 * n)) X => φ (X k)) (sampleLaw d n S) :=
      iIndepFun_pi (fun _ => hφ_meas.aemeasurable)
    exact hpi.precomp hι
  have hmap_g : ∀ m : Fin n,
      Measure.map (fun X => g (X (ι m))) (sampleLaw d n S) = gaussianReal 0 1 := by
    intro m
    have heval : Measure.map (fun X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) => X (ι m))
        (sampleLaw d n S) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S :=
      (measurePreserving_eval (fun _ : Fin (2 * n) =>
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) (ι m)).map_eq
    have hcomp : (fun X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) => g (X (ι m))) =
        g ∘ (fun X => X (ι m)) := rfl
    rw [hcomp, ← Measure.map_map hg_meas (measurable_pi_apply (ι m)), heval]
    exact map_normalized_inner_multivariateGaussian hS u hσ_pos
  have hZ_int : ∀ (t : ℝ), |t| ≤ 1 / 4 → ∀ m : Fin n,
      Integrable (fun X => Real.exp (t * Z m X)) (sampleLaw d n S) := by
    intro t ht m
    have hbase := integrable_exp_mul_sq_sub_one_gaussianReal ht
    rw [← hmap_g m] at hbase
    exact hbase.comp_measurable (hg_meas.comp (measurable_pi_apply (ι m)))
  have hZ_mgf : ∀ (t : ℝ), |t| ≤ 1 / 4 → ∀ m : Fin n,
      mgf (Z m) (sampleLaw d n S) t ≤ Real.exp (2 * t ^ 2) := by
    intro t ht m
    have h1 : mgf (Z m) (sampleLaw d n S) t =
        mgf (fun y : ℝ => y ^ 2 - 1) (gaussianReal 0 1) t := by
      rw [← hmap_g m]
      unfold mgf
      symm
      exact integral_map ((hg_meas.comp (measurable_pi_apply (ι m))).aemeasurable)
        (((measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const)).exp).aestronglyMeasurable)
    rw [h1]
    exact mgf_sq_sub_one_gaussianReal_le ht
  have hsum_int : ∀ (t : ℝ), |t| ≤ 1 / 4 →
      Integrable (fun X => Real.exp (t * (∑ m : Fin n, Z m X))) (sampleLaw d n S) := by
    intro t ht
    have h := hZ_indep.integrable_exp_mul_sum hZ_meas (s := Finset.univ)
      (fun m _ => hZ_int t ht m)
    simpa [Finset.sum_apply] using h
  have hsum_mgf : ∀ (t : ℝ), |t| ≤ 1 / 4 →
      mgf (∑ m : Fin n, Z m) (sampleLaw d n S) t ≤ Real.exp (2 * (n : ℝ) * t ^ 2) := by
    intro t ht
    rw [hZ_indep.mgf_sum hZ_meas Finset.univ]
    calc ∏ m : Fin n, mgf (Z m) (sampleLaw d n S) t
        ≤ ∏ _m : Fin n, Real.exp (2 * t ^ 2) :=
          Finset.prod_le_prod (fun m _ => mgf_nonneg) (fun m _ => hZ_mgf t ht m)
      _ = Real.exp (∑ _m : Fin n, 2 * t ^ 2) := by rw [← Real.exp_sum]
      _ = Real.exp (2 * (n : ℝ) * t ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; ring
  have hupper_tail : (sampleLaw d n S).real {X | (n : ℝ) * ε ≤ ∑ m : Fin n, Z m X} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    have ht0 : 0 ≤ ε / 4 := by linarith
    have ht_abs : |ε / 4| ≤ 1 / 4 := by rw [abs_of_nonneg ht0]; linarith
    have h := measure_ge_le_exp_mul_mgf (μ := sampleLaw d n S)
      (X := ∑ m : Fin n, Z m) (t := ε / 4) ((n : ℝ) * ε) ht0 (by simpa [Finset.sum_apply] using hsum_int (ε / 4) ht_abs)
    simp only [Finset.sum_apply] at h
    calc (sampleLaw d n S).real {X | (n : ℝ) * ε ≤ ∑ m : Fin n, Z m X}
        ≤ Real.exp (-(ε / 4) * ((n : ℝ) * ε)) * mgf (∑ m : Fin n, Z m) (sampleLaw d n S) (ε / 4) := h
      _ ≤ Real.exp (-(ε / 4) * ((n : ℝ) * ε)) * Real.exp (2 * (n : ℝ) * (ε / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum_mgf (ε / 4) ht_abs) (Real.exp_nonneg _)
      _ = Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hlower_tail : (sampleLaw d n S).real {X | ∑ m : Fin n, Z m X ≤ -((n : ℝ) * ε)} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    have ht0 : -(ε / 4) ≤ 0 := by linarith
    have ht_abs : |-(ε / 4)| ≤ 1 / 4 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    have h := measure_le_le_exp_mul_mgf (μ := sampleLaw d n S)
      (X := ∑ m : Fin n, Z m) (t := -(ε / 4)) (-((n : ℝ) * ε)) ht0
      (by simpa [Finset.sum_apply] using hsum_int (-(ε / 4)) ht_abs)
    simp only [Finset.sum_apply] at h
    calc (sampleLaw d n S).real {X | ∑ m : Fin n, Z m X ≤ -((n : ℝ) * ε)}
        ≤ Real.exp (-(-(ε / 4)) * -((n : ℝ) * ε)) * mgf (∑ m : Fin n, Z m) (sampleLaw d n S) (-(ε / 4)) := h
      _ ≤ Real.exp (-(-(ε / 4)) * -((n : ℝ) * ε)) * Real.exp (2 * (n : ℝ) * (-(ε / 4)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum_mgf (-(ε / 4)) ht_abs) (Real.exp_nonneg _)
      _ = Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hsub : {X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) |
      ε * lmax < |u.ofLp ⬝ᵥ
        ((Matrix.of fun j k =>
          (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp|} ⊆
      {X | (n : ℝ) * ε ≤ ∑ m : Fin n, Z m X} ∪ {X | ∑ m : Fin n, Z m X ≤ -((n : ℝ) * ε)} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hX ⊢
    have hquad : u.ofLp ⬝ᵥ
        ((Matrix.of fun j k =>
          (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp =
        σ2 * ((∑ m : Fin n, Z m X) / (n : ℝ)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, quadForm_sampleCov_subset]
      have hZsum : ∑ m : Fin n, Z m X =
          σ2⁻¹ * (∑ m : Fin n, (u.ofLp ⬝ᵥ (X (ι m)).ofLp) ^ 2) - (n : ℝ) := by
        simp only [Z, φ, g, mul_pow, c, inv_pow, Real.sq_sqrt hσ_pos.le,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hZsum]
      field_simp [hσ_pos.ne', hn_pos.ne']
      rfl
    rw [hquad, abs_mul, abs_of_pos hσ_pos, abs_div, abs_of_pos hn_pos] at hX
    have hbound : σ2 * (|∑ m : Fin n, Z m X| / (n : ℝ)) ≤
        lmax * (|∑ m : Fin n, Z m X| / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hσ_hi (div_nonneg (abs_nonneg _) hn_pos.le)
    have hlt : ε * lmax < lmax * (|∑ m : Fin n, Z m X| / (n : ℝ)) := lt_of_lt_of_le hX hbound
    have hlt2 : ε < |∑ m : Fin n, Z m X| / (n : ℝ) := by nlinarith
    have hlt3 : (n : ℝ) * ε < |∑ m : Fin n, Z m X| := by
      have := (lt_div_iff₀ hn_pos).mp hlt2
      linarith
    rcases le_or_gt 0 (∑ m : Fin n, Z m X) with hpos | hneg
    · left; rw [abs_of_nonneg hpos] at hlt3; linarith
    · right; rw [abs_of_neg hneg] at hlt3; linarith
  calc (sampleLaw d n S).real
        {X | ε * lmax < |u.ofLp ⬝ᵥ
          ((Matrix.of fun j k =>
            (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp|}
      ≤ (sampleLaw d n S).real
          ({X | (n : ℝ) * ε ≤ ∑ m : Fin n, Z m X} ∪
           {X | ∑ m : Fin n, Z m X ≤ -((n : ℝ) * ε)}) :=
        measureReal_mono hsub
    _ ≤ (sampleLaw d n S).real {X | (n : ℝ) * ε ≤ ∑ m : Fin n, Z m X} +
        (sampleLaw d n S).real {X | ∑ m : Fin n, Z m X ≤ -((n : ℝ) * ε)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) + Real.exp (-(n : ℝ) * ε ^ 2 / 8) :=
        add_le_add hupper_tail hlower_tail
    _ = 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by ring

/-! ### Part 3: Volume packing and existence of a 1/4-net on the unit sphere -/

private lemma sphere_packing_card_le {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d)))
    (hunit : ∀ u ∈ s, ‖u‖ = 1)
    (hsep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → (1 / 4 : ℝ) < ‖u - v‖) :
    s.card ≤ 9 ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfinrank : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hdisj : Set.PairwiseDisjoint (s : Set E) (fun u => Metric.ball u (1 / 8)) := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    rw [Metric.mem_ball, dist_eq_norm] at hxu hxv
    have h1 : ‖u - v‖ ≤ ‖u - x‖ + ‖x - v‖ := by
      have : u - v = (u - x) + (x - v) := by abel
      rw [this]
      exact norm_add_le _ _
    have hux : ‖u - x‖ = ‖x - u‖ := norm_sub_rev u x
    have hlt := hsep u hu v hv huv
    linarith
  have hsub : (⋃ u ∈ s, Metric.ball u (1 / 8)) ⊆ Metric.ball (0 : E) (9 / 8) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨u, hu, hxu⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxu ⊢
    rw [sub_zero]
    have htri : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by
      have : x = (x - u) + u := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    rw [hunit u hu] at htri
    linarith
  have hvol_le : (∑ u ∈ s, (volume : Measure E) (Metric.ball u (1 / 8))) ≤
      (volume : Measure E) (Metric.ball (0 : E) (9 / 8)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    exact measure_mono hsub
  have hball18 : ∀ u : E, (volume : Measure E) (Metric.ball u (1 / 8)) =
      ENNReal.ofReal ((1 / 8 : ℝ) ^ d) * (volume : Measure E) (Metric.ball (0 : E) 1) := by
    intro u
    rw [Measure.addHaar_ball_of_pos volume u (by norm_num), hfinrank]
  have hball98 : (volume : Measure E) (Metric.ball (0 : E) (9 / 8)) =
      ENNReal.ofReal ((9 / 8 : ℝ) ^ d) * (volume : Measure E) (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_ball_of_pos volume 0 (by norm_num), hfinrank]
  simp_rw [hball18] at hvol_le
  rw [hball98, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
  have hpos_ball : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
  have htop_ball : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hball_toReal_pos : 0 < ((volume : Measure E) (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos hpos_ball htop_ball
  have htoReal_le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop_ball) hvol_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ d),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (9 / 8 : ℝ) ^ d)] at htoReal_le
  have hcard_real : (s.card : ℝ) * (1 / 8 : ℝ) ^ d ≤ (9 / 8 : ℝ) ^ d :=
    le_of_mul_le_mul_right htoReal_le hball_toReal_pos
  have h98 : (9 / 8 : ℝ) ^ d = (9 : ℝ) ^ d * (1 / 8 : ℝ) ^ d := by
    rw [← mul_pow]
    ring_nf
  rw [h98] at hcard_real
  have h18_pos : (0 : ℝ) < (1 / 8 : ℝ) ^ d := by positivity
  have hle_real : (s.card : ℝ) ≤ (9 : ℝ) ^ d := le_of_mul_le_mul_right hcard_real h18_pos
  exact_mod_cast hle_real

private lemma exists_quarter_net (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.card ≤ 9 ^ d ∧
      (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ u ∈ N, ‖x - u‖ ≤ 1 / 4) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
      s.card = k ∧ (∀ u ∈ s, ‖u‖ = 1) ∧
      (∀ u ∈ s, ∀ v ∈ s, u ≠ v → (1 / 4 : ℝ) < ‖u - v‖)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  let k0 := Nat.findGreatest P (9 ^ d)
  have hk0_le : k0 ≤ 9 ^ d := Nat.findGreatest_le (9 ^ d)
  have hk0_P : P k0 := Nat.findGreatest_spec (Nat.zero_le (9 ^ d)) hP0
  rcases hk0_P with ⟨N, hNcard, hNunit, hNsep⟩
  refine ⟨N, hNcard ▸ hk0_le, hNunit, ?_⟩
  intro x hx
  by_contra hcontra
  push Not at hcontra
  have hx_not : x ∉ N := by
    intro hxN
    have hlt := hcontra x hxN
    simp at hlt
    linarith
  have hP_succ : P (k0 + 1) := by
    refine ⟨insert x N, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not, hNcard]
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huN
      · exact hx
      · exact hNunit u huN
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huN
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · exact absurd rfl huv
        · exact hcontra v hvN
      · rcases Finset.mem_insert.mp hv with rfl | hvN
        · rw [norm_sub_rev]
          exact hcontra u huN
        · exact hNsep u huN v hvN huv
  have hle9 : k0 + 1 ≤ 9 ^ d := by
    rcases hP_succ with ⟨s, hs_card, hs_unit, hs_sep⟩
    rw [← hs_card]
    exact sphere_packing_card_le s hs_unit hs_sep
  have hmax : k0 + 1 ≤ k0 := Nat.le_findGreatest hle9 hP_succ
  omega

/-! ### Part 4: Net-to-bilinear-form inequality for symmetric matrices -/

private lemma l2Norm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

private lemma l2Norm_sq {d : ℕ} (v : Fin d → ℝ) : (l2Norm v) ^ 2 = ∑ j : Fin d, (v j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma l2Norm_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : l2Norm u.ofLp = ‖u‖ := by
  unfold l2Norm
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma l2Norm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  unfold l2Norm
  have h : (∑ j : Fin d, ((c • v) j) ^ 2) = c ^ 2 * ∑ j : Fin d, (v j) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma symm_dotProduct_comm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : Mᵀ = M) (a b : Fin d → ℝ) :
    a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : M i j = M j i := by
    have := congr_fun (congr_fun hM j) i
    simpa using this
  rw [hij]
  ring

private lemma net_bilinear_bound {d : ℕ} (hd : 0 < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M)
    {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hNunit : ∀ u ∈ N, ‖u‖ = 1)
    (hNcov : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ u ∈ N, ‖x - u‖ ≤ 1 / 4)
    {t : ℝ} (_ht : 0 ≤ t)
    (hNt : ∀ u ∈ N, |u.ofLp ⬝ᵥ M *ᵥ u.ofLp| ≤ t) :
    ∀ a b : Fin d → ℝ, |a ⬝ᵥ M *ᵥ b| ≤ 2 * t * l2Norm a * l2Norm b := by
  let Sset : Set ℝ := Set.range fun x : {x : EuclideanSpace ℝ (Fin d) // ‖x‖ = 1} =>
    |x.1.ofLp ⬝ᵥ M *ᵥ x.1.ofLp|
  have hne : Sset.Nonempty := by
    let i0 : Fin d := ⟨0, hd⟩
    let e0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => if j = i0 then (1 : ℝ) else 0)
    have he0 : ‖e0‖ = 1 := by
      rw [← l2Norm_ofLp]
      unfold l2Norm
      have hsum : ∑ j : Fin d, (e0.ofLp j) ^ 2 = 1 := by
        simp [e0]
      rw [hsum, Real.sqrt_one]
    exact ⟨|e0.ofLp ⬝ᵥ M *ᵥ e0.ofLp|, ⟨⟨e0, he0⟩, rfl⟩⟩
  have hbdd : BddAbove Sset := by
    refine ⟨∑ i : Fin d, ∑ j : Fin d, |M i j|, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx_coord : ∀ i : Fin d, |x.ofLp i| ≤ 1 := by
      intro i
      have h1 : (x.ofLp i) ^ 2 ≤ ∑ j : Fin d, (x.ofLp j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x.ofLp j)) (Finset.mem_univ i)
      have h2 : ∑ j : Fin d, (x.ofLp j) ^ 2 = 1 := by
        rw [← l2Norm_sq, l2Norm_ofLp, hx, one_pow]
      have h3 : (x.ofLp i) ^ 2 ≤ 1 := h1.trans_eq h2
      nlinarith [sq_abs (x.ofLp i)]
    simp only [dotProduct, Matrix.mulVec]
    calc |∑ i : Fin d, x.ofLp i * ∑ j : Fin d, M i j * x.ofLp j|
        ≤ ∑ i : Fin d, |x.ofLp i * ∑ j : Fin d, M i j * x.ofLp j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |M i j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc |x.ofLp i| * |∑ j : Fin d, M i j * x.ofLp j|
              ≤ 1 * ∑ j : Fin d, |M i j * x.ofLp j| := by
                refine mul_le_mul (hx_coord i) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
            _ ≤ ∑ j : Fin d, |M i j| := by
                rw [one_mul]
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                calc |M i j| * |x.ofLp j| ≤ |M i j| * 1 :=
                      mul_le_mul_of_nonneg_left (hx_coord j) (abs_nonneg _)
                  _ = |M i j| := mul_one _
  let L : ℝ := sSup Sset
  have hL_nonneg : 0 ≤ L := by
    rcases hne with ⟨y, ⟨x, rfl⟩⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨x, rfl⟩)
  have hquad_L : ∀ z : Fin d → ℝ, |z ⬝ᵥ M *ᵥ z| ≤ L * (l2Norm z) ^ 2 := by
    intro z
    by_cases hz : l2Norm z = 0
    · have hz0 : z = 0 := by
        ext i
        have hsum0 : ∑ j : Fin d, (z j) ^ 2 = 0 := by rw [← l2Norm_sq, hz]; ring
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp hsum0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi0
      simp [hz0]
      exact mul_nonneg hL_nonneg (sq_nonneg _)
    · have hpos : 0 < l2Norm z := lt_of_le_of_ne (l2Norm_nonneg z) (Ne.symm hz)
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((l2Norm z)⁻¹ • z)
      have hx : ‖x‖ = 1 := by
        rw [← l2Norm_ofLp]
        change l2Norm ((l2Norm z)⁻¹ • z) = 1
        rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hle : |x.ofLp ⬝ᵥ M *ᵥ x.ofLp| ≤ L := le_csSup hbdd ⟨⟨x, hx⟩, rfl⟩
      have hscale : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ((l2Norm z)⁻¹) ^ 2 * (z ⬝ᵥ M *ᵥ z) := by
        change ((l2Norm z)⁻¹ • z) ⬝ᵥ M *ᵥ ((l2Norm z)⁻¹ • z) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _)] at hle
      have hsq_pos : 0 < (l2Norm z) ^ 2 := sq_pos_of_pos hpos
      have := mul_le_mul_of_nonneg_left hle hsq_pos.le
      calc |z ⬝ᵥ M *ᵥ z| = (l2Norm z) ^ 2 * (((l2Norm z)⁻¹) ^ 2 * |z ⬝ᵥ M *ᵥ z|) := by
            field_simp [hpos.ne']
        _ ≤ (l2Norm z) ^ 2 * L := this
        _ = L * (l2Norm z) ^ 2 := mul_comm _ _
  have hbilin_L : ∀ a b : Fin d → ℝ, |a ⬝ᵥ M *ᵥ b| ≤ L * l2Norm a * l2Norm b := by
    intro a b
    have hpol_raw : ∀ p q : Fin d → ℝ,
        4 * |p ⬝ᵥ M *ᵥ q| ≤ 2 * L * ((l2Norm p) ^ 2 + (l2Norm q) ^ 2) := by
      intro p q
      have hpol : 4 * (p ⬝ᵥ M *ᵥ q) =
          (p + q) ⬝ᵥ M *ᵥ (p + q) - (p - q) ⬝ᵥ M *ᵥ (p - q) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct, add_dotProduct, sub_dotProduct,
          symm_dotProduct_comm hM q p]
        ring
      have hpar : (l2Norm (p + q)) ^ 2 + (l2Norm (p - q)) ^ 2 =
          2 * ((l2Norm p) ^ 2 + (l2Norm q) ^ 2) := by
        simp only [l2Norm_sq, Pi.add_apply, Pi.sub_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      calc 4 * |p ⬝ᵥ M *ᵥ q| = |4 * (p ⬝ᵥ M *ᵥ q)| := by rw [abs_mul]; norm_num
        _ = |(p + q) ⬝ᵥ M *ᵥ (p + q) - (p - q) ⬝ᵥ M *ᵥ (p - q)| := by rw [hpol]
        _ ≤ |(p + q) ⬝ᵥ M *ᵥ (p + q)| + |(p - q) ⬝ᵥ M *ᵥ (p - q)| := abs_sub _ _
        _ ≤ L * (l2Norm (p + q)) ^ 2 + L * (l2Norm (p - q)) ^ 2 :=
            add_le_add (hquad_L (p + q)) (hquad_L (p - q))
        _ = L * ((l2Norm (p + q)) ^ 2 + (l2Norm (p - q)) ^ 2) := by ring
        _ = 2 * L * ((l2Norm p) ^ 2 + (l2Norm q) ^ 2) := by rw [hpar]; ring
    by_cases ha : l2Norm a = 0
    · have ha0 : a = 0 := by
        ext i
        have hsum0 : ∑ j : Fin d, (a j) ^ 2 = 0 := by rw [← l2Norm_sq, ha]; ring
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp hsum0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi0
      simp [ha0]
      exact mul_nonneg (mul_nonneg hL_nonneg (l2Norm_nonneg _)) (l2Norm_nonneg _)
    · by_cases hb : l2Norm b = 0
      · have hb0 : b = 0 := by
          ext i
          have hsum0 : ∑ j : Fin d, (b j) ^ 2 = 0 := by rw [← l2Norm_sq, hb]; ring
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j))).mp hsum0 i (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp hi0
        simp [hb0]
        exact mul_nonneg (mul_nonneg hL_nonneg (l2Norm_nonneg _)) (l2Norm_nonneg _)
      · have hapos : 0 < l2Norm a := lt_of_le_of_ne (l2Norm_nonneg a) (Ne.symm ha)
        have hbpos : 0 < l2Norm b := lt_of_le_of_ne (l2Norm_nonneg b) (Ne.symm hb)
        let a' := (l2Norm a)⁻¹ • a
        let b' := (l2Norm b)⁻¹ • b
        have ha' : l2Norm a' = 1 := by
          rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hapos), inv_mul_cancel₀ hapos.ne']
        have hb' : l2Norm b' = 1 := by
          rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hbpos), inv_mul_cancel₀ hbpos.ne']
        have h4 := hpol_raw a' b'
        rw [ha', hb'] at h4
        have h1 : |a' ⬝ᵥ M *ᵥ b'| ≤ L := by linarith
        have hscale : a' ⬝ᵥ M *ᵥ b' = (l2Norm a)⁻¹ * (l2Norm b)⁻¹ * (a ⬝ᵥ M *ᵥ b) := by
          simp only [a', b', Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hapos.le) (inv_nonneg.mpr hbpos.le))] at h1
        have hprod := mul_le_mul_of_nonneg_left h1 (mul_nonneg hapos.le hbpos.le)
        calc |a ⬝ᵥ M *ᵥ b| = (l2Norm a * l2Norm b) * ((l2Norm a)⁻¹ * (l2Norm b)⁻¹ * |a ⬝ᵥ M *ᵥ b|) := by
              field_simp [hapos.ne', hbpos.ne']
          _ ≤ (l2Norm a * l2Norm b) * L := hprod
          _ = L * l2Norm a * l2Norm b := by ring
  have hL_le : L ≤ 2 * t := by
    have hL_half : L ≤ t + (1 / 2) * L := by
      refine csSup_le hne ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases hNcov x hx with ⟨u, huN, hxu⟩
      have hdiff : x.ofLp ⬝ᵥ M *ᵥ x.ofLp - u.ofLp ⬝ᵥ M *ᵥ u.ofLp =
          (x.ofLp - u.ofLp) ⬝ᵥ M *ᵥ (x.ofLp + u.ofLp) := by
        rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct,
          symm_dotProduct_comm hM u.ofLp x.ofLp]
        ring
      have htri : |x.ofLp ⬝ᵥ M *ᵥ x.ofLp| ≤
          |u.ofLp ⬝ᵥ M *ᵥ u.ofLp| + |(x.ofLp - u.ofLp) ⬝ᵥ M *ᵥ (x.ofLp + u.ofLp)| := by
        have : x.ofLp ⬝ᵥ M *ᵥ x.ofLp =
            u.ofLp ⬝ᵥ M *ᵥ u.ofLp + (x.ofLp - u.ofLp) ⬝ᵥ M *ᵥ (x.ofLp + u.ofLp) := by linarith
        rw [this]
        exact abs_add_le _ _
      have hnorm_sub : l2Norm (x.ofLp - u.ofLp) ≤ 1 / 4 := by
        have : x.ofLp - u.ofLp = (x - u).ofLp := rfl
        rw [this, l2Norm_ofLp]
        exact hxu
      have hnorm_add : l2Norm (x.ofLp + u.ofLp) ≤ 2 := by
        have : x.ofLp + u.ofLp = (x + u).ofLp := rfl
        rw [this, l2Norm_ofLp]
        calc ‖x + u‖ ≤ ‖x‖ + ‖u‖ := norm_add_le x u
          _ = 1 + 1 := by rw [hx, hNunit u huN]
          _ = 2 := by norm_num
      have hbil := hbilin_L (x.ofLp - u.ofLp) (x.ofLp + u.ofLp)
      have hprod : L * l2Norm (x.ofLp - u.ofLp) * l2Norm (x.ofLp + u.ofLp) ≤ (1 / 2) * L := by
        calc L * l2Norm (x.ofLp - u.ofLp) * l2Norm (x.ofLp + u.ofLp)
            ≤ L * (1 / 4) * 2 := by
              have h1 : L * l2Norm (x.ofLp - u.ofLp) ≤ L * (1 / 4) :=
                mul_le_mul_of_nonneg_left hnorm_sub hL_nonneg
              exact mul_le_mul h1 hnorm_add (l2Norm_nonneg _) (by positivity)
          _ = (1 / 2) * L := by ring
      linarith [hNt u huN]
    linarith
  intro a b
  calc |a ⬝ᵥ M *ᵥ b| ≤ L * l2Norm a * l2Norm b := hbilin_L a b
    _ ≤ (2 * t) * l2Norm a * l2Norm b := by
        have h1 : L * l2Norm a ≤ (2 * t) * l2Norm a :=
          mul_le_mul_of_nonneg_right hL_le (l2Norm_nonneg a)
        exact mul_le_mul_of_nonneg_right h1 (l2Norm_nonneg b)

/-! ### Part 5: Deterministic feasibility, unique optimality, and test bound -/

private lemma continuous_l2Norm {d : ℕ} : Continuous (l2Norm : (Fin d → ℝ) → ℝ) := by
  unfold l2Norm
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)

private lemma deterministic_generalization {d : ℕ} (hd : 0 < d)
    {S S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hS₁_sym : S₁ᵀ = S₁) (hS₂_sym : S₂ᵀ = S₂)
    {lmin μ : ℝ} (hlmin : 0 < lmin) (hμ : 0 ≤ μ)
    (hlower : ∀ v : Fin d → ℝ, lmin * (∑ i, (v i) ^ 2) ≤ v ⬝ᵥ S *ᵥ v)
    (h1 : ∀ a b : Fin d → ℝ, |a ⬝ᵥ (S₁ - S) *ᵥ b| ≤ μ * lmin * l2Norm a * l2Norm b)
    (h2 : ∀ a b : Fin d → ℝ, |a ⬝ᵥ (S₂ - S) *ᵥ b| ≤ μ * lmin * l2Norm a * l2Norm b) :
    (∃! W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ S₁ W) ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ S₁ W →
      maxNorm (W * S₂ - 1) ≤ 3 * μ := by
  have hS_sym : Sᵀ = S := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian i) j
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hbasis_norm : ∀ j : Fin d, l2Norm (fun k => if k = j then (1 : ℝ) else 0) = 1 := by
    intro j
    unfold l2Norm
    simp
  have hvecMul_eq_dot : ∀ (M : Matrix (Fin d) (Fin d) ℝ), Mᵀ = M →
      ∀ (w : Fin d → ℝ) (j : Fin d),
      (w ᵥ* M) j = w ⬝ᵥ M *ᵥ (fun k => if k = j then (1 : ℝ) else 0) := by
    intro M hM w j
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_ite_eq']
  have hω_norm : ∀ i : Fin d, l2Norm (S⁻¹ i) ≤ 1 / lmin := by
    intro i
    let ω : Fin d → ℝ := S⁻¹ i
    have hωS : ∀ j : Fin d, (S *ᵥ ω) j = if i = j then 1 else 0 := by
      intro j
      have h1' : (S⁻¹ * S) i j = if i = j then 1 else 0 := by
        rw [hinv_mul, Matrix.one_apply]
      have h2' : (S *ᵥ ω) j = (S⁻¹ * S) i j := by
        simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, ω]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hjk : S j k = S k j := by
          have := congr_fun (congr_fun hS_sym k) j
          simpa using this
        rw [hjk, mul_comm]
      rw [h2', h1']
    have hdot : ω ⬝ᵥ S *ᵥ ω = ω i := by
      simp only [dotProduct, hωS]
      simp
    have hle1 : ω i ≤ l2Norm ω := by
      calc ω i ≤ |ω i| := le_abs_self _
        _ = Real.sqrt ((ω i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ j : Fin d, (ω j) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (ω j)) (Finset.mem_univ i))
    have hquad := hlower ω
    rw [← l2Norm_sq, hdot] at hquad
    have hle2 : lmin * (l2Norm ω) ^ 2 ≤ l2Norm ω := hquad.trans hle1
    by_cases h0 : l2Norm ω = 0
    · rw [h0]; positivity
    · have hpos : 0 < l2Norm ω := lt_of_le_of_ne (l2Norm_nonneg ω) (Ne.symm h0)
      have h3 : lmin * l2Norm ω ≤ 1 := by nlinarith
      exact (le_div_iff₀ hlmin).mpr (by linarith)
  have hω_feas : ∀ i : Fin d, IsFeasibleRow μ S₁ i (S⁻¹ i) := by
    intro i j
    have hωS : ((S⁻¹ i) ᵥ* S) j = if i = j then 1 else 0 := by
      have : ((S⁻¹ i) ᵥ* S) j = (S⁻¹ * S) i j := by
        simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]
      rw [this, hinv_mul, Matrix.one_apply]
    have hdiff : ((S⁻¹ i) ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0) =
        (S⁻¹ i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0) := by
      rw [← hωS]
      have hsub : ((S⁻¹ i) ᵥ* S₁) j - ((S⁻¹ i) ᵥ* S) j = ((S⁻¹ i) ᵥ* (S₁ - S)) j := by
        simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      exact hvecMul_eq_dot (S₁ - S) (by rw [Matrix.transpose_sub, hS₁_sym, hS_sym]) (S⁻¹ i) j
    rw [hdiff]
    calc |(S⁻¹ i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)|
        ≤ μ * lmin * l2Norm (S⁻¹ i) * l2Norm (fun k => if k = j then (1 : ℝ) else 0) :=
          h1 (S⁻¹ i) (fun k => if k = j then (1 : ℝ) else 0)
      _ ≤ μ * lmin * (1 / lmin) * 1 := by
          rw [hbasis_norm j, mul_one, mul_one]
          exact mul_le_mul_of_nonneg_left (hω_norm i) (mul_nonneg hμ hlmin.le)
      _ = μ := by field_simp [hlmin.ne']
  have hrow_exists_unique : ∀ i : Fin d, ∃! w : Fin d → ℝ, IsOptimalRow μ S₁ i w := by
    intro i
    let F : Set (Fin d → ℝ) := {w | IsFeasibleRow μ S₁ i w}
    have hF_closed : IsClosed F := by
      have hFeq : F = ⋂ j : Fin d,
          {w : Fin d → ℝ | |(w ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0)| ≤ μ} := by
        ext w; simp [F, IsFeasibleRow]
      rw [hFeq]
      refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
      have hcont : Continuous (fun w : Fin d → ℝ => (w ᵥ* S₁) j) := by
        simp only [Matrix.vecMul, dotProduct]
        exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const
      exact (hcont.sub continuous_const).abs
    let R := l2Norm (S⁻¹ i)
    let K : Set (Fin d → ℝ) := F ∩ {w | l2Norm w ≤ R}
    have hK_closed : IsClosed K := hF_closed.inter (isClosed_le continuous_l2Norm continuous_const)
    have hK_sub : K ⊆ Metric.closedBall (0 : Fin d → ℝ) R := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (l2Norm_nonneg _)]
      intro j
      calc ‖w j‖ = |w j| := Real.norm_eq_abs _
        _ = Real.sqrt ((w j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ l2Norm w := Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun k _ => sq_nonneg (w k)) (Finset.mem_univ j))
        _ ≤ R := hw.2
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := ⟨S⁻¹ i, hω_feas i, show l2Norm (S⁻¹ i) ≤ R from le_rfl⟩
    rcases hK_compact.exists_isMinOn hK_ne continuous_l2Norm.continuousOn with ⟨w0, hw0K, hw0min⟩
    have hw0_opt : IsOptimalRow μ S₁ i w0 := by
      refine ⟨hw0K.1, fun v hv => ?_⟩
      by_cases hvR : l2Norm v ≤ R
      · exact hw0min ⟨hv, hvR⟩
      · push Not at hvR
        exact hw0K.2.trans hvR.le
    refine ⟨w0, hw0_opt, fun w hw => ?_⟩
    have heq_norm : l2Norm w = l2Norm w0 := le_antisymm (hw.2 w0 hw0_opt.1) (hw0_opt.2 w hw.1)
    let m : Fin d → ℝ := fun j => (w j + w0 j) / 2
    have hm_feas : IsFeasibleRow μ S₁ i m := by
      intro j
      have hmid : (m ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0) =
          (((w ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0)) +
           ((w0 ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0))) / 2 := by
        simp only [Matrix.vecMul, dotProduct, m]
        have hsum : ∑ k : Fin d, (w k + w0 k) / 2 * S₁ k j =
            ((∑ k : Fin d, w k * S₁ k j) + (∑ k : Fin d, w0 k * S₁ k j)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hsum]
        ring
      rw [hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |((w ᵥ* S₁) j - (if i = j then 1 else 0)) +
            ((w0 ᵥ* S₁) j - (if i = j then 1 else 0))| / 2
          ≤ (|(w ᵥ* S₁) j - (if i = j then 1 else 0)| +
             |(w0 ᵥ* S₁) j - (if i = j then 1 else 0)|) / 2 :=
            div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        _ ≤ (μ + μ) / 2 := div_le_div_of_nonneg_right (add_le_add (hw.1 j) (hw0_opt.1 j)) (by norm_num)
        _ = μ := by ring
    have hm_ge : l2Norm w0 ≤ l2Norm m := hw0_opt.2 m hm_feas
    have hm_sq : (l2Norm w0) ^ 2 ≤ (l2Norm m) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg w0) hm_ge 2
    have hpar : ∑ j : Fin d, ((w j - w0 j) / 2) ^ 2 =
        ((l2Norm w) ^ 2 + (l2Norm w0) ^ 2) / 2 - (l2Norm m) ^ 2 := by
      simp only [l2Norm_sq, m]
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hdiff_le : ∑ j : Fin d, ((w j - w0 j) / 2) ^ 2 ≤ 0 := by
      rw [hpar, heq_norm]
      linarith
    have hdiff_eq : ∑ j : Fin d, ((w j - w0 j) / 2) ^ 2 = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hdiff_eq j (Finset.mem_univ j)
    have hj0 : (w j - w0 j) / 2 = 0 := sq_eq_zero_iff.mp hj
    linarith
  constructor
  · let W0 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i => Classical.choose (hrow_exists_unique i)
    refine ⟨W0, fun i => (Classical.choose_spec (hrow_exists_unique i)).1, fun W hW => ?_⟩
    ext i j
    have hrow : W i = W0 i := (Classical.choose_spec (hrow_exists_unique i)).2 (W i) (hW i)
    exact congr_fun hrow j
  · intro W hW
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    unfold maxNorm
    refine ciSup_le fun p => ?_
    rcases p with ⟨i, j⟩
    have hWi_norm : l2Norm (W i) ≤ 1 / lmin :=
      ((hW i).2 (S⁻¹ i) (hω_feas i)).trans (hω_norm i)
    have hsplit : (W * S₂ - 1) i j =
        (((W i) ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0)) +
        ((W i) ⬝ᵥ (S₂ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)) -
        ((W i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)) := by
      rw [← hvecMul_eq_dot (S₂ - S) (by rw [Matrix.transpose_sub, hS₂_sym, hS_sym]) (W i) j]
      rw [← hvecMul_eq_dot (S₁ - S) (by rw [Matrix.transpose_sub, hS₁_sym, hS_sym]) (W i) j]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMul, dotProduct]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hterm1 : |((W i) ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0)| ≤ μ := (hW i).1 j
    have hterm2 : |(W i) ⬝ᵥ (S₂ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)| ≤ μ := by
      calc |(W i) ⬝ᵥ (S₂ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)|
          ≤ μ * lmin * l2Norm (W i) * l2Norm (fun k => if k = j then (1 : ℝ) else 0) :=
            h2 (W i) (fun k => if k = j then (1 : ℝ) else 0)
        _ ≤ μ * lmin * (1 / lmin) * 1 := by
            rw [hbasis_norm j, mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left hWi_norm (mul_nonneg hμ hlmin.le)
        _ = μ := by field_simp [hlmin.ne']
    have hterm3 : |(W i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)| ≤ μ := by
      calc |(W i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)|
          ≤ μ * lmin * l2Norm (W i) * l2Norm (fun k => if k = j then (1 : ℝ) else 0) :=
            h1 (W i) (fun k => if k = j then (1 : ℝ) else 0)
        _ ≤ μ * lmin * (1 / lmin) * 1 := by
            rw [hbasis_norm j, mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left hWi_norm (mul_nonneg hμ hlmin.le)
        _ = μ := by field_simp [hlmin.ne']
    have htri1 := abs_sub
      ((((W i) ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0)) +
       ((W i) ⬝ᵥ (S₂ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0)))
      ((W i) ⬝ᵥ (S₁ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0))
    have htri2 := abs_add_le
      (((W i) ᵥ* S₁) j - (if i = j then (1 : ℝ) else 0))
      ((W i) ⬝ᵥ (S₂ - S) *ᵥ (fun k => if k = j then (1 : ℝ) else 0))
    linarith

/-! ### Part 6: Main proof assembling net union bound and deterministic lemma -/

private lemma sampleCov1_symm {d n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :
    (sampleCov1 X)ᵀ = sampleCov1 X := by
  ext j k
  simp only [Matrix.transpose_apply, sampleCov1, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => mul_comm _ _

private lemma sampleCov2_symm {d n : ℕ} (X : Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :
    (sampleCov2 X)ᵀ = sampleCov2 X := by
  ext j k
  simp only [Matrix.transpose_apply, sampleCov2, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => mul_comm _ _

private lemma measurable_quadForm_subset {d n : ℕ}
    (ι : Fin n → Fin (2 * n)) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable fun X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) =>
      |u.ofLp ⬝ᵥ ((Matrix.of fun j k =>
        (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp| := by
  have hcont_eval : ∀ (m : Fin n) (j : Fin d),
      Continuous fun X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) => (X (ι m)).ofLp j := by
    intro m j
    exact (EuclideanSpace.proj j).continuous.comp (continuous_apply (ι m))
  have hcont : Continuous fun X : Fin (2 * n) → EuclideanSpace ℝ (Fin d) =>
      |u.ofLp ⬝ᵥ ((Matrix.of fun j k =>
        (∑ m : Fin n, (X (ι m)).ofLp j * (X (ι m)).ofLp k) / (n : ℝ)) - S) *ᵥ u.ofLp| := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply]
    refine Continuous.abs (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (((continuous_finsetSum _ fun m _ =>
            (hcont_eval m j).mul (hcont_eval m k)).div_const _).sub continuous_const).mul
          continuous_const))
  exact hcont.measurable

end OMA.P_mo_247468_c3

open OMA.S_mo_247468_c3 OMA.P_mo_247468_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_247468_c3.main := by
  intro d n hd hn S hS lmin lmax hlmin hlower hupper δ μ hδ0 hδ1 hn_cond hμ_cond
  have hlmin_le_lmax : lmin ≤ lmax := by
    let e0 : Fin d → ℝ := fun j => if j = ⟨0, hd⟩ then 1 else 0
    have h1 := hlower e0
    have h2 := hupper e0
    have hsum : ∑ i : Fin d, (e0 i) ^ 2 = 1 := by simp [e0]
    rw [hsum, mul_one] at h1 h2
    linarith
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hlmin hlmin_le_lmax
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlog4δ_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have harg_nonneg : 0 ≤ (d : ℝ) * Real.log 9 + Real.log (4 / δ) := by positivity
  set A : ℝ := (d : ℝ) * Real.log 9 + Real.log (4 / δ)
  set ε : ℝ := Real.sqrt (8 * A / (n : ℝ))
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hε1 : ε ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hn_pos).mpr hn_cond
  have hε_sq : ε ^ 2 = 8 * A / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hμ_nonneg : 0 ≤ μ := by
    have : 0 ≤ 2 * (lmax / lmin) * ε := by positivity
    exact this.trans hμ_cond
  have h2ε_le : 2 * (ε * lmax) ≤ μ * lmin := by
    have h := mul_le_mul_of_nonneg_right hμ_cond hlmin.le
    have heq : 2 * (lmax / lmin) * ε * lmin = 2 * (ε * lmax) := by
      field_simp [hlmin.ne']
    linarith
  rcases exists_quarter_net d with ⟨N, hNcard, hNunit, hNcov⟩
  let ι₁ : Fin n → Fin (2 * n) := fun m => ⟨m.1, by have := m.isLt; omega⟩
  let ι₂ : Fin n → Fin (2 * n) := fun m => ⟨n + m.1, by have := m.isLt; omega⟩
  have hι₁_inj : Function.Injective ι₁ := by
    intro a b hab
    exact Fin.ext (by simpa [ι₁] using congr_arg Fin.val hab)
  have hι₂_inj : Function.Injective ι₂ := by
    intro a b hab
    have hval : n + a.1 = n + b.1 := by simpa [ι₂] using congr_arg Fin.val hab
    exact Fin.ext (by omega)
  let B₁ : Set (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :=
    ⋃ u ∈ N, {X | ε * lmax < |u.ofLp ⬝ᵥ (sampleCov1 X - S) *ᵥ u.ofLp|}
  let B₂ : Set (Fin (2 * n) → EuclideanSpace ℝ (Fin d)) :=
    ⋃ u ∈ N, {X | ε * lmax < |u.ofLp ⬝ᵥ (sampleCov2 X - S) *ᵥ u.ofLp|}
  let B := B₁ ∪ B₂
  have hB₁_meas : MeasurableSet B₁ :=
    Finset.measurableSet_biUnion N fun u _ =>
      measurableSet_lt measurable_const (measurable_quadForm_subset ι₁ S u)
  have hB₂_meas : MeasurableSet B₂ :=
    Finset.measurableSet_biUnion N fun u _ =>
      measurableSet_lt measurable_const (measurable_quadForm_subset ι₂ S u)
  have hB_meas : MeasurableSet B := hB₁_meas.union hB₂_meas
  have hB₁_prob : (sampleLaw d n S).real B₁ ≤ (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
    calc (sampleLaw d n S).real B₁
        ≤ ∑ u ∈ N, (sampleLaw d n S).real
            {X | ε * lmax < |u.ofLp ⬝ᵥ (sampleCov1 X - S) *ᵥ u.ofLp|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) :=
          Finset.sum_le_sum fun u hu =>
            single_direction_tail hn hS hlmin hlower hupper ι₁ hι₁_inj u (hNunit u hu) hε0 hε1
      _ = (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hB₂_prob : (sampleLaw d n S).real B₂ ≤ (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
    calc (sampleLaw d n S).real B₂
        ≤ ∑ u ∈ N, (sampleLaw d n S).real
            {X | ε * lmax < |u.ofLp ⬝ᵥ (sampleCov2 X - S) *ᵥ u.ofLp|} :=
          measureReal_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) :=
          Finset.sum_le_sum fun u hu =>
            single_direction_tail hn hS hlmin hlower hupper ι₂ hι₂_inj u (hNunit u hu) hε0 hε1
      _ = (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hexp_eq : 4 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 8) = δ := by
    have h1 : -(n : ℝ) * ε ^ 2 / 8 = -A := by
      rw [hε_sq]
      field_simp [hn_pos.ne']
    rw [h1]
    have h2 : Real.exp (-A) = ((9 : ℝ) ^ d)⁻¹ * (δ / 4) := by
      change Real.exp (-((d : ℝ) * Real.log 9 + Real.log (4 / δ))) = _
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by positivity : (0 : ℝ) < 4 / δ), inv_div]
      congr 1
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
    rw [h2]
    have h9d : (9 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h9d]
  have hB_prob : (sampleLaw d n S).real B ≤ δ := by
    calc (sampleLaw d n S).real B
        ≤ (sampleLaw d n S).real B₁ + (sampleLaw d n S).real B₂ := measureReal_union_le B₁ B₂
      _ ≤ 4 * (N.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by linarith
      _ ≤ 4 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
          have hcard_real : (N.card : ℝ) ≤ (9 : ℝ) ^ d := by exact_mod_cast hNcard
          have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) := Real.exp_nonneg _
          nlinarith
      _ = δ := hexp_eq
  have hS_sym : Sᵀ = S := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian i) j
  have hgood_sub : Bᶜ ⊆
      {X | (∃! W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ (sampleCov1 X) W) ∧
           ∀ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalMatrix μ (sampleCov1 X) W →
             maxNorm (W * sampleCov2 X - 1) ≤ 3 * μ} := by
    intro X hX
    have hnot1 : X ∉ B₁ := fun h => hX (Or.inl h)
    have hnot2 : X ∉ B₂ := fun h => hX (Or.inr h)
    have hN1 : ∀ u ∈ N, |u.ofLp ⬝ᵥ (sampleCov1 X - S) *ᵥ u.ofLp| ≤ ε * lmax := by
      intro u hu
      by_contra hgt
      push Not at hgt
      exact hnot1 (Set.mem_biUnion hu hgt)
    have hN2 : ∀ u ∈ N, |u.ofLp ⬝ᵥ (sampleCov2 X - S) *ᵥ u.ofLp| ≤ ε * lmax := by
      intro u hu
      by_contra hgt
      push Not at hgt
      exact hnot2 (Set.mem_biUnion hu hgt)
    have hbil1 : ∀ a b : Fin d → ℝ,
        |a ⬝ᵥ (sampleCov1 X - S) *ᵥ b| ≤ μ * lmin * l2Norm a * l2Norm b := by
      intro a b
      have hb := net_bilinear_bound hd (by rw [Matrix.transpose_sub, sampleCov1_symm, hS_sym])
        hNunit hNcov (mul_nonneg hε0 hlmax_pos.le) hN1 a b
      calc |a ⬝ᵥ (sampleCov1 X - S) *ᵥ b|
          ≤ 2 * (ε * lmax) * l2Norm a * l2Norm b := hb
        _ ≤ μ * lmin * l2Norm a * l2Norm b := by
            have h1 := mul_le_mul_of_nonneg_right h2ε_le (l2Norm_nonneg a)
            exact mul_le_mul_of_nonneg_right h1 (l2Norm_nonneg b)
    have hbil2 : ∀ a b : Fin d → ℝ,
        |a ⬝ᵥ (sampleCov2 X - S) *ᵥ b| ≤ μ * lmin * l2Norm a * l2Norm b := by
      intro a b
      have hb := net_bilinear_bound hd (by rw [Matrix.transpose_sub, sampleCov2_symm, hS_sym])
        hNunit hNcov (mul_nonneg hε0 hlmax_pos.le) hN2 a b
      calc |a ⬝ᵥ (sampleCov2 X - S) *ᵥ b|
          ≤ 2 * (ε * lmax) * l2Norm a * l2Norm b := hb
        _ ≤ μ * lmin * l2Norm a * l2Norm b := by
            have h1 := mul_le_mul_of_nonneg_right h2ε_le (l2Norm_nonneg a)
            exact mul_le_mul_of_nonneg_right h1 (l2Norm_nonneg b)
    exact deterministic_generalization hd hS (sampleCov1_symm X) (sampleCov2_symm X)
      hlmin hμ_nonneg hlower hbil1 hbil2
  have : IsProbabilityMeasure (sampleLaw d n S) := by
    unfold sampleLaw
    infer_instance
  have hcompl : ENNReal.ofReal (1 - δ) ≤ sampleLaw d n S Bᶜ := by
    rw [prob_compl_eq_one_sub hB_meas]
    have hB_eq : sampleLaw d n S B = ENNReal.ofReal ((sampleLaw d n S).real B) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [hB_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hcompl.trans (measure_mono hgood_sub)
