import OMAStatements.S_mo_86356_c3
import Mathlib

/-!
Proof of `OMA.S_mo_86356_c3.main` (expected operator norm of inverse white Wishart matrix,
https://mathoverflow.net/questions/86356).

The lemmas `ae_ne`, `ae_det`, `norm_inv_ge`, and the proof of almost-sure positive definiteness
and the `1 / n` lower bound are adapted from `mo-86356-c2`.

The upper bound `O(1 / n)` for `p ≤ c * n` (`c < 1`) and `p + 1 < n` is proved by:
1. Reducing to the canonical product Gaussian measure `matLaw n p` (and column measure `colLaw n p`).
2. Proving first and second inverse chi-square moment bounds via Tonelli and the Gaussian Laplace
   transform, and bounding diagonal entries `(W⁻¹) j j` via orthogonal projection onto the
   complement of the remaining `p - 1` columns.
3. Proving an exponential lower-tail bound on the smallest singular value of `X` via volumetric
   epsilon-nets on the unit sphere and Chernoff bounds for chi-square tails.
4. Combining the good event (`λ_min(W) ≥ (β / 4) n`), the trace bound `‖W⁻¹‖_op ≤ tr(W⁻¹)` on
   the bad event, and AM-GM with the second inverse diagonal moment for large `n` (and the first
   inverse diagonal moment directly for small `n`).
-/

namespace OMA.P_mo_86356_c3

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace

/-! Part 1: Almost-sure positive definiteness and lower bound (from `mo-86356-c2`) -/

private lemma ae_ne : ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℝ), q ≠ 0 →
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1), MvPolynomial.eval x q ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro q hq
    refine Filter.Eventually.of_forall fun x hx => hq ?_
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) q
    simpa using hx
  | succ n ih =>
    intro q hq
    have hQ : MvPolynomial.finSuccEquiv ℝ n q ≠ 0 := by simpa using hq
    have hc := ih _ (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have key : ∀ᵐ z ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)),
        MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) q ≠ 0 := by
      have hm : Measurable fun z : ℝ × (Fin n → ℝ) =>
          MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) q := by
        refine (MvPolynomial.continuous_eval q).measurable.comp ?_
        refine measurable_pi_iff.mpr fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_fst
        · simpa [Function.comp_def] using
            (measurable_pi_apply j).comp (measurable_snd (α := ℝ) (β := Fin n → ℝ))
      have hs : MeasurableSet {z : ℝ × (Fin n → ℝ) |
          MvPolynomial.eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) q ≠ 0} :=
        (hm (measurableSet_singleton 0)).compl
      rw [Measure.ae_prod_iff_ae_ae hs, Measure.ae_ae_comm hs]
      filter_upwards [hc] with y hy
      have hr : (MvPolynomial.finSuccEquiv ℝ n q).map (MvPolynomial.eval y) ≠ 0 := by
        intro h0
        apply hy
        have := congrArg (fun r => Polynomial.coeff r (MvPolynomial.finSuccEquiv ℝ n q).natDegree) h0
        simpa [Polynomial.coeff_map] using this
      have hf := Polynomial.finite_setOfPred_isRoot hr
      rw [ae_iff]
      refine measure_mono_null ?_ (hf.measure_zero _)
      intro t ht
      simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht ⊢
      rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht
      exact ht
    have := mp.quasiMeasurePreserving.ae key
    filter_upwards [this] with x hx
    have e : (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).1
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) x).2 : Fin (n + 1) → ℝ) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rwa [e] at hx

private lemma ae_det {n p : ℕ} (hpn : p ≤ n) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (hI : iIndepFun (fun (ij : Fin n × Fin p) ω => X ω ij.1 ij.2) P)
    (hL : ∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ((X ω)ᵀ * X ω).det ≠ 0 := by
  let e := Fintype.equivFin (Fin n × Fin p)
  let Z : Matrix (Fin n) (Fin p) (MvPolynomial (Fin (Fintype.card (Fin n × Fin p))) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (e (i, j))
  have hev : ∀ x, MvPolynomial.eval x (Zᵀ * Z).det =
      ((Matrix.of fun i j => x (e (i, j)))ᵀ * (Matrix.of fun i j => x (e (i, j)) :
        Matrix (Fin n) (Fin p) ℝ)).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Z, Matrix.mul_apply]
  have hne : (Zᵀ * Z).det ≠ 0 := by
    intro h0
    have h1 := hev (fun k => if ((e.symm k).1 : ℕ) = (e.symm k).2 then 1 else 0)
    rw [h0, map_zero] at h1
    have h2 : ((Matrix.of fun i j => (if ((e.symm (e (i, j))).1 : ℕ) = (e.symm (e (i, j))).2
        then (1 : ℝ) else 0))ᵀ * (Matrix.of fun i j => (if ((e.symm (e (i, j))).1 : ℕ) =
        (e.symm (e (i, j))).2 then (1 : ℝ) else 0) : Matrix (Fin n) (Fin p) ℝ)) = 1 := by
      ext a b
      simp only [Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.castLE hpn a)]
      · simp [Matrix.one_apply, Fin.ext_iff]
      · intro i _ hi
        have : (i : ℕ) ≠ a := fun h => hi (Fin.ext h)
        simp [this]
      · simp
    rw [h2] at h1
    simp at h1
  have hI' := hI.precomp e.symm.injective
  have hm : ∀ k, AEMeasurable (fun ω => X ω (e.symm k).1 (e.symm k).2) P :=
    fun k => (hL _ _).aemeasurable
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hI'
  simp only [fun k => (hL (e.symm k).1 (e.symm k).2).map_eq] at hmap
  have h3 := ae_ne _ _ hne
  rw [← hmap] at h3
  have h4 := ae_of_ae_map (aemeasurable_pi_lambda _ hm) h3
  filter_upwards [h4] with ω hω
  rw [hev] at hω
  convert hω using 4 <;> ext i j <;> simp

private lemma norm_inv_ge {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (hW : W.PosDef) (a : Fin p) (c : ℝ) :
    2 * c - c ^ 2 * W a a ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖ := by
  have h1 := hW.inv.posSemidef.dotProduct_mulVec_nonneg (c • (W *ᵥ Pi.single a 1) - Pi.single a 1)
  have hdet : IsUnit W.det := hW.det_pos.ne'.isUnit
  have hsym : Wᵀ = W := by simpa using hW.isHermitian.eq
  have h2 : W⁻¹ *ᵥ (c • (W *ᵥ Pi.single a 1) - Pi.single a 1)
      = c • Pi.single a 1 - W⁻¹ *ᵥ Pi.single a 1 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have h3 : (W *ᵥ Pi.single a 1) ⬝ᵥ (W⁻¹ *ᵥ Pi.single a 1) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, hsym,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
    simp
  rw [h2] at h1
  simp only [star_trivial, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h3] at h1
  simp at h1
  have h4 : W⁻¹ a a ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖ := by
    have h5 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹)
      (EuclideanSpace.single a 1)
    have h6 := PiLp.norm_apply_le ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹)
      (EuclideanSpace.single a 1)) a
    have h7 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹ (EuclideanSpace.single a 1)) a
        = W⁻¹ a a := by
      have := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) W⁻¹ (EuclideanSpace.single a 1)) a
      rw [this]; simp
    rw [h7] at h6
    simp at h5
    exact (le_abs_self _).trans (h6.trans h5)
  nlinarith

/-! Part 2: Canonical Gaussian measures and inverse chi-square moments -/

private noncomputable abbrev normal (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

private noncomputable abbrev matLaw (n p : ℕ) : Measure (Fin n → Fin p → ℝ) :=
  Measure.pi fun _ : Fin n => normal p

private noncomputable abbrev colLaw (n p : ℕ) : Measure (Fin p → Fin n → ℝ) :=
  Measure.pi fun _ : Fin p => normal n

private lemma map_X_eq_matLaw {n p : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (hI : iIndepFun (fun (ij : Fin n × Fin p) ω => X ω ij.1 ij.2) P)
    (hL : ∀ i j, HasLaw (fun ω => X ω i j) (gaussianReal 0 1) P) :
    P.map (fun ω i j => X ω i j) = matLaw n p := by
  have hm : ∀ ij : Fin n × Fin p, AEMeasurable (fun ω => X ω ij.1 ij.2) P :=
    fun ij => (hL ij.1 ij.2).aemeasurable
  have hflat : P.map (fun ω (ij : Fin n × Fin p) => X ω ij.1 ij.2) =
      Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1 := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hI
    simpa only [fun ij : Fin n × Fin p => (hL ij.1 ij.2).map_eq] using h
  have hcomp : (fun ω i j => X ω i j) =
      MeasurableEquiv.curry (Fin n) (Fin p) ℝ ∘ (fun ω (ij : Fin n × Fin p) => X ω ij.1 ij.2) := by
    ext ω i j; rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.curry _ _ _).measurable.aemeasurable
    (aemeasurable_pi_lambda _ hm), hflat]
  unfold matLaw normal
  simp only [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_curry (μ := fun (_ : Fin n) (_ : Fin p) => gaussianReal 0 1)

private lemma map_transpose_matLaw (n p : ℕ) :
    (matLaw n p).map (fun M : Fin n → Fin p → ℝ => fun j i => M i j) = colLaw n p := by
  let e1 := (MeasurableEquiv.curry (Fin n) (Fin p) ℝ).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin p × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin p))
  let e3 := MeasurableEquiv.curry (Fin p) (Fin n) ℝ
  have hcomp : (fun M : Fin n → Fin p → ℝ => fun j i => M i j) = e3 ∘ e2 ∘ e1 := by
    ext M j i
    change M i j = (Equiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin n) (Fin p))) (e1 M) (j, i)
    have hpair : (j, i) = Equiv.prodComm (Fin n) (Fin p) (i, j) := rfl
    rw [hpair, Equiv.piCongrLeft_apply]
    rfl
  rw [hcomp, ← Measure.map_map e3.measurable (e2.measurable.comp e1.measurable),
    ← Measure.map_map e2.measurable e1.measurable]
  unfold matLaw colLaw normal
  have h1 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1).map e1 =
      Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1 := by
    simp only [← Measure.infinitePi_eq_pi, e1]
    exact Measure.infinitePi_map_curry_symm (μ := fun (_ : Fin n) (_ : Fin p) => gaussianReal 0 1)
  have h2 : (Measure.pi fun _ : Fin n × Fin p => gaussianReal 0 1).map e2 =
      Measure.pi fun _ : Fin p × Fin n => gaussianReal 0 1 := by
    exact Measure.pi_map_piCongrLeft (Equiv.prodComm (Fin n) (Fin p))
      (fun _ : Fin p × Fin n => gaussianReal 0 1)
  have h3 : (Measure.pi fun _ : Fin p × Fin n => gaussianReal 0 1).map e3 =
      Measure.pi fun _ : Fin p => Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    simp only [← Measure.infinitePi_eq_pi, e3]
    exact Measure.infinitePi_map_curry (μ := fun (_ : Fin p) (_ : Fin n) => gaussianReal 0 1)
  rw [h1, h2, h3]

private lemma lintegral_exp_neg_mul_sq_gaussian (t : ℝ) (ht : -(1 / 2 : ℝ) < t) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-t * x ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(1 / 2 : ℝ))) := by
  have hb : 0 < t + 1 / 2 := by linarith
  have h12t : 0 < 1 + 2 * t := by linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hrew : ∀ x : ℝ,
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-t * x ^ 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2)) := by
    intro x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply, hrew]
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity)]
  congr 1
  rw [integral_const_mul, integral_gaussian (t + 1 / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi / (t + 1 / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt (1 + 2 * t) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [hsqrt, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_neg h12t.le]

private lemma lintegral_exp_neg_mul_sum_sq (k : ℕ) (t : ℝ) (ht : -(1 / 2 : ℝ) < t) :
    ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k) =
      ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) := by
  have h12t : 0 < 1 + 2 * t := by linarith
  induction k with
  | zero =>
    simp [normal]
  | succ k ih =>
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-t * x ^ 2))
    let g : (Fin k → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, y r ^ 2))
    have heq : (∫⁻ z : Fin (k + 1) → ℝ,
        ENNReal.ofReal (Real.exp (-t * ∑ r : Fin (k + 1), z r ^ 2)) ∂(normal (k + 1))) =
        ∫⁻ p : ℝ × (Fin k → ℝ), f p.1 * g p.2 ∂((gaussianReal 0 1).prod (normal k)) := by
      rw [← mp.lintegral_comp (by fun_prop)]
      refine lintegral_congr fun z => ?_
      dsimp only [f, g, Function.comp_def]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 z).1 = z 0 := rfl
      have h2 : ∀ r : Fin k, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 z).2 r = z r.succ :=
        fun r => rfl
      simp only [h1, h2, Fin.sum_univ_succ]
      ring
    rw [heq, lintegral_prod_mul (by fun_prop) (by fun_prop)]
    dsimp only [f, g]
    rw [lintegral_exp_neg_mul_sq_gaussian t ht, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_add h12t]
    congr 1
    push_cast
    ring

private lemma lintegral_Ioi_one_add_two_mul_rpow (k : ℕ) (hk : 3 ≤ k) :
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) =
      ENNReal.ofReal (1 / ((k : ℝ) - 2)) := by
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let F : ℝ → ℝ := fun t => -((1 + 2 * t) ^ (1 - (k : ℝ) / 2)) / ((k : ℝ) - 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 + 2 * t) ^ (-(k : ℝ) / 2)) t := by
    intro t ht
    have hpos : 0 < 1 + 2 * t := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 t := by
      have h0 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 : ℝ))
      exact h0.congr_deriv (by ring)
    have h2 := h1.rpow_const (p := 1 - (k : ℝ) / 2) (Or.inl hpos.ne')
    have h3 : HasDerivAt F (-(2 * (1 - (k : ℝ) / 2) * (1 + 2 * t) ^ (1 - (k : ℝ) / 2 - 1)) / ((k : ℝ) - 2)) t :=
      (h2.neg).div_const ((k : ℝ) - 2)
    refine h3.congr_deriv ?_
    have hexp : 1 - (k : ℝ) / 2 - 1 = -(k : ℝ) / 2 := by ring
    rw [hexp]
    field_simp
    ring
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => 1 + 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1
        (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
    have hrpow : Filter.Tendsto (fun t : ℝ => (1 + 2 * t) ^ (1 - (k : ℝ) / 2)) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (k : ℝ) / 2 - 1 by linarith)).comp hlin
      refine h.congr fun t => ?_
      dsimp only [Function.comp_def]
      congr 1; ring
    have h0 : -(0 : ℝ) / ((k : ℝ) - 2) = 0 := by simp
    simpa [F, h0] using (hrpow.neg).div_const ((k : ℝ) - 2)
  have hint : IntegrableOn (fun t : ℝ => (1 + 2 * t) ^ (-(k : ℝ) / 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [hval]
    congr 1
    simp [F]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _

private lemma ae_sum_sq_pos (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ z ∂(normal k), 0 < ∑ r : Fin k, z r ^ 2 := by
  let i0 : Fin k := ⟨0, hk⟩
  have mp := measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) i0
  have hne : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
    rw [ae_iff]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simpa using measure_singleton (0 : ℝ)
  filter_upwards [mp.quasiMeasurePreserving.ae hne] with z hz
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hz)
    (Finset.single_le_sum (fun r _ => sq_nonneg (z r)) (Finset.mem_univ i0))

private lemma lintegral_inv_sum_sq (k : ℕ) (hk : 3 ≤ k) :
    ∫⁻ z : Fin k → ℝ, ENNReal.ofReal ((∑ r : Fin k, z r ^ 2)⁻¹) ∂(normal k) =
      ENNReal.ofReal (1 / ((k : ℝ) - 2)) := by
  have hae_pos := ae_sum_sq_pos k (by omega)
  have h1 : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal s⁻¹ = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t * s)) := by
    intro s hs
    let F : ℝ → ℝ := fun t => -Real.exp (-t * s) / s
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-t * s)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => -x * s) (-s) t :=
        ((hasDerivAt_id t).neg.mul_const s).congr_deriv (by ring)
      have h2 : HasDerivAt F (-(Real.exp (-t * s) * (-s)) / s) t := (hlin.exp.neg).div_const s
      refine h2.congr_deriv ?_
      field_simp
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ => -t * s) Filter.atTop Filter.atBot := by
        have h := Filter.Tendsto.atTop_mul_const hs Filter.tendsto_id
        have h' := Filter.tendsto_neg_atTop_atBot.comp h
        refine h'.congr fun t => ?_
        simp only [Function.comp_def, id_eq]; ring
      have hexp := Real.tendsto_exp_atBot.comp hlin
      have h0 : -(0 : ℝ) / s = 0 := by simp
      simpa [F, h0] using (hexp.neg).div_const s
    have hint : IntegrableOn (fun t : ℝ => Real.exp (-t * s)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ => Real.exp_nonneg _) htend
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.exp_nonneg _),
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    congr 1
    simp [F]
    ring
  have hswap :
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal ((∑ r : Fin k, z r ^ 2)⁻¹) ∂(normal k) =
      ∫⁻ t : ℝ in Set.Ioi 0,
        (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k)) := by
    calc
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal ((∑ r : Fin k, z r ^ 2)⁻¹) ∂(normal k)
          = ∫⁻ z : Fin k → ℝ, (∫⁻ t : ℝ in Set.Ioi 0,
              ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2))) ∂(normal k) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae_pos] with z hz
            exact h1 _ hz
      _ = ∫⁻ t : ℝ in Set.Ioi 0,
            (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k)) := by
            refine lintegral_lintegral_swap ?_
            exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  rw [hswap]
  calc
    ∫⁻ t : ℝ in Set.Ioi 0,
        (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k))
      = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal ((1 + 2 * t) ^ (-(k : ℝ) / 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        exact lintegral_exp_neg_mul_sum_sq k t (by linarith [Set.mem_Ioi.mp ht])
    _ = ENNReal.ofReal (1 / ((k : ℝ) - 2)) := lintegral_Ioi_one_add_two_mul_rpow k hk

private lemma lintegral_inv_sum_sq_sq (k : ℕ) (hk : 5 ≤ k) :
    ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (((∑ r : Fin k, z r ^ 2)⁻¹) ^ 2) ∂(normal k) ≤
      ENNReal.ofReal (1 / (2 * ((k : ℝ) - 4))) := by
  have hae_pos := ae_sum_sq_pos k (by omega)
  have h2 : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (s⁻¹ ^ 2) = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (t * Real.exp (-t * s)) := by
    intro s hs
    let F : ℝ → ℝ := fun t => -(t / s + 1 / s ^ 2) * Real.exp (-t * s)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-t * s)) t := by
      intro t _
      have hp : HasDerivAt (fun x : ℝ => -(x / s + 1 / s ^ 2)) (-(1 / s)) t :=
        ((((hasDerivAt_id t).div_const s).add (hasDerivAt_const t (1 / s ^ 2))).neg).congr_deriv (by ring)
      have he : HasDerivAt (fun x : ℝ => Real.exp (-x * s)) (Real.exp (-t * s) * (-s)) t :=
        (((hasDerivAt_id t).neg.mul_const s).congr_deriv (by ring)).exp
      refine (hp.mul he).congr_deriv ?_
      field_simp
      ring
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => t * Real.exp (-(s * t))) Filter.atTop (nhds 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hmul := Filter.Tendsto.const_mul_atTop hs Filter.tendsto_id
        have hcomp := h.comp hmul
        have hdiv := hcomp.div_const s
        rw [zero_div] at hdiv
        refine hdiv.congr fun t => ?_
        simp only [Function.comp_def, id_eq, pow_one]
        field_simp
      have h2' : Filter.Tendsto (fun t : ℝ => Real.exp (-(s * t))) Filter.atTop (nhds 0) := by
        have hmul := Filter.Tendsto.const_mul_atTop hs Filter.tendsto_id
        exact (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).comp hmul
      have hcomb := ((h1.div_const s).add (h2'.mul_const (1 / s ^ 2))).neg
      simp only [zero_div, zero_mul, add_zero, neg_zero] at hcomb
      refine hcomb.congr fun t => ?_
      have : -t * s = -(s * t) := by ring
      simp only [F, this]
      ring
    have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-t * s)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv
        (fun t ht => mul_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) (Real.exp_nonneg _)) htend
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
      congr 1
      simp [F, inv_pow]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (le_of_lt (Set.mem_Ioi.mp ht)) (Real.exp_nonneg _)
  have hswap :
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (((∑ r : Fin k, z r ^ 2)⁻¹) ^ 2) ∂(normal k) =
      ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal t *
        (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k)) := by
    calc
      ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (((∑ r : Fin k, z r ^ 2)⁻¹) ^ 2) ∂(normal k)
          = ∫⁻ z : Fin k → ℝ, (∫⁻ t : ℝ in Set.Ioi 0,
              ENNReal.ofReal (t * Real.exp (-t * ∑ r : Fin k, z r ^ 2))) ∂(normal k) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae_pos] with z hz
            exact h2 _ hz
      _ = ∫⁻ t : ℝ in Set.Ioi 0,
            (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (t * Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k)) := by
            refine lintegral_lintegral_swap ?_
            exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      _ = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal t *
            (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k)) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (le_of_lt (Set.mem_Ioi.mp ht))]
  rw [hswap]
  calc
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal t *
        (∫⁻ z : Fin k → ℝ, ENNReal.ofReal (Real.exp (-t * ∑ r : Fin k, z r ^ 2)) ∂(normal k))
      = ∫⁻ t : ℝ in Set.Ioi 0,
          ENNReal.ofReal (t * (1 + 2 * t) ^ (-(k : ℝ) / 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [lintegral_exp_neg_mul_sum_sq k t (by linarith [Set.mem_Ioi.mp ht]),
          ENNReal.ofReal_mul (le_of_lt (Set.mem_Ioi.mp ht))]
    _ ≤ ∫⁻ t : ℝ in Set.Ioi 0,
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 + 2 * t) ^ (-((k - 2 : ℕ) : ℝ) / 2)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hpos : 0 < 1 + 2 * t := by linarith [Set.mem_Ioi.mp ht]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : t ≤ (1 / 2 : ℝ) * (1 + 2 * t) := by linarith
        have hpow : (1 + 2 * t) * (1 + 2 * t) ^ (-(k : ℝ) / 2) =
            (1 + 2 * t) ^ (-((k - 2 : ℕ) : ℝ) / 2) := by
          calc (1 + 2 * t) * (1 + 2 * t) ^ (-(k : ℝ) / 2)
              = (1 + 2 * t) ^ (1 : ℝ) * (1 + 2 * t) ^ (-(k : ℝ) / 2) := by rw [Real.rpow_one]
            _ = (1 + 2 * t) ^ (1 + -(k : ℝ) / 2) := (Real.rpow_add hpos _ _).symm
            _ = (1 + 2 * t) ^ (-((k - 2 : ℕ) : ℝ) / 2) := by
                congr 1
                have : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                rw [this]; ring
        calc
          t * (1 + 2 * t) ^ (-(k : ℝ) / 2)
            ≤ (1 / 2 : ℝ) * (1 + 2 * t) * (1 + 2 * t) ^ (-(k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le _)
          _ = (1 / 2 : ℝ) * (1 + 2 * t) ^ (-((k - 2 : ℕ) : ℝ) / 2) := by
              rw [mul_assoc, hpow]
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / (((k - 2 : ℕ) : ℝ) - 2)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioi_one_add_two_mul_rpow (k - 2) (by omega)]
    _ = ENNReal.ofReal (1 / (2 * ((k : ℝ) - 4))) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have h4 : (((k - 2 : ℕ) : ℝ) - 2) = (k : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h4, one_div_mul_one_div]

private lemma diag_inv_mul_sum_sq_le_one {n p k : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (hW : (Mᵀ * M).PosDef) (j : Fin p)
    (q : Fin k → EuclideanSpace ℝ (Fin n))
    (hq_orth : Orthonormal ℝ q)
    (hq_perp : ∀ r : Fin k, ∀ l : Fin p, l ≠ j → ⟪q r, WithLp.toLp 2 (fun i => M i l)⟫ = 0) :
    ((Mᵀ * M)⁻¹ j j) * (∑ r : Fin k, ⟪q r, WithLp.toLp 2 (fun i => M i j)⟫ ^ 2) ≤ 1 := by
  set W := Mᵀ * M
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => M i j)
  set y : EuclideanSpace ℝ (Fin n) := ∑ r : Fin k, ⟪q r, v⟫ • q r
  have hy_norm_sq : ‖y‖ ^ 2 = ∑ r : Fin k, ⟪q r, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [y, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [real_inner_self_eq_norm_sq, hq_orth.1 r]; ring
    · intro s _ hs; rw [hq_orth.2 hs]; ring
    · intro h; exact absurd (Finset.mem_univ r) h
  have hy_inner_v : ⟪y, v⟫ = ∑ r : Fin k, ⟪q r, v⟫ ^ 2 := by
    simp only [y, sum_inner, inner_smul_left, RCLike.conj_to_real, sq]
  have hy_perp : ∀ l : Fin p, l ≠ j → ⟪y, WithLp.toLp 2 (fun i => M i l)⟫ = 0 := by
    intro l hl
    simp only [y, sum_inner, inner_smul_left, RCLike.conj_to_real]
    exact Finset.sum_eq_zero fun r _ => by rw [hq_perp r l hl, mul_zero]
  set u : Fin p → ℝ := W⁻¹ *ᵥ Pi.single j 1
  have hu_j : u j = W⁻¹ j j := by simp [u, Matrix.mulVec_single]
  have hdet : IsUnit W.det := hW.det_pos.ne'.isUnit
  have hMu_norm_sq : ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 = W⁻¹ j j := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin n, ‖(WithLp.toLp 2 (M *ᵥ u)) i‖ ^ 2 = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
      simp [dotProduct, sq]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    have hWu : (Mᵀ * M) *ᵥ u = Pi.single j 1 := by
      change W *ᵥ (W⁻¹ *ᵥ Pi.single j 1) = Pi.single j 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hWu, single_dotProduct, one_mul, hu_j]
  have hMu_eq : WithLp.toLp 2 (M *ᵥ u) = ∑ l : Fin p, u l • WithLp.toLp 2 (fun i => M i l) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hy_inner_Mu : ⟪y, WithLp.toLp 2 (M *ᵥ u)⟫ = W⁻¹ j j * ∑ r : Fin k, ⟪q r, v⟫ ^ 2 := by
    rw [hMu_eq, inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right, hu_j, hy_inner_v]
    · intro l _ hl; rw [inner_smul_right, hy_perp l hl, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcs : ⟪y, WithLp.toLp 2 (M *ᵥ u)⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 := by
    have h := abs_real_inner_le_norm y (WithLp.toLp 2 (M *ᵥ u))
    have h1 : |⟪y, WithLp.toLp 2 (M *ᵥ u)⟫| ^ 2 ≤ (‖y‖ * ‖WithLp.toLp 2 (M *ᵥ u)‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  rw [hy_inner_Mu, hy_norm_sq, hMu_norm_sq] at hcs
  have hWjj_pos : 0 < W⁻¹ j j := by
    have := hW.inv.dotProduct_mulVec_pos (x := Pi.single j 1) (by
      intro h0
      have := congrFun h0 j
      simp at this)
    simpa [Matrix.mulVec_single] using this
  have hS_nn : 0 ≤ ∑ r : Fin k, ⟪q r, v⟫ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS : ∑ r : Fin k, ⟪q r, v⟫ ^ 2 = 0
  · rw [hS, mul_zero]; exact zero_le_one
  · have hS_pos : 0 < ∑ r : Fin k, ⟪q r, v⟫ ^ 2 := lt_of_le_of_ne hS_nn (Ne.symm hS)
    nlinarith [hcs, mul_pos hWjj_pos hS_pos]

private lemma exists_orthonormalBasis_perp {n p k : ℕ} (hp : 1 ≤ p) (hk : k + p ≤ n + 1)
    (cols : Fin p → EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ (r : Fin k) (l : Fin p), l ≠ j → ⟪b ⟨r.val, by omega⟩, cols l⟫ = 0 := by
  let S : Finset (EuclideanSpace ℝ (Fin n)) := (Finset.univ.erase j).image cols
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  have hV_le : Module.finrank ℝ V ≤ p - 1 := by
    calc Module.finrank ℝ V ≤ S.card := by simpa using finrank_span_le_card (S : Set (EuclideanSpace ℝ (Fin n)))
      _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ = p - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hVp_ge : k ≤ Module.finrank ℝ Vᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal V
    rw [finrank_euclideanSpace_fin] at hsum
    omega
  let bV := stdOrthonormalBasis ℝ Vᗮ
  let s : Set (Fin n) := { i : Fin n | i.val < k }
  let q0 : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if hi : i.val < k then ((bV ⟨i.val, lt_of_lt_of_le hi hVp_ge⟩ : Vᗮ) : EuclideanSpace ℝ (Fin n)) else 0
  have hq0_orth : Orthonormal ℝ (s.restrict q0) := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    have h1 : s.restrict q0 ⟨i₁, hi₁⟩ = (bV ⟨i₁.val, lt_of_lt_of_le hi₁ hVp_ge⟩ : EuclideanSpace ℝ (Fin n)) := by
      change q0 i₁ = _
      exact dif_pos hi₁
    have h2 : s.restrict q0 ⟨i₂, hi₂⟩ = (bV ⟨i₂.val, lt_of_lt_of_le hi₂ hVp_ge⟩ : EuclideanSpace ℝ (Fin n)) := by
      change q0 i₂ = _
      exact dif_pos hi₂
    rw [h1, h2]
    change ⟪bV ⟨i₁.val, lt_of_lt_of_le hi₁ hVp_ge⟩, bV ⟨i₂.val, lt_of_lt_of_le hi₂ hVp_ge⟩⟫ = _
    rw [orthonormal_iff_ite.mp bV.orthonormal]
    congr 1
    simp [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨b, hb⟩ := hq0_orth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin])
  refine ⟨b, fun r l hl => ?_⟩
  have hr_mem : (⟨r.val, by omega⟩ : Fin n) ∈ s := r.isLt
  rw [hb ⟨r.val, by omega⟩ hr_mem]
  simp only [q0, dif_pos r.isLt]
  have hmem : cols l ∈ V := Submodule.subset_span (Finset.mem_image_of_mem cols
    (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩))
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hmem (bV ⟨r.val, lt_of_lt_of_le r.isLt hVp_ge⟩).2

private lemma measurable_mat_inv_entry {n p : ℕ} (j : Fin p) :
    Measurable (fun C : Fin p → Fin n → ℝ =>
      ((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) := by
  have heq : (fun C : Fin p → Fin n → ℝ =>
      ((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) =
      fun C =>
        (((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i)).det)⁻¹ *
        (((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i)).adjugate j j) := by
    ext C
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hW_cont : Continuous (fun C : Fin p → Fin n → ℝ =>
      (Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i)) := by
    refine Continuous.matrix_mul ?_ ?_
    · refine Continuous.matrix_transpose ?_
      exact continuous_pi fun i => continuous_pi fun l => (continuous_apply i).comp (continuous_apply l)
    · exact continuous_pi fun i => continuous_pi fun l => (continuous_apply i).comp (continuous_apply l)
  exact (measurable_inv.comp hW_cont.matrix_det.measurable).mul
    ((continuous_apply j).comp ((continuous_apply j).comp hW_cont.matrix_adjugate)).measurable

private lemma measurable_mat_inv_entry_row {n p : ℕ} (j : Fin p) :
    Measurable (fun M : Fin n → Fin p → ℝ =>
      ((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j)) := by
  have htr : Measurable (fun M : Fin n → Fin p → ℝ => fun l i => M i l) :=
    measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun i =>
      (measurable_pi_apply l).comp (measurable_pi_apply i)
  exact (measurable_mat_inv_entry j).comp htr

private lemma measurable_opNorm_inv {n p : ℕ} :
    Measurable (fun M : Fin n → Fin p → ℝ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
        ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ) := by
  have hmat : Measurable (fun M : Fin n → Fin p → ℝ =>
      fun a b : Fin p => ((Matrix.of Mᵀ * Matrix.of M)⁻¹ a b)) := by
    refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
    have heq : (fun M : Fin n → Fin p → ℝ =>
        ((Matrix.of Mᵀ * Matrix.of M)⁻¹ a b)) =
        fun M =>
          ((Matrix.of Mᵀ * Matrix.of M).det)⁻¹ *
          ((Matrix.of Mᵀ * Matrix.of M).adjugate a b) := by
      ext M; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hW_cont : Continuous (fun M : Fin n → Fin p → ℝ =>
        Matrix.of Mᵀ * Matrix.of M) := by
      refine Continuous.matrix_mul ?_ continuous_id
      exact Continuous.matrix_transpose continuous_id
    exact (measurable_inv.comp hW_cont.matrix_det.measurable).mul
      ((continuous_apply b).comp ((continuous_apply a).comp hW_cont.matrix_adjugate)).measurable
  have hclm_cont : Continuous (fun A : Fin p → Fin p → ℝ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (Matrix.of A)‖ₑ) := by
    let L : (Fin p → Fin p → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
      { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (Matrix.of A)
        map_add' := fun A B => map_add (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)) (Matrix.of A) (Matrix.of B)
        map_smul' := fun r A => map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)) r (Matrix.of A) }
    exact continuous_enorm.comp L.continuous_of_finiteDimensional
  exact hclm_cont.measurable.comp hmat

private lemma map_inner_orthonormalBasis {n k : ℕ} (hk : k ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (normal n).map (fun v : Fin n → ℝ => fun r : Fin k => ⟪b ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, WithLp.toLp 2 v⟫) =
      normal k := by
  have hstd : (normal n).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    map_pi_eq_stdGaussian
  let proj : EuclideanSpace ℝ (Fin n) → Fin k → ℝ :=
    fun x r => ⟪b ⟨r.val, lt_of_lt_of_le r.isLt hk⟩, x⟫
  have hproj_meas : Measurable proj := by
    refine measurable_pi_lambda _ fun r => ?_
    exact (continuous_const.inner continuous_id).measurable
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable
  change (normal n).map (proj ∘ WithLp.toLp 2) = normal k
  rw [← Measure.map_map hproj_meas htoLp_meas, hstd, stdGaussian_eq_map_pi_orthonormalBasis b]
  have hlin_meas : Measurable (fun z : Fin n → ℝ => ∑ i : Fin n, z i • b i) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).measurable
  rw [Measure.map_map hproj_meas hlin_meas]
  have hcomp : proj ∘ (fun z : Fin n → ℝ => ∑ i : Fin n, z i • b i) =
      fun z r => z ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
    ext z r
    simp only [Function.comp_def, proj, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single ⟨r.val, lt_of_lt_of_le r.isLt hk⟩]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1]; ring
    · intro i _ hi; rw [b.orthonormal.2 hi.symm]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcomp]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply
    (measurable_pi_lambda _ fun r : Fin k => measurable_pi_apply (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin n))
    (MeasurableSet.univ_pi hs)]
  let s' : Fin n → Set ℝ := fun i => if hi : i.val < k then s ⟨i.val, hi⟩ else Set.univ
  have hpre : (fun z : Fin n → ℝ => fun r : Fin k => z ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) ⁻¹' Set.univ.pi s =
      Set.univ.pi s' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, s']
    constructor
    · intro h i
      split_ifs with hi
      · exact h ⟨i.val, hi⟩
      · trivial
    · intro h r
      have := h ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
      simp [r.isLt] at this
      exact this
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (s₁ := Finset.univ.filter fun i : Fin n => i.val < k) (Finset.subset_univ _)]
  · refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro r _; exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
    · intro i hi; simp [s', (Finset.mem_filter.mp hi).2]
  · intro i _ hi
    have hnot : ¬ i.val < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [s', hnot]

private lemma lintegral_diag_inv_pow_le {n p m : ℕ} (hp : 1 ≤ p) (hpn : p + 1 < n) (j : Fin p)
    (B : ℝ≥0∞)
    (hB : ∫⁻ z : Fin (n - p + 1) → ℝ, ENNReal.ofReal (((∑ r : Fin (n - p + 1), z r ^ 2)⁻¹) ^ m)
        ∂(normal (n - p + 1)) ≤ B) :
    ∫⁻ C : Fin p → Fin n → ℝ,
        ENNReal.ofReal ((((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) ^ m)
        ∂(colLaw n p) ≤ B := by
  cases p with
  | zero => omega
  | succ p' =>
    set k := n - (p' + 1) + 1
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ n := by omega
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p' + 1) => Fin n → ℝ) j
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (p' + 1) => normal n) j
    let F : (Fin (p' + 1) → Fin n → ℝ) → ℝ≥0∞ :=
      fun C => ENNReal.ofReal ((((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) ^ m)
    have hF_meas : Measurable F := ((measurable_mat_inv_entry j).pow_const m).ennreal_ofReal
    have hrew : ∫⁻ C, F C ∂(colLaw n (p' + 1)) =
        ∫⁻ rest : (Fin p' → Fin n → ℝ),
          ∫⁻ v : Fin n → ℝ, F (e.symm (v, rest)) ∂(normal n)
          ∂(Measure.pi fun _ : Fin p' => normal n) := by
      rw [← mp.symm.lintegral_comp hF_meas]
      exact lintegral_prod_symm' _ (hF_meas.comp e.symm.measurable)
    rw [hrew]
    calc
      ∫⁻ rest : (Fin p' → Fin n → ℝ),
          ∫⁻ v : Fin n → ℝ, F (e.symm (v, rest)) ∂(normal n)
          ∂(Measure.pi fun _ : Fin p' => normal n)
        ≤ ∫⁻ _ : (Fin p' → Fin n → ℝ), B
            ∂(Measure.pi fun _ : Fin p' => normal n) := by
          refine lintegral_mono fun rest => ?_
          let cols : Fin (p' + 1) → EuclideanSpace ℝ (Fin n) :=
            fun l => WithLp.toLp 2 (e.symm (0, rest) l)
          obtain ⟨b, hb⟩ := exists_orthonormalBasis_perp (k := k) hp (by omega) cols j
          let q : Fin k → EuclideanSpace ℝ (Fin n) := fun r => b ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
          have hq_orth : Orthonormal ℝ q := by
            refine ⟨fun r => b.orthonormal.1 _, fun r₁ r₂ hne => b.orthonormal.2 ?_⟩
            intro h; exact hne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          let g : (Fin n → ℝ) → Fin k → ℝ := fun v r => ⟪q r, WithLp.toLp 2 v⟫
          have hg_meas : Measurable g :=
            measurable_pi_lambda _ fun r => (continuous_const.inner (PiLp.continuous_toLp 2 _)).measurable
          have hg_map : (normal n).map g = normal k := map_inner_orthonormalBasis hk_le b
          have hae_pos : ∀ᵐ v ∂(normal n), 0 < ∑ r : Fin k, (g v r) ^ 2 := by
            have hae_k := ae_sum_sq_pos k hk_pos
            rw [← hg_map] at hae_k
            exact ae_of_ae_map hg_meas.aemeasurable hae_k
          have hpt : ∀ᵐ v ∂(normal n),
              F (e.symm (v, rest)) ≤ ENNReal.ofReal (((∑ r : Fin k, (g v r) ^ 2)⁻¹) ^ m) := by
            filter_upwards [hae_pos] with v hS_pos
            set M : Matrix (Fin n) (Fin (p' + 1)) ℝ := Matrix.of fun i l => e.symm (v, rest) l i
            by_cases hpd : (Mᵀ * M).PosDef
            · have hq_perp : ∀ r l, l ≠ j → ⟪q r, WithLp.toLp 2 (fun i => M i l)⟫ = 0 := by
                intro r l hl
                have hcol : (fun i => M i l) = e.symm (0, rest) l := by
                  ext i
                  simp only [M, Matrix.of_apply]
                  obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
                rw [hcol]
                exact hb r l hl
              have hcol_j : (fun i => M i j) = v := by
                ext i; simp [M, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              have hbound := diag_inv_mul_sum_sq_le_one M hpd j q hq_orth hq_perp
              rw [hcol_j] at hbound
              have hWjj_nn : 0 ≤ (Mᵀ * M)⁻¹ j j := hpd.inv.posSemidef.diag_nonneg
              have hle1 : (Mᵀ * M)⁻¹ j j ≤ (∑ r : Fin k, (g v r) ^ 2)⁻¹ := by
                rw [← mul_le_mul_iff_left₀ hS_pos, inv_mul_cancel₀ hS_pos.ne']
                exact hbound
              change ENNReal.ofReal (((Mᵀ * M)⁻¹ j j) ^ m) ≤ _
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hWjj_nn hle1 m)
            · have hdet0 : (Mᵀ * M).det = 0 := by
                by_contra hd
                apply hpd
                have hpsd := Matrix.posSemidef_conjTranspose_mul_self M
                rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
                exact hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
              have hinv0 : (Mᵀ * M)⁻¹ j j = 0 := by
                simp [Matrix.inv_def, hdet0]
              change ENNReal.ofReal (((Mᵀ * M)⁻¹ j j) ^ m) ≤ _
              rw [hinv0]
              cases m with
              | zero => simp
              | succ m' => simp
          calc
            ∫⁻ v : Fin n → ℝ, F (e.symm (v, rest)) ∂(normal n)
              ≤ ∫⁻ v : Fin n → ℝ, ENNReal.ofReal (((∑ r : Fin k, (g v r) ^ 2)⁻¹) ^ m) ∂(normal n) :=
                lintegral_mono_ae hpt
            _ = ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (((∑ r : Fin k, z r ^ 2)⁻¹) ^ m) ∂(normal k) := by
                rw [← hg_map, lintegral_map (Measurable.ennreal_ofReal (by fun_prop)) hg_meas]
            _ ≤ B := hB
      _ = B := by simp

private lemma lintegral_diag_inv_pow_matLaw_le {n p m : ℕ} (hp : 1 ≤ p) (hpn : p + 1 < n) (j : Fin p)
    (B : ℝ≥0∞)
    (hB : ∫⁻ z : Fin (n - p + 1) → ℝ, ENNReal.ofReal (((∑ r : Fin (n - p + 1), z r ^ 2)⁻¹) ^ m)
        ∂(normal (n - p + 1)) ≤ B) :
    ∫⁻ M : Fin n → Fin p → ℝ,
        ENNReal.ofReal (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ m)
        ∂(matLaw n p) ≤ B := by
  have htr_meas : Measurable (fun M : Fin n → Fin p → ℝ => fun l i => M i l) :=
    measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun i =>
      (measurable_pi_apply l).comp (measurable_pi_apply i)
  have hF_meas : Measurable (fun C : Fin p → Fin n → ℝ =>
      ENNReal.ofReal ((((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) ^ m)) :=
    ((measurable_mat_inv_entry j).pow_const m).ennreal_ofReal
  have heq :
      ∫⁻ M : Fin n → Fin p → ℝ,
        ENNReal.ofReal (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ m)
        ∂(matLaw n p) =
      ∫⁻ C : Fin p → Fin n → ℝ,
        ENNReal.ofReal ((((Matrix.of fun i l => C l i)ᵀ * (Matrix.of fun i l => C l i))⁻¹ j j) ^ m)
        ∂(colLaw n p) := by
    rw [← map_transpose_matLaw n p, lintegral_map hF_meas htr_meas]
    rfl
  rw [heq]
  exact lintegral_diag_inv_pow_le hp hpn j B hB

/-! Part 3: Trace bound, epsilon-net, and Chernoff tail bounds -/

private lemma psd_entry_sq_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (i j : Fin p) :
    A i j ^ 2 ≤ A i i * A j j := by
  have hsym : A j i = A i j := by
    have := congrFun (congrFun hA.isHermitian.eq i) j
    simpa using this
  have hquad : ∀ t : ℝ, 0 ≤ A i i * t ^ 2 + 2 * A i j * t + A j j := by
    intro t
    have h := hA.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    simp only [star_trivial, add_dotProduct, smul_dotProduct, Matrix.mulVec_add,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, Matrix.mulVec_single,
      single_dotProduct, smul_eq_mul, op_smul_eq_mul, mul_one, one_mul, hsym,
      Matrix.col_apply] at h
    linarith
  have hii : 0 ≤ A i i := by simpa using hA.diag_nonneg
  by_cases h0 : A i i = 0
  · rw [h0, zero_mul]
    have hlin : ∀ t : ℝ, 0 ≤ 2 * A i j * t + A j j := fun t => by
      have := hquad t; rw [h0, zero_mul, zero_add] at this; exact this
    have hij0 : A i j = 0 := by
      by_contra hne
      have h := hlin (-(A j j + 1) / (2 * A i j))
      have h2 : 2 * A i j ≠ 0 := mul_ne_zero two_ne_zero hne
      have : 2 * A i j * (-(A j j + 1) / (2 * A i j)) + A j j = -1 := by field_simp; ring
      linarith
    rw [hij0]; norm_num
  · have hii_pos : 0 < A i i := lt_of_le_of_ne hii (Ne.symm h0)
    have h := hquad (-A i j / A i i)
    have hrew : A i i * (-A i j / A i i) ^ 2 + 2 * A i j * (-A i j / A i i) + A j j =
        (A i i * A j j - A i j ^ 2) / A i i := by field_simp; ring
    rw [hrew, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma psd_opNorm_le_trace {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A‖ ≤ ∑ j : Fin p, A j j := by
  have htr_nn : 0 ≤ ∑ j : Fin p, A j j := Finset.sum_nonneg fun j _ => hA.diag_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ htr_nn fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A x‖ ^ 2 ≤
      ((∑ j : Fin p, A j j) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin p,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A x) i‖ ^ 2 ≤
          (∑ j : Fin p, A i j ^ 2) * ‖x‖ ^ 2 := by
      intro i
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A x) i = ∑ j : Fin p, A i j * x j := by
        have := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) A x) i
        simpa [Matrix.mulVec, dotProduct] using this
      rw [hi, Real.norm_eq_abs, sq_abs]
      calc (∑ j : Fin p, A i j * x j) ^ 2
          ≤ (∑ j : Fin p, A i j ^ 2) * (∑ j : Fin p, x j ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
        _ = (∑ j : Fin p, A i j ^ 2) * ‖x‖ ^ 2 := by
            congr 1; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    calc ∑ i : Fin p, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A x) i‖ ^ 2
        ≤ ∑ i : Fin p, (∑ j : Fin p, A i j ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = (∑ i : Fin p, ∑ j : Fin p, A i j ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ (∑ i : Fin p, ∑ j : Fin p, A i i * A j j) * ‖x‖ ^ 2 := by
          gcongr with i _ j _
          exact psd_entry_sq_le hA i j
      _ = (∑ i : Fin p, A i i) ^ 2 * ‖x‖ ^ 2 := by
          congr 1
          rw [sq, Finset.sum_mul_sum]
      _ = ((∑ j : Fin p, A j j) * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A x),
    mul_nonneg htr_nn (norm_nonneg x), hsq]

private lemma exists_eps_net_sphere {p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin p)),
      (∀ v ∈ S, ‖v‖ = 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 → ∃ v ∈ S, ‖u - v‖ ≤ ε) ∧
      (S.card : ℝ) ≤ (1 + 2 / ε) ^ p := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hcard_le : ∀ S : Finset (EuclideanSpace ℝ (Fin p)),
      (∀ v ∈ S, ‖v‖ = 1) →
      (∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → ε < ‖v₁ - v₂‖) →
      (S.card : ℝ) ≤ (1 + 2 / ε) ^ p := by
    intro S hunit hsep
    have hdisj : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin p)))
        (fun v₁ v₂ => Disjoint (Metric.ball v₁ (ε / 2)) (Metric.ball v₂ (ε / 2))) := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
      have htri : ‖v₁ - v₂‖ ≤ ‖v₁ - x‖ + ‖x - v₂‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub v₁ x v₂
      rw [norm_sub_rev v₁ x] at htri
      have hgt := hsep v₁ hv₁ v₂ hv₂ hne
      linarith
    have hsub : (⋃ v ∈ S, Metric.ball v (ε / 2)) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) (1 + ε / 2) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, hxv⟩
      rw [Metric.mem_ball, dist_eq_norm] at hxv ⊢
      have hv1 := hunit v hv
      calc ‖x - 0‖ = ‖(x - v) + v‖ := by simp
        _ ≤ ‖x - v‖ + ‖v‖ := norm_add_le _ _
        _ < ε / 2 + 1 := by linarith
        _ = 1 + ε / 2 := by ring
    have hmeas_sum : ∑ v ∈ S, volume (Metric.ball v (ε / 2)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) (1 + ε / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) :=
      Metric.measure_ball_pos volume 0 one_pos
    have hball_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
    have hlhs : ∑ v ∈ S, volume (Metric.ball v (ε / 2)) =
        (S.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ p) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) := by
      have : ∀ v ∈ S, volume (Metric.ball v (ε / 2)) =
          ENNReal.ofReal ((ε / 2) ^ p) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) := by
        intro v _
        rw [Measure.addHaar_ball_of_pos volume v (by positivity), hfr]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hrhs : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) (1 + ε / 2)) =
        ENNReal.ofReal ((1 + ε / 2) ^ p) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume 0 (by positivity), hfr]
    rw [hlhs, hrhs] at hmeas_sum
    have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ p) ≤
        ENNReal.ofReal ((1 + ε / 2) ^ p) := by
      have hmul :
          (S.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ p) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1))⁻¹ ≤
          ENNReal.ofReal ((1 + ε / 2) ^ p) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) *
              (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1))⁻¹ := by
        gcongr
      rw [mul_assoc ((S.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 2) ^ p)),
        mul_assoc (ENNReal.ofReal ((1 + ε / 2) ^ p)),
        ENNReal.mul_inv_cancel hball_pos.ne' hball_ne_top,
        mul_one, mul_one] at hmul
      exact hmul
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hdiv : (1 + ε / 2) ^ p / (ε / 2) ^ p = (1 + 2 / ε) ^ p := by
      rw [← div_pow]
      congr 1
      field_simp
      ring
    rw [← hdiv, le_div_iff₀ (by positivity)]
    exact hreal
  classical
  let P : ℕ → Prop := fun m => ∃ S : Finset (EuclideanSpace ℝ (Fin p)),
    S.card = m ∧ (∀ v ∈ S, ‖v‖ = 1) ∧ (∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → ε < ‖v₁ - v₂‖)
  let N : ℕ := Nat.floor ((1 + 2 / ε) ^ p)
  have hP_le : ∀ m, P m → m ≤ N := by
    rintro m ⟨S, rfl, hunit, hsep⟩
    exact Nat.le_floor (hcard_le S hunit hsep)
  let k := Nat.findGreatest P N
  have hk_spec : P k := Nat.findGreatest_spec (m := 0) (Nat.zero_le N) ⟨∅, by simp, by simp, by simp⟩
  rcases hk_spec with ⟨S, hScard, hunit, hsep⟩
  refine ⟨S, hunit, ?_, hcard_le S hunit hsep⟩
  intro u hu
  by_contra hno
  push Not at hno
  have hu_not_mem : u ∉ S := fun huS => by
    have := hno u huS
    simp at this
    linarith
  have hP_succ : P (k + 1) := by
    refine ⟨insert u S, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_not_mem, hScard]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact hu
      · exact hunit v hvS
    · intro v₁ hv₁ v₂ hv₂ hne
      rcases Finset.mem_insert.mp hv₁ with rfl | hv₁S <;>
      rcases Finset.mem_insert.mp hv₂ with rfl | hv₂S
      · exact absurd rfl hne
      · exact hno v₂ hv₂S
      · rw [norm_sub_rev]; exact hno v₁ hv₁S
      · exact hsep v₁ hv₁S v₂ hv₂S hne
  have hleN : k + 1 ≤ N := hP_le (k + 1) hP_succ
  have hle_k : k + 1 ≤ k := Nat.le_findGreatest hleN hP_succ
  omega

private lemma map_dot_unit_normal {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1) :
    (normal p).map (fun r : Fin p → ℝ => ∑ j : Fin p, r j * v j) = gaussianReal 0 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := innerSL ℝ v
  have hL_apply : ∀ r : Fin p → ℝ, L (WithLp.toLp 2 r) = ∑ j : Fin p, r j * v j := by
    intro r
    change ⟪v, WithLp.toLp 2 r⟫ = ∑ j : Fin p, r j * v j
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).measurable
  have hcomp : (fun r : Fin p → ℝ => ∑ j : Fin p, r j * v j) = L ∘ WithLp.toLp 2 := by
    ext r; exact (hL_apply r).symm
  rw [hcomp, ← Measure.map_map L.continuous.measurable htoLp_meas, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian L,
    variance_dual_stdGaussian L]
  have hLnorm : ‖L‖ = 1 := by
    rw [show ‖L‖ = ‖v‖ from innerSL_apply_norm (𝕜 := ℝ) v, hv]
  simp [hLnorm]

private lemma map_mulVec_unit_matLaw {n p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (hv : ‖v‖ = 1) :
    (matLaw n p).map (fun M : Fin n → Fin p → ℝ => Matrix.of M *ᵥ v.ofLp) = normal n := by
  have hmeas : Measurable (fun M : Fin n → Fin p → ℝ => Matrix.of M *ᵥ v.ofLp) := by
    refine measurable_pi_lambda _ fun i => ?_
    change Measurable (fun M : Fin n → Fin p → ℝ => ∑ j : Fin p, M i j * v j)
    fun_prop
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let f : (Fin p → ℝ) → ℝ := fun r => ∑ j : Fin p, r j * v j
  have hf_meas : Measurable f := by fun_prop
  have hpre : (fun M : Fin n → Fin p → ℝ => Matrix.of M *ᵥ v.ofLp) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n => f ⁻¹' s i) := by
    ext M
    simp [Matrix.mulVec, dotProduct, f]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_dot_unit_normal v hv, Measure.map_apply hf_meas (hs i)]

private lemma opNorm_inv_le_of_lower_bound {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) {α : ℝ} (hα : 0 < α)
    (hlb : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 → α ≤ ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖) :
    (Mᵀ * M).PosDef ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (Mᵀ * M)⁻¹‖ ≤ 1 / α ^ 2 := by
  have hquad : ∀ x : EuclideanSpace ℝ (Fin p), α ^ 2 * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
    intro x
    have heq : ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ ^ 2 = x.ofLp ⬝ᵥ (Mᵀ * M) *ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      have : ∑ i : Fin n, ‖(WithLp.toLp 2 (M *ᵥ x.ofLp)) i‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
        simp [dotProduct, sq]
      rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [← heq]
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ (Fin p) := ‖x‖⁻¹ • x
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hxn.ne']
      have hlu := hlb u hu1
      have hscale : WithLp.toLp 2 (M *ᵥ u.ofLp) = ‖x‖⁻¹ • WithLp.toLp 2 (M *ᵥ x.ofLp) := by
        ext i; simp [u, Matrix.mulVec_smul]
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn)] at hlu
      have hmul : α * ‖x‖ ≤ ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ := by
        have h1 := (mul_le_mul_iff_right₀ hxn).mpr hlu
        rw [mul_inv_cancel_left₀ hxn.ne'] at h1
        linarith
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ - α * ‖x‖),
        mul_nonneg hα.le hxn.le, norm_nonneg (WithLp.toLp 2 (M *ᵥ x.ofLp))]
  have hpd : (Mᵀ * M).PosDef := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
    refine hpsd.posDef_iff_isUnit.mpr ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hq := hquad (WithLp.toLp 2 v)
    rw [show (WithLp.toLp 2 v).ofLp = v from rfl, hMv, dotProduct_zero] at hq
    have hvn : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h => hv0 (by simpa using congrArg WithLp.ofLp h)
    nlinarith [sq_pos_of_pos hα, sq_pos_of_pos hvn]
  refine ⟨hpd, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  set x := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (Mᵀ * M)⁻¹ y
  have hdet : IsUnit (Mᵀ * M).det := hpd.det_pos.ne'.isUnit
  have hWx : (Mᵀ * M) *ᵥ x.ofLp = y.ofLp := by
    have hx : x.ofLp = (Mᵀ * M)⁻¹ *ᵥ y.ofLp := Matrix.ofLp_toEuclideanCLM _ y
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hq := hquad x
  rw [hWx] at hq
  have hcs : x.ofLp ⬝ᵥ y.ofLp ≤ ‖x‖ * ‖y‖ := by
    have h := real_inner_le_norm x y
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  have hle : α ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := hq.trans hcs
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; positivity
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have h1 : α ^ 2 * ‖x‖ ≤ ‖y‖ := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hα)]
    linarith

private lemma opNorm_le_two_mul_net {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin p)))
    (hnet : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 → ∃ v ∈ S, ‖u - v‖ ≤ 1 / 2)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ v ∈ S, ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ R) :
    ∀ u : EuclideanSpace ℝ (Fin p), ‖WithLp.toLp 2 (M *ᵥ u.ofLp)‖ ≤ (2 * R) * ‖u‖ := by
  let f : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hf : ∀ x : EuclideanSpace ℝ (Fin p), f x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by
    intro x
    ext i
    simp [f, Matrix.toLin'_apply]
  have hfnorm : ‖f‖ ≤ 2 * R := by
    have hstep : ‖f‖ ≤ R + (1 / 2) * ‖f‖ := by
      refine ContinuousLinearMap.opNorm_le_bound f (by positivity) fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : EuclideanSpace ℝ (Fin p) := ‖x‖⁻¹ • x
        have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, hxn.ne']
        obtain ⟨v, hvS, huv⟩ := hnet u hu1
        have hfu : ‖f u‖ ≤ R + (1 / 2) * ‖f‖ := by
          calc ‖f u‖ = ‖f v + f (u - v)‖ := by rw [← map_add, add_sub_cancel]
            _ ≤ ‖f v‖ + ‖f (u - v)‖ := norm_add_le _ _
            _ ≤ R + ‖f‖ * ‖u - v‖ := add_le_add (by rw [hf]; exact hbound v hvS) (f.le_opNorm _)
            _ ≤ R + ‖f‖ * (1 / 2) := by gcongr
            _ = R + (1 / 2) * ‖f‖ := by ring
        have hfx : f x = ‖x‖ • f u := by
          rw [← map_smul]; congr 1; simp [u, smul_smul, hxn.ne']
        rw [hfx, norm_smul, Real.norm_eq_abs, abs_of_pos hxn]
        nlinarith
    linarith
  intro u
  rw [← hf]
  exact (f.le_opNorm u).trans (mul_le_mul_of_nonneg_right hfnorm (norm_nonneg u))

private lemma prob_sum_sq_gt_le (n : ℕ) :
    normal n { z : Fin n → ℝ | 16 * (n : ℝ) < ∑ i : Fin n, z i ^ 2 } ≤
      ENNReal.ofReal ((Real.sqrt 2 * Real.exp (-4)) ^ n) := by
  let S : Set (Fin n → ℝ) := { z | 16 * (n : ℝ) < ∑ i : Fin n, z i ^ 2 }
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, z i ^ 2))
  have h1 : ENNReal.ofReal (Real.exp (4 * (n : ℝ))) * normal n S ≤ ∫⁻ z, f z ∂(normal n) := by
    calc ENNReal.ofReal (Real.exp (4 * (n : ℝ))) * normal n S
        = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (4 * (n : ℝ))) ∂(normal n) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in S, f z ∂(normal n) := by
          refine setLIntegral_mono' hS_meas fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hz' : 16 * (n : ℝ) < ∑ i : Fin n, z i ^ 2 := hz
          linarith
      _ ≤ ∫⁻ z, f z ∂(normal n) := setLIntegral_le_lintegral S f
  have h2 : ∫⁻ z, f z ∂(normal n) = ENNReal.ofReal ((Real.sqrt 2) ^ n) := by
    have h := lintegral_exp_neg_mul_sum_sq n (-(1 / 4 : ℝ)) (by norm_num)
    have hrew : (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (-(-(1 / 4 : ℝ)) * ∑ i : Fin n, z i ^ 2))) = f := by
      ext z; simp [f]
    rw [hrew] at h
    rw [h]
    congr 1
    have h12 : (1 : ℝ) + 2 * -(1 / 4 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div, neg_neg,
      show (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [h2] at h1
  have hpos : (0 : ℝ) < Real.exp (4 * (n : ℝ)) := Real.exp_pos _
  have hne0 : ENNReal.ofReal (Real.exp (4 * (n : ℝ))) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hnetop : ENNReal.ofReal (Real.exp (4 * (n : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc normal n S
      = (ENNReal.ofReal (Real.exp (4 * (n : ℝ))))⁻¹ *
          (ENNReal.ofReal (Real.exp (4 * (n : ℝ))) * normal n S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (4 * (n : ℝ))))⁻¹ * ENNReal.ofReal ((Real.sqrt 2) ^ n) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt 2 * Real.exp (-4)) ^ n) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
        ring_nf

private lemma prob_sum_sq_lt_le (n : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    normal n { z : Fin n → ℝ | ∑ i : Fin n, z i ^ 2 < β * (n : ℝ) } ≤
      ENNReal.ofReal ((2 * Real.sqrt β) ^ n) := by
  let t : ℝ := (1 - β) / (2 * β)
  have ht : 0 < t := by positivity
  let S : Set (Fin n → ℝ) := { z | ∑ i : Fin n, z i ^ 2 < β * (n : ℝ) }
  have hS_meas : MeasurableSet S :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let f : (Fin n → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-t * ∑ i : Fin n, z i ^ 2))
  have h1 : ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) * normal n S ≤ ∫⁻ z, f z ∂(normal n) := by
    calc ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) * normal n S
        = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) ∂(normal n) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in S, f z ∂(normal n) := by
          refine setLIntegral_mono' hS_meas fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hz' : ∑ i : Fin n, z i ^ 2 < β * (n : ℝ) := hz
          nlinarith
      _ ≤ ∫⁻ z, f z ∂(normal n) := setLIntegral_le_lintegral S f
  have h2 : ∫⁻ z, f z ∂(normal n) = ENNReal.ofReal ((Real.sqrt β) ^ n) := by
    have h := lintegral_exp_neg_mul_sum_sq n t (by linarith)
    rw [h]
    congr 1
    have h12t : 1 + 2 * t = β⁻¹ := by
      dsimp only [t]
      field_simp
      ring
    rw [h12t, Real.inv_rpow hβ0.le, ← Real.rpow_neg hβ0.le, neg_div, neg_neg,
      show (n : ℝ) / 2 = (1 / 2 : ℝ) * (n : ℝ) by ring, Real.rpow_mul hβ0.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [h2] at h1
  have hpos : (0 : ℝ) < Real.exp (-t * (β * (n : ℝ))) := Real.exp_pos _
  have hne0 : ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hnetop : ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc normal n S
      = (ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))))⁻¹ *
          (ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))) * normal n S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (-t * (β * (n : ℝ)))))⁻¹ * ENNReal.ofReal ((Real.sqrt β) ^ n) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 * Real.sqrt β) ^ n) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_neg, show -(-t * (β * (n : ℝ))) = (n : ℝ) * ((1 - β) / 2) by
          dsimp only [t]; field_simp, Real.exp_nat_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have hexp_le : Real.exp ((1 - β) / 2) ≤ 2 := by
          have h12 : Real.exp ((1 - β) / 2) ≤ Real.exp (1 / 2) :=
            Real.exp_le_exp.mpr (by linarith)
          have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg β)

private lemma exists_bad_event {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (hpcn : (p : ℝ) ≤ c * (n : ℝ)) :
    let β : ℝ := (192 : ℝ) ^ (-(2 : ℝ) / (1 - c))
    ∃ B : Set (Fin n → Fin p → ℝ), MeasurableSet B ∧
      matLaw n p B ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) ∧
      ∀ M : Fin n → Fin p → ℝ, M ∉ B →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
          ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ ≤
          4 / (β * (n : ℝ)) := by
  intro β
  have h1mc : 0 < 1 - c := by linarith
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ1 : β < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      rw [div_neg_iff]; right; exact ⟨by norm_num, h1mc⟩)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp hpn)
  -- Net 1: 1/2-net for upper bound on operator norm of M
  obtain ⟨S₁, hS₁_unit, hS₁_net, hS₁_card⟩ := exists_eps_net_sphere hp (ε := 1 / 2) (by norm_num)
  let B₁ : Set (Fin n → Fin p → ℝ) :=
    ⋃ v ∈ S₁, { M : Fin n → Fin p → ℝ |
      16 * (n : ℝ) < ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 }
  have hB₁_meas : MeasurableSet B₁ := by
    refine MeasurableSet.biUnion S₁.countable_toSet fun v _ => ?_
    refine (isOpen_lt continuous_const ?_).measurableSet
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.pow ?_ 2
    change Continuous (fun M : Fin n → Fin p → ℝ => ∑ j : Fin p, M i j * v j)
    fun_prop
  have hB₁_prob : matLaw n p B₁ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    calc matLaw n p B₁
        ≤ ∑ v ∈ S₁, matLaw n p { M : Fin n → Fin p → ℝ |
            16 * (n : ℝ) < ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 } :=
          measure_biUnion_finset_le S₁ _
      _ ≤ ∑ _ ∈ S₁, ENNReal.ofReal ((Real.sqrt 2 * Real.exp (-4)) ^ n) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hmeas_mv : Measurable (fun M : Fin n → Fin p → ℝ =>
              Matrix.of M *ᵥ v.ofLp) := by
            refine measurable_pi_lambda _ fun i => ?_
            change Measurable (fun M : Fin n → Fin p → ℝ => ∑ j : Fin p, M i j * v j)
            fun_prop
          have hopen : MeasurableSet { z : Fin n → ℝ | 16 * (n : ℝ) < ∑ i : Fin n, z i ^ 2 } :=
            (isOpen_lt continuous_const (by fun_prop)).measurableSet
          have hpre : { M : Fin n → Fin p → ℝ |
              16 * (n : ℝ) < ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 } =
              (fun M : Fin n → Fin p → ℝ => Matrix.of M *ᵥ v.ofLp) ⁻¹'
                { z : Fin n → ℝ | 16 * (n : ℝ) < ∑ i : Fin n, z i ^ 2 } := rfl
          rw [hpre, ← Measure.map_apply hmeas_mv hopen, map_mulVec_unit_matLaw v (hS₁_unit v hv)]
          exact prob_sum_sq_gt_le n
      _ = (S₁.card : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt 2 * Real.exp (-4)) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard5 : (S₁.card : ℝ) ≤ (5 : ℝ) ^ n := by
            have h5 : 1 + 2 / (1 / 2 : ℝ) = 5 := by norm_num
            rw [h5] at hS₁_card
            exact hS₁_card.trans (pow_le_pow_right₀ (by norm_num) hpn)
          calc (S₁.card : ℝ) * (Real.sqrt 2 * Real.exp (-4)) ^ n
              ≤ (5 : ℝ) ^ n * (Real.sqrt 2 * Real.exp (-4)) ^ n :=
                mul_le_mul_of_nonneg_right hcard5 (by positivity)
            _ = (5 * Real.sqrt 2 * Real.exp (-4)) ^ n := by rw [← mul_pow]; ring_nf
            _ ≤ (1 / 2 : ℝ) ^ n := by
                refine pow_le_pow_left₀ (by positivity) ?_ n
                have hsq2 : Real.sqrt 2 < 2 := by
                  rw [Real.sqrt_lt' (by norm_num)]; norm_num
                have he4 : (20 : ℝ) < Real.exp 4 := by
                  have hgt : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                  have h4 : (2.5 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
                    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
                  rw [← Real.exp_nat_mul] at h4
                  norm_num at h4
                  linarith
                rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]
                nlinarith
  -- Net 2: ε-net for lower bound on smallest singular value
  let ε : ℝ := Real.sqrt β / 16
  have hε : 0 < ε := by positivity
  obtain ⟨S₂, hS₂_unit, hS₂_net, hS₂_card⟩ := exists_eps_net_sphere hp hε
  let B₂ : Set (Fin n → Fin p → ℝ) :=
    ⋃ v ∈ S₂, { M : Fin n → Fin p → ℝ |
      ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 < β * (n : ℝ) }
  have hB₂_meas : MeasurableSet B₂ := by
    refine MeasurableSet.biUnion S₂.countable_toSet fun v _ => ?_
    refine (isOpen_lt ?_ continuous_const).measurableSet
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.pow ?_ 2
    change Continuous (fun M : Fin n → Fin p → ℝ => ∑ j : Fin p, M i j * v j)
    fun_prop
  have hB₂_prob : matLaw n p B₂ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    calc matLaw n p B₂
        ≤ ∑ v ∈ S₂, matLaw n p { M : Fin n → Fin p → ℝ |
            ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 < β * (n : ℝ) } :=
          measure_biUnion_finset_le S₂ _
      _ ≤ ∑ _ ∈ S₂, ENNReal.ofReal ((2 * Real.sqrt β) ^ n) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hmeas_mv : Measurable (fun M : Fin n → Fin p → ℝ =>
              Matrix.of M *ᵥ v.ofLp) := by
            refine measurable_pi_lambda _ fun i => ?_
            change Measurable (fun M : Fin n → Fin p → ℝ => ∑ j : Fin p, M i j * v j)
            fun_prop
          have hopen : MeasurableSet { z : Fin n → ℝ | ∑ i : Fin n, z i ^ 2 < β * (n : ℝ) } :=
            (isOpen_lt (by fun_prop) continuous_const).measurableSet
          have hpre : { M : Fin n → Fin p → ℝ |
              ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 < β * (n : ℝ) } =
              (fun M : Fin n → Fin p → ℝ => Matrix.of M *ᵥ v.ofLp) ⁻¹'
                { z : Fin n → ℝ | ∑ i : Fin n, z i ^ 2 < β * (n : ℝ) } := rfl
          rw [hpre, ← Measure.map_apply hmeas_mv hopen, map_mulVec_unit_matLaw v (hS₂_unit v hv)]
          exact prob_sum_sq_lt_le n hβ0 hβ1
      _ = (S₂.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.sqrt β) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
          have hsqrtβ_lt1 : Real.sqrt β < 1 := by
            rw [Real.sqrt_lt' one_pos]; linarith
          have hbase_le : 1 + 2 / ε ≤ 48 / Real.sqrt β := by
            dsimp only [ε]
            have h1 : 1 + 2 / (Real.sqrt β / 16) = (Real.sqrt β + 32) / Real.sqrt β := by
              field_simp; ring
            rw [h1]
            exact div_le_div_of_nonneg_right (by linarith) hsqrtβ_pos.le
          have hbase_ge1 : (1 : ℝ) ≤ 48 / Real.sqrt β := by
            rw [one_le_div hsqrtβ_pos]; linarith
          have hcard_le : (S₂.card : ℝ) ≤ ((48 / Real.sqrt β) ^ c) ^ n := by
            calc (S₂.card : ℝ)
                ≤ (1 + 2 / ε) ^ p := hS₂_card
              _ ≤ (48 / Real.sqrt β) ^ p := pow_le_pow_left₀ (by positivity) hbase_le p
              _ = (48 / Real.sqrt β) ^ (p : ℝ) := (Real.rpow_natCast _ p).symm
              _ ≤ (48 / Real.sqrt β) ^ (c * (n : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hbase_ge1 hpcn
              _ = ((48 / Real.sqrt β) ^ c) ^ (n : ℝ) := by
                  rw [Real.rpow_mul (by positivity)]
              _ = ((48 / Real.sqrt β) ^ c) ^ n := Real.rpow_natCast _ n
          calc (S₂.card : ℝ) * (2 * Real.sqrt β) ^ n
              ≤ ((48 / Real.sqrt β) ^ c) ^ n * (2 * Real.sqrt β) ^ n :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = ((48 / Real.sqrt β) ^ c * (2 * Real.sqrt β)) ^ n := (mul_pow _ _ n).symm
            _ ≤ (1 / 2 : ℝ) ^ n := by
                refine pow_le_pow_left₀ (by positivity) ?_ n
                have h48c : (48 : ℝ) ^ c ≤ 48 := by
                  calc (48 : ℝ) ^ c ≤ (48 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
                    _ = 48 := Real.rpow_one 48
                have hpow_beta : (Real.sqrt β) ^ (1 - c) = 1 / 192 := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ0.le]
                  dsimp only [β]
                  rw [← Real.rpow_mul (by norm_num)]
                  have hexp : -(2 : ℝ) / (1 - c) * (1 / 2 * (1 - c)) = -1 := by
                    field_simp
                  rw [hexp, Real.rpow_neg_one, one_div]
                have hsplit : (48 / Real.sqrt β) ^ c * (2 * Real.sqrt β) =
                    (48 : ℝ) ^ c * 2 * (Real.sqrt β) ^ (1 - c) := by
                  rw [Real.div_rpow (by norm_num) hsqrtβ_pos.le, div_eq_mul_inv,
                    ← Real.rpow_neg hsqrtβ_pos.le]
                  calc (48 : ℝ) ^ c * (Real.sqrt β) ^ (-c) * (2 * Real.sqrt β)
                      = (48 : ℝ) ^ c * 2 * ((Real.sqrt β) ^ (1 : ℝ) * (Real.sqrt β) ^ (-c)) := by
                        rw [Real.rpow_one]; ring
                    _ = (48 : ℝ) ^ c * 2 * (Real.sqrt β) ^ (1 - c) := by
                        rw [← Real.rpow_add hsqrtβ_pos, sub_eq_add_neg]
                rw [hsplit, hpow_beta]
                nlinarith
  refine ⟨B₁ ∪ B₂, hB₁_meas.union hB₂_meas, ?_, ?_⟩
  · calc matLaw n p (B₁ ∪ B₂)
        ≤ matLaw n p B₁ + matLaw n p B₂ := measure_union_le B₁ B₂
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          add_le_add hB₁_prob hB₂_prob
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  · intro M hM
    have hM1 : M ∉ B₁ := fun h => hM (Or.inl h)
    have hM2 : M ∉ B₂ := fun h => hM (Or.inr h)
    have hop_bound : ∀ u : EuclideanSpace ℝ (Fin p),
        ‖WithLp.toLp 2 (Matrix.of M *ᵥ u.ofLp)‖ ≤ (8 * Real.sqrt n) * ‖u‖ := by
      have hnet1 : ∀ v ∈ S₁, ‖WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)‖ ≤ 4 * Real.sqrt n := by
        intro v hv
        have hnot : ¬ (16 * (n : ℝ) < ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2) :=
          fun h => hM1 (Set.mem_biUnion hv h)
        push Not at hnot
        have hsq : ‖WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)‖ ^ 2 ≤ (4 * Real.sqrt n) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          change ∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 ≤ 4 ^ 2 * (n : ℝ)
          linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)),
          Real.sqrt_nonneg (n : ℝ)]
      have h := opNorm_le_two_mul_net (Matrix.of M) S₁ hS₁_net (by positivity) hnet1
      simpa [show 2 * (4 * Real.sqrt n) = 8 * Real.sqrt n by ring] using h
    have hlb : ∀ u : EuclideanSpace ℝ (Fin p), ‖u‖ = 1 →
        (Real.sqrt β / 2) * Real.sqrt n ≤ ‖WithLp.toLp 2 (Matrix.of M *ᵥ u.ofLp)‖ := by
      intro u hu
      obtain ⟨v, hvS, huv⟩ := hS₂_net u hu
      have hnot : ¬ (∑ i : Fin n, (Matrix.of M *ᵥ v.ofLp) i ^ 2 < β * (n : ℝ)) :=
        fun h => hM2 (Set.mem_biUnion hvS h)
      push Not at hnot
      have hMv_ge : Real.sqrt β * Real.sqrt n ≤ ‖WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)‖ := by
        have hsq : (Real.sqrt β * Real.sqrt n) ^ 2 ≤
            ‖WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt (Nat.cast_nonneg n)]
          simpa [Real.norm_eq_abs, sq_abs] using hnot
        nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)),
          mul_nonneg (Real.sqrt_nonneg β) (Real.sqrt_nonneg n)]
      have hdiff : WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp) =
          WithLp.toLp 2 (Matrix.of M *ᵥ u.ofLp) -
          WithLp.toLp 2 (Matrix.of M *ᵥ (u - v).ofLp) := by
        ext i; simp [Matrix.mulVec_sub]
      have htri : ‖WithLp.toLp 2 (Matrix.of M *ᵥ v.ofLp)‖ ≤
          ‖WithLp.toLp 2 (Matrix.of M *ᵥ u.ofLp)‖ +
          ‖WithLp.toLp 2 (Matrix.of M *ᵥ (u - v).ofLp)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      have herr : ‖WithLp.toLp 2 (Matrix.of M *ᵥ (u - v).ofLp)‖ ≤
          (Real.sqrt β / 2) * Real.sqrt n := by
        calc ‖WithLp.toLp 2 (Matrix.of M *ᵥ (u - v).ofLp)‖
            ≤ (8 * Real.sqrt n) * ‖u - v‖ := hop_bound (u - v)
          _ ≤ (8 * Real.sqrt n) * ε := mul_le_mul_of_nonneg_left huv (by positivity)
          _ = (Real.sqrt β / 2) * Real.sqrt n := by dsimp only [ε]; ring
      linarith
    have hα : 0 < (Real.sqrt β / 2) * Real.sqrt n := by positivity
    have hres := (opNorm_inv_le_of_lower_bound (Matrix.of M) hα hlb).2
    have hsq_eq : 1 / ((Real.sqrt β / 2) * Real.sqrt n) ^ 2 = 4 / (β * (n : ℝ)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp
      ring
    rwa [hsq_eq] at hres

private lemma two_mul_n_mul_half_rpow_le (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 2)) ≤ (16 / (Real.log 2) ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x : ℝ := (Real.log 2 / 2) * (n : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpow_eq : (2 : ℝ) ^ (-((n : ℝ) / 2)) = (Real.exp x)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1
    dsimp only [x]
    ring
  rw [hpow_eq, le_div_iff₀ hn_pos]
  have hx2_pos : 0 < x ^ 2 / 2 := by positivity
  have hinv_le : (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ hx2_pos hexp_ge
  calc 2 * (n : ℝ) * (Real.exp x)⁻¹ * (n : ℝ)
      ≤ 2 * (n : ℝ) * (x ^ 2 / 2)⁻¹ * (n : ℝ) := by gcongr
    _ = 16 / (Real.log 2) ^ 2 := by
        dsimp only [x]
        field_simp
        ring

private lemma upper_bound_matLaw {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let β : ℝ := (192 : ℝ) ^ (-(2 : ℝ) / (1 - c))
    let C : ℝ := max (4 / β + 16 / (Real.log 2) ^ 2) ((4 / (1 - c)) ^ 2) + 1
    0 < C ∧ ∀ (n p : ℕ), 1 ≤ p → p + 1 < n → (p : ℝ) ≤ c * (n : ℝ) →
      ∫⁻ M : Fin n → Fin p → ℝ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
          ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ
        ∂(matLaw n p) ≤ ENNReal.ofReal (C / (n : ℝ)) := by
  intro β C
  have h1mc : 0 < 1 - c := by linarith
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hC_pos : 0 < C := by
    have : 0 ≤ max (4 / β + 16 / (Real.log 2) ^ 2) ((4 / (1 - c)) ^ 2) :=
      le_max_of_le_right (sq_nonneg _)
    linarith
  refine ⟨hC_pos, fun n p hp hpn hpcn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htr_pt : ∀ M : Fin n → Fin p → ℝ,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
        ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ ≤
      ∑ j : Fin p, ENNReal.ofReal
        ((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) := by
    intro M
    set W : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of Mᵀ * Matrix.of M
    by_cases hpd : W.PosDef
    · have hle := psd_opNorm_le_trace hpd.inv.posSemidef
      rw [← ofReal_norm]
      calc ENNReal.ofReal ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) W⁻¹‖
          ≤ ENNReal.ofReal (∑ j : Fin p, W⁻¹ j j) := ENNReal.ofReal_le_ofReal hle
        _ = ∑ j : Fin p, ENNReal.ofReal (W⁻¹ j j) :=
            ENNReal.ofReal_sum_of_nonneg fun j _ => hpd.inv.posSemidef.diag_nonneg
    · have hdet0 : W.det = 0 := by
        by_contra hd
        apply hpd
        have hpsd := Matrix.posSemidef_conjTranspose_mul_self (Matrix.of M)
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
        exact hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
      have hinv0 : W⁻¹ = 0 := by simp [Matrix.inv_def, hdet0]
      simp only [hinv0, map_zero, Matrix.zero_apply, ENNReal.ofReal_zero, Finset.sum_const_zero]
      rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  by_cases hsmall : (1 - c) * (n : ℝ) < 4
  · -- Small n: use trace bound + first inverse moment directly
    have hk3 : 3 ≤ n - p + 1 := by omega
    have h1 : ∀ j : Fin p,
        ∫⁻ M : Fin n → Fin p → ℝ,
          ENNReal.ofReal ((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j)
          ∂(matLaw n p) ≤ 1 := by
      intro j
      have hdiag := lintegral_diag_inv_pow_matLaw_le (m := 1) hp hpn j
        (ENNReal.ofReal (1 / (((n - p + 1 : ℕ) : ℝ) - 2)))
        (by simpa [pow_one] using (lintegral_inv_sum_sq (n - p + 1) hk3).le)
      simp only [pow_one] at hdiag
      refine hdiag.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk_ge3 : (3 : ℝ) ≤ (n - p + 1 : ℕ) := by exact_mod_cast hk3
      rw [div_le_one (by linarith)]
      linarith
    calc ∫⁻ M : Fin n → Fin p → ℝ,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
            ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ
          ∂(matLaw n p)
        ≤ ∫⁻ M : Fin n → Fin p → ℝ,
            ∑ j : Fin p, ENNReal.ofReal
              ((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j)
            ∂(matLaw n p) := lintegral_mono htr_pt
      _ = ∑ j : Fin p, ∫⁻ M : Fin n → Fin p → ℝ,
            ENNReal.ofReal
              ((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j)
            ∂(matLaw n p) := by
          rw [lintegral_finsetSum _ fun j _ => (measurable_mat_inv_entry_row j).ennreal_ofReal]
      _ ≤ ∑ _ : Fin p, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => h1 j
      _ = (p : ℝ≥0∞) := by simp
      _ ≤ ENNReal.ofReal (C / (n : ℝ)) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hn_pos]
          have hpn_real : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show p ≤ n by omega)
          have hn_lt : (n : ℝ) < 4 / (1 - c) := by
            rw [lt_div_iff₀ h1mc]; linarith
          have hC_ge : (4 / (1 - c)) ^ 2 ≤ C := by
            have : (4 / (1 - c)) ^ 2 ≤ max (4 / β + 16 / (Real.log 2) ^ 2) ((4 / (1 - c)) ^ 2) :=
              le_max_right _ _
            linarith
          nlinarith [sq_nonneg ((n : ℝ) - 4 / (1 - c))]
  · -- Large n: (1 - c) * n ≥ 4, so k = n - p + 1 ≥ 5
    push Not at hsmall
    have hk5 : 5 ≤ n - p + 1 := by
      have hdiff : (4 : ℝ) ≤ (n : ℝ) - (p : ℝ) := by linarith
      have hdiff_nat : 4 ≤ n - p := by
        have : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub (by omega)
        exact_mod_cast (this.symm ▸ hdiff)
      omega
    obtain ⟨B, hB_meas, hB_prob, hB_good⟩ := exists_bad_event hc0 hc1 hp (by omega) hpcn
    let t : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have hpt_split : ∀ M : Fin n → Fin p → ℝ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
          ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ ≤
        ENNReal.ofReal (4 / (β * (n : ℝ))) +
        ∑ j : Fin p,
          (B.indicator (fun _ => ENNReal.ofReal (t / 2)) M +
            ENNReal.ofReal (1 / (2 * t)) *
              ENNReal.ofReal
                (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)) := by
      intro M
      by_cases hM : M ∈ B
      · refine (htr_pt M).trans ?_
        refine le_add_of_nonneg_of_le bot_le ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Set.indicator_of_mem hM, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        set a : ℝ := (Matrix.of Mᵀ * Matrix.of M)⁻¹ j j
        have hsq : 0 ≤ (t - a) ^ 2 := sq_nonneg (t - a)
        have h2t : 0 < 2 * t := by positivity
        have : a ≤ (t ^ 2 + a ^ 2) / (2 * t) := by
          rw [le_div_iff₀ h2t]; nlinarith
        calc a ≤ (t ^ 2 + a ^ 2) / (2 * t) := this
          _ = t / 2 + 1 / (2 * t) * a ^ 2 := by field_simp
      · have hgood := hB_good M hM
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hgood).trans le_self_add
    have hdiag2 : ∀ j : Fin p,
        ∫⁻ M : Fin n → Fin p → ℝ,
          ENNReal.ofReal
            (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)
          ∂(matLaw n p) ≤ ENNReal.ofReal (1 / 2) := by
      intro j
      have h := lintegral_diag_inv_pow_matLaw_le (m := 2) hp hpn j
        (ENNReal.ofReal (1 / (2 * (((n - p + 1 : ℕ) : ℝ) - 4))))
        (lintegral_inv_sum_sq_sq (n - p + 1) hk5)
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hk_ge5 : (5 : ℝ) ≤ (n - p + 1 : ℕ) := by exact_mod_cast hk5
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hterm_j : ∀ j : Fin p,
        ∫⁻ M : Fin n → Fin p → ℝ,
          (B.indicator (fun _ => ENNReal.ofReal (t / 2)) M +
            ENNReal.ofReal (1 / (2 * t)) *
              ENNReal.ofReal
                (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2))
          ∂(matLaw n p) ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by
      intro j
      have hm1 : Measurable (B.indicator (fun _ : Fin n → Fin p → ℝ => ENNReal.ofReal (t / 2))) :=
        measurable_const.indicator hB_meas
      have hm2 : Measurable (fun M : Fin n → Fin p → ℝ =>
          ENNReal.ofReal
            (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)) :=
        ((measurable_mat_inv_entry_row j).pow_const 2).ennreal_ofReal
      rw [lintegral_add_left hm1, lintegral_indicator hB_meas, setLIntegral_const,
        lintegral_const_mul _ hm2]
      calc ENNReal.ofReal (t / 2) * matLaw n p B +
            ENNReal.ofReal (1 / (2 * t)) *
              ∫⁻ M : Fin n → Fin p → ℝ,
                ENNReal.ofReal
                  (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)
                ∂(matLaw n p)
          ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (1 / 2) := by
            gcongr
            exact hdiag2 j
        _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hhalf : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
              rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
            have ht_mul : t * (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
              dsimp only [t]
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
            have ht_inv : t⁻¹ = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
              dsimp only [t]
              rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            have hrhs1 : t / 2 * (2 * (1 / 2 : ℝ) ^ n) = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
              rw [hhalf, show t / 2 * (2 * (2 : ℝ) ^ (-(n : ℝ))) = t * (2 : ℝ) ^ (-(n : ℝ)) by ring, ht_mul]
            have hrhs2 : 1 / (2 * t) * (1 / 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
              rw [← ht_inv]; field_simp; ring
            rw [hrhs1, hrhs2]
            have hpos2 : 0 < (2 : ℝ) ^ (-((n : ℝ) / 2)) := Real.rpow_pos_of_pos (by norm_num) _
            linarith
    have hsum_meas : ∀ j : Fin p, Measurable (fun M : Fin n → Fin p → ℝ =>
        B.indicator (fun _ => ENNReal.ofReal (t / 2)) M +
          ENNReal.ofReal (1 / (2 * t)) *
            ENNReal.ofReal
              (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)) := by
      intro j
      exact (measurable_const.indicator hB_meas).add
        (measurable_const.mul (((measurable_mat_inv_entry_row j).pow_const 2).ennreal_ofReal))
    calc ∫⁻ M : Fin n → Fin p → ℝ,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
            ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ
          ∂(matLaw n p)
        ≤ ∫⁻ M : Fin n → Fin p → ℝ,
            (ENNReal.ofReal (4 / (β * (n : ℝ))) +
              ∑ j : Fin p,
                (B.indicator (fun _ => ENNReal.ofReal (t / 2)) M +
                  ENNReal.ofReal (1 / (2 * t)) *
                    ENNReal.ofReal
                      (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2)))
            ∂(matLaw n p) := lintegral_mono hpt_split
      _ = ENNReal.ofReal (4 / (β * (n : ℝ))) +
            ∑ j : Fin p,
              ∫⁻ M : Fin n → Fin p → ℝ,
                (B.indicator (fun _ => ENNReal.ofReal (t / 2)) M +
                  ENNReal.ofReal (1 / (2 * t)) *
                    ENNReal.ofReal
                      (((Matrix.of Mᵀ * Matrix.of M)⁻¹ j j) ^ 2))
                ∂(matLaw n p) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_finsetSum _ fun j _ => hsum_meas j]
      _ ≤ ENNReal.ofReal (4 / (β * (n : ℝ))) +
            ∑ _ : Fin p, ENNReal.ofReal (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by
          gcongr with j _
          exact hterm_j j
      _ = ENNReal.ofReal (4 / (β * (n : ℝ))) +
            (p : ℝ≥0∞) * ENNReal.ofReal (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (C / (n : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpn_real : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show p ≤ n by omega)
          have hexp_bound := two_mul_n_mul_half_rpow_le n (by omega)
          have hC_ge : 4 / β + 16 / (Real.log 2) ^ 2 ≤ C := by
            have : 4 / β + 16 / (Real.log 2) ^ 2 ≤
                max (4 / β + 16 / (Real.log 2) ^ 2) ((4 / (1 - c)) ^ 2) := le_max_left _ _
            linarith
          have hp_mul : (p : ℝ) * (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) ≤
              (16 / (Real.log 2) ^ 2) / (n : ℝ) := by
            calc (p : ℝ) * (2 * (2 : ℝ) ^ (-((n : ℝ) / 2)))
                ≤ (n : ℝ) * (2 * (2 : ℝ) ^ (-((n : ℝ) / 2))) := by gcongr
              _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / 2)) := by ring
              _ ≤ (16 / (Real.log 2) ^ 2) / (n : ℝ) := hexp_bound
          calc 4 / (β * (n : ℝ)) + (p : ℝ) * (2 * (2 : ℝ) ^ (-((n : ℝ) / 2)))
              ≤ (4 / β) / (n : ℝ) + (16 / (Real.log 2) ^ 2) / (n : ℝ) := by
                rw [div_div]; exact add_le_add le_rfl hp_mul
            _ = (4 / β + 16 / (Real.log 2) ^ 2) / (n : ℝ) := (add_div _ _ _).symm
            _ ≤ C / (n : ℝ) := div_le_div_of_nonneg_right hC_ge hn_pos.le

end OMA.P_mo_86356_c3

open MeasureTheory ProbabilityTheory Matrix OMA.P_mo_86356_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_86356_c3.main := by
  intro c hc1
  by_cases hc0 : c ≤ 0
  · refine ⟨1, one_pos, fun n p hp hpn hpcn => ?_⟩
    exfalso
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcn : c * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hn0
    linarith
  · push Not at hc0
    set β : ℝ := (192 : ℝ) ^ (-(2 : ℝ) / (1 - c))
    set C : ℝ := max (4 / β + 16 / (Real.log 2) ^ 2) ((4 / (1 - c)) ^ 2) + 1
    obtain ⟨hC_pos, hupper_law⟩ := upper_bound_matLaw hc0 hc1
    refine ⟨C, hC_pos, fun n p hp hpn hpcn Ω _ P _ X hI hL => ?_⟩
    have hpn_le : p ≤ n := by omega
    have hpos : ∀ᵐ ω ∂P, ((X ω)ᵀ * X ω).PosDef := by
      filter_upwards [ae_det hpn_le P X hI hL] with ω hω
      have h := Matrix.posSemidef_conjTranspose_mul_self (X ω)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hω.isUnit)
    have hlower : (1 / n : ENNReal) ≤
        ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω)ᵀ * X ω)⁻¹‖ₑ ∂P := by
      have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp hpn_le)
      let a : Fin p := ⟨0, hp⟩
      have hsq : ∀ i, Integrable (fun ω => X ω i a ^ 2) P ∧ ∫ ω, X ω i a ^ 2 ∂P = 1 := by
        intro i
        have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := by
          exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 2
        have hmem' : MemLp (fun ω => X ω i a) 2 P := by
          have := hmem
          rw [← (hL i a).map_eq] at this
          exact this.comp_of_map (hL i a).aemeasurable
        refine ⟨hmem'.integrable_sq, ?_⟩
        have hv := (hL i a).variance_eq
        rw [variance_id_gaussianReal, variance_of_integral_eq_zero (hL i a).aemeasurable
          (by rw [(hL i a).integral_eq, integral_id_gaussianReal])] at hv
        simpa using hv
      have hdiag : ∀ ω, ((X ω)ᵀ * X ω) a a = ∑ i, X ω i a ^ 2 := by
        intro ω; simp [Matrix.mul_apply, pow_two]
      have hint : Integrable (fun ω => (1 / (n : ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a) P := by
        simp only [hdiag]
        exact (integrable_finsetSum _ fun i _ => (hsq i).1).const_mul _
      have hval : ∫ ω, (1 / (n : ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a ∂P = (1 / n : ℝ) := by
        simp only [hdiag]
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hsq i).1]
        simp only [(hsq _).2]
        simp; field_simp
      have hW0 : ∀ ω, 0 ≤ (1 / (n : ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a := by
        intro ω; rw [hdiag]; positivity
      have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (2 * (1 / (n : ℝ))) ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω)ᵀ * X ω)⁻¹‖ₑ +
            ENNReal.ofReal ((1 / (n : ℝ)) ^ 2 * ((X ω)ᵀ * X ω) a a) := by
        filter_upwards [hpos] with ω hω
        rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (hW0 ω)]
        exact ENNReal.ofReal_le_ofReal (by linarith [norm_inv_ge _ hω a (1 / (n : ℝ))])
      have h := lintegral_mono_ae hpt
      rw [lintegral_add_right' _ hint.aemeasurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hW0), hval] at h
      simp only [lintegral_const, measure_univ, mul_one] at h
      rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)] at h
      have h' := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
      have e : (1 / n : ENNReal) = ENNReal.ofReal (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hn]; simp
      rw [e]; exact h'
    have hupper : ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω)ᵀ * X ω)⁻¹‖ₑ ∂P ≤
        ENNReal.ofReal (C / (n : ℝ)) := by
      let X' : Ω → Fin n → Fin p → ℝ := fun ω i j => X ω i j
      have hX_meas : AEMeasurable X' P := by
        refine aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j => ?_
        exact (hL i j).aemeasurable
      have hmapX : P.map X' = matLaw n p := map_X_eq_matLaw P X hI hL
      have heq :
          ∫⁻ ω, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) ((X ω)ᵀ * X ω)⁻¹‖ₑ ∂P =
          ∫⁻ M : Fin n → Fin p → ℝ,
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p)
              ((Matrix.of Mᵀ * Matrix.of M)⁻¹)‖ₑ
            ∂(matLaw n p) := by
        rw [← hmapX, lintegral_map' measurable_opNorm_inv.aemeasurable hX_meas]
        rfl
      rw [heq]
      exact hupper_law n p hp hpn hpcn
    exact ⟨hpos, hlower, hupper⟩
