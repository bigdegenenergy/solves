import OMAStatements.S_mo_306887_c3

/-!
The positivity, inverse norm bound and gamma integrability arguments use
mo-306887-c2. The additional argument integrates the coefficients of a finite
Neumann polynomial and bounds both the polynomial remainder and the discarded
part of the positive orthant.
-/

namespace OMA.P_mo_306887_c3

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_306887_c3 Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable local instance (n : ℕ) : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := borel _
local instance (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩

private lemma diagonal_shift {n : ℕ} (t : ℝ) :
    Matrix.diagonal (fun _ : Fin n => (t : ℂ)) = t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma gamma_pos_ae (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  unfold gammaMeasure
  rw [ae_withDensity_iff (show Measurable (gammaPDF a r) from
    (measurable_gammaPDFReal a r).ennreal_ofReal)]
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  intro h
  exact lt_of_le_of_ne (le_of_not_gt fun hn => h (gammaPDF_of_neg hn)) hx.symm

private lemma gamma_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable id (gammaMeasure a r) := by
  unfold gammaMeasure gammaPDF
  rw [integrable_withDensity_iff (measurable_gammaPDFReal a r).ennreal_ofReal
    (by simp)]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < a by linarith) (show (0 : ℝ) < 1 by norm_num) hr
  simp only [Real.rpow_one, neg_mul] at h
  apply ((integrable_indicator_iff measurableSet_Ioi).2
    (h.const_mul (r ^ a / Real.Gamma a))).congr
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  simp only [id_eq, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [Set.indicator_of_notMem, hn.not_gt, gammaPDFReal, hn.not_ge]
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hp)]
    have he := Real.rpow_add_one hx (a - 1)
    rw [sub_add_cancel] at he
    simp only [gammaPDFReal, if_pos hp.le, he]
    ring

private lemma gamma_mean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ t, t ∂gammaMeasure a r) = a / r := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a r).ennreal_ofReal (by simp) (fun t : ℝ => t)]
  simp_rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  have he : (fun t => gammaPDFReal a r t * t) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun t => (r ^ a / Real.Gamma a) *
        (t ^ ((a + 1) - 1) * Real.exp (-(r * t)))) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff]] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [gammaPDFReal, h.not_ge, h.not_gt]
    · rw [indicator_of_mem (s := Ioi (0 : ℝ)) h]
      simp only [gammaPDFReal, if_pos h.le, add_sub_cancel_right]
      have e := Real.rpow_add_one ht (a - 1)
      rw [sub_add_cancel] at e
      rw [e]
      ring
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioi, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < a + 1 by linarith) hr,
    Real.Gamma_add_one ha.ne', Real.rpow_add (by positivity : 0 < 1 / r), Real.rpow_one,
    Real.div_rpow zero_le_one hr.le, Real.one_rpow]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr a).ne']

private noncomputable abbrev reciprocal {m : ℕ} (x : Option (Fin m) → ℝ) (i : Option (Fin m)) : ℂ :=
  ((x i)⁻¹ : ℝ)

private noncomputable abbrev gram {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) :=
  shiftedGram A Aᴴ (reciprocal x)

private lemma gram_lower {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) (hx : ∀ i, 0 < x i) :
    (x none)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ gram A x := by
  have hd : (Matrix.diagonal (fun j : Fin m => reciprocal x (some j))).PosSemidef := by
    apply PosSemidef.diagonal
    intro j
    have := hx (some j)
    change (0 : ℂ) ≤ (((x (some j))⁻¹ : ℝ) : ℂ)
    positivity
  unfold gram shiftedGram
  rw [show Matrix.diagonal (fun _ : Fin n => reciprocal x none) =
    (x none)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) from diagonal_shift _]
  exact le_add_of_nonneg_left (hd.mul_mul_conjTranspose_same A).nonneg

private lemma gram_pos {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) (hx : ∀ i, 0 < x i) :
    IsStrictlyPositive (gram A x) :=
  (PosDef.one.smul (inv_pos.mpr (hx none))).isStrictlyPositive.of_le (gram_lower A x hx)

private lemma bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) (hx : ∀ i, 0 < x i) :
    ‖response A x‖ ≤ x none := by
  let B := (x none)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hb : IsStrictlyPositive B :=
    (PosDef.one.smul (inv_pos.mpr (hx none))).isStrictlyPositive
  have hpos : 0 ≤ response A x :=
    (Matrix.isStrictlyPositive_iff_posDef.mp (gram_pos A x hx)).inv.posSemidef.nonneg
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (hx none).le hpos).mpr
  have hbi : B⁻¹ = x none • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.inv_eq_left_inv
    simp [B, smul_smul, (hx none).ne']
  rw [Algebra.algebraMap_eq_smul_one, ← hbi]
  change (gram A x)⁻¹ ≤ B⁻¹
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse (gram_lower A x hx) hb

private lemma gram_continuous {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    Continuous (shiftedGram A Aᴴ) := by
  unfold shiftedGram
  apply Continuous.add
  · apply Continuous.matrix_mul
    · apply Continuous.matrix_mul continuous_const
      apply Continuous.matrix_diagonal
      fun_prop
    · exact continuous_const
  · apply Continuous.matrix_diagonal
    fun_prop

private lemma reciprocal_measurable {m : ℕ} :
    Measurable (reciprocal : (Option (Fin m) → ℝ) → Option (Fin m) → ℂ) := by
  unfold reciprocal
  fun_prop

private lemma response_measurable {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    Measurable (response A) := by
  unfold response
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  have h := gram_continuous A
  exact (h.matrix_det.measurable.inv.smul h.matrix_adjugate.measurable).comp reciprocal_measurable

private lemma norm_one_matrix_le (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

private lemma gram_norm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) {lo : ℝ} (hlo : 0 < lo) (hx : ∀ i, lo ≤ x i) :
    ‖gram A x‖ ≤ (‖A‖ ^ 2 + 1) / lo := by
  have hv (i : Option (Fin m)) : ‖reciprocal x i‖ ≤ lo⁻¹ := by
    change ‖(((x i)⁻¹ : ℝ) : ℂ)‖ ≤ lo⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hlo.trans_le (hx i)))]
    exact inv_anti₀ hlo (hx i)
  let D := Matrix.diagonal (fun j : Fin m => reciprocal x (some j))
  have hd : ‖D‖ ≤ lo⁻¹ := by
    rw [show D = Matrix.diagonal (fun j : Fin m => reciprocal x (some j)) from rfl,
      Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlo.le)).2 (fun j => hv (some j))
  have hB : ‖Matrix.diagonal (fun _ : Fin n => reciprocal x none)‖ ≤ lo⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlo.le)).2 (fun _ => hv none)
  unfold gram shiftedGram
  calc
    ‖A * D * Aᴴ + Matrix.diagonal (fun _ : Fin n => reciprocal x none)‖
      ≤ ‖A * D * Aᴴ‖ + ‖Matrix.diagonal (fun _ : Fin n => reciprocal x none)‖ := norm_add_le _ _
    _ ≤ (‖A‖ * lo⁻¹) * ‖A‖ + lo⁻¹ := by
      calc
        _ ≤ (‖A‖ * ‖D‖) * ‖Aᴴ‖ + ‖Matrix.diagonal (fun _ : Fin n => reciprocal x none)‖ := by
          apply add_le_add_left
          exact (Matrix.l2_opNorm_mul (A * D) Aᴴ).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A D) (norm_nonneg _))
        _ ≤ (‖A‖ * lo⁻¹) * ‖A‖ + lo⁻¹ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _)) hB
    _ = _ := by rw [div_eq_mul_inv]; ring

private lemma step_pos {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    {lo : ℝ} (hlo : 0 < lo) : 0 < step A lo := by
  unfold step
  positivity

private lemma step_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    {lo : ℝ} (hlo : 0 < lo) : step A lo ≤ lo := by
  unfold step
  apply div_le_self hlo.le
  linarith [sq_nonneg ‖A‖]

private lemma norm_residual {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hx : ∀ i, x i ∈ Icc lo hi) :
    ‖1 - step A lo • gram A x‖ ≤ 1 - step A lo / hi := by
  let s := step A lo
  have hs : 0 < s := step_pos A hlo
  have hhi' : 0 < hi := hlo.trans_le hhi
  have hp := gram_pos A x (fun i => hlo.trans_le (hx i).1)
  have hsp : 0 ≤ s • gram A x := smul_nonneg hs.le hp.nonneg
  have hle : s • gram A x ≤ 1 := by
    have hn := gram_norm A x hlo (fun i => (hx i).1)
    have h : s * ((‖A‖ ^ 2 + 1) / lo) = 1 := by
      dsimp [s, step]
      field_simp
    have hh : ‖s • gram A x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, ← h]
      exact mul_le_mul_of_nonneg_left hn hs.le
    simpa using (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one hsp).1 hh
  have hmin : hi⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ gram A x :=
    (smul_le_smul_of_nonneg_right (inv_anti₀ (hlo.trans_le (hx none).1) (hx none).2)
      PosSemidef.one.nonneg).trans (gram_lower A x (fun i => hlo.trans_le (hx i).1))
  have hq : 0 ≤ 1 - s / hi := by
    exact sub_nonneg.mpr ((div_le_one hhi').2 ((step_le A hlo).trans hhi))
  change ‖1 - s • gram A x‖ ≤ 1 - s / hi
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hq (sub_nonneg.mpr hle)).2
  rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul, div_eq_mul_inv, ← smul_smul]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left hmin hs.le) _

private lemma remainder_identity {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : IsUnit R) (s : ℝ) (N : ℕ) :
    R⁻¹ - neumann (s : ℂ) R N = (1 - s • R) ^ N * R⁻¹ := by
  have hcancel : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hR)
  have hsmul (M : Matrix (Fin n) (Fin n) ℂ) : (s : ℂ) • M = s • M := rfl
  unfold neumann
  simp only [hsmul]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, smul_add, ← sub_sub, ih, pow_succ, mul_assoc,
      sub_mul, one_mul, smul_mul_assoc, hcancel, mul_sub, mul_smul_comm, mul_one]

private lemma remainder_bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hx : ∀ i, x i ∈ Icc lo hi) (N : ℕ) :
    ‖response A x - neumann (step A lo : ℂ) (gram A x) N‖ ≤
      hi * (1 - step A lo / hi) ^ N := by
  have hp (i) : 0 < x i := hlo.trans_le (hx i).1
  change ‖(gram A x)⁻¹ - _‖ ≤ _
  rw [remainder_identity _ (gram_pos A x hp).isUnit]
  have hpow : ‖(1 - step A lo • gram A x) ^ N‖ ≤ (1 - step A lo / hi) ^ N := by
    let Q := 1 - step A lo • gram A x
    cases N with
    | zero => simpa only [pow_zero] using norm_one_matrix_le n
    | succ N =>
      exact (norm_pow_le' Q (Nat.succ_pos N)).trans
        (pow_le_pow_left₀ (norm_nonneg Q) (norm_residual A x hlo hhi hx) _)
  calc
    _ ≤ ‖(1 - step A lo • gram A x) ^ N‖ * ‖(gram A x)⁻¹‖ := norm_mul_le _ _
    _ ≤ (1 - step A lo / hi) ^ N * hi :=
      mul_le_mul hpow ((bound A x hp).trans (hx none).2) (norm_nonneg _) ((norm_nonneg _).trans hpow)
    _ = _ := mul_comm _ _

private abbrev box (m : ℕ) (lo hi : ℝ) : Set (Option (Fin m) → ℝ) :=
  univ.pi (fun _ => Icc lo hi)

private lemma box_measurable (m : ℕ) (lo hi : ℝ) :
    MeasurableSet (box m lo hi) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma on_box {m : ℕ} {lo hi : ℝ} {x : Option (Fin m) → ℝ}
    (hx : x ∈ box m lo hi) (i : Option (Fin m)) : x i ∈ Icc lo hi :=
  hx i (mem_univ i)

private lemma reciprocal_continuousOn {m : ℕ} {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn (reciprocal : (Option (Fin m) → ℝ) → Option (Fin m) → ℂ) (box m lo hi) := by
  apply continuousOn_pi.mpr
  intro i
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuous_apply i).continuousOn.inv₀ fun x hx => (hlo.trans_le (on_box hx i).1).ne')

private lemma neumann_integrableOn {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (μ : Measure (Option (Fin m) → ℝ)) [IsFiniteMeasure μ]
    {lo hi : ℝ} (hlo : 0 < lo) (N : ℕ) :
    IntegrableOn (fun x => neumann (step A lo : ℂ) (gram A x) N) (box m lo hi) μ := by
  have hc : Continuous (fun v => neumann (step A lo : ℂ) (shiftedGram A Aᴴ v) N) := by
    unfold neumann
    have := gram_continuous A
    fun_prop
  exact (hc.comp_continuousOn (reciprocal_continuousOn hlo)).integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)

private lemma eval_neumann {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (v : Option (Fin m) → ℂ) (s : ℂ) (N : ℕ) :
    (MvPolynomial.eval v).mapMatrix
      (neumann (MvPolynomial.C s)
        (shiftedGram (A.map MvPolynomial.C) (Aᴴ.map MvPolynomial.C) MvPolynomial.X) N) =
      neumann s (shiftedGram A Aᴴ v) N := by
  have hg : (MvPolynomial.eval v).mapMatrix
      (shiftedGram (A.map MvPolynomial.C) (Aᴴ.map MvPolynomial.C) MvPolynomial.X) =
      shiftedGram A Aᴴ v := by
    unfold shiftedGram
    rw [map_add]
    simp only [RingHom.mapMatrix_apply]
    rw [Matrix.map_mul (f := MvPolynomial.eval v), Matrix.map_mul (f := MvPolynomial.eval v)]
    simp only [Matrix.diagonal_map (map_zero (MvPolynomial.eval v)), Matrix.map_map,
      Function.comp_def, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl
  unfold neumann
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), MvPolynomial.eval_C,
    ← RingHom.mapMatrix_apply, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_pow, map_sub, map_one, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
    MvPolynomial.eval_C, ← RingHom.mapMatrix_apply, hg]

private lemma integral_polynomial {m : ℕ} (μ : Option (Fin m) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {lo hi : ℝ} (hlo : 0 < lo)
    (p : MvPolynomial (Option (Fin m)) ℂ) :
    (∫ x in box m lo hi, MvPolynomial.eval (reciprocal x) p ∂Measure.pi μ) =
      ∑ d ∈ p.support, p.coeff d *
        ∏ q, ∫ t in Icc lo hi, (((t⁻¹ : ℝ) : ℂ) ^ d q) ∂μ q := by
  classical
  have hc := reciprocal_continuousOn (m := m) (hi := hi) hlo
  have hint (d : Option (Fin m) →₀ ℕ) :
      IntegrableOn (fun x => p.coeff d * ∏ q, reciprocal x q ^ d q) (box m lo hi)
        (Measure.pi μ) := by
    apply ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    exact continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => ((continuous_apply i).comp_continuousOn hc).pow _)
  simp_rw [MvPolynomial.eval_eq']
  rw [integral_finsetSum _ (fun d _ => hint d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, Measure.restrict_pi_pi]
  congr 1
  exact integral_fintype_prod_eq_prod (fun q t => (((t⁻¹ : ℝ) : ℂ) ^ d q))

private lemma approximation_integral {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (a r : Option (Fin m) → ℝ) [∀ i, IsProbabilityMeasure (gammaLaw (a i) (r i))]
    {lo hi : ℝ} (hlo : 0 < lo) (N : ℕ) :
    approximation A a r lo hi N =
      ∫ x in box m lo hi, neumann (step A lo : ℂ) (gram A x) N
        ∂Measure.pi (fun i => gammaLaw (a i) (r i)) := by
  have hint := neumann_integrableOn A (Measure.pi (fun i => gammaLaw (a i) (r i)))
    (hi := hi) hlo N
  ext i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  change approximation A a r lo hi N i j = L (∫ x in box m lo hi, neumann (step A lo : ℂ) (gram A x) N
    ∂Measure.pi (fun i => gammaLaw (a i) (r i)))
  refine Eq.trans ?_ (L.integral_comp_comm hint)
  unfold approximation
  rw [← integral_polynomial _ hlo]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
    (eval_neumann A (reciprocal x) (step A lo : ℂ) N)

private lemma coordinate_integral {m : ℕ} (μ : Option (Fin m) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (∫ x : Option (Fin m) → ℝ, x none ∂Measure.pi μ) = ∫ t, t ∂μ none := by
  calc
    _ = ∫ t, t ∂(Measure.pi μ).map (Function.eval none) :=
      (integral_map (μ := Measure.pi μ) (φ := fun x : Option (Fin m) → ℝ => x none)
        (measurable_pi_apply none).aemeasurable
        (f := fun t : ℝ => t) aestronglyMeasurable_id).symm
    _ = _ := by rw [(measurePreserving_eval μ none).map_eq]

private lemma coordinate_integral_box {m : ℕ} (μ : Option (Fin m) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (lo hi : ℝ) :
    (∫ x in box m lo hi, x none ∂Measure.pi μ) =
      (∫ t in Icc lo hi, t ∂μ none) * ∏ j : Fin m, (μ (some j)).real (Icc lo hi) := by
  let f : Option (Fin m) → ℝ → ℝ := fun i => i.elim id (fun _ _ => 1)
  have hp (x : Option (Fin m) → ℝ) : (∏ i, f i (x i)) = x none := by
    simp [Fintype.prod_option, f]
  simp_rw [← hp, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod f, Fintype.prod_option]
  simp [f, integral_const, Measure.real]

private lemma tail_eq {m : ℕ} (a r : Option (Fin m) → ℝ)
    [∀ i, IsProbabilityMeasure (gammaLaw (a i) (r i))]
    (ha : 0 < a none) (hr : 0 < r none) (lo hi : ℝ) :
    tailMoment a r lo hi =
      (∫ x : Option (Fin m) → ℝ, x none ∂Measure.pi (fun i => gammaLaw (a i) (r i))) -
      (∫ x in box m lo hi, x none ∂Measure.pi (fun i => gammaLaw (a i) (r i))) := by
  rw [coordinate_integral, coordinate_integral_box]
  unfold tailMoment
  rw [show (∫ t, t ∂gammaLaw (a none) (r none)) = a none / r none from gamma_mean ha hr]

private lemma tail_tendsto {m : ℕ} (a r : Option (Fin m) → ℝ)
    [∀ i, IsProbabilityMeasure (gammaLaw (a i) (r i))]
    (ha : 0 < a none) (hr : 0 < r none)
    (hg : Integrable (fun x : Option (Fin m) → ℝ => x none)
      (Measure.pi (fun i => gammaLaw (a i) (r i))))
    (hp : ∀ᵐ x ∂Measure.pi (fun i => gammaLaw (a i) (r i)), ∀ i, 0 < x i) :
    Tendsto (fun k : ℕ => tailMoment a r ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1)) atTop (𝓝 0) := by
  let μ := Measure.pi (fun i => gammaLaw (a i) (r i))
  let B (k : ℕ) := box m ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1)
  have hmono : Monotone B := by
    intro i j hij x hx q _
    have hreal : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by gcongr
    exact ⟨(inv_anti₀ (by positivity) hreal).trans (on_box hx q).1,
      (on_box hx q).2.trans hreal⟩
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ k, B k := by
    filter_upwards [hp] with x hx
    have he : ∀ᶠ k : ℕ in atTop, ∀ i, x i ∈ Icc ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 1) := by
      apply eventually_all.mpr
      intro i
      obtain ⟨k, hk⟩ := exists_nat_ge (max (x i) (x i)⁻¹)
      refine eventually_atTop.mpr ⟨k, fun j hj => ?_⟩
      have hmax : max (x i) (x i)⁻¹ ≤ (j : ℝ) + 1 :=
        hk.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one))
      refine ⟨?_, (le_max_left _ _).trans hmax⟩
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hx i))
        ((le_max_right _ _).trans hmax)
    obtain ⟨k, hk⟩ := he.exists
    exact mem_iUnion.mpr ⟨k, fun i _ => hk i⟩
  have ht := tendsto_setIntegral_of_monotone (fun k => box_measurable m _ _)
    hmono hg.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem hcover] at ht
  simp_rw [tail_eq a r ha hr]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, x none ∂μ)).sub ht

set_option maxHeartbeats 500000 in
theorem solve : type_of% @OMA.S_mo_306887_c3.main := by
  intro n m A a r ha hr μ
  let ν := fun i => gammaLaw (a i) (r i)
  have hν (i) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasure_gammaMeasure (ha i) (hr i)
  have hg : Integrable (fun x : Option (Fin m) → ℝ => x none) μ :=
    ((measurePreserving_eval ν none).integrable_comp aestronglyMeasurable_id).2
      (gamma_int (ha none) (hr none))
  have hp : ∀ᵐ x ∂μ, ∀ i, 0 < x i :=
    ae_all_iff.mpr fun i => (measurePreserving_eval ν i).quasiMeasurePreserving.ae
      (gamma_pos_ae (a i) (r i))
  have hresp : Integrable (response A) μ :=
    hg.mono' (response_measurable A).aestronglyMeasurable (hp.mono fun x hx => bound A x hx)
  refine ⟨hresp, ?_, ?_⟩
  · intro lo hi hlo hhi N
    let B := box m lo hi
    let F := fun x => neumann (step A lo : ℂ) (gram A x) N
    let C := hi * (1 - step A lo / hi) ^ N
    have hb : MeasurableSet B := box_measurable m lo hi
    have he {x} (hx : x ∈ B) : ‖response A x - F x‖ ≤ C :=
      remainder_bound A x hlo hhi (on_box hx) N
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (hlo.le.trans hhi) (pow_nonneg
        (sub_nonneg.mpr ((div_le_one (hlo.trans_le hhi)).2 ((step_le A hlo).trans hhi))) _)
    have hf : IntegrableOn F B μ := neumann_integrableOn A μ hlo N
    have hboxBound : ‖(∫ x in B, response A x ∂μ) - ∫ x in B, F x ∂μ‖ ≤ C := by
      rw [← integral_sub hresp.integrableOn hf]
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B) (fun x hx => he hx)).trans ?_
      have hmass : μ.real B ≤ 1 := by
        rw [← probReal_univ (μ := μ)]
        exact measureReal_mono (subset_univ _)
      exact mul_le_of_le_one_right hC hmass
    have htail : ‖∫ x in Bᶜ, response A x ∂μ‖ ≤ tailMoment a r lo hi := by
      rw [tail_eq a r (ha none) (hr none), ← integral_add_compl hb hg, add_sub_cancel_left]
      apply (norm_integral_le_integral_norm _).trans
      exact integral_mono_ae hresp.norm.integrableOn hg.integrableOn
        ((ae_restrict_of_ae hp).mono fun x hx => bound A x hx)
    have hdecomp := integral_add_compl hb hresp
    rw [approximation_integral A a r hlo N]
    change ‖(∫ x, response A x ∂μ) - ∫ x in B, F x ∂μ‖ ≤ tailMoment a r lo hi + C
    rw [← hdecomp, add_comm, add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add htail hboxBound)
  · intro ε hε
    have ht := tail_tendsto a r (ha none) (hr none) hg hp
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
    let hi : ℝ := (k : ℝ) + 1
    let lo : ℝ := hi⁻¹
    have hhi : 0 < hi := by dsimp [hi]; positivity
    have hlo : 0 < lo := inv_pos.mpr hhi
    have hle : lo ≤ hi := by
      have ho : 1 ≤ hi := by dsimp [hi]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ((inv_le_one₀ hhi).2 ho).trans ho
    have hq0 : 0 ≤ 1 - step A lo / hi :=
      sub_nonneg.mpr ((div_le_one hhi).2 ((step_le A hlo).trans hle))
    have hq1 : 1 - step A lo / hi < 1 :=
      sub_lt_self _ (div_pos (step_pos A hlo) hhi)
    have ht' : Tendsto (fun N : ℕ => hi * (1 - step A lo / hi) ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    obtain ⟨N, hN⟩ := (ht'.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
    refine ⟨lo, hi, N, hlo, hle, ?_⟩
    change tailMoment a r lo hi < ε / 2 at hk
    change hi * (1 - step A lo / hi) ^ N < ε / 2 at hN
    unfold errorBound
    linarith

end OMA.P_mo_306887_c3

theorem OMA.solution : type_of% @OMA.S_mo_306887_c3.main := OMA.P_mo_306887_c3.solve
