import OMAStatements.S_mo_320044_c2

open OMA.S_mo_320044_c2
open scoped OMA.S_mo_320044_c2 Matrix.Norms.L2Operator
open MeasureTheory MeasureTheory.Measure Filter Set

private theorem angle_bounds {k : ℕ} (A : Mat k) (i : Fin k) :
    Real.pi / 2 * (1 - ‖A‖) ≤ principalAngle A i ∧
      principalAngle A i ≤ Real.pi / 2 := by
  let S : Set (Mat k) := {B | B.rank ≤ i.val}
  let d := Metric.infDist A S
  have h0 : (0 : Mat k) ∈ S := by simp [S]
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hdn : d ≤ ‖A‖ := by simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem h0
  change _ ≤ Real.arccos d ∧ Real.arccos d ≤ _
  have hu : Real.arccos d ≤ Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hd0
  refine ⟨?_, hu⟩
  by_cases hd : d ≤ 1
  · have hp := Real.pi_div_two_pos
    have hsin := Real.mul_le_sin (x := Real.pi / 2 - Real.arccos d)
      (sub_nonneg.mpr hu) (sub_le_self _ (Real.arccos_nonneg _))
    rw [Real.sin_pi_div_two_sub, Real.cos_arccos (by linarith) hd,
      show 2 / Real.pi = (Real.pi / 2)⁻¹ by field_simp] at hsin
    rw [← div_eq_inv_mul, div_le_iff₀ hp] at hsin
    nlinarith [mul_le_mul_of_nonneg_left hdn hp.le]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith)).trans (Real.arccos_nonneg d)

private theorem angle_cont {k : ℕ} : Continuous (angleNorm : Mat k → ℝ) := by
  unfold angleNorm principalAngle
  exact (continuous_finset_sum _ fun _ _ =>
    (Real.continuous_arccos.comp (Metric.continuous_infDist_pt _)).pow _).sqrt

private theorem norm_bounds {k : ℕ} (A : Mat k) :
    Real.sqrt k * (Real.pi / 2) * (1 - ‖A‖) ≤ angleNorm A ∧
      angleNorm A ≤ Real.sqrt k * (Real.pi / 2) := by
  have hn (i : Fin k) : 0 ≤ principalAngle A i := Real.arccos_nonneg _
  have sum0 : 0 ≤ ∑ i : Fin k, principalAngle A i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk := Real.sq_sqrt (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have hs : angleNorm A ^ 2 = ∑ i : Fin k, principalAngle A i ^ 2 :=
    Real.sq_sqrt sum0
  have ha : 0 ≤ angleNorm A := Real.sqrt_nonneg _
  constructor
  · by_cases h : ‖A‖ ≤ 1
    · have hh : (k : ℝ) * (Real.pi / 2 * (1 - ‖A‖)) ^ 2 ≤
          ∑ i : Fin k, principalAngle A i ^ 2 := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
          pow_le_pow_left₀ (by positivity) (angle_bounds A i).1 2
      have he : (Real.sqrt k * (Real.pi / 2) * (1 - ‖A‖)) ^ 2 =
          (k : ℝ) * (Real.pi / 2 * (1 - ‖A‖)) ^ 2 := by
        rw [mul_assoc, mul_pow, hk]
      have hp : 0 ≤ Real.sqrt k * (Real.pi / 2) * (1 - ‖A‖) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr h)
      exact (sq_le_sq₀ hp ha).1 (by rw [he, hs]; exact hh)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans ha
  · have hh : (∑ i : Fin k, principalAngle A i ^ 2) ≤ (k : ℝ) * (Real.pi / 2) ^ 2 := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        pow_le_pow_left₀ (hn i) (angle_bounds A i).2 2
    have he : (Real.sqrt k * (Real.pi / 2)) ^ 2 = (k : ℝ) * (Real.pi / 2) ^ 2 := by
      rw [mul_pow, hk]
    have hp : 0 ≤ Real.sqrt k * (Real.pi / 2) := by positivity
    exact (sq_le_sq₀ ha hp).1 (by rw [he, hs]; exact hh)

private theorem ortho_compact (n : ℕ) : CompactSpace (Ortho n) :=
  isCompact_univ_iff.mp (show IsCompact univ from (wholeGroup n).isCompact)

private theorem haar_prob (n : ℕ) : IsProbabilityMeasure (haarO n) :=
  ⟨show Measure.haarMeasure (wholeGroup n) (wholeGroup n) = 1 from Measure.haarMeasure_self⟩

private theorem norm_single_le {k : ℕ} (i j : Fin k) (r : ℝ) :
    ‖Matrix.single i j r‖ ≤ |r| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
  obtain ⟨x, rfl⟩ := WithLp.toLp_surjective 2 x
  rw [Matrix.toEuclideanCLM_toLp, Matrix.single_mulVec_eq]
  rw [WithLp.toLp_smul]
  change ‖(r * x j) • (PiLp.single (β := fun _ : Fin k => ℝ) 2 i 1)‖ ≤ _
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul, Real.norm_eq_abs r]
  exact mul_le_mul_of_nonneg_left
    (PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k)) j) (abs_nonneg _)

private theorem entry_mean {n : ℕ} (i j : Fin n) :
    (∫ W : Ortho n, |W.val i j| ∂haarO n) ≤ Real.sqrt (1 / (n : ℝ)) := by
  letI := ortho_compact n
  let μ := haarO n
  letI : IsProbabilityMeasure μ := haar_prob n
  letI : IsMulLeftInvariant μ := inferInstanceAs (IsMulLeftInvariant (Measure.haarMeasure (wholeGroup n)))
  have hc (l : Fin n) : Continuous (fun W : Ortho n => W.val l j) :=
    (continuous_apply j).comp ((continuous_apply l).comp continuous_subtype_val)
  have he (l : Fin n) :
      (∫ W : Ortho n, (W.val l j) ^ 2 ∂μ) = ∫ W : Ortho n, (W.val i j) ^ 2 ∂μ := by
    let e := Equiv.swap i l
    let P : Ortho n := ⟨e.permMatrix ℝ, by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
      simp⟩
    have hP (W : Ortho n) : (P * W).val i j = W.val l j := by
      change (e.permMatrix ℝ * W.val) i j = _
      have h := congrFun (Matrix.permMatrix_mulVec e (v := fun a => W.val a j)) i
      simpa [Matrix.mulVec, Matrix.mul_apply, e, Function.comp_def] using h
    simpa only [hP] using integral_mul_left_eq_self (μ := μ)
      (fun W : Ortho n => (W.val i j) ^ 2) P
  have hsum (W : Ortho n) : ∑ l, (W.val l j) ^ 2 = 1 := by
    have hW := congrArg (fun M : Mat n => M j j) (Unitary.star_mul_self_of_mem W.property)
    simpa [Matrix.mul_apply, Matrix.star_apply, pow_two] using hW
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hint : (∫ W : Ortho n, (W.val i j) ^ 2 ∂μ) = 1 / (n : ℝ) := by
    have h := integral_finset_sum (μ := μ) (s := Finset.univ)
      (f := fun l (W : Ortho n) => (W.val l j) ^ 2)
      (fun l _ => ((hc l).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp [hsum, he] at h
    exact (eq_div_iff hn.ne').2 (by linarith)
  let t := Real.sqrt (1 / (n : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t ^ 2 = 1 / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hbound (W : Ortho n) : |W.val i j| ≤ ((W.val i j) ^ 2 / t + t) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h := sq_nonneg (|W.val i j| - t)
    rw [sub_sq, sq_abs] at h
    have hh : |W.val i j| * 2 ≤ ((W.val i j) ^ 2 + t ^ 2) / t :=
      (le_div_iff₀ ht).2 (by nlinarith)
    simpa only [add_div, pow_two, mul_div_cancel_right₀ _ ht.ne'] using hh
  have hi (f : Ortho n → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : Continuous (fun W : Ortho n => ((W.val i j) ^ 2 / t + t) / 2) :=
    ((((hc i).pow 2).div_const t).add continuous_const).div_const 2
  have h := integral_mono (hi _ (hc i).abs) (hi _ hh) hbound
  rw [integral_div] at h
  have hsplit := integral_add (hi _ (((hc i).pow 2).div_const t)) (hi _ (continuous_const (y := t)))
  change (∫ W : Ortho n, (W.val i j) ^ 2 / t + t ∂μ) = _ at hsplit
  rw [hsplit, integral_div] at h
  change (∫ x : Ortho n, |x.val i j| ∂μ) ≤
    ((∫ x : Ortho n, (x.val i j) ^ 2 ∂μ) / t + ∫ _ : Ortho n, t ∂μ) / 2 at h
  rw [hint, ← ht2] at h
  change (∫ W : Ortho n, |W.val i j| ∂μ) ≤ t
  simpa [pow_two, ht.ne'] using h

private theorem estimate (k m : ℕ) :
    Real.sqrt k * (Real.pi / 2) * (1 - (k : ℝ) ^ 2 * Real.sqrt (1 / ((k + m : ℕ) : ℝ))) ≤
      meanDistance k m ∧ meanDistance k m ≤ Real.sqrt k * (Real.pi / 2) := by
  let μ := haarO (k + m)
  letI : IsProbabilityMeasure μ := haar_prob (k + m)
  letI : IsMulLeftInvariant μ := inferInstanceAs (IsMulLeftInvariant (Measure.haarMeasure (wholeGroup (k + m))))
  letI := ortho_compact (k + m)
  let f : Ortho (k + m) → ℝ := fun W => angleNorm (block k m W)
  have hc : Continuous f := angle_cont.comp (continuous_subtype_val.matrix_submatrix _ _)
  have hf : meanDistance k m = ∫ W, f W ∂μ := by
    change (∫ U, ∫ V, f (U⁻¹ * V) ∂μ ∂μ) = _
    simp_rw [integral_mul_left_eq_self (μ := μ) f]
    simp
  let s := Real.sqrt k * (Real.pi / 2)
  let g : Ortho (k + m) → ℝ := fun W =>
    ∑ i : Fin k, ∑ j : Fin k, |W.val (Fin.castAdd m i) (Fin.castAdd m j)|
  have hce (i j : Fin k) :
      Continuous (fun W : Ortho (k + m) => |W.val (Fin.castAdd m i) (Fin.castAdd m j)|) :=
    ((continuous_subtype_val : Continuous (fun W : Ortho (k + m) => W.val)).matrix_elem
      (Fin.castAdd m i) (Fin.castAdd m j)).abs
  have hg : Continuous g := continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => hce i j
  have hgn (W : Ortho (k + m)) : ‖block k m W‖ ≤ g W := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (block k m W)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_single_le i j _))
  have hi (f : Ortho (k + m) → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgm : (∫ W, g W ∂μ) ≤ (k : ℝ) ^ 2 * Real.sqrt (1 / ((k + m : ℕ) : ℝ)) := by
    unfold g
    rw [integral_finset_sum _ (fun i _ => hi _ (continuous_finset_sum _ fun j _ => hce i j))]
    simp_rw [integral_finset_sum _ (fun j _ => hi _ (hce _ j))]
    simpa [pow_two, mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        entry_mean (Fin.castAdd m i) (Fin.castAdd m j)
  have hl := integral_mono (hi _ (continuous_const.mul (continuous_const.sub hg))) (hi _ hc)
    (fun W => (mul_le_mul_of_nonneg_left (sub_le_sub_left (hgn W) 1) (by dsimp [s]; positivity)).trans
      (norm_bounds (block k m W)).1)
  change (∫ W, s * (1 - g W) ∂μ) ≤ (∫ W, f W ∂μ) at hl
  rw [integral_const_mul] at hl
  have hd := integral_sub (hi _ (continuous_const (y := (1 : ℝ)))) (hi _ hg)
  change (∫ W, 1 - g W ∂μ) = _ at hd
  rw [hd, integral_const] at hl
  have hu := integral_mono (hi _ hc) (hi _ continuous_const)
    (fun W => (norm_bounds (block k m W)).2)
  rw [integral_const] at hu
  have hs : 0 ≤ s := by dsimp [s]; positivity
  rw [hf]
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hgm 1) hs).trans
    (by simpa using hl), by simpa using hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_320044_c2.main := by
  intro k
  refine ⟨estimate k, ?_⟩
  have h : Tendsto (fun m : ℕ => (1 : ℝ) / ((k + m : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [Nat.cast_add, one_div] using
      (tendsto_atTop_add_const_left atTop (k : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop (1 : ℝ)
  have hh := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Function.comp_apply, Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun m => Real.sqrt k * (Real.pi / 2) *
      (1 - (k : ℝ) ^ 2 * Real.sqrt (1 / ((k + m : ℕ) : ℝ))))
    (h := fun _ => Real.sqrt k * (Real.pi / 2))
  · simpa using
      (tendsto_const_nhds (x := Real.sqrt k * (Real.pi / 2))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (k : ℝ) ^ 2)).mul hh))
  · exact tendsto_const_nhds
  · exact fun m => (estimate k m).1
  · exact fun m => (estimate k m).2
