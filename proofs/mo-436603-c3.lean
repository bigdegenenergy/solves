import OMAStatements.S_mo_436603_c3

/-!
The differentiation and local ascent arguments use mo-436603-c2.
The state and parameter spaces are independent. The bias and mixing bound
use the separate endpoint laws of the observation-indexed Markov chains.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace OMA.P_mo_436603_c3

private theorem ascent {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {L : V → ℝ} {θ : V} {a : V →L[ℝ] ℝ}
    (h : HasFDerivAt L a θ) :
    let g := (InnerProductSpace.toDual ℝ V).symm a
    g ≠ 0 → ∀ᶠ η : ℝ in 𝓝[>] 0, L θ < L (θ + η • g) := by
  intro g hg
  have hp : 0 < a g := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_pos.mpr hg
  have hd : HasDerivAt (fun t : ℝ => θ + t • g) g 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const g).const_add θ)
  have hl := h.comp_hasDerivAt_of_eq 0 hd (by simp)
  filter_upwards [hl.tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
    self_mem_nhdsWithin] with t ht htpos
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt htpos)))

private theorem coupledMeanBound {X U : Type} [MeasurableSpace X] [MeasurableEq X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {q : Measure (X × X)} [IsFiniteMeasure q] {d : X → U} {M : ℝ}
    (h₁ : Integrable d q.fst) (h₂ : Integrable d q.snd)
    (hM : ∀ y, ‖d y‖ ≤ M) :
    ‖(∫ y, d y ∂q.fst) - (∫ y, d y ∂q.snd)‖ ≤
      2 * M * q.real {z | z.1 ≠ z.2} := by
  let bad : Set (X × X) := {z | z.1 ≠ z.2}
  have hbad : MeasurableSet bad := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hfst := h₁.comp_aemeasurable (μ := q) measurable_fst.aemeasurable
  have hsnd := h₂.comp_aemeasurable (μ := q) measurable_snd.aemeasurable
  have hdiff : Integrable (fun z : X × X => d z.1 - d z.2) q := hfst.sub hsnd
  have pointwise (z : X × X) :
      ‖d z.1 - d z.2‖ ≤ bad.indicator (fun _ => 2 * M) z := by
    by_cases hz : z.1 = z.2
    · simp [bad, hz]
    · rw [indicator_of_mem (show z ∈ bad from hz)]
      calc
        ‖d z.1 - d z.2‖ ≤ ‖d z.1‖ + ‖d z.2‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hM z.1, hM z.2]
  rw [Measure.fst, Measure.snd,
    integral_map measurable_fst.aemeasurable h₁.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable h₂.aestronglyMeasurable,
    ← show (∫ z : X × X, d z.1 - d z.2 ∂q) =
      (∫ z : X × X, d z.1 ∂q) - (∫ z : X × X, d z.2 ∂q) from integral_sub hfst hsnd]
  calc
    _ ≤ ∫ z, ‖d z.1 - d z.2‖ ∂q := norm_integral_le_integral_norm _
    _ ≤ ∫ z, bad.indicator (fun _ => 2 * M) z ∂q :=
      integral_mono hdiff.norm ((integrable_const _).indicator hbad) pointwise
    _ = _ := by rw [integral_indicator hbad, setIntegral_const, smul_eq_mul, mul_comm]

private theorem batchMean {X U V I : Type} [MeasurableSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype I]
    {ρ : Measure (I → X)} [IsProbabilityMeasure ρ] {d : X → U} {ν : I → Measure X}
    (hν : ∀ i, Measure.map (fun y => y i) ρ = ν i)
    (hd : ∀ i, Integrable d (ν i))
    (a : I → U) (R : U →L[ℝ] V) (θ : V) (η c : ℝ) :
    (∫ y, (θ + η • R (c • ∑ i, (a i + d (y i)))) ∂ρ) =
      θ + η • R (c • ∑ i, (a i + ∫ y, d y ∂(ν i))) := by
  have hm (i : I) : Integrable d (Measure.map (fun y : I → X => y i) ρ) := by
    rw [hν i]
    exact hd i
  have heval (i : I) := (measurable_pi_apply i).aemeasurable (μ := ρ)
  have hi (i : I) : Integrable (fun y : I → X => d (y i)) ρ :=
    (hm i).comp_aemeasurable (heval i)
  have hf : ∀ i ∈ Finset.univ, Integrable (fun y : I → X => a i + d (y i)) ρ :=
    fun i _ => (integrable_const _).add (hi i)
  have hs := integrable_finsetSum _ hf
  have hη : Integrable (fun y : I → X => η • R (c • ∑ i, (a i + d (y i)))) ρ :=
    (R.integrable_comp (hs.smul c)).smul η
  have hcomp : (∫ y, R (c • ∑ i, (a i + d (y i))) ∂ρ) =
      R (∫ y, c • ∑ i, (a i + d (y i)) ∂ρ) := R.integral_comp_comm (hs.smul c)
  rw [integral_add (integrable_const θ) hη,
    integral_const, integral_smul, hcomp, integral_smul, integral_finsetSum _ hf]
  simp only [probReal_univ, one_smul]
  apply congrArg (fun z => θ + η • R (c • z))
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (integrable_const _) (hi i), integral_const, probReal_univ, one_smul,
    ← integral_map (heval i) (hm i).aestronglyMeasurable, hν i]

private theorem reversible_invariant {X : Type} [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] (K : Kernel X X) [IsMarkovKernel K]
    (h : Measure.map Prod.swap (π ⊗ₘ K) = π ⊗ₘ K) : K ∘ₘ π = π := by
  rw [← Measure.snd_compProd, ← h, Measure.snd,
    Measure.map_map measurable_snd measurable_swap]
  change (π ⊗ₘ K).fst = π
  exact Measure.fst_compProd π K

private theorem stationary_chain {X : Type} [MeasurableSpace X]
    (π : Measure X) (K : Kernel X X) (h : K ∘ₘ π = π) :
    ∀ k, OMA.S_mo_436603_c3.chainLaw K π k = π := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [OMA.S_mo_436603_c3.chainLaw, ih] using h

private theorem probability_chain {X : Type} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (K : Kernel X X) [IsMarkovKernel K]
    (k : ℕ) : IsProbabilityMeasure (OMA.S_mo_436603_c3.chainLaw K ν k) := by
  induction k with
  | zero => exact ‹IsProbabilityMeasure ν›
  | succ k ih =>
    let := ih
    change IsProbabilityMeasure (K ∘ₘ OMA.S_mo_436603_c3.chainLaw K ν k)
    infer_instance

end OMA.P_mo_436603_c3

open OMA.P_mo_436603_c3 in
open OMA.S_mo_436603_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_436603_c3.main := by
  intro X _ _ μ n m V E D θ x s bound w Z p π c likelihood L R modelMean score step
    hs hm hi hp hDm hb hbi hD hx
  have hw : Integrable (fun y => w θ y • D θ y) μ := by
    apply hbi.mono' (hi.aestronglyMeasurable.smul hDm.aestronglyMeasurable)
    filter_upwards [hb] with y hy
    exact hy θ (mem_of_mem_nhds hs)
  have hweight : ∀ y, 0 ≤ p θ y := fun y => (div_pos (Real.exp_pos _) hp).le
  have hmeas := (hi.div_const (Z θ)).aemeasurable.ennreal_ofReal
  have hnorm : (∫ y, p θ y ∂μ) = 1 := by
    unfold p
    rw [integral_div, div_self hp.ne']
  have hπ : IsProbabilityMeasure π := by
    constructor
    change μ.withDensity (fun y => ENNReal.ofReal (p θ y)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const (Z θ))
        (Eventually.of_forall hweight), hnorm, ENNReal.ofReal_one]
  let := hπ
  have hpd : Integrable (fun y => p θ y • D θ y) μ := by
    have he (y : X) : p θ y • D θ y = (Z θ)⁻¹ • (w θ y • D θ y) := by
      rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    simp_rw [he]
    exact hw.smul (Z θ)⁻¹
  have hreal (y : X) : (ENNReal.ofReal (p θ y)).toReal = p θ y :=
    ENNReal.toReal_ofReal (hweight y)
  have hDπ : Integrable (D θ) π := by
    apply (integrable_withDensity_iff_integrable_smul₀' hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    change Integrable (fun y => (ENNReal.ofReal (p θ y)).toReal • D θ y) μ
    simpa only [hreal] using hpd
  have hmodel : modelMean = ∫ y, p θ y • D θ y ∂μ := by
    change (∫ y, D θ y ∂(μ.withDensity fun y => ENNReal.ofReal (p θ y))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg (fun r : ℝ => r • D θ y) (hreal y)
  have hbound : ∀ᵐ y ∂μ, ∀ t ∈ s, ‖-(w t y • D t y)‖ ≤ bound y := by
    simpa only [norm_neg] using hb
  have hz : HasFDerivAt Z (∫ y, -(w θ y • D θ y) ∂μ) θ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := w)
      (F' := fun t y => -(w t y • D t y)) hs hm hi hw.aestronglyMeasurable.neg hbound hbi
    filter_upwards [hD] with y hy t ht
    convert (hy t ht).neg.exp using 1 <;> try simp [w, smul_neg]
    all_goals rfl
  have heq : (Z θ)⁻¹ • (∫ y, -(w θ y • D θ y) ∂μ) = -modelMean := by
    rw [hmodel, integral_neg, smul_neg, ← integral_smul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change (Z θ)⁻¹ • (w θ y • D θ y) = (w θ y / Z θ) • D θ y
      rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hlog := hz.log hp.ne'
  rw [heq] at hlog
  have hL : HasFDerivAt L score θ := by
    apply HasFDerivAt.const_mul
    apply HasFDerivAt.fun_sum (A := fun i t => Real.log (p t (x i)))
    intro i _
    have hh := (hx i).neg.sub hlog
    rw [sub_neg_eq_add] at hh
    apply hh.congr_of_eventuallyEq
    have hne : ∀ᶠ t in 𝓝 θ, Z t ≠ 0 := hz.continuousAt.eventually_ne hp.ne'
    filter_upwards [hne] with t ht
    simp [p, w, Real.log_div (Real.exp_ne_zero _) ht]
  have hc : 0 < c := inv_pos.mpr (by positivity)
  refine ⟨hπ, hDπ, ?_, hlog, hL, ascent hL, ?_⟩
  · intro t u ht hu
    have positive (a : V) (ha : 0 < Z a) (i : Fin (m + 1)) : 0 < p a (x i) :=
      div_pos (Real.exp_pos _) ha
    have logLikelihood (a : V) (ha : 0 < Z a) : Real.log (likelihood a) =
        ∑ i, Real.log (p a (x i)) :=
      Real.log_prod fun i _ => (positive a ha i).ne'
    change c * (∑ i, Real.log (p t (x i))) ≤ c * (∑ i, Real.log (p u (x i))) ↔ _
    rw [mul_le_mul_iff_of_pos_left hc, ← logLikelihood t ht, ← logLikelihood u hu]
    exact Real.log_le_log_iff (Finset.prod_pos fun i _ => positive t ht i)
      (Finset.prod_pos fun i _ => positive u hu i)
  · intro K _
    refine ⟨reversible_invariant π K, stationary_chain π K, ?_⟩
    intro ν _ k ρ _ hρ hI η bias
    have hmstep : (∫ y, step η y ∂ρ) = θ + η • R (score + bias) := by
      have combine : score + bias =
          c • ∑ i, (-D θ (x i) + ∫ y, D θ y ∂(chainLaw K (ν i) k)) := by
        unfold score bias
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by abel
      rw [combine]
      exact batchMean hρ hI (fun i => -D θ (x i))
        R.toContinuousLinearEquiv.toContinuousLinearMap θ η c
    refine ⟨hmstep, ?_, ?_⟩
    · intro hst
      have hbzero : bias = 0 := by simp [bias, hst, modelMean]
      rw [hmstep, hbzero, add_zero]
    · intro M hM q hq₁ hq₂
      have hcoupling (i : Fin (m + 1)) :
          ‖(∫ y, D θ y ∂(chainLaw K (ν i) k)) - modelMean‖ ≤
            2 * M * (q i).real {z | z.1 ≠ z.2} := by
        let := probability_chain (ν i) K k
        have hqi : IsProbabilityMeasure (q i) := by
          constructor
          rw [← Measure.fst_univ, hq₁ i, measure_univ]
        let := hqi
        rw [← hq₁ i, show modelMean = ∫ y, D θ y ∂π from rfl, ← hq₂ i]
        apply coupledMeanBound _ _ hM
        · rw [hq₁ i]
          exact hI i
        · rw [hq₂ i]
          exact hDπ
      rw [hmstep, map_add, smul_add, ← add_assoc, add_sub_cancel_left,
        norm_smul, R.norm_map, Real.norm_eq_abs]
      unfold bias
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hc.le)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hcoupling i)

