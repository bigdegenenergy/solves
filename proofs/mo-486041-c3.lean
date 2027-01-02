import OMAStatements.S_mo_486041_c3

/-!
The weak Markov property gives a continuous approximation to the exit
expectation after any positive deterministic time. The probability of a hit
before that time tends to zero locally uniformly in the starting point.

The unbounded payoff and Gaussian lower bound come from `mo-486041-c2`.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open OMA.S_mo_486041_c3
open scoped NNReal ENNReal

namespace OMA.P_mo_486041_c3

noncomputable section

abbrev V := C(ℝ≥0, ℝ)

local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩

private theorem dense_eval_embedding {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace C(X, ℝ)] [BorelSpace C(X, ℝ)]
    [PolishSpace C(X, ℝ)] {s : Set X} [Countable s] (hd : Dense s) :
    MeasurableEmbedding (fun (w : C(X, ℝ)) (t : s) => w t) := by
  apply Continuous.measurableEmbedding (continuous_pi fun t : s => continuous_eval_const t.val)
  intro g h he
  ext t
  have hD : DenseRange (Subtype.val : s → X) := by
    simpa only [DenseRange, Subtype.range_coe] using hd
  exact congrFun (hD.equalizer g.continuous h.continuous (funext (congrFun he))) t

private theorem measurable_by_eval {A X : Type*} [MeasurableSpace A]
    [TopologicalSpace X] [SeparableSpace X] [LocallyCompactSpace X]
    [MeasurableSpace C(X, ℝ)] [BorelSpace C(X, ℝ)] [PolishSpace C(X, ℝ)]
    {f : A → C(X, ℝ)} (hf : ∀ t, Measurable fun a => f a t) : Measurable f := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense X
  let : Countable s := hs.to_subtype
  exact (dense_eval_embedding hd).measurable_comp_iff.mp (measurable_pi_lambda _ fun t => hf t)

private theorem exists_path_reader :
    ∃ read : (ℝ≥0 → ℝ) → V, Measurable read ∧ ∀ v : V, read (fun t => v t) = v := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense ℝ≥0
  let : Countable s := hs.to_subtype
  obtain ⟨g, hg, he⟩ := (dense_eval_embedding hd).exists_measurable_extend (g := id) measurable_id (fun _ => ⟨0⟩)
  exact ⟨fun v => g fun t : s => v t, hg.comp (measurable_pi_lambda _ fun t => measurable_pi_apply t.val),
    fun v => congrFun he v⟩

private def center (x : ℝ) (w : W) : V :=
  ⟨fun t => w t - x, (w.continuous.comp continuous_subtype_val).sub continuous_const⟩

private def future (e : ℝ≥0) (w : W) : V :=
  ⟨fun t => w ((e : ℝ) + (t : ℝ)) - w e,
    (w.continuous.comp (continuous_const.add continuous_subtype_val)).sub
      continuous_const⟩

private theorem measurable_center (x : ℝ) : Measurable (center x) :=
  measurable_by_eval fun t => (continuous_eval_const (t : ℝ)).measurable.sub_const x

private theorem measurable_future (e : ℝ≥0) : Measurable (future e) :=
  measurable_by_eval fun t =>
    (continuous_eval_const ((e : ℝ) + (t : ℝ))).measurable.sub (continuous_eval_const (e : ℝ)).measurable

private theorem map_path_eq {μ ν : Measure W} {f g : W → V}
    (hf : Measurable f) (hg : Measurable g)
    (h₁ : IsPreBrownianReal (fun t w => f w t) μ)
    (h₂ : IsPreBrownianReal (fun t w => g w t) ν) :
    μ.map f = ν.map g := by
  obtain ⟨read, hr, he⟩ := exists_path_reader
  let F : W → (ℝ≥0 → ℝ) := fun w t => f w t
  let G : W → (ℝ≥0 → ℝ) := fun w t => g w t
  have hF : Measurable F :=
    measurable_pi_lambda _ fun t => (continuous_eval_const t).measurable.comp hf
  have hG : Measurable G :=
    measurable_pi_lambda _ fun t => (continuous_eval_const t).measurable.comp hg
  have hP : IsProjectiveLimit (μ.map F) BrownianReal.projectiveFamily := by
    intro I
    have hm : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      measurable_pi_lambda _ fun t : I => measurable_pi_apply t.val
    rw [Measure.map_map hm hF]
    exact (h₁.hasLaw I).map_eq
  have hQ : IsProjectiveLimit (ν.map G) BrownianReal.projectiveFamily := by
    intro I
    have hm : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
      measurable_pi_lambda _ fun t : I => measurable_pi_apply t.val
    rw [Measure.map_map hm hG]
    exact (h₂.hasLaw I).map_eq
  have h := congrArg (Measure.map read) (hP.unique hQ)
  rw [Measure.map_map hr hF, Measure.map_map hr hG] at h
  simpa [Function.comp_def, F, G, he] using h

private theorem future_indep {μ : Measure W} {x : ℝ}
    (h : IsPreBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) μ) (e : ℝ≥0) :
    IndepFun (fun w : W => w e) (future e) μ := by
  obtain ⟨read, hr, he⟩ := exists_path_reader
  let ψ : (Iic e → ℝ) → ℝ := fun v => v ⟨e, mem_Iic.mpr le_rfl⟩ + x
  have hψ : Measurable ψ := by
    let q : Iic e := ⟨e, mem_Iic.mpr le_rfl⟩
    exact Measurable.add_const (measurable_pi_apply (X := fun _ : Iic e => ℝ) q) x
  have hi := ((h.indepFun_shift e).comp hr hψ).symm
  have hleft : (fun w : W => ψ (fun t : Iic e => w t.val - x)) = fun w => w e := by
    funext w
    simp [ψ]
  have hright :
      (fun w : W => read (fun t : ℝ≥0 => w (↑(e + t) : ℝ) - x - (w e - x))) =
      future e := by
    funext w
    simp only [NNReal.coe_add, sub_sub_sub_cancel_right]
    exact he (future e w)
  simp only [Function.comp_def, hleft, hright] at hi
  exact hi

private def hitSet (T R : ℝ) (w : W) : Set ℝ :=
  insert T {t : ℝ | 0 ≤ t ∧ |w t| = R}

private theorem hit_bddBelow (T R : ℝ) (w : W) (hT : 0 ≤ T) :
    BddBelow (hitSet T R w) :=
  ⟨0, fun _ ht => ht.elim (fun h => h.symm ▸ hT) And.left⟩

private theorem exit_mem (T R : ℝ) (w : W) (hT : 0 ≤ T) :
    exitTime T R w ∈ hitSet T R w := by
  have hc : IsClosed (hitSet T R w) :=
    isClosed_singleton.union (isClosed_Ici.inter (isClosed_eq w.continuous.abs continuous_const))
  exact hc.csInf_mem (insert_nonempty _ _) (hit_bddBelow T R w hT)

private theorem exit_le (T R : ℝ) (w : W) (hT : 0 ≤ T) : exitTime T R w ≤ T :=
  csInf_le (hit_bddBelow T R w hT) (mem_insert _ _)

private theorem exit_in_boundary {T R : ℝ} {w : W} (hT : 0 < T)
    (hw : |w 0| < R) : exitPair T R w ∈ boundary T R := by
  have hm := exit_mem T R w hT.le
  have hle := exit_le T R w hT.le
  change (exitTime T R w = T) ∨ (0 ≤ exitTime T R w ∧ |w (exitTime T R w)| = R) at hm
  change 0 < exitTime T R w ∧ exitTime T R w ≤ T ∧ |w (exitTime T R w)| ≤ R ∧
    (exitTime T R w = T ∨ |w (exitTime T R w)| = R)
  rcases hm with ht | ⟨ht, hx⟩
  · refine ⟨by rw [ht]; exact hT, hle, ?_, Or.inl ht⟩
    by_contra! hh
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hT.le w.continuous.abs.continuousOn
      (show R ∈ Icc |w 0| |w T| from ⟨hw.le, by simpa [exitPair, ht] using hh.le⟩)
    have hsT : s ≠ T := fun hh' => (ne_of_gt (by simpa [exitPair, ht] using hh : R < |w T|)) (hh' ▸ he)
    have hst : exitTime T R w ≤ s :=
      csInf_le (hit_bddBelow T R w hT.le) (Or.inr ⟨hs.1, he⟩)
    exact hsT (le_antisymm hs.2 (ht ▸ hst))
  · refine ⟨lt_of_le_of_ne ht ?_, hle, hx.le, Or.inr hx⟩
    intro he
    rw [← he] at hx
    exact hw.ne hx

private theorem measurable_exitTime {T R : ℝ} (hT : 0 ≤ T) :
    Measurable (exitTime T R) := by
  refine measurable_of_Iic fun a => ?_
  by_cases ha : T ≤ a
  · convert MeasurableSet.univ (α := W) using 1
    exact eq_univ_of_forall fun w => (exit_le T R w hT).trans ha
  let K := Icc (0 : ℝ) a
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (K × W) := {p | |p.2 p.1.val| = R}
  have hS : IsClosed S := by
    have h : Continuous (fun p : K × W => p.2 p.1.val) :=
      continuous_eval.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    exact isClosed_eq h.abs continuous_const
  convert (isClosedMap_snd_of_compactSpace S hS).measurableSet using 1
  ext w
  change exitTime T R w ≤ a ↔ w ∈ Prod.snd '' S
  constructor
  · intro hw
    rcases exit_mem T R w hT with he | ⟨he, hr⟩
    · exact (ha (he ▸ hw)).elim
    · exact ⟨(⟨_, he, hw⟩, w), hr, rfl⟩
  · rintro ⟨⟨t, w'⟩, ht, rfl⟩
    exact (csInf_le (hit_bddBelow T R w' hT) (Or.inr ⟨t.2.1, ht⟩)).trans t.2.2

private theorem measurable_exitPair {T R : ℝ} (hT : 0 ≤ T) :
    Measurable (exitPair T R) :=
  (measurable_exitTime hT).prodMk
    (continuous_eval.measurable.comp (measurable_id.prodMk (measurable_exitTime hT)))


private theorem continuous_gaussian_average {e : ℝ≥0} (he : e ≠ 0)
    {g : ℝ → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hgM : ∀ y, |g y| ≤ M) :
    Continuous fun x => ∫ y, g y ∂gaussianReal x e := by
  have ep : 0 < (e : ℝ) := by exact_mod_cast pos_of_ne_zero he
  simp_rw [integral_gaussianReal_eq_integral_smul he, smul_eq_mul]
  rw [continuous_iff_continuousAt]
  intro a
  let C := (√(2 * Real.pi * (e : ℝ)))⁻¹
  let D := (|a| + 1)^2 / (2 * (e : ℝ))
  let b := (4 * (e : ℝ))⁻¹
  refine continuousAt_of_dominated (bound := fun y => (C * Real.exp D * M) *
    Real.exp (-b * y^2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => ((stronglyMeasurable_gaussianPDFReal x e).mul hg).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds a (show (0:ℝ) < 1 by norm_num)] with x hx
    refine ae_of_all _ fun y => ?_
    change dist x a < 1 at hx
    rw [Real.dist_eq] at hx
    have hxa : |x| ≤ |a| + 1 := by
      calc
        |x| = |(x - a) + a| := by rw [sub_add_cancel]
        _ ≤ |x - a| + |a| := abs_add_le ..
        _ ≤ _ := by linarith
    have hsq : x^2 ≤ (|a| + 1)^2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
    have hquad : y^2 / 2 ≤ (y - x)^2 + x^2 := by nlinarith [sq_nonneg (y - 2 * x)]
    have hex : -(y - x)^2 / (2 * (e : ℝ)) ≤ D + -b * y^2 := by
      dsimp [D, b]
      field_simp
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    calc
      _ ≤ gaussianPDFReal x e y * M := mul_le_mul_of_nonneg_left (hgM y) (gaussianPDFReal_nonneg _ _ _)
      _ ≤ (C * Real.exp (D + -b * y^2)) * M := by
        unfold gaussianPDFReal
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
          (by positivity)) ((abs_nonneg (g y)).trans (hgM y))
      _ = _ := by rw [Real.exp_add]; ring
  · exact (integrable_exp_neg_mul_sq (show 0 < b by dsimp [b]; positivity)).const_mul _
  · exact ae_of_all _ fun y => by
      apply Continuous.continuousAt
      unfold gaussianPDFReal
      fun_prop

private def tailPath (e : ℝ≥0) (p : ℝ × V) : W :=
  ⟨fun t => p.1 + p.2 (Real.toNNReal (t - e)),
    continuous_const.add (p.2.continuous.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const)))⟩

private theorem measurable_tailPath (e : ℝ≥0) : Measurable (tailPath e) :=
  measurable_by_eval fun t =>
    measurable_fst.add ((continuous_eval_const (Real.toNNReal (t - e))).measurable.comp measurable_snd)

private theorem tailPath_after {e : ℝ≥0} {w : W} {t : ℝ} (ht : (e : ℝ) ≤ t) :
    tailPath e (w e, future e w) t = w t := by
  change w e + (w ((e : ℝ) + (Real.toNNReal (t - e) : ℝ)) - w e) = w t
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht), show (e : ℝ) + (t - e) = t by ring]
  ring

private theorem tailPath_before {e : ℝ≥0} {w : W} {t : ℝ} (ht : t ≤ (e : ℝ)) :
    tailPath e (w e, future e w) t = w e := by
  change w e + (w ((e : ℝ) + (Real.toNNReal (t - e) : ℝ)) - w e) = w e
  rw [Real.toNNReal_eq_zero.mpr (sub_nonpos.mpr ht), NNReal.coe_zero, add_zero, sub_self, add_zero]

private theorem exitPair_tail {e : ℝ≥0} {w : W} {T R : ℝ} (heT : (e : ℝ) ≤ T)
    (hw : ∀ t ∈ Icc (0 : ℝ) (e : ℝ), |w t| < R) :
    exitPair T R (tailPath e (w e, future e w)) = exitPair T R w := by
  let v := tailPath e (w e, future e w)
  have hn (t : ℝ) (ht : 0 ≤ t) (h : |w t| = R ∨ |v t| = R) : (e : ℝ) ≤ t := by
    by_contra! hte
    rcases h with h | h
    · exact (hw t ⟨ht, hte.le⟩).ne h
    · exact (hw e ⟨e.2, le_rfl⟩).ne (by simpa [v, tailPath_before hte.le] using h)
  have hs : hitSet T R v = hitSet T R w := by
    ext t
    simp only [hitSet, mem_insert_iff, mem_ofPred_eq]
    constructor
    · rintro (h | ⟨ht, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ht, (tailPath_after (hn t ht (Or.inr h))) ▸ h⟩
    · rintro (h | ⟨ht, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ht, (tailPath_after (hn t ht (Or.inl h))).symm ▸ h⟩
  have htime : exitTime T R v = exitTime T R w := congrArg sInf hs
  have ht : (e : ℝ) ≤ exitTime T R w := by
    rcases exit_mem T R w (e.2.trans heT) with h | ⟨h, hR⟩
    · change exitTime T R w = T at h
      rwa [h]
    · exact hn _ h (Or.inl hR)
  change exitPair T R v = _
  unfold exitPair
  rw [htime, tailPath_after ht]


private def goodPrefix (e : ℝ≥0) (d : ℝ) : Set V :=
  {v | ∀ t ≤ e, |v t| ≤ d}

private theorem measurableSet_goodPrefix (e : ℝ≥0) (d : ℝ) :
    MeasurableSet (goodPrefix e d) := by
  have he : goodPrefix e d = ⋂ t : Iic e, {v : V | |v t.val| ≤ d} := by
    ext v
    simp only [goodPrefix, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iic]
  rw [he]
  exact (isClosed_iInter fun t : Iic e =>
    isClosed_le (continuous_eval_const t.val).abs continuous_const).measurableSet

private theorem small_badPrefix (ν : Measure V) [IsProbabilityMeasure ν]
    (h0 : ∀ᵐ v ∂ν, v 0 = 0) {d T δ : ℝ} (hd : 0 < d) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ e : ℝ≥0, e ≠ 0 ∧ (e : ℝ) ≤ T ∧ ν.real (goodPrefix e d)ᶜ < δ := by
  let e : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹
  have he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) := by
    simp only [e, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let F : ℕ → V → ℝ := fun n => (goodPrefix (e n) d)ᶜ.indicator (fun _ => 1)
  have hμ : Tendsto (fun n => ν.real (goodPrefix (e n) d)ᶜ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ v ∂ν, Tendsto (fun n => F n v) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [h0] with v hv
      obtain ⟨r, hr, habs⟩ := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := 0)) d hd
      apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually_lt_const hr] with n hn
      have hgood : v ∈ goodPrefix (e n) d := by
        intro t ht
        have hdist : dist t 0 < r := by
          change dist (t : ℝ) ((0 : ℝ≥0) : ℝ) < r
          rw [NNReal.coe_zero, Real.dist_eq, sub_zero]
          have ht0 : 0 ≤ (t : ℝ) := t.2
          rw [abs_of_nonneg ht0]
          exact (show (t : ℝ) ≤ e n from ht).trans_lt hn
        have hh := habs hdist
        rw [hv, Real.dist_eq, sub_zero] at hh
        exact hh.le
      exact (indicator_of_notMem (by simpa using hgood) _).symm
    have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := F) (f := fun _ => (0 : ℝ))
      (fun _ => (1 : ℝ))
      (fun n => ((measurable_const (a := (1 : ℝ))).indicator
        (measurableSet_goodPrefix _ _).compl).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun v => by
        by_cases hv : v ∈ (goodPrefix (e n) d)ᶜ <;> simp [F, hv, indicator_of_notMem, indicator_of_mem])
      hlim
    have hint (n : ℕ) : (∫ v, F n v ∂ν) = ν.real (goodPrefix (e n) d)ᶜ := by
      change (∫ v, (goodPrefix (e n) d)ᶜ.indicator (fun _ : V => (1 : ℝ)) v ∂ν) = _
      rw [integral_indicator (measurableSet_goodPrefix _ _).compl, setIntegral_const]
      simp
    simpa only [hint, integral_zero] using h
  obtain ⟨n, hnT, hnδ⟩ := ((he.eventually_lt_const hT).and (hμ.eventually_lt_const hδ)).exists
  exact ⟨e n, by dsimp [e]; positivity, hnT.le, hnδ⟩

private theorem tail_average {P : ℝ → Measure W} [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ x, IsPreBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) (P x))
    {e : ℝ≥0} (he : e ≠ 0) {f : W → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ w, |f w| ≤ M) :
    Continuous fun x => ∫ w, f (tailPath e (w e, future e w)) ∂P x := by
  let ν := (P 0).map (center 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_center 0).aemeasurable
  let K : ℝ × V → ℝ := f ∘ tailPath e
  have hK : Measurable K := hf.comp (measurable_tailPath e)
  let g : ℝ → ℝ := fun y => ∫ v, K (y, v) ∂ν
  have hg : StronglyMeasurable g := hK.stronglyMeasurable.integral_prod_right'
  have hgB (y : ℝ) : |g y| ≤ M := by
    rw [← Real.norm_eq_abs]
    change ‖∫ v, K (y, v) ∂ν‖ ≤ M
    have h : ∀ᵐ v ∂ν, ‖K (y, v)‖ ≤ M := ae_of_all _ fun v => hb _
    simpa using norm_integral_le_of_norm_le_const h
  convert continuous_gaussian_average he hg hgB using 1
  funext x
  have hMe : Measurable (fun w : W => w (e : ℝ)) := (continuous_eval_const (e : ℝ)).measurable
  have hI := (future_indep (hP x) e).map_prod_eq_prod_map_map hMe.aemeasurable
    (measurable_future e).aemeasurable
  have hL : (P x).map (fun w : W => w (e : ℝ)) = gaussianReal x e := by
    simpa using (gaussianReal_add_const ((hP x).hasLaw_eval e) x).map_eq
  have hN : (P x).map (future e) = ν := by
    apply map_path_eq (measurable_future e) (measurable_center 0) _ (hP 0)
    change IsPreBrownianReal (fun (t : ℝ≥0) w => w ((e : ℝ) + t) - w e) (P x)
    simpa only [NNReal.coe_add, sub_sub_sub_cancel_right] using (hP x).shift e
  have h_prod : Integrable K ((gaussianReal x e).prod ν) :=
    Integrable.of_bound hK.aestronglyMeasurable M (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hb _)
  change (∫ w, K (w e, future e w) ∂P x) = _
  rw [← integral_map (hMe.prodMk (measurable_future e)).aemeasurable hK.aestronglyMeasurable,
    hI, hL, hN, integral_prod K h_prod]

private theorem approximation_error {μ : Measure W} [IsProbabilityMeasure μ]
    {e : ℝ≥0} {d x M : ℝ} {f : W → ℝ} (hf : Measurable f)
    (hb : ∀ w, |f w| ≤ M)
    (heq : ∀ w, center x w ∈ goodPrefix e d → f w = f (tailPath e (w e, future e w))) :
    dist (∫ w, f w ∂μ) (∫ w, f (tailPath e (w e, future e w)) ∂μ) ≤
      2 * M * (μ.map (center x)).real (goodPrefix e d)ᶜ := by
  let G : W → ℝ := fun w => f (tailPath e (w e, future e w))
  let A := center x ⁻¹' (goodPrefix e d)ᶜ
  have hA : MeasurableSet A := (measurableSet_goodPrefix _ _).compl.preimage (measurable_center x)
  have hG : Measurable G := hf.comp ((measurable_tailPath e).comp
    ((continuous_eval_const (e : ℝ)).measurable.prodMk (measurable_future e)))
  have hif : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun w => by simpa using hb w)
  have hiG : Integrable G μ :=
    Integrable.of_bound hG.aestronglyMeasurable M (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact hb _)
  rw [Real.dist_eq, ← integral_sub hif hiG, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w, ‖f w - G w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, A.indicator (fun _ => 2 * M) w ∂μ := by
      refine integral_mono (hif.sub hiG).norm ((integrable_const _).indicator hA) ?_
      intro w
      by_cases hw : w ∈ A
      · rw [indicator_of_mem hw]
        exact (norm_sub_le _ _).trans (by
          simp only [Real.norm_eq_abs]
          have h1 := hb w
          have h2 : |G w| ≤ M := hb _
          linarith)
      · change ‖f w - G w‖ ≤ A.indicator (fun _ => 2 * M) w
        have hh : f w = G w := heq w (by simpa [A] using hw)
        rw [indicator_of_notMem hw, hh, sub_self, norm_zero]
    _ = 2 * M * (μ.map (center x)).real (goodPrefix e d)ᶜ := by
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm,
        measureReal_def (μ.map (center x)), Measure.map_apply (measurable_center x) (measurableSet_goodPrefix _ _).compl]
      rfl


private theorem continuous_exit_average {P : ℝ → Measure W} [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ x, IsPreBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) (P x))
    {T R : ℝ} (hT : 0 < T)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {M : ℝ} (hb : ∀ z, |u z| ≤ M) :
    ContinuousOn (fun x => ∫ w, u (exitPair T R w) ∂P x) (Ioo (-R) R) := by
  intro a ha
  have haR : |a| < R := abs_lt.mpr ha
  let d := (R - |a|) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  let ν := (P 0).map (center 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_center 0).aemeasurable
  have hν : ∀ᵐ v ∂ν, v 0 = 0 := by
    rw [ae_map_iff (measurable_center 0).aemeasurable]
    · exact (hP 0).eval_zero_ae_eq_zero
    · exact measurableSet_singleton _ |>.preimage (continuous_eval_const (0 : ℝ≥0)).measurable
  let f : W → ℝ := u ∘ exitPair T R
  have hf : Measurable f := hu.comp (measurable_exitPair hT.le)
  have hfB (w : W) : |f w| ≤ M := hb _
  let J := fun x => ∫ w, f w ∂P x
  change ContinuousWithinAt J _ a
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (0, 0))
  let δ := ε / (8 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδB : 2 * M * δ ≤ ε / 4 := by
    dsimp [δ]
    have hp : 0 < 8 * (M + 1) := by positivity
    apply (le_of_mul_le_mul_right · hp)
    field_simp
    nlinarith
  obtain ⟨e, he, heT, hbad⟩ := small_badPrefix ν hν hd hT hδ
  let A := fun x => ∫ w, f (tailPath e (w e, future e w)) ∂P x
  have hA : Continuous A := tail_average hP he hf hfB
  have happ (x : ℝ) (hx : dist x a < d) : dist (J x) (A x) ≤ ε / 4 := by
    have hxR : |x| ≤ |a| + d := by
      rw [Real.dist_eq] at hx
      calc
        |x| = |x - a + a| := by rw [sub_add_cancel]
        _ ≤ |x - a| + |a| := abs_add_le ..
        _ ≤ _ := by linarith
    have heq (w : W) (hw : center x w ∈ goodPrefix e d) :
        f w = f (tailPath e (w e, future e w)) := by
      have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (e : ℝ)) : |w t| < R := by
        have hh := hw ⟨t, ht.1⟩ (show (⟨t, ht.1⟩ : ℝ≥0) ≤ e from ht.2)
        change |w t - x| ≤ d at hh
        calc
          |w t| = |w t - x + x| := by rw [sub_add_cancel]
          _ ≤ |w t - x| + |x| := abs_add_le ..
          _ < R := by dsimp [d] at *; linarith
      change u (exitPair T R w) = u (exitPair T R (tailPath e (w e, future e w)))
      rw [exitPair_tail heT hs]
    have hmap : (P x).map (center x) = ν :=
      map_path_eq (measurable_center x) (measurable_center 0) (hP x) (hP 0)
    calc
      _ ≤ 2 * M * ν.real (goodPrefix e d)ᶜ := by
        rw [← hmap]
        exact approximation_error hf hfB heq
      _ ≤ 2 * M * δ := mul_le_mul_of_nonneg_left hbad.le (by positivity)
      _ ≤ _ := hδB
  obtain ⟨r, hr, hrA⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := a))
    (ε / 4) (by positivity)
  refine ⟨min d r, lt_min hd hr, fun x _ hx => ?_⟩
  have hxa := happ x (hx.trans_le (min_le_left _ _))
  have haa := happ a (by simpa using hd)
  have hAx := hrA (hx.trans_le (min_le_right _ _))
  have ht := dist_triangle4 (J x) (A x) (A a) (J a)
  rw [dist_comm (A a) (J a)] at ht
  linarith

private theorem measurable_boundary (T R : ℝ) : MeasurableSet (boundary T R) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_snd.abs measurable_const).inter
        ((measurableSet_eq_fun measurable_fst measurable_const).union
          (measurableSet_eq_fun measurable_snd.abs measurable_const))))

private theorem bounded_payoffs {P : ℝ → Measure W} [∀ x, IsProbabilityMeasure (P x)]
    (hP : ∀ x, IsPreBrownianReal (fun (t : ℝ≥0) (w : W) => w t - x) (P x))
    {T R : ℝ} (hT : 0 < T) :
    (∀ x ∈ Ioo (-R) R, ∀ᵐ w ∂P x, exitPair T R w ∈ boundary T R) ∧
    ∀ u : ℝ × ℝ → ℝ, ContinuousOn u (boundary T R) →
      (∃ M : ℝ, ∀ z ∈ boundary T R, |u z| ≤ M) →
      (∀ x ∈ Ioo (-R) R, Integrable (fun w => u (exitPair T R w)) (P x)) ∧
      ContinuousOn (fun x => ∫ w, u (exitPair T R w) ∂P x) (Ioo (-R) R) := by
  classical
  have hs (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      ∀ᵐ w ∂P x, exitPair T R w ∈ boundary T R := by
    filter_upwards [(hP x).eval_zero_ae_eq_zero] with w hw
    apply exit_in_boundary hT
    change w 0 - x = 0 at hw
    rw [sub_eq_zero.mp hw]
    exact abs_lt.mpr hx
  refine ⟨hs, fun u hu ⟨M, hM⟩ => ?_⟩
  let U := (boundary T R).piecewise u (fun _ => 0)
  have hU : Measurable U :=
    hu.measurable_piecewise continuousOn_const (measurable_boundary T R)
  have hUB (z : ℝ × ℝ) : |U z| ≤ max M 0 := by
    by_cases hz : z ∈ boundary T R
    · rw [show U z = (boundary T R).piecewise u (fun _ => 0) z by rfl, piecewise_eq_of_mem _ _ _ hz]
      exact (hM z hz).trans (le_max_left _ _)
    · rw [show U z = (boundary T R).piecewise u (fun _ => 0) z by rfl, piecewise_eq_of_notMem _ _ _ hz, abs_zero]
      exact le_max_right _ _
  have heq (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      (fun w => U (exitPair T R w)) =ᵐ[P x] fun w => u (exitPair T R w) := by
    filter_upwards [hs x hx] with w hw
    exact piecewise_eq_of_mem _ _ _ hw
  constructor
  · intro x hx
    refine (Integrable.of_bound (hU.comp (measurable_exitPair hT.le)).aestronglyMeasurable
      (max M 0) (ae_of_all _ fun w => ?_)).congr (heq x hx)
    exact hUB (exitPair T R w)
  · exact (continuous_exit_average hP hT hU hUB).congr
      (fun x hx => integral_congr_ae (heq x hx).symm)


open Real in
private lemma gaussian_mass (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (√(2 * π * t))⁻¹ * exp (-(2 / (t : ℝ))) ≤
      (gaussianReal 0 t).real (Icc 1 2) := by
  have hn : t ≠ 0 := by intro he; simp [he] at ht
  rw [Measure.real, gaussianReal_apply_eq_integral _ hn,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  let c := (√(2 * π * t))⁻¹ * exp (-(2 / (t : ℝ)))
  calc
    _ = ∫ _x in Icc (1 : ℝ) 2, c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num [c]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_
      intro x hx
      unfold c gaussianPDFReal
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      rw [sub_zero]
      field_simp
      nlinarith [hx.1, hx.2]

open Real in
private theorem unbounded_payoff {μ : Measure W} [IsProbabilityMeasure μ]
    (hB : IsPreBrownianReal (fun (s : ℝ≥0) (w : W) => w s) μ) :
    ∃ u : ℝ × ℝ → ℝ, ContinuousOn u (boundary 1 1) ∧
      ¬ Integrable (fun w => u (exitPair 1 1 w)) μ := by
  let u : ℝ × ℝ → ℝ := fun z => exp (2 / z.1)
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    exact continuous_exp.continuousAt.comp_continuousWithinAt
      (f := fun z : ℝ × ℝ => 2 / z.1)
      (continuousWithinAt_const.div continuous_fst.continuousWithinAt hz.1.ne')
  let f : W → ℝ := fun w => u (exitPair 1 1 w)
  change ¬ Integrable f μ
  intro hi
  have hf : ∀ w, 0 ≤ f w := fun _ => (exp_pos _).le
  let a := (∫ w, f w ∂μ) + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (integral_nonneg hf) one_pos
  let t : ℝ≥0 := ⟨(a⁻¹ ^ 2) / (2 * π), by positivity⟩
  have ht : 0 < (t : ℝ) := by change 0 < a⁻¹ ^ 2 / (2 * π); positivity
  have he : (√(2 * π * t))⁻¹ = a := by
    have he' : 2 * π * (t : ℝ) = a⁻¹ ^ 2 := by
      change 2 * π * (a⁻¹ ^ 2 / (2 * π)) = _
      field_simp
    rw [he', sqrt_sq (by positivity), inv_inv]
  let A := {w : W | w t ∈ Icc (1 : ℝ) 2}
  have hm : MeasurableSet A :=
    measurableSet_Icc.preimage (continuous_eval_const (t : ℝ)).measurable
  have hl : μ A = gaussianReal 0 t (Icc 1 2) :=
    (hB.hasLaw_eval t).measure_eq (p := fun x => x ∈ Icc 1 2) measurableSet_Icc
  have hp : a * exp (-(2 / (t : ℝ))) ≤ μ.real A := by
    rw [Measure.real, hl, ← he]
    exact gaussian_mass t ht
  have hle : a ≤ ∫ w, f w ∂μ := by
    calc
      a = a * exp (-(2 / (t : ℝ))) * exp (2 / (t : ℝ)) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ μ.real A * exp (2 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_right hp (exp_pos _).le
      _ = ∫ _w in A, exp (2 / (t : ℝ)) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in A, f w ∂μ := by
        refine setIntegral_mono_on_ae (integrable_const _) hi.integrableOn hm ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
        intro hwA
        have hw0 : w 0 = 0 := hw
        have hpos : 0 < exitTime 1 1 w := (exit_in_boundary one_pos
          (show |w 0| < 1 by rw [hw0, abs_zero]; norm_num)).1
        obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc ht.le w.continuous.continuousOn
          (show (1 : ℝ) ∈ Icc (w 0) (w t) from ⟨by rw [hw0]; norm_num, hwA.1⟩)
        have hst : exitTime 1 1 w ≤ (t : ℝ) :=
          (csInf_le (hit_bddBelow 1 1 w zero_le_one)
            (show s ∈ hitSet 1 1 w from Or.inr ⟨hs.1, by simp [hs1]⟩)).trans hs.2
        exact exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hpos hst)
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hf)
  exact (not_lt_of_ge hle) (lt_add_one _)

end

end OMA.P_mo_486041_c3

open OMA.P_mo_486041_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_486041_c3.main := by
  intro P inst hB
  refine ⟨fun T R hT _ => bounded_payoffs (fun x => (hB x).toIsPreBrownianReal) hT, ?_⟩
  exact unbounded_payoff (μ := P 0) (by simpa using (hB 0).toIsPreBrownianReal)
