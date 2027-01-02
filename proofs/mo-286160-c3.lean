import OMAStatements.S_mo_286160_c3

/-!
Proof of `OMA.S_mo_286160_c3.main`.
The proofs of the first two conjuncts (chain rule and sharpness counterexample)
reuse the helper structure from `mo-286160-c2`.
The third conjunct establishes the exact pointwise-multiplier Newton derivative
on `L^2 → L^p` (`1 ≤ p < 2`) on any finite measure space.
The fourth conjunct proves nonexistence on any nonempty open set of `L^2` for
`L^2 → L^p` (`2 ≤ p < ∞`) via Baire category and nowhere Frechet differentiability,
and proves pointwise failure of the multiplier field on `L^2 → L^2` at every point.
-/

namespace OMA.P_mo_286160_c3

open Filter Asymptotics MeasureTheory OMA.S_mo_286160_c3
open scoped Topology ENNReal

/-! Part 1 and 2: Chain rule and counterexample (from `mo-286160-c2`) -/

private theorem exactField {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x : E) :
    ∃ A : E → E →L[ℝ] E, ∀ z, A z (z - x) = f z - f x := by
  have h : ∀ z, ∃ T : E →L[ℝ] E, T (z - x) = f z - f x := by
    intro z
    by_cases e : z = x
    · exact ⟨0, by simp [e]⟩
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr e)
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (z - x) hn
    refine ⟨φ.smulRight (‖z - x‖⁻¹ • (f z - f x)), ?_⟩
    simp [ContinuousLinearMap.smulRight_apply, hφ, smul_smul, hn]
  choose A hA using h
  exact ⟨A, hA⟩

private theorem ofExact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} {A : E → E →L[ℝ] E}
    (h : ∀ᶠ z in 𝓝 x, A z (z - x) = f z - f x) : NewtonAt f A x := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h] with z hz
  simp only [hz, sub_self, norm_zero]
  positivity

private theorem part1 :
    ∀ {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (f : X → Y) (g : Y → Z) (A : X → X →L[ℝ] Y) (B : Y → Y →L[ℝ] Z) (x : X),
      NewtonAt f A x → NewtonAt g B (f x) →
      (fun z => f z - f x) =O[𝓝 x] (fun z => z - x) →
      (∃ C : ℝ, ∀ᶠ y in 𝓝 (f x), ‖B y‖ ≤ C) →
      NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) x := by
  intro X Y Z _ _ _ _ _ _ f g A B x hf hg hd hb
  unfold NewtonAt at *
  have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    have h := hd.trans_tendsto (by simpa using
      (show Tendsto (fun z : X => z) (𝓝 x) (𝓝 x) from tendsto_id).sub_const x)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h.norm)
  obtain ⟨C, hC⟩ := hb
  let r := fun z => f z - f x - A z (z - x)
  have hB : (fun z => B (f z) (r z)) =O[𝓝 x] r := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [ht.eventually hC] with z hz
    exact ((B (f z)).le_opNorm (r z)).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  apply (((hg.comp_tendsto ht).trans_isBigO hd).add
    (hB.trans_isLittleO hf)).congr' _ (EventuallyEq.refl _ _)
  filter_upwards with z
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, r, map_sub]
  abel

private theorem part2 :
    ∃ (f g : ℝ → ℝ) (A B : ℝ → ℝ →L[ℝ] ℝ),
      NewtonAt f A 0 ∧ NewtonAt g B (f 0) ∧
      ¬ NewtonAt (g ∘ f) (fun z => (B (f z)).comp (A z)) 0 := by
  let f := fun t : ℝ => if t = 0 then (0 : ℝ) else 1
  let B := fun t : ℝ => if t = 1 then (0 : ℝ →L[ℝ] ℝ) else ContinuousLinearMap.id ℝ ℝ
  obtain ⟨A, hA⟩ := exactField f 0
  refine ⟨f, id, A, B, ofExact (Eventually.of_forall hA), ofExact ?_, ?_⟩
  · have he : f 0 ≠ 1 := by simp [f]
    filter_upwards [eventually_ne_nhds he] with z hz
    simp [B, hz]
  · intro h
    have he := isLittleO_iff.mp h (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨z, ⟨hz, hs⟩, hn⟩ := ((he.and (Metric.ball_mem_nhds (0 : ℝ)
      (show (0 : ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have hn' : z ≠ 0 := hn
    simp [B, f, hn'] at hz
    exact (not_le_of_gt (by simpa [Metric.mem_ball, Real.dist_eq] using hs : |z| < 1)) hz

/-! Scalar properties of `clip` and `clipDeriv` -/

private lemma continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

private lemma abs_clip_le_one (t : ℝ) : |clip t| ≤ 1 := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma abs_clip_le_abs (t : ℝ) : |clip t| ≤ |t| := by
  unfold clip
  rw [abs_le]
  have h1 := le_abs_self t
  have h2 := neg_le_abs t
  have h3 := abs_nonneg t
  constructor
  · exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · exact max_le (by linarith) (min_le_of_right_le h1)

private lemma abs_clip_sub_clip_le (s t : ℝ) : |clip s - clip t| ≤ |s - t| := by
  unfold clip
  rcases le_total s 1 with hs1 | hs1 <;> rcases le_total t 1 with ht1 | ht1 <;>
    rcases le_total (-1) s with hs2 | hs2 <;> rcases le_total (-1) t with ht2 | ht2 <;>
    simp only [min_eq_right, min_eq_left, max_eq_right, max_eq_left, hs1, ht1, hs2, ht2,
      (by linarith : (-1 : ℝ) ≤ 1)] <;>
    rw [abs_le] <;>
    constructor <;>
    linarith [le_abs_self (s - t), neg_le_abs (s - t)]

private lemma abs_clip_sub_clip_le_two (s t : ℝ) : |clip s - clip t| ≤ 2 := by
  calc |clip s - clip t| ≤ |clip s| + |clip t| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_clip_le_one s) (abs_clip_le_one t)
    _ = 2 := by norm_num

private lemma measurable_clipDeriv (cNeg cPos : ℝ) : Measurable (clipDeriv cNeg cPos) := by
  unfold clipDeriv
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const measurable_const

private noncomputable def slopeBound (cNeg cPos : ℝ) : ℝ :=
  max 1 (max |cNeg| |cPos|)

private lemma one_le_slopeBound (cNeg cPos : ℝ) : 1 ≤ slopeBound cNeg cPos :=
  le_max_left _ _

private lemma abs_clipDeriv_le (cNeg cPos t : ℝ) :
    |clipDeriv cNeg cPos t| ≤ slopeBound cNeg cPos := by
  unfold clipDeriv slopeBound
  split_ifs
  · simp [le_max_of_le_left zero_le_one]
  · exact le_max_of_le_right (le_max_left _ _)
  · simp [le_max_left]
  · exact le_max_of_le_right (le_max_right _ _)
  · simp [le_max_of_le_left zero_le_one]

private noncomputable def kinkDist (t : ℝ) : ℝ :=
  if |t| = 1 then 2 else min |t - 1| |t + 1|

private lemma kinkDist_pos (t : ℝ) : 0 < kinkDist t := by
  unfold kinkDist
  split_ifs with h
  · norm_num
  · refine lt_min ?_ ?_
    · rw [abs_pos, sub_ne_zero]
      intro ht
      apply h
      simp [ht]
    · rw [abs_pos]
      intro ht
      apply h
      have : t = -1 := by linarith
      simp [this]

private lemma measurable_kinkDist : Measurable kinkDist := by
  unfold kinkDist
  refine Measurable.ite (measurableSet_eq_fun (continuous_abs.measurable) measurable_const)
    measurable_const ?_
  exact (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).min
    (continuous_abs.measurable.comp (measurable_id.add measurable_const))

private lemma clip_eq_neg_one_of_lt {t : ℝ} (ht : t < -1) : clip t = -1 := by
  unfold clip
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma clip_eq_self_of_mem {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : clip t = t := by
  unfold clip
  rw [min_eq_right h2, max_eq_right h1]

private lemma clip_eq_one_of_gt {t : ℝ} (ht : 1 < t) : clip t = 1 := by
  unfold clip
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma clipDeriv_eq_zero_of_lt (cNeg cPos : ℝ) {t : ℝ} (ht : t < -1) :
    clipDeriv cNeg cPos t = 0 := by
  unfold clipDeriv
  simp [ht]

private lemma clipDeriv_eq_one_of_mem (cNeg cPos : ℝ) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    clipDeriv cNeg cPos t = 1 := by
  unfold clipDeriv
  have h1' : ¬ t < -1 := not_lt.mpr (le_of_lt h1)
  have h2' : t ≠ -1 := ne_of_gt h1
  simp [h1', h2', h2]

private lemma clipDeriv_eq_zero_of_gt (cNeg cPos : ℝ) {t : ℝ} (ht : 1 < t) :
    clipDeriv cNeg cPos t = 0 := by
  unfold clipDeriv
  have h1 : ¬ t < -1 := by linarith
  have h2 : t ≠ -1 := by linarith
  have h3 : ¬ t < 1 := by linarith
  have h4 : t ≠ 1 := by linarith
  simp [h1, h2, h3, h4]

private lemma clip_residual_eq_zero_of_lt_kinkDist (cNeg cPos t s : ℝ)
    (h : |s - t| < kinkDist t) :
    clip s - clip t - clipDeriv cNeg cPos s * (s - t) = 0 := by
  rcases lt_trichotomy t (-1) with ht_lt | rfl | ht_gt
  · have hd : kinkDist t = min |t - 1| |t + 1| := by
      unfold kinkDist; rw [if_neg]; intro habs
      rw [abs_of_neg (by linarith)] at habs; linarith
    rw [hd] at h
    have hs : s < -1 := by
      have h1 : |s - t| < |t + 1| := lt_of_lt_of_le h (min_le_right _ _)
      rw [abs_of_neg (show t + 1 < 0 by linarith), abs_lt] at h1
      linarith
    rw [clip_eq_neg_one_of_lt hs, clip_eq_neg_one_of_lt ht_lt,
      clipDeriv_eq_zero_of_lt cNeg cPos hs]
    ring
  · have hd : kinkDist (-1) = 2 := by unfold kinkDist; simp
    rw [hd, abs_lt] at h
    rcases lt_trichotomy s (-1) with hs_lt | rfl | hs_gt
    · rw [clip_eq_neg_one_of_lt hs_lt, clip_eq_self_of_mem (by norm_num) (by norm_num),
        clipDeriv_eq_zero_of_lt cNeg cPos hs_lt]
      ring
    · ring
    · have hs1 : s < 1 := by linarith
      rw [clip_eq_self_of_mem (le_of_lt hs_gt) (le_of_lt hs1),
        clip_eq_self_of_mem (by norm_num) (by norm_num),
        clipDeriv_eq_one_of_mem cNeg cPos hs_gt hs1]
      ring
  · rcases lt_trichotomy t 1 with ht1_lt | rfl | ht1_gt
    · have hd : kinkDist t = min |t - 1| |t + 1| := by
        unfold kinkDist; rw [if_neg]; intro habs
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> linarith
      rw [hd] at h
      have h1 : |s - t| < |t - 1| := lt_of_lt_of_le h (min_le_left _ _)
      have h2 : |s - t| < |t + 1| := lt_of_lt_of_le h (min_le_right _ _)
      rw [abs_of_neg (show t - 1 < 0 by linarith), abs_lt] at h1
      rw [abs_of_pos (show 0 < t + 1 by linarith), abs_lt] at h2
      have hs_lo : -1 < s := by linarith
      have hs_hi : s < 1 := by linarith
      rw [clip_eq_self_of_mem (le_of_lt hs_lo) (le_of_lt hs_hi),
        clip_eq_self_of_mem (le_of_lt ht_gt) (le_of_lt ht1_lt),
        clipDeriv_eq_one_of_mem cNeg cPos hs_lo hs_hi]
      ring
    · have hd : kinkDist 1 = 2 := by unfold kinkDist; simp
      rw [hd, abs_lt] at h
      rcases lt_trichotomy s 1 with hs_lt | rfl | hs_gt
      · have hs_lo : -1 < s := by linarith
        rw [clip_eq_self_of_mem (le_of_lt hs_lo) (le_of_lt hs_lt),
          clip_eq_self_of_mem (by norm_num) (by norm_num),
          clipDeriv_eq_one_of_mem cNeg cPos hs_lo hs_lt]
        ring
      · ring
      · rw [clip_eq_one_of_gt hs_gt, clip_eq_self_of_mem (by norm_num) (by norm_num),
          clipDeriv_eq_zero_of_gt cNeg cPos hs_gt]
        ring
    · have hd : kinkDist t = min |t - 1| |t + 1| := by
        unfold kinkDist; rw [if_neg]; intro habs
        rw [abs_of_pos (by linarith)] at habs; linarith
      rw [hd] at h
      have hs : 1 < s := by
        have h1 : |s - t| < |t - 1| := lt_of_lt_of_le h (min_le_left _ _)
        rw [abs_of_pos (show 0 < t - 1 by linarith), abs_lt] at h1
        linarith
      rw [clip_eq_one_of_gt hs, clip_eq_one_of_gt ht1_gt,
        clipDeriv_eq_zero_of_gt cNeg cPos hs]
      ring

private lemma abs_clip_residual_le (cNeg cPos t s : ℝ) :
    |clip s - clip t - clipDeriv cNeg cPos s * (s - t)| ≤
      (1 + slopeBound cNeg cPos) * |s - t| := by
  calc |clip s - clip t - clipDeriv cNeg cPos s * (s - t)|
      ≤ |clip s - clip t| + |clipDeriv cNeg cPos s * (s - t)| := abs_sub _ _
    _ = |clip s - clip t| + |clipDeriv cNeg cPos s| * |s - t| := by rw [abs_mul]
    _ ≤ |s - t| + slopeBound cNeg cPos * |s - t| :=
        add_le_add (abs_clip_sub_clip_le s t)
          (mul_le_mul_of_nonneg_right (abs_clipDeriv_le cNeg cPos s) (abs_nonneg _))
    _ = (1 + slopeBound cNeg cPos) * |s - t| := by ring

/-! Part 3: Positive result on `L^2 → L^p` (`1 ≤ p < 2`) on finite measure spaces -/

private lemma eLpNorm_le_mul_rpow_of_le_two {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (s.indicator f) p μ ≤
      eLpNorm f 2 μ * (μ s) ^ (1 / p.toReal - 1 / 2) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) hp2 hf.restrict
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h1
  calc eLpNorm f p (μ.restrict s)
      ≤ eLpNorm f 2 (μ.restrict s) * μ s ^ (1 / p.toReal - 1 / 2) := h1
    _ ≤ eLpNorm f 2 μ * μ s ^ (1 / p.toReal - 1 / 2) := by
        gcongr
        exact Measure.restrict_le_self

private lemma part3 :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (p : ℝ≥0∞) [Fact (1 ≤ p)], p < 2 →
      ∃ F : Lp ℝ 2 μ → Lp ℝ p μ,
        (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) ∧
        ∀ cNeg cPos : ℝ,
          ∃ G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ,
            (∀ v h, ∀ᵐ w ∂μ, (G v h) w = clipDeriv cNeg cPos (v w) * h w) ∧
            (∃ C : ℝ, ∀ v, ‖G v‖ ≤ C) ∧
            (∀ u, NewtonAt F G u) := by
  intro Ω _ μ _ p hpFact hp2
  have hp1 : 1 ≤ p := hpFact.out
  have hp_le2 : p ≤ 2 := le_of_lt hp2
  have hp_ne_top : p ≠ ⊤ := ne_top_of_lt hp2
  have hp_toReal_ge1 : (1 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_ne_top hp1
    simpa using this
  have hp_toReal_lt2 : p.toReal < 2 := by
    have := (ENNReal.toReal_lt_toReal hp_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr hp2
    simpa using this
  have hp_toReal_pos : 0 < p.toReal := by linarith
  have hq_pos : 0 < 1 / p.toReal - 1 / 2 := by
    rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 2) hp_toReal_pos]
    exact hp_toReal_lt2
  let q : ℝ := 1 / p.toReal - 1 / 2
  have hmemF : ∀ u : Lp ℝ 2 μ, MemLp (fun w => clip (u w)) p μ := by
    intro u
    refine (memLp_const (1 : ℝ)).mono (continuous_clip.comp_aestronglyMeasurable (Lp.memLp u).1) ?_
    filter_upwards with w
    simpa [Real.norm_eq_abs] using abs_clip_le_one (u w)
  let F : Lp ℝ 2 μ → Lp ℝ p μ := fun u => (hmemF u).toLp _
  refine ⟨F, fun u => (hmemF u).coeFn_toLp, ?_⟩
  intro cNeg cPos
  let M : ℝ := slopeBound cNeg cPos
  have hM_ge1 : 1 ≤ M := one_le_slopeBound cNeg cPos
  have hM_pos : 0 < M := by linarith
  have hmemG : ∀ (v h : Lp ℝ 2 μ), MemLp (fun w => clipDeriv cNeg cPos (v w) * h w) p μ := by
    intro v h
    have h_meas : AEStronglyMeasurable (fun w => clipDeriv cNeg cPos (v w) * h w) μ :=
      ((measurable_clipDeriv cNeg cPos).comp_aemeasurable (Lp.memLp v).1.aemeasurable).aestronglyMeasurable.mul
        (Lp.memLp h).1
    refine ((Lp.memLp h).mono_exponent hp_le2).const_mul M |>.mono h_meas ?_
    filter_upwards with w
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_right (abs_clipDeriv_le cNeg cPos (v w)) (abs_nonneg _)
  let C : ℝ := M * (μ Set.univ).toReal ^ q
  have hC_nonneg : 0 ≤ C := by positivity
  have hG_bound : ∀ (v h : Lp ℝ 2 μ), ‖(hmemG v h).toLp _‖ ≤ C * ‖h‖ := by
    intro v h
    rw [Lp.norm_def, Lp.norm_def]
    have h_eLp : eLpNorm ((hmemG v h).toLp _) p μ ≤
        ENNReal.ofReal M * (eLpNorm h 2 μ * (μ Set.univ) ^ q) := by
      calc eLpNorm ((hmemG v h).toLp _) p μ
          = eLpNorm (fun w => clipDeriv cNeg cPos (v w) * h w) p μ :=
            eLpNorm_congr_ae (hmemG v h).coeFn_toLp
        _ ≤ eLpNorm (M • (h : Ω → ℝ)) p μ := by
            refine eLpNorm_mono_ae ?_
            filter_upwards with w
            simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hM_pos]
            exact mul_le_mul_of_nonneg_right (abs_clipDeriv_le cNeg cPos (v w)) (abs_nonneg _)
        _ = ENNReal.ofReal M * eLpNorm h p μ := by
            rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (le_of_lt hM_pos)]
        _ ≤ ENNReal.ofReal M * (eLpNorm h 2 μ * (μ Set.univ) ^ q) := by
            gcongr
            have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le2 (Lp.memLp h).1
            simpa [q, ENNReal.toReal_ofNat] using hle
    have h_fin1 : eLpNorm h 2 μ ≠ ⊤ := ne_of_lt (Lp.memLp h).2
    have h_fin2 : (μ Set.univ) ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (le_of_lt hq_pos) (measure_ne_top μ Set.univ)
    have h_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top h_fin1 h_fin2)) h_eLp
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hM_pos),
      ← ENNReal.toReal_rpow] at h_toReal
    calc (eLpNorm ((hmemG v h).toLp _) p μ).toReal
        ≤ M * ((eLpNorm h 2 μ).toReal * (μ Set.univ).toReal ^ q) := h_toReal
      _ = C * (eLpNorm h 2 μ).toReal := by simp only [C]; ring
  let G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ := fun v =>
    LinearMap.mkContinuous
      { toFun := fun h => (hmemG v h).toLp _
        map_add' := fun h₁ h₂ => by
          apply Lp.ext
          filter_upwards [(hmemG v (h₁ + h₂)).coeFn_toLp, (hmemG v h₁).coeFn_toLp,
            (hmemG v h₂).coeFn_toLp, Lp.coeFn_add ((hmemG v h₁).toLp _) ((hmemG v h₂).toLp _),
            Lp.coeFn_add h₁ h₂] with w hw1 hw2 hw3 hw4 hw5
          simp only [hw1, hw4, Pi.add_apply, hw2, hw3, hw5]
          ring
        map_smul' := fun c h => by
          apply Lp.ext
          filter_upwards [(hmemG v (c • h)).coeFn_toLp, (hmemG v h).coeFn_toLp,
            Lp.coeFn_smul c ((hmemG v h).toLp _), Lp.coeFn_smul c h] with w hw1 hw2 hw3 hw4
          simp only [RingHom.id_apply, hw1, hw3, Pi.smul_apply, smul_eq_mul, hw2, hw4]
          ring }
      C (fun h => hG_bound v h)
  refine ⟨G, fun v h => (hmemG v h).coeFn_toLp, ⟨C, fun v => LinearMap.mkContinuous_norm_le _ hC_nonneg _⟩, ?_⟩
  intro u
  rw [NewtonAt, isLittleO_iff]
  intro ε hε
  let M1 : ℝ := 1 + M
  have hM1_pos : 0 < M1 := by positivity
  let η : ℝ := (ε / M1) ^ (1 / q)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hε hM1_pos) _
  have hη_bound : M1 * η ^ q = ε := by
    dsimp only [η]
    rw [← Real.rpow_mul (le_of_lt (div_pos hε hM1_pos)), one_div_mul_cancel (ne_of_gt hq_pos),
      Real.rpow_one, mul_div_cancel₀ _ (ne_of_gt hM1_pos)]
  let u₀ : Ω → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu₀_ae : u =ᵐ[μ] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  let A : ℕ → Set Ω := fun n => { w | kinkDist (u₀ w) < 1 / (n + 1 : ℝ) }
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt (measurable_kinkDist.comp hu₀_meas) measurable_const
  have hA_anti : Antitone A := by
    intro m n hmn w hw
    dsimp only [A, Set.mem_setOf_eq] at hw ⊢
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
      gcongr
    exact lt_of_lt_of_le hw hle
  have hA_inter : (⋂ n, A n) = ∅ := by
    ext w
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_setOf_eq, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (kinkDist_pos (u₀ w))
    exact ⟨n, le_of_lt hn⟩
  have hA_tendsto : Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun n => (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top μ (A 0)⟩
    rw [hA_inter, measure_empty] at ht
    exact ht.congr fun _ => rfl
  have hA_ev : ∀ᶠ n in atTop, μ (A n) < ENNReal.ofReal (η / 2) :=
    hA_tendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη_pos)))
  obtain ⟨N, hN⟩ := hA_ev.exists
  let δ₀ : ℝ := 1 / (N + 1 : ℝ)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let r : ℝ := δ₀ * Real.sqrt (η / 2)
  have hr_pos : 0 < r := mul_pos hδ₀_pos (Real.sqrt_pos.mpr (half_pos hη_pos))
  filter_upwards [Metric.ball_mem_nhds u hr_pos] with z hz
  have hzu_lt : ‖z - u‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  let h₀ : Ω → ℝ := (Lp.aestronglyMeasurable (z - u)).mk ⇑(z - u)
  have hh₀_meas : Measurable h₀ :=
    (Lp.aestronglyMeasurable (z - u)).stronglyMeasurable_mk.measurable
  have hh₀_ae : (z - u : Lp ℝ 2 μ) =ᵐ[μ] h₀ := (Lp.aestronglyMeasurable (z - u)).ae_eq_mk
  let E : Set Ω := { w | kinkDist (u₀ w) ≤ |h₀ w| }
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_kinkDist.comp hu₀_meas) (continuous_abs.measurable.comp hh₀_meas)
  let Bset : Set Ω := { w | δ₀ ≤ |h₀ w| }
  have hE_sub : E ⊆ A N ∪ Bset := by
    intro w hw
    by_cases hA : w ∈ A N
    · exact Or.inl hA
    · refine Or.inr ?_
      have hA' : δ₀ ≤ kinkDist (u₀ w) := not_lt.mp hA
      have hw' : kinkDist (u₀ w) ≤ |h₀ w| := hw
      exact le_trans hA' hw'
  have hB_meas_bound : μ Bset ≤ ENNReal.ofReal (η / 2) := by
    have hmarkov := mul_meas_ge_le_pow_eLpNorm' (μ := μ) (p := 2) (by norm_num) (by norm_num)
      hh₀_meas.aestronglyMeasurable (ENNReal.ofReal δ₀)
    have hset_eq : { w | ENNReal.ofReal δ₀ ≤ ‖h₀ w‖ₑ } = Bset := by
      ext w
      simp only [Set.mem_setOf_eq, Bset, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    rw [hset_eq, ENNReal.toReal_ofNat] at hmarkov
    have heLp_eq : eLpNorm h₀ 2 μ = eLpNorm (z - u) 2 μ := eLpNorm_congr_ae hh₀_ae.symm
    rw [heLp_eq] at hmarkov
    have h_eLp_le : eLpNorm (z - u) 2 μ ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal (ne_of_lt (Lp.memLp (z - u)).2), ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hzu_lt)
    have h1 : ENNReal.ofReal δ₀ ^ (2 : ℝ) * μ Bset ≤ ENNReal.ofReal r ^ (2 : ℝ) :=
      hmarkov.trans (ENNReal.rpow_le_rpow h_eLp_le (by norm_num))
    rw [ENNReal.ofReal_rpow_of_pos hδ₀_pos, ENNReal.ofReal_rpow_of_pos hr_pos] at h1
    have hr2 : r ^ (2 : ℝ) = δ₀ ^ (2 : ℝ) * (η / 2) := by
      dsimp only [r]
      rw [Real.mul_rpow (le_of_lt hδ₀_pos) (Real.sqrt_nonneg _)]
      congr 1
      norm_cast
      exact Real.sq_sqrt (le_of_lt (half_pos hη_pos))
    rw [hr2, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hδ₀_pos) _)] at h1
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hδ₀_pos _)).ne' ENNReal.ofReal_ne_top).mp h1
  have hE_bound : μ E ≤ ENNReal.ofReal η := by
    calc μ E ≤ μ (A N ∪ Bset) := measure_mono hE_sub
      _ ≤ μ (A N) + μ Bset := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          add_le_add (le_of_lt hN) hB_meas_bound
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (le_of_lt (half_pos hη_pos)) (le_of_lt (half_pos hη_pos))]
          ring_nf
  have hres_ae : ∀ᵐ w ∂μ,
      ‖(F z - F u - G z (z - u)) w‖ ≤ ‖M1 • E.indicator h₀ w‖ := by
    filter_upwards [Lp.coeFn_sub (F z - F u) (G z (z - u)), Lp.coeFn_sub (F z) (F u),
      (hmemF z).coeFn_toLp, (hmemF u).coeFn_toLp, (hmemG z (z - u)).coeFn_toLp,
      Lp.coeFn_sub z u, hu₀_ae, hh₀_ae] with w hw1 hw2 hwFz hwFu hwG hwzu hwu hwh
    have hz_eq : z w = u₀ w + h₀ w := by
      have : z w - u w = h₀ w := by
        change (⇑z - ⇑u) w = h₀ w
        rw [← hwzu]
        exact hwh
      linarith [hwu]
    dsimp only [F, G, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at hw1 hw2 ⊢
    simp only [hw1, Pi.sub_apply, hw2, hwFz, hwFu, hwG, hwu, hwh, hz_eq,
      Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hM1_pos]
    by_cases hwE : w ∈ E
    · rw [Set.indicator_of_mem hwE]
      have hle := abs_clip_residual_le cNeg cPos (u₀ w) (u₀ w + h₀ w)
      simpa [M1, M] using hle
    · rw [Set.indicator_of_notMem hwE, abs_zero, mul_zero]
      have hwE' : |h₀ w| < kinkDist (u₀ w) := lt_of_not_ge hwE
      have hzero := clip_residual_eq_zero_of_lt_kinkDist cNeg cPos (u₀ w) (u₀ w + h₀ w)
        (by simpa using hwE')
      have : clip (u₀ w + h₀ w) - clip (u₀ w) - clipDeriv cNeg cPos (u₀ w + h₀ w) * h₀ w = 0 := by
        simpa using hzero
      simp [this]
  rw [Lp.norm_def, Lp.norm_def]
  have h_eLp_res : eLpNorm (F z - F u - G z (z - u)) p μ ≤
      ENNReal.ofReal M1 * (eLpNorm (z - u) 2 μ * ENNReal.ofReal η ^ q) := by
    calc eLpNorm (F z - F u - G z (z - u)) p μ
        ≤ eLpNorm (M1 • E.indicator h₀) p μ := eLpNorm_mono_ae hres_ae
      _ = ENNReal.ofReal M1 * eLpNorm (E.indicator h₀) p μ := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (le_of_lt hM1_pos)]
      _ ≤ ENNReal.ofReal M1 * (eLpNorm h₀ 2 μ * (μ E) ^ q) := by
          gcongr
          exact eLpNorm_le_mul_rpow_of_le_two hp1 hp_le2 hE_meas hh₀_meas.aestronglyMeasurable
      _ = ENNReal.ofReal M1 * (eLpNorm (z - u) 2 μ * (μ E) ^ q) := by
          rw [eLpNorm_congr_ae hh₀_ae.symm]
      _ ≤ ENNReal.ofReal M1 * (eLpNorm (z - u) 2 μ * ENNReal.ofReal η ^ q) := by
          gcongr
  have hfin : ENNReal.ofReal M1 * (eLpNorm (z - u) 2 μ * ENNReal.ofReal η ^ q) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ne_of_lt (Lp.memLp (z - u)).2)
        (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hq_pos) ENNReal.ofReal_ne_top))
  have h_toReal := ENNReal.toReal_mono hfin h_eLp_res
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hM1_pos),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (le_of_lt hη_pos)] at h_toReal
  calc (eLpNorm (F z - F u - G z (z - u)) p μ).toReal
      ≤ M1 * ((eLpNorm (z - u) 2 μ).toReal * η ^ q) := h_toReal
    _ = (M1 * η ^ q) * (eLpNorm (z - u) 2 μ).toReal := by ring
    _ = ε * (eLpNorm (z - u) 2 μ).toReal := by rw [hη_bound]

/-! General Baire Category lemma: open-set Newton derivative implies dense Frechet differentiability -/

private lemma exists_hasFDerivAt_of_newtonAt_on_open
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {G : X → X →L[ℝ] Y} {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hF : ContinuousOn F U)
    (hN : ∀ u ∈ U, NewtonAt F G u) :
    ∃ z ∈ U, HasFDerivAt F (G z) z := by
  let S : ℕ → ℕ → Set X := fun k n =>
    { x ∈ U | ∀ z ∈ U, ‖z - x‖ < 1 / (n + 1 : ℝ) →
        ‖F z - F x - G z (z - x)‖ ≤ (1 / (k + 1 : ℝ)) * ‖z - x‖ }
  let C : ℕ → ℕ → Set X := fun k n => Uᶜ ∪ S k n
  have hC_closed : ∀ k n, IsClosed (C k n) := by
    intro k n
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_cases hxU : x ∈ U
    · refine Or.inr ⟨hxU, ?_⟩
      intro z hzU hzx
      let W : Set X := U ∩ { y | ‖z - y‖ < 1 / (n + 1 : ℝ) }
      have hW_open : IsOpen W :=
        hU.inter (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const)
      have hxW : x ∈ W := ⟨hxU, hzx⟩
      have hne_nhds : (𝓝[C k n ∩ W] x).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        exact mem_closure_iff_nhds.mpr fun t ht => by
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx (t ∩ W)
            (inter_mem ht (hW_open.mem_nhds hxW))
          exact ⟨y, hy1.1, hy2, hy1.2⟩
      have h_le : ∀ᶠ y in 𝓝[C k n ∩ W] x,
          ‖F z - F y - G z (z - y)‖ ≤ (1 / (k + 1 : ℝ)) * ‖z - y‖ := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyU : y ∈ U := hy.2.1
        have hyS : y ∈ S k n := by
          rcases hy.1 with hyc | hyS
          · exact absurd hyU hyc
          · exact hyS
        exact hyS.2 z hzU hy.2.2
      have hF_cont : ContinuousAt F x := hF.continuousAt (hU.mem_nhds hxU)
      have h_lhs : Tendsto (fun y => ‖F z - F y - G z (z - y)‖) (𝓝[C k n ∩ W] x)
          (𝓝 ‖F z - F x - G z (z - x)‖) := by
        have h1 : ContinuousAt (fun y => ‖F z - F y - G z (z - y)‖) x :=
          ((continuousAt_const.sub hF_cont).sub
            ((G z).continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id))).norm
        exact h1.tendsto.mono_left nhdsWithin_le_nhds
      have h_rhs : Tendsto (fun y => (1 / (k + 1 : ℝ)) * ‖z - y‖) (𝓝[C k n ∩ W] x)
          (𝓝 ((1 / (k + 1 : ℝ)) * ‖z - x‖)) := by
        have h2 : ContinuousAt (fun y => (1 / (k + 1 : ℝ)) * ‖z - y‖) x :=
          continuousAt_const.mul (continuousAt_const.sub continuousAt_id).norm
        exact h2.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto h_lhs h_rhs h_le
    · exact Or.inl hxU
  have hC_cover : ∀ k, (⋃ n, C k n) = Set.univ := by
    intro k
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hev := isLittleO_iff.mp (hN x hxU) hk_pos
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
      refine ⟨n, Or.inr ⟨hxU, ?_⟩⟩
      intro z _ hzx
      exact hr (by simpa [dist_eq_norm] using lt_trans hzx hn)
    · exact ⟨0, Or.inl hxU⟩
  let O : ℕ → Set X := fun k => ⋃ n, interior (C k n)
  have hO_open : ∀ k, IsOpen (O k) := fun k => isOpen_iUnion fun n => isOpen_interior
  have hO_dense : ∀ k, Dense (O k) := fun k =>
    dense_iUnion_interior_of_closed (hC_closed k) (hC_cover k)
  have h_inter_dense : Dense (⋂ k, O k) := dense_iInter_of_isOpen_nat hO_open hO_dense
  obtain ⟨z, hzU, hzO⟩ := h_inter_dense.inter_open_nonempty U hU hne
  refine ⟨z, hzU, ?_⟩
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hzOk : z ∈ O k := Set.mem_iInter.mp hzO k
  obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp hzOk
  have hnbhd : U ∩ interior (C k n) ∩ Metric.ball z (1 / (n + 1 : ℝ)) ∈ 𝓝 z :=
    inter_mem (inter_mem (hU.mem_nhds hzU) (isOpen_interior.mem_nhds hzn))
      (Metric.ball_mem_nhds z (by positivity))
  filter_upwards [hnbhd] with x hx
  have hxU : x ∈ U := hx.1.1
  have hxC : x ∈ C k n := interior_subset hx.1.2
  have hxS : x ∈ S k n := by
    rcases hxC with hxc | hxS
    · exact absurd hxU hxc
    · exact hxS
  have hzx : ‖z - x‖ < 1 / (n + 1 : ℝ) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx.2
  have hbound := hxS.2 z hzU hzx
  have hneg : F x - F z - G z (x - z) = -(F z - F x - G z (z - x)) := by
    have : G z (x - z) = -G z (z - x) := by
      rw [← map_neg, neg_sub]
    rw [this]
    abel
  rw [hneg, norm_neg]
  calc ‖F z - F x - G z (z - x)‖
      ≤ (1 / (k + 1 : ℝ)) * ‖z - x‖ := hbound
    _ ≤ ε * ‖x - z‖ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (le_of_lt hk) (norm_nonneg _)

/-! Atomless measure halving lemma -/

private lemma exists_subset_measure_pos_le_half {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ) {s : Set Ω} (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ⊤) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ μ s / 2 := by
  obtain ⟨e, he_sub, he_meas, he_pos, he_lt⟩ := hat s hs hpos
  have hadd : μ e + μ (s \ e) = μ s := by
    rw [← measure_union disjoint_sdiff_self_right (hs.diff he_meas), Set.union_diff_cancel he_sub]
  by_cases h1 : μ e ≤ μ s / 2
  · exact ⟨e, he_sub, he_meas, he_pos, h1⟩
  · refine ⟨s \ e, Set.diff_subset, hs.diff he_meas, ?_, ?_⟩
    · by_contra h0
      push_neg at h0
      have h0' : μ (s \ e) = 0 := nonpos_iff_eq_zero.mp h0
      rw [h0', add_zero] at hadd
      exact ne_of_lt he_lt hadd
    · have h2 : μ s / 2 < μ e := lt_of_not_ge h1
      have hfin_e : μ e ≠ ⊤ := ne_top_of_lt (lt_trans he_lt hfin)
      have hfin_d : μ (s \ e) ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt hfin) (measure_mono Set.diff_subset)
      have hfin_s : μ s ≠ ⊤ := ne_of_lt hfin
      have hsum_r : (μ e).toReal + (μ (s \ e)).toReal = (μ s).toReal := by
        rw [← ENNReal.toReal_add hfin_e hfin_d, hadd]
      have hgt_r : (μ s).toReal / 2 < (μ e).toReal := by
        have := (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top hfin_s (by norm_num)) hfin_e).mpr h2
        simpa [ENNReal.toReal_div] using this
      have hle_r : (μ (s \ e)).toReal ≤ (μ s).toReal / 2 := by linarith
      rw [← ENNReal.ofReal_toReal hfin_d]
      have hdiv : μ s / 2 = ENNReal.ofReal ((μ s).toReal / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_toReal hfin_s, ENNReal.ofReal_ofNat]
      rw [hdiv]
      exact ENNReal.ofReal_le_ofReal hle_r

private lemma exists_subset_measure_pos_lt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ) {s : Set Ω} (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < ⊤ ∧ (μ t).toReal < ε := by
  have hiter : ∀ n : ℕ, ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < ⊤ ∧
      (μ t).toReal ≤ (μ s).toReal / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      exact ⟨s, subset_rfl, hs, hpos, hfin, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht_sub, ht_meas, ht_pos, ht_fin, ht_le⟩ := ih
      obtain ⟨t', ht'_sub, ht'_meas, ht'_pos, ht'_le⟩ :=
        exists_subset_measure_pos_le_half hat ht_meas ht_pos ht_fin
      have ht'_fin : μ t' < ⊤ := lt_of_le_of_lt (measure_mono ht'_sub) ht_fin
      refine ⟨t', ht'_sub.trans ht_sub, ht'_meas, ht'_pos, ht'_fin, ?_⟩
      have h1 : (μ t').toReal ≤ (μ t).toReal / 2 := by
        have := ENNReal.toReal_mono (ENNReal.div_ne_top (ne_of_lt ht_fin) (by norm_num)) ht'_le
        simpa [ENNReal.toReal_div] using this
      calc (μ t').toReal ≤ (μ t).toReal / 2 := h1
        _ ≤ ((μ s).toReal / 2 ^ n) / 2 := by gcongr
        _ = (μ s).toReal / 2 ^ (n + 1) := by rw [pow_succ]; ring
  have htend : Tendsto (fun n : ℕ => (μ s).toReal / 2 ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (μ s).toReal)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨t, ht_sub, ht_meas, ht_pos, ht_fin, ht_le⟩ := hiter n
  exact ⟨t, ht_sub, ht_meas, ht_pos, ht_fin, lt_of_le_of_lt ht_le hn⟩

/-! Part 4a: Nonexistence on `L^2 → L^p` (`2 ≤ p < ⊤`) -/

private lemma memLp_clip_of_two_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_ne_top : p ≠ ⊤) (u : Lp ℝ 2 μ) :
    MemLp (fun w => clip (u w)) p μ := by
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp2)
  have hp_toReal_ge2 : (2 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_ne_top hp2
    simpa using this
  have hp_toReal_pos : 0 < p.toReal := by linarith
  refine ⟨continuous_clip.comp_aestronglyMeasurable (Lp.memLp u).1, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hle : ∫⁻ w, ‖clip (u w)‖ₑ ^ p.toReal ∂μ ≤ ∫⁻ w, ‖u w‖ₑ ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono fun w => ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (le_of_lt hp_toReal_pos),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    calc |clip (u w)| ^ p.toReal
        ≤ |clip (u w)| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge'
          (abs_nonneg _) (abs_clip_le_one (u w)) (by norm_num) hp_toReal_ge2
      _ ≤ |u w| ^ (2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) (abs_clip_le_abs (u w)) (by norm_num)
  have hu2 : ∫⁻ w, ‖u w‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have h2 := (Lp.memLp u).2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat] at h2
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h2
    exact lt_irrefl _ h2
  exact ne_of_lt (lt_of_le_of_lt hle hu2)

private lemma continuous_clipOp_two_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_ne_top : p ≠ ⊤)
    (F : Lp ℝ 2 μ → Lp ℝ p μ) (hF : ∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) :
    Continuous F := by
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp2)
  have hp_toReal_ge2 : (2 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_ne_top hp2
    simpa using this
  have hp_toReal_pos : 0 < p.toReal := by linarith
  have hbound : ∀ u v : Lp ℝ 2 μ,
      ‖F u - F v‖ ≤ 2 ^ (1 - 2 / p.toReal) * ‖u - v‖ ^ (2 / p.toReal) := by
    intro u v
    rw [Lp.norm_def, Lp.norm_def]
    have h_enorm : eLpNorm (F u - F v) p μ ≤
        ENNReal.ofReal (2 ^ (1 - 2 / p.toReal)) * eLpNorm (u - v) 2 μ ^ (2 / p.toReal) := by
      have hae : ∀ᵐ w ∂μ, ‖(F u - F v) w‖ₑ ^ p.toReal ≤
          ENNReal.ofReal (2 ^ (p.toReal - 2)) * ‖(u - v) w‖ₑ ^ (2 : ℝ) := by
        filter_upwards [Lp.coeFn_sub (F u) (F v), Lp.coeFn_sub u v, hF u, hF v] with w h1 h2 h3 h4
        simp only [h1, h2, Pi.sub_apply, h3, h4, Real.enorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (le_of_lt hp_toReal_pos),
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        apply ENNReal.ofReal_le_ofReal
        have hsplit : |clip (u w) - clip (v w)| ^ p.toReal =
            |clip (u w) - clip (v w)| ^ (p.toReal - 2) * |clip (u w) - clip (v w)| ^ (2 : ℝ) := by
          by_cases hz : |clip (u w) - clip (v w)| = 0
          · rw [hz, Real.zero_rpow (ne_of_gt hp_toReal_pos),
              Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero]
          · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))]
            ring_nf
        rw [hsplit]
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (by norm_num) _)
        · exact Real.rpow_le_rpow (abs_nonneg _) (abs_clip_sub_clip_le_two _ _) (by linarith)
        · exact Real.rpow_le_rpow (abs_nonneg _) (abs_clip_sub_clip_le _ _) (by norm_num)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        ENNReal.toReal_ofNat]
      have hlint : ∫⁻ w, ‖(F u - F v) w‖ₑ ^ p.toReal ∂μ ≤
          ENNReal.ofReal (2 ^ (p.toReal - 2)) * ∫⁻ w, ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ := by
        calc ∫⁻ w, ‖(F u - F v) w‖ₑ ^ p.toReal ∂μ
            ≤ ∫⁻ w, ENNReal.ofReal (2 ^ (p.toReal - 2)) * ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ :=
              lintegral_mono_ae hae
          _ = ENNReal.ofReal (2 ^ (p.toReal - 2)) * ∫⁻ w, ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc (∫⁻ w, ‖(F u - F v) w‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
          ≤ (ENNReal.ofReal (2 ^ (p.toReal - 2)) *
              ∫⁻ w, ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal (2 ^ (p.toReal - 2)) ^ (1 / p.toReal) *
              (∫⁻ w, ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / p.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal (2 ^ (1 - 2 / p.toReal)) *
              ((∫⁻ w, ‖(u - v) w‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 / p.toReal) := by
            congr 1
            · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
                ← Real.rpow_mul (by norm_num)]
              congr 2
              field_simp [ne_of_gt hp_toReal_pos]
            · rw [← ENNReal.rpow_mul]
              congr 1
              ring
    have hfin : ENNReal.ofReal (2 ^ (1 - 2 / p.toReal)) *
        eLpNorm (u - v) 2 μ ^ (2 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_of_lt (Lp.memLp (u - v)).2))
    have htr := ENNReal.toReal_mono hfin h_enorm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _),
      ← ENNReal.toReal_rpow] at htr
    exact htr
  rw [Metric.continuous_iff]
  intro u ε hε
  let C : ℝ := 2 ^ (1 - 2 / p.toReal)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  let α : ℝ := 2 / p.toReal
  have hα_pos : 0 < α := by positivity
  let δ : ℝ := (ε / (2 * C)) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  refine ⟨δ, hδ_pos, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc ‖F v - F u‖ ≤ C * ‖v - u‖ ^ α := hbound v u
    _ ≤ C * δ ^ α := by gcongr
    _ = C * (ε / (2 * C)) := by
        congr 1
        dsimp only [δ]
        rw [← Real.rpow_mul (le_of_lt (div_pos hε (by positivity))),
          one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one]
    _ = ε / 2 := by field_simp [ne_of_gt hC_pos]
    _ < ε := half_lt_self hε

private noncomputable def restrictOp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤) :
    Lp ℝ p μ →L[ℝ] Lp ℝ 2 μ := by
  have hmem : ∀ f : Lp ℝ p μ, MemLp (S₀.indicator f) 2 μ := fun f =>
    ((Lp.memLp f).indicator hS₀).mono_exponent_of_measure_support_ne_top
      (fun w hw => Set.indicator_of_notMem hw _) (ne_of_lt hS₀_fin) hp2
  let C : ℝ := (μ S₀).toReal ^ (1 / (2 : ℝ) - 1 / p.toReal)
  have hC_nonneg : 0 ≤ C := by positivity
  refine LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), Lp.coeFn_add f g] with w h1 h2 h3 h4 h5
        simp only [h1, h4, Pi.add_apply, h2, h3]
        by_cases hw : w ∈ S₀
        · simp only [Set.indicator_of_mem hw, h5, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hw, add_zero]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), Lp.coeFn_smul c f] with w h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2]
        by_cases hw : w ∈ S₀
        · simp only [Set.indicator_of_mem hw, h4, Pi.smul_apply, smul_eq_mul]
        · simp only [Set.indicator_of_notMem hw, mul_zero] }
    C ?_
  intro f
  rw [Lp.norm_def, Lp.norm_def]
  have hexp_nonneg : 0 ≤ 1 / (2 : ℝ) - 1 / p.toReal := by
    by_cases htop : p = ⊤
    · simp [htop]
    · have hp_ge2 : (2 : ℝ) ≤ p.toReal := by
        have := ENNReal.toReal_mono htop hp2
        simpa using this
      rw [sub_nonneg, one_div_le_one_div (by linarith) (by norm_num)]
      exact hp_ge2
  have h_eLp : eLpNorm ((hmem f).toLp _) 2 μ ≤
      eLpNorm f p μ * (μ S₀) ^ (1 / (2 : ℝ) - 1 / p.toReal) := by
    rw [eLpNorm_congr_ae (hmem f).coeFn_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hS₀]
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict S₀) hp2
      (Lp.memLp f).1.restrict
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at hle
    calc eLpNorm f 2 (μ.restrict S₀)
        ≤ eLpNorm f p (μ.restrict S₀) * μ S₀ ^ (1 / (2 : ℝ) - 1 / p.toReal) := hle
      _ ≤ eLpNorm f p μ * μ S₀ ^ (1 / (2 : ℝ) - 1 / p.toReal) := by
          gcongr
          exact Measure.restrict_le_self
  have hfin : eLpNorm f p μ * (μ S₀) ^ (1 / (2 : ℝ) - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_of_lt (Lp.memLp f).2)
      (ENNReal.rpow_ne_top_of_nonneg hexp_nonneg (ne_of_lt hS₀_fin))
  have htr := ENNReal.toReal_mono hfin h_eLp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htr
  calc (eLpNorm ((hmem f).toLp _) 2 μ).toReal
      ≤ (eLpNorm f p μ).toReal * (μ S₀).toReal ^ (1 / (2 : ℝ) - 1 / p.toReal) := htr
    _ = C * (eLpNorm f p μ).toReal := by ring

private lemma restrictOp_coeFn {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤) (f : Lp ℝ p μ) :
    ∀ᵐ w ∂μ, (restrictOp hp2 hS₀ hS₀_fin f) w = S₀.indicator f w := by
  have hmem : MemLp (S₀.indicator f) 2 μ :=
    ((Lp.memLp f).indicator hS₀).mono_exponent_of_measure_support_ne_top
      (fun w hw => Set.indicator_of_notMem hw _) (ne_of_lt hS₀_fin) hp2
  exact hmem.coeFn_toLp

private lemma norm_indicatorConstLp_two {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤) (c : ℝ) :
    ‖indicatorConstLp 2 hE hE_fin c‖ = |c| * Real.sqrt (μ E).toReal := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_eq_abs,
    ENNReal.toReal_ofNat, Measure.real_def, Real.sqrt_eq_rpow]

private lemma norm_ge_of_ae_indicator_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤) {c : ℝ} (hc : 0 ≤ c)
    {g : Lp ℝ 2 μ} (hg : ∀ᵐ w ∂μ, w ∈ E → c ≤ |g w|) :
    c * Real.sqrt (μ E).toReal ≤ ‖g‖ := by
  have hle : ‖indicatorConstLp 2 hE hE_fin c‖ ≤ ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (ne_of_lt (Lp.memLp g).2) (eLpNorm_mono_ae ?_)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := hE_fin) (c := c), hg]
      with w hw1 hw2
    rw [hw1]
    by_cases hwE : w ∈ E
    · simpa [Set.indicator_of_mem hwE, Real.norm_eq_abs, abs_of_nonneg hc] using hw2 hwE
    · simp [Set.indicator_of_notMem hwE]
  rwa [norm_indicatorConstLp_two hE hE_fin c, abs_of_nonneg hc] at hle

private lemma hasDerivAt_comp_line {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : X →L[ℝ] Y} {u h : X} (hf : HasFDerivAt f L u) :
    HasDerivAt (fun t : ℝ => f (u + t • h)) (L h) 0 := by
  have hline : HasDerivAt (fun t : ℝ => u + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add u
  have hf' : HasFDerivAt f L (u + (0 : ℝ) • h) := by simpa using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) hline

private lemma fderiv_indicator_of_ev_pos {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hFDeriv : HasFDerivAt Φ L u)
    {E : Set Ω} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤)
    (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hslope : ∀ t : ℝ, 0 < t → t < r →
      Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u =
        (t * α) • indicatorConstLp 2 hE hE_fin 1) :
    L (indicatorConstLp 2 hE hE_fin 1) = α • indicatorConstLp 2 hE hE_fin 1 := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u))
      (𝓝[>] (0 : ℝ)) (𝓝 (L (indicatorConstLp 2 hE hE_fin 1))) := by
    simpa only [zero_add, zero_smul, add_zero] using
      (hasDerivAt_comp_line hFDeriv (h := indicatorConstLp 2 hE hE_fin 1)).tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u) =
        α • indicatorConstLp 2 hE hE_fin 1 := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    rw [hslope t ht.1 ht.2, smul_smul, inv_mul_cancel_left₀ (ne_of_gt ht.1)]
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma fderiv_indicator_of_ev_neg {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hFDeriv : HasFDerivAt Φ L u)
    {E : Set Ω} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤)
    (α : ℝ) {r : ℝ} (hr : 0 < r)
    (hslope : ∀ t : ℝ, -r < t → t < 0 →
      Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u =
        (t * α) • indicatorConstLp 2 hE hE_fin 1) :
    L (indicatorConstLp 2 hE hE_fin 1) = α • indicatorConstLp 2 hE hE_fin 1 := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u))
      (𝓝[<] (0 : ℝ)) (𝓝 (L (indicatorConstLp 2 hE hE_fin 1))) := by
    simpa only [zero_add, zero_smul, add_zero] using
      (hasDerivAt_comp_line hFDeriv (h := indicatorConstLp 2 hE hE_fin 1)).tendsto_slope_zero_left
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
      t⁻¹ • (Φ (u + t • indicatorConstLp 2 hE hE_fin 1) - Φ u) =
        α • indicatorConstLp 2 hE hE_fin 1 := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr)] with t ht
    rw [hslope t ht.1 ht.2, smul_smul, inv_mul_cancel_left₀ (ne_of_lt ht.2)]
  exact tendsto_nhds_unique hd (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma not_hasFDerivAt_case_pos1 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤)
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hFDeriv : HasFDerivAt Φ L u)
    {v : Ω → ℝ} (hv_meas : Measurable v) (hv_ae : u =ᵐ[μ] v)
    (h1 : 0 < μ (S₀ ∩ { w | v w = 1 })) : False := by
  let S_pos1 : Set Ω := S₀ ∩ { w | v w = 1 }
  have hS_pos1_meas : MeasurableSet S_pos1 :=
    hS₀.inter (measurableSet_eq_fun hv_meas measurable_const)
  have hfin1 : μ S_pos1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt hS₀_fin) (measure_mono Set.inter_subset_left)
  let e := indicatorConstLp 2 hS_pos1_meas hfin1 (1 : ℝ)
  have hL0 : L e = (0 : ℝ) • e := by
    refine fderiv_indicator_of_ev_pos hFDeriv hS_pos1_meas hfin1 0 zero_lt_one fun t ht _ => ?_
    change Φ (u + t • e) - Φ u = (t * 0) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 0) e,
      indicatorConstLp_coeFn (p := 2) (hs := hS_pos1_meas) (hμs := hfin1) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ S_pos1
    · have hwS : w ∈ S₀ := hw.1
      have hwv : v w = 1 := hw.2
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one, hwv]
      rw [clip_eq_one_of_gt (by linarith), clip_eq_self_of_mem (by norm_num) (by norm_num)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  have hL1 : L e = (1 : ℝ) • e := by
    refine fderiv_indicator_of_ev_neg hFDeriv hS_pos1_meas hfin1 1 zero_lt_one fun t ht1 ht2 => ?_
    change Φ (u + t • e) - Φ u = (t * 1) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 1) e,
      indicatorConstLp_coeFn (p := 2) (hs := hS_pos1_meas) (hμs := hfin1) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ S_pos1
    · have hwS : w ∈ S₀ := hw.1
      have hwv : v w = 1 := hw.2
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one, hwv]
      rw [clip_eq_self_of_mem (by linarith) (by linarith),
        clip_eq_self_of_mem (by norm_num) (by norm_num)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  have he0 : e = 0 := by
    have : (0 : ℝ) • e = (1 : ℝ) • e := hL0.symm.trans hL1
    simpa using this.symm
  have hnorm : ‖e‖ = Real.sqrt (μ S_pos1).toReal := by
    simpa using norm_indicatorConstLp_two hS_pos1_meas hfin1 (1 : ℝ)
  rw [he0, norm_zero] at hnorm
  have hpos_r : 0 < (μ S_pos1).toReal := ENNReal.toReal_pos (ne_of_gt h1) hfin1
  exact ne_of_lt (Real.sqrt_pos.mpr hpos_r) hnorm

private lemma not_hasFDerivAt_case_neg1 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤)
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hFDeriv : HasFDerivAt Φ L u)
    {v : Ω → ℝ} (hv_meas : Measurable v) (hv_ae : u =ᵐ[μ] v)
    (h2 : 0 < μ (S₀ ∩ { w | v w = -1 })) : False := by
  let S_neg1 : Set Ω := S₀ ∩ { w | v w = -1 }
  have hS_neg1_meas : MeasurableSet S_neg1 :=
    hS₀.inter (measurableSet_eq_fun hv_meas measurable_const)
  have hfin2 : μ S_neg1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt hS₀_fin) (measure_mono Set.inter_subset_left)
  let e := indicatorConstLp 2 hS_neg1_meas hfin2 (1 : ℝ)
  have hL0 : L e = (0 : ℝ) • e := by
    refine fderiv_indicator_of_ev_neg hFDeriv hS_neg1_meas hfin2 0 zero_lt_one fun t _ ht => ?_
    change Φ (u + t • e) - Φ u = (t * 0) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 0) e,
      indicatorConstLp_coeFn (p := 2) (hs := hS_neg1_meas) (hμs := hfin2) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ S_neg1
    · have hwS : w ∈ S₀ := hw.1
      have hwv : v w = -1 := hw.2
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one, hwv]
      rw [clip_eq_neg_one_of_lt (by linarith), clip_eq_self_of_mem (by norm_num) (by norm_num)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  have hL1 : L e = (1 : ℝ) • e := by
    refine fderiv_indicator_of_ev_pos hFDeriv hS_neg1_meas hfin2 1 zero_lt_one fun t ht1 ht2 => ?_
    change Φ (u + t • e) - Φ u = (t * 1) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 1) e,
      indicatorConstLp_coeFn (p := 2) (hs := hS_neg1_meas) (hμs := hfin2) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ S_neg1
    · have hwS : w ∈ S₀ := hw.1
      have hwv : v w = -1 := hw.2
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one, hwv]
      rw [clip_eq_self_of_mem (by linarith) (by linarith),
        clip_eq_self_of_mem (by norm_num) (by norm_num)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  have he0 : e = 0 := by
    have : (0 : ℝ) • e = (1 : ℝ) • e := hL0.symm.trans hL1
    simpa using this.symm
  have hnorm : ‖e‖ = Real.sqrt (μ S_neg1).toReal := by
    simpa using norm_indicatorConstLp_two hS_neg1_meas hfin2 (1 : ℝ)
  rw [he0, norm_zero] at hnorm
  have hpos_r : 0 < (μ S_neg1).toReal := ENNReal.toReal_pos (ne_of_gt h2) hfin2
  exact ne_of_lt (Real.sqrt_pos.mpr hpos_r) hnorm

private lemma not_hasFDerivAt_case_mid {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤)
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hFDeriv : HasFDerivAt Φ L u)
    {v : Ω → ℝ} (hv_meas : Measurable v) (hv_ae : u =ᵐ[μ] v)
    (hmid : 0 < μ (S₀ ∩ { w | |v w| < 1 })) : False := by
  have hlo := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hFDeriv)
  let T : ℕ → Set Ω := fun k => S₀ ∩ { w | |v w| ≤ 1 - 1 / (k + 2 : ℝ) }
  have hT_sub : S₀ ∩ { w | |v w| < 1 } ⊆ ⋃ k, T k := by
    intro w ⟨hwS, hwv⟩
    have hwv' : |v w| < 1 := hwv
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hwv')
    refine Set.mem_iUnion.mpr ⟨k, hwS, ?_⟩
    have hle : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / (k + 1 : ℝ) := by gcongr; linarith
    show |v w| ≤ 1 - 1 / (k + 2 : ℝ)
    linarith
  have hT_pos : ∃ k, 0 < μ (T k) := by
    by_contra hall
    push_neg at hall
    have : μ (S₀ ∩ { w | |v w| < 1 }) ≤ 0 := by
      calc μ (S₀ ∩ { w | |v w| < 1 }) ≤ μ (⋃ k, T k) := measure_mono hT_sub
        _ ≤ ∑' k, μ (T k) := measure_iUnion_le _
        _ = 0 := by simp [fun k => nonpos_iff_eq_zero.mp (hall k)]
    exact not_le_of_gt hmid this
  obtain ⟨k, hk_pos⟩ := hT_pos
  have hT_meas : MeasurableSet (T k) :=
    hS₀.inter (measurableSet_le (continuous_abs.measurable.comp hv_meas) measurable_const)
  have hT_fin : μ (T k) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hlo (show (0 : ℝ) < 1 / 6 by norm_num))
  let ε_m : ℝ := (δ / 4) ^ 2
  obtain ⟨E, hE_sub, hE_meas, hE_pos, hE_fin, hE_lt⟩ :=
    exists_subset_measure_pos_lt hat hT_meas hk_pos hT_fin (by positivity : 0 < ε_m)
  let e := indicatorConstLp 2 hE_meas (ne_of_lt hE_fin) (1 : ℝ)
  have hLe : L e = (1 : ℝ) • e := by
    refine fderiv_indicator_of_ev_pos hFDeriv hE_meas (ne_of_lt hE_fin) 1
      (by positivity : (0 : ℝ) < 1 / (k + 2 : ℝ)) fun t ht1 ht2 => ?_
    change Φ (u + t • e) - Φ u = (t * 1) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 1) e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ E
    · have hwT := hE_sub hw
      have hwS : w ∈ S₀ := hwT.1
      have hwv : |v w| ≤ 1 - 1 / (k + 2 : ℝ) := hwT.2
      rw [abs_le] at hwv
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one]
      rw [clip_eq_self_of_mem (by linarith) (by linarith),
        clip_eq_self_of_mem (by linarith) (by linarith)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  let h := (3 : ℝ) • e
  have hh_norm : ‖h‖ = 3 * Real.sqrt (μ E).toReal := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      norm_indicatorConstLp_two hE_meas (ne_of_lt hE_fin) 1, abs_one, one_mul]
  have hdist : dist (u + h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, hh_norm]
    have hsq : Real.sqrt (μ E).toReal < δ / 4 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hE_lt
    linarith
  have hupper := hδ hdist
  rw [add_sub_cancel_left] at hupper
  have hlower : 1 * Real.sqrt (μ E).toReal ≤ ‖Φ (u + h) - Φ u - L h‖ := by
    refine norm_ge_of_ae_indicator_bound hE_meas (ne_of_lt hE_fin) zero_le_one ?_
    have hLh : L h = (3 : ℝ) • e := by
      dsimp only [h]
      rw [map_smul, hLe, one_smul]
    filter_upwards [Lp.coeFn_sub (Φ (u + h) - Φ u) (L h), Lp.coeFn_sub (Φ (u + h)) (Φ u),
      hΦ (u + h), hΦ u, Lp.coeFn_add u h, Lp.coeFn_smul (3 : ℝ) e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae] with w hsub1 hsub2 h1' h2' hadd hsm hind hvu
    intro hw
    have hwT := hE_sub hw
    have hwS : w ∈ S₀ := hwT.1
    have hwv : |v w| ≤ 1 - 1 / (k + 2 : ℝ) := hwT.2
    rw [abs_le] at hwv
    have hkv : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
    have hhw : h w = 3 := by dsimp only [h]; rw [hsm, Pi.smul_apply, smul_eq_mul, hew, mul_one]
    have hLhw : (L h) w = 3 := by rw [hLh, hsm, Pi.smul_apply, smul_eq_mul, hew, mul_one]
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1', h2', Set.indicator_of_mem hwS,
      Set.indicator_of_mem hwS, hadd, Pi.add_apply, hvu, hhw, hLhw]
    rw [clip_eq_one_of_gt (by linarith), clip_eq_self_of_mem (by linarith) (by linarith)]
    rw [abs_of_neg (by linarith)]
    linarith
  rw [hh_norm] at hupper
  have hsqrt_pos : 0 < Real.sqrt (μ E).toReal :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (ne_of_gt hE_pos) (ne_of_lt hE_fin))
  linarith

private lemma not_hasFDerivAt_case_hi {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤)
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hFDeriv : HasFDerivAt Φ L u)
    {v : Ω → ℝ} (hv_meas : Measurable v) (hv_ae : u =ᵐ[μ] v)
    (hhi : 0 < μ (S₀ ∩ { w | 1 < v w })) : False := by
  have hlo := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hFDeriv)
  let T : ℕ → Set Ω := fun k => S₀ ∩ { w | 1 + 1 / (k + 2 : ℝ) ≤ v w ∧ v w ≤ (k + 2 : ℝ) }
  have hT_sub : S₀ ∩ { w | 1 < v w } ⊆ ⋃ k, T k := by
    intro w ⟨hwS, hwv⟩
    have hwv' : 1 < v w := hwv
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hwv')
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (v w)
    let k := max k₁ k₂
    refine Set.mem_iUnion.mpr ⟨k, hwS, ?_, ?_⟩
    · have hk1 : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 2 := by
        have : k₁ ≤ k := le_max_left k₁ k₂
        have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hle : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / (k₁ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hk1
      show 1 + 1 / (k + 2 : ℝ) ≤ v w
      linarith
    · have hk2 : (k₂ : ℝ) ≤ (k : ℝ) + 2 := by
        have : k₂ ≤ k := le_max_right k₁ k₂
        have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      show v w ≤ (k + 2 : ℝ)
      linarith
  have hT_pos : ∃ k, 0 < μ (T k) := by
    by_contra hall
    push_neg at hall
    have : μ (S₀ ∩ { w | 1 < v w }) ≤ 0 := by
      calc μ (S₀ ∩ { w | 1 < v w }) ≤ μ (⋃ k, T k) := measure_mono hT_sub
        _ ≤ ∑' k, μ (T k) := measure_iUnion_le _
        _ = 0 := by simp [fun k => nonpos_iff_eq_zero.mp (hall k)]
    exact not_le_of_gt hhi this
  obtain ⟨k, hk_pos⟩ := hT_pos
  have hT_meas : MeasurableSet (T k) :=
    hS₀.inter ((measurableSet_le measurable_const hv_meas).inter
      (measurableSet_le hv_meas measurable_const))
  have hT_fin : μ (T k) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin
  let M : ℝ := (k + 3 : ℝ)
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hlo (show (0 : ℝ) < 1 / M by positivity))
  let ε_m : ℝ := (δ / (2 * M)) ^ 2
  obtain ⟨E, hE_sub, hE_meas, hE_pos, hE_fin, hE_lt⟩ :=
    exists_subset_measure_pos_lt hat hT_meas hk_pos hT_fin (by positivity : 0 < ε_m)
  let e := indicatorConstLp 2 hE_meas (ne_of_lt hE_fin) (1 : ℝ)
  have hLe : L e = (0 : ℝ) • e := by
    refine fderiv_indicator_of_ev_pos hFDeriv hE_meas (ne_of_lt hE_fin) 0
      (by positivity : (0 : ℝ) < 1 / (k + 2 : ℝ)) fun t ht1 ht2 => ?_
    change Φ (u + t • e) - Φ u = (t * 0) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 0) e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ E
    · have hwT := hE_sub hw
      have hwS : w ∈ S₀ := hwT.1
      have hwv1 : 1 + 1 / (k + 2 : ℝ) ≤ v w := hwT.2.1
      have hkpos' : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one]
      rw [clip_eq_one_of_gt (by linarith), clip_eq_one_of_gt (by linarith)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  let h := (-M) • e
  have hh_norm : ‖h‖ = M * Real.sqrt (μ E).toReal := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hM_pos,
      norm_indicatorConstLp_two hE_meas (ne_of_lt hE_fin) 1, abs_one, one_mul]
  have hdist : dist (u + h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, hh_norm]
    have hsq : Real.sqrt (μ E).toReal < δ / (2 * M) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hE_lt
    have : M * Real.sqrt (μ E).toReal < M * (δ / (2 * M)) :=
      mul_lt_mul_of_pos_left hsq hM_pos
    have hsimp : M * (δ / (2 * M)) = δ / 2 := by field_simp [ne_of_gt hM_pos]
    linarith
  have hupper := hδ hdist
  rw [add_sub_cancel_left] at hupper
  have hlower : 2 * Real.sqrt (μ E).toReal ≤ ‖Φ (u + h) - Φ u - L h‖ := by
    refine norm_ge_of_ae_indicator_bound hE_meas (ne_of_lt hE_fin) (by norm_num) ?_
    have hLh : L h = 0 := by
      dsimp only [h]
      rw [map_smul, hLe, zero_smul, smul_zero]
    filter_upwards [Lp.coeFn_sub (Φ (u + h) - Φ u) (L h), Lp.coeFn_sub (Φ (u + h)) (Φ u),
      hΦ (u + h), hΦ u, Lp.coeFn_add u h, Lp.coeFn_smul (-M) e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae, Lp.coeFn_zero ℝ 2 μ] with w hsub1 hsub2 h1' h2' hadd hsm hind hvu hz0
    intro hw
    have hwT := hE_sub hw
    have hwS : w ∈ S₀ := hwT.1
    have hwv1 : 1 + 1 / (k + 2 : ℝ) ≤ v w := hwT.2.1
    have hwv2 : v w ≤ (k + 2 : ℝ) := hwT.2.2
    have hkpos' : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
    have hhw : h w = -M := by dsimp only [h]; rw [hsm, Pi.smul_apply, smul_eq_mul, hew, mul_one]
    have hLhw : (L h) w = 0 := by rw [hLh]; exact hz0
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1', h2', Set.indicator_of_mem hwS,
      Set.indicator_of_mem hwS, hadd, Pi.add_apply, hvu, hhw, hLhw, sub_zero]
    have hle_neg1 : v w + -M ≤ -1 := by dsimp only [M]; linarith
    have hclip_lo : clip (v w + -M) = -1 := by
      unfold clip
      rw [min_eq_right (by linarith), max_eq_left hle_neg1]
    rw [hclip_lo, clip_eq_one_of_gt (by linarith)]
    norm_num
  rw [hh_norm] at hupper
  have hmul : (1 / M) * (M * Real.sqrt (μ E).toReal) = Real.sqrt (μ E).toReal := by
    field_simp [ne_of_gt hM_pos]
  rw [hmul] at hupper
  have hsqrt_pos : 0 < Real.sqrt (μ E).toReal :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (ne_of_gt hE_pos) (ne_of_lt hE_fin))
  linarith

private lemma not_hasFDerivAt_case_lo {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_fin : μ S₀ < ⊤)
    {Φ : Lp ℝ 2 μ → Lp ℝ 2 μ}
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    {u : Lp ℝ 2 μ} {L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hFDeriv : HasFDerivAt Φ L u)
    {v : Ω → ℝ} (hv_meas : Measurable v) (hv_ae : u =ᵐ[μ] v)
    (hlo_case : 0 < μ (S₀ ∩ { w | v w < -1 })) : False := by
  have hlo := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hFDeriv)
  let T : ℕ → Set Ω := fun k => S₀ ∩ { w | -(k + 2 : ℝ) ≤ v w ∧ v w ≤ -(1 + 1 / (k + 2 : ℝ)) }
  have hT_sub : S₀ ∩ { w | v w < -1 } ⊆ ⋃ k, T k := by
    intro w ⟨hwS, hwv⟩
    have hwv' : v w < -1 := hwv
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt (show 0 < -1 - v w by linarith)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (-v w)
    let k := max k₁ k₂
    refine Set.mem_iUnion.mpr ⟨k, hwS, ?_, ?_⟩
    · have hk2 : (k₂ : ℝ) ≤ (k : ℝ) + 2 := by
        have : k₂ ≤ k := le_max_right k₁ k₂
        have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      show -(k + 2 : ℝ) ≤ v w
      linarith
    · have hk1 : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 2 := by
        have : k₁ ≤ k := le_max_left k₁ k₂
        have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hle : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / (k₁ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hk1
      show v w ≤ -(1 + 1 / (k + 2 : ℝ))
      linarith
  have hT_pos : ∃ k, 0 < μ (T k) := by
    by_contra hall
    push_neg at hall
    have : μ (S₀ ∩ { w | v w < -1 }) ≤ 0 := by
      calc μ (S₀ ∩ { w | v w < -1 }) ≤ μ (⋃ k, T k) := measure_mono hT_sub
        _ ≤ ∑' k, μ (T k) := measure_iUnion_le _
        _ = 0 := by simp [fun k => nonpos_iff_eq_zero.mp (hall k)]
    exact not_le_of_gt hlo_case this
  obtain ⟨k, hk_pos⟩ := hT_pos
  have hT_meas : MeasurableSet (T k) :=
    hS₀.inter ((measurableSet_le measurable_const hv_meas).inter
      (measurableSet_le hv_meas measurable_const))
  have hT_fin : μ (T k) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin
  let M : ℝ := (k + 3 : ℝ)
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hlo (show (0 : ℝ) < 1 / M by positivity))
  let ε_m : ℝ := (δ / (2 * M)) ^ 2
  obtain ⟨E, hE_sub, hE_meas, hE_pos, hE_fin, hE_lt⟩ :=
    exists_subset_measure_pos_lt hat hT_meas hk_pos hT_fin (by positivity : 0 < ε_m)
  let e := indicatorConstLp 2 hE_meas (ne_of_lt hE_fin) (1 : ℝ)
  have hLe : L e = (0 : ℝ) • e := by
    refine fderiv_indicator_of_ev_neg hFDeriv hE_meas (ne_of_lt hE_fin) 0
      (by positivity : (0 : ℝ) < 1 / (k + 2 : ℝ)) fun t ht1 ht2 => ?_
    change Φ (u + t • e) - Φ u = (t * 0) • e
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Φ (u + t • e)) (Φ u), hΦ (u + t • e), hΦ u,
      Lp.coeFn_add u (t • e), Lp.coeFn_smul t e, Lp.coeFn_smul (t * 0) e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae] with w hsub h1' h2' hadd hsm1 hsm2 hind hvu
    rw [hsub, Pi.sub_apply, h1', h2', hsm2, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ E
    · have hwT := hE_sub hw
      have hwS : w ∈ S₀ := hwT.1
      have hwv2 : v w ≤ -(1 + 1 / (k + 2 : ℝ)) := hwT.2.2
      have hkpos' : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
      have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
      rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd, Pi.add_apply, hsm1,
        Pi.smul_apply, smul_eq_mul, hvu, hew, mul_one]
      rw [clip_eq_neg_one_of_lt (by linarith), clip_eq_neg_one_of_lt (by linarith)]
      ring
    · have hew : e w = 0 := by dsimp only [e]; rw [hind, Set.indicator_of_notMem hw]
      have hadd' : (u + t • e) w = u w := by
        rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hew, mul_zero, add_zero]
      rw [hew, mul_zero]
      by_cases hwS : w ∈ S₀
      · rw [Set.indicator_of_mem hwS, Set.indicator_of_mem hwS, hadd', sub_self]
      · rw [Set.indicator_of_notMem hwS, Set.indicator_of_notMem hwS, sub_self]
  let h := M • e
  have hh_norm : ‖h‖ = M * Real.sqrt (μ E).toReal := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos,
      norm_indicatorConstLp_two hE_meas (ne_of_lt hE_fin) 1, abs_one, one_mul]
  have hdist : dist (u + h) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, hh_norm]
    have hsq : Real.sqrt (μ E).toReal < δ / (2 * M) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hE_lt
    have : M * Real.sqrt (μ E).toReal < M * (δ / (2 * M)) :=
      mul_lt_mul_of_pos_left hsq hM_pos
    have hsimp : M * (δ / (2 * M)) = δ / 2 := by field_simp [ne_of_gt hM_pos]
    linarith
  have hupper := hδ hdist
  rw [add_sub_cancel_left] at hupper
  have hlower : 2 * Real.sqrt (μ E).toReal ≤ ‖Φ (u + h) - Φ u - L h‖ := by
    refine norm_ge_of_ae_indicator_bound hE_meas (ne_of_lt hE_fin) (by norm_num) ?_
    have hLh : L h = 0 := by
      dsimp only [h]
      rw [map_smul, hLe, zero_smul, smul_zero]
    filter_upwards [Lp.coeFn_sub (Φ (u + h) - Φ u) (L h), Lp.coeFn_sub (Φ (u + h)) (Φ u),
      hΦ (u + h), hΦ u, Lp.coeFn_add u h, Lp.coeFn_smul M e,
      indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := (1 : ℝ)),
      hv_ae, Lp.coeFn_zero ℝ 2 μ] with w hsub1 hsub2 h1' h2' hadd hsm hind hvu hz0
    intro hw
    have hwT := hE_sub hw
    have hwS : w ∈ S₀ := hwT.1
    have hwv1 : -(k + 2 : ℝ) ≤ v w := hwT.2.1
    have hwv2 : v w ≤ -(1 + 1 / (k + 2 : ℝ)) := hwT.2.2
    have hkpos' : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    have hew : e w = 1 := by dsimp only [e]; rw [hind, Set.indicator_of_mem hw]
    have hhw : h w = M := by dsimp only [h]; rw [hsm, Pi.smul_apply, smul_eq_mul, hew, mul_one]
    have hLhw : (L h) w = 0 := by rw [hLh]; exact hz0
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1', h2', Set.indicator_of_mem hwS,
      Set.indicator_of_mem hwS, hadd, Pi.add_apply, hvu, hhw, hLhw, sub_zero]
    have hge1 : 1 ≤ v w + M := by dsimp only [M]; linarith
    have hclip_hi : clip (v w + M) = 1 := by
      unfold clip
      rw [min_eq_left hge1, max_eq_right (by norm_num)]
    rw [hclip_hi, clip_eq_neg_one_of_lt (by linarith)]
    norm_num
  rw [hh_norm] at hupper
  have hmul : (1 / M) * (M * Real.sqrt (μ E).toReal) = Real.sqrt (μ E).toReal := by
    field_simp [ne_of_gt hM_pos]
  rw [hmul] at hupper
  have hsqrt_pos : 0 < Real.sqrt (μ E).toReal :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (ne_of_gt hE_pos) (ne_of_lt hE_fin))
  linarith

private lemma not_hasFDerivAt_restrict_clip {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_pos : 0 < μ S₀) (hS₀_fin : μ S₀ < ⊤)
    (Φ : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hΦ : ∀ u, ∀ᵐ w ∂μ, Φ u w = S₀.indicator (fun w => clip (u w)) w)
    (u : Lp ℝ 2 μ) (L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    ¬ HasFDerivAt Φ L u := by
  intro hFDeriv
  let v : Ω → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hv_meas : Measurable v := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hv_ae : u =ᵐ[μ] v := (Lp.aestronglyMeasurable u).ae_eq_mk
  let S_pos1 : Set Ω := S₀ ∩ { w | v w = 1 }
  let S_neg1 : Set Ω := S₀ ∩ { w | v w = -1 }
  let S_mid : Set Ω := S₀ ∩ { w | |v w| < 1 }
  let S_hi : Set Ω := S₀ ∩ { w | 1 < v w }
  let S_lo : Set Ω := S₀ ∩ { w | v w < -1 }
  have hcover : S₀ ⊆ S_pos1 ∪ S_neg1 ∪ S_mid ∪ S_hi ∪ S_lo := by
    intro w hw
    by_cases hv1 : v w = 1
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hw, hv1⟩)))
    by_cases hv2 : v w = -1
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hw, hv2⟩)))
    rcases lt_or_gt_of_ne hv1 with hlt1 | hgt1
    · rcases lt_or_gt_of_ne hv2 with hlt2 | hgt2
      · exact Or.inr ⟨hw, hlt2⟩
      · exact Or.inl (Or.inl (Or.inr ⟨hw, abs_lt.mpr ⟨hgt2, hlt1⟩⟩))
    · exact Or.inl (Or.inr ⟨hw, hgt1⟩)
  by_cases h1 : 0 < μ S_pos1
  · exact not_hasFDerivAt_case_pos1 hS₀ hS₀_fin hΦ hFDeriv hv_meas hv_ae h1
  by_cases h2 : 0 < μ S_neg1
  · exact not_hasFDerivAt_case_neg1 hS₀ hS₀_fin hΦ hFDeriv hv_meas hv_ae h2
  by_cases h3 : 0 < μ S_mid
  · exact not_hasFDerivAt_case_mid hat hS₀ hS₀_fin hΦ hFDeriv hv_meas hv_ae h3
  by_cases h4 : 0 < μ S_hi
  · exact not_hasFDerivAt_case_hi hat hS₀ hS₀_fin hΦ hFDeriv hv_meas hv_ae h4
  by_cases h5 : 0 < μ S_lo
  · exact not_hasFDerivAt_case_lo hat hS₀ hS₀_fin hΦ hFDeriv hv_meas hv_ae h5
  have hle : μ S₀ ≤ 0 := by
    calc μ S₀ ≤ μ (S_pos1 ∪ S_neg1 ∪ S_mid ∪ S_hi ∪ S_lo) := measure_mono hcover
      _ ≤ μ S_pos1 + μ S_neg1 + μ S_mid + μ S_hi + μ S_lo := by
          grw [measure_union_le, measure_union_le, measure_union_le, measure_union_le]
      _ ≤ 0 := by
          rw [nonpos_iff_eq_zero.mp (not_lt.mp h1), nonpos_iff_eq_zero.mp (not_lt.mp h2),
            nonpos_iff_eq_zero.mp (not_lt.mp h3), nonpos_iff_eq_zero.mp (not_lt.mp h4),
            nonpos_iff_eq_zero.mp (not_lt.mp h5)]
          simp
  exact not_le_of_gt hS₀_pos hle

/-! Part 4b: Pointwise failure of the multiplier field on `L^2 → L^2` -/

private lemma part4b {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (hat : IsAtomless μ)
    {S₀ : Set Ω} (hS₀ : MeasurableSet S₀) (hS₀_pos : 0 < μ S₀) (hS₀_fin : μ S₀ < ⊤)
    (cNeg cPos : ℝ) (F : Lp ℝ 2 μ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hF : ∀ u, ∀ᵐ w ∂μ, F u w = clip (u w))
    (hG : ∀ v h, ∀ᵐ w ∂μ, (G v h) w = clipDeriv cNeg cPos (v w) * h w)
    (u : Lp ℝ 2 μ) :
    ¬ NewtonAt F G u := by
  intro hN
  have hlo := isLittleO_iff.mp hN
  let v : Ω → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hv_meas : Measurable v := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hv_ae : u =ᵐ[μ] v := (Lp.aestronglyMeasurable u).ae_eq_mk
  let S1 : Set Ω := S₀ ∩ { w | 0 ≤ v w ∧ v w ≤ 1 }
  let S2 : Set Ω := S₀ ∩ { w | -1 ≤ v w ∧ v w < 0 }
  let S3 : Set Ω := S₀ ∩ { w | 1 < v w }
  let S4 : Set Ω := S₀ ∩ { w | v w < -1 }
  have hcover : S₀ ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro w hw
    by_cases h1 : v w < -1
    · exact Or.inr ⟨hw, h1⟩
    by_cases h2 : v w < 0
    · exact Or.inl (Or.inl (Or.inr ⟨hw, not_lt.mp h1, h2⟩))
    by_cases h3 : v w ≤ 1
    · exact Or.inl (Or.inl (Or.inl ⟨hw, not_lt.mp h2, h3⟩))
    exact Or.inl (Or.inr ⟨hw, not_le.mp h3⟩)
  have hpos_four : 0 < μ S1 ∨ 0 < μ S2 ∨ 0 < μ S3 ∨ 0 < μ S4 := by
    by_contra hall
    push_neg at hall
    obtain ⟨h1, h2, h3, h4⟩ := hall
    have hle : μ S₀ ≤ 0 := by
      calc μ S₀ ≤ μ (S1 ∪ S2 ∪ S3 ∪ S4) := measure_mono hcover
        _ ≤ μ S1 + μ S2 + μ S3 + μ S4 := by
            grw [measure_union_le, measure_union_le, measure_union_le]
        _ ≤ 0 := by
            rw [nonpos_iff_eq_zero.mp h1, nonpos_iff_eq_zero.mp h2,
              nonpos_iff_eq_zero.mp h3, nonpos_iff_eq_zero.mp h4]
            simp
    exact not_le_of_gt hS₀_pos hle
  -- Reusable bump contradiction when on E ⊆ S₀, |clip(v+c) - clip(v) - clipDeriv(v+c)*c| ≥ a > 0
  have hbump : ∀ {T : Set Ω} (hT : MeasurableSet T) (hT_pos : 0 < μ T) (hT_fin : μ T < ⊤)
      (c a : ℝ) (hc : c ≠ 0) (ha : 0 < a)
      (hpt : ∀ w ∈ T, a ≤ |clip (v w + c) - clip (v w) - clipDeriv cNeg cPos (v w + c) * c|),
      False := by
    intro T hT hT_pos hT_fin c a hc ha hpt
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hlo (show 0 < a / (2 * |c|) by positivity))
    let ε_m : ℝ := (δ / (2 * |c|)) ^ 2
    obtain ⟨E, hE_sub, hE_meas, hE_pos, hE_fin, hE_lt⟩ :=
      exists_subset_measure_pos_lt hat hT hT_pos hT_fin (by positivity : 0 < ε_m)
    let h := indicatorConstLp 2 hE_meas (ne_of_lt hE_fin) c
    have hh_norm : ‖h‖ = |c| * Real.sqrt (μ E).toReal :=
      norm_indicatorConstLp_two hE_meas (ne_of_lt hE_fin) c
    have hdist : dist (u + h) u < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, hh_norm]
      have hsq : Real.sqrt (μ E).toReal < δ / (2 * |c|) := by
        rw [Real.sqrt_lt' (by positivity)]
        exact hE_lt
      have : |c| * Real.sqrt (μ E).toReal < |c| * (δ / (2 * |c|)) :=
        mul_lt_mul_of_pos_left hsq hc_pos
      have hsimp : |c| * (δ / (2 * |c|)) = δ / 2 := by field_simp [ne_of_gt hc_pos]
      linarith
    have hupper := hδ hdist
    rw [add_sub_cancel_left] at hupper
    have hlower : a * Real.sqrt (μ E).toReal ≤ ‖F (u + h) - F u - G (u + h) h‖ := by
      refine norm_ge_of_ae_indicator_bound hE_meas (ne_of_lt hE_fin) (le_of_lt ha) ?_
      filter_upwards [Lp.coeFn_sub (F (u + h) - F u) (G (u + h) h),
        Lp.coeFn_sub (F (u + h)) (F u), hF (u + h), hF u, hG (u + h) h,
        Lp.coeFn_add u h,
        indicatorConstLp_coeFn (p := 2) (hs := hE_meas) (hμs := ne_of_lt hE_fin) (c := c),
        hv_ae] with w hsub1 hsub2 hFu1 hFu2 hGu hadd hind hvu
      intro hw
      simp only [hsub1, Pi.sub_apply, hsub2, hFu1, hFu2, hGu, hadd, Pi.add_apply, hvu]
      dsimp only [h]
      simp only [hind, Set.indicator_of_mem hw]
      exact hpt w (hE_sub hw)
    rw [hh_norm] at hupper
    have hsimp : a / (2 * |c|) * (|c| * Real.sqrt (μ E).toReal) = (a / 2) * Real.sqrt (μ E).toReal := by
      field_simp [ne_of_gt hc_pos]
    rw [hsimp] at hupper
    have hsqrt_pos : 0 < Real.sqrt (μ E).toReal :=
      Real.sqrt_pos.mpr (ENNReal.toReal_pos (ne_of_gt hE_pos) (ne_of_lt hE_fin))
    nlinarith
  rcases hpos_four with h1 | h2 | h3 | h4
  · refine hbump (hS₀.inter ((measurableSet_le measurable_const hv_meas).inter
      (measurableSet_le hv_meas measurable_const))) h1
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin) (-3) 1 (by norm_num) zero_lt_one ?_
    intro w ⟨_, hv0, hv1⟩
    simp only [Set.mem_setOf_eq] at hv0 hv1
    rw [clip_eq_neg_one_of_lt (by linarith), clip_eq_self_of_mem (by linarith) hv1,
      clipDeriv_eq_zero_of_lt cNeg cPos (by linarith)]
    rw [zero_mul, sub_zero, abs_of_neg (by linarith)]
    linarith
  · refine hbump (hS₀.inter ((measurableSet_le measurable_const hv_meas).inter
      (measurableSet_lt hv_meas measurable_const))) h2
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin) 3 1 (by norm_num) zero_lt_one ?_
    intro w ⟨_, hv1, hv0⟩
    simp only [Set.mem_setOf_eq] at hv1 hv0
    rw [clip_eq_one_of_gt (by linarith), clip_eq_self_of_mem hv1 (by linarith),
      clipDeriv_eq_zero_of_gt cNeg cPos (by linarith)]
    rw [zero_mul, sub_zero, abs_of_pos (by linarith)]
    linarith
  · let T : ℕ → Set Ω := fun k => S₀ ∩ { w | 1 < v w ∧ v w ≤ (k + 2 : ℝ) }
    have hT_sub : S3 ⊆ ⋃ k, T k := by
      intro w ⟨hwS, hwv⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (v w)
      exact Set.mem_iUnion.mpr ⟨k, hwS, hwv, by linarith⟩
    have hT_pos : ∃ k, 0 < μ (T k) := by
      by_contra hall; push_neg at hall
      have : μ S3 ≤ 0 := by
        calc μ S3 ≤ μ (⋃ k, T k) := measure_mono hT_sub
          _ ≤ ∑' k, μ (T k) := measure_iUnion_le _
          _ = 0 := by simp [fun k => nonpos_iff_eq_zero.mp (hall k)]
      exact not_le_of_gt h3 this
    obtain ⟨k, hk_pos⟩ := hT_pos
    refine hbump (hS₀.inter ((measurableSet_lt measurable_const hv_meas).inter
      (measurableSet_le hv_meas measurable_const))) hk_pos
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin) (-(k + 4 : ℝ)) 2
      (neg_ne_zero.mpr (by positivity)) (by norm_num) ?_
    intro w ⟨_, hv1, hv2⟩
    simp only [Set.mem_setOf_eq] at hv1 hv2
    rw [clip_eq_neg_one_of_lt (by linarith), clip_eq_one_of_gt hv1,
      clipDeriv_eq_zero_of_lt cNeg cPos (by linarith)]
    norm_num
  · let T : ℕ → Set Ω := fun k => S₀ ∩ { w | -(k + 2 : ℝ) ≤ v w ∧ v w < -1 }
    have hT_sub : S4 ⊆ ⋃ k, T k := by
      intro w ⟨hwS, hwv⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (-v w)
      exact Set.mem_iUnion.mpr ⟨k, hwS, by linarith, hwv⟩
    have hT_pos : ∃ k, 0 < μ (T k) := by
      by_contra hall; push_neg at hall
      have : μ S4 ≤ 0 := by
        calc μ S4 ≤ μ (⋃ k, T k) := measure_mono hT_sub
          _ ≤ ∑' k, μ (T k) := measure_iUnion_le _
          _ = 0 := by simp [fun k => nonpos_iff_eq_zero.mp (hall k)]
      exact not_le_of_gt h4 this
    obtain ⟨k, hk_pos⟩ := hT_pos
    refine hbump (hS₀.inter ((measurableSet_le measurable_const hv_meas).inter
      (measurableSet_lt hv_meas measurable_const))) hk_pos
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS₀_fin) (k + 4 : ℝ) 2
      (by positivity) (by norm_num) ?_
    intro w ⟨_, hv1, hv2⟩
    simp only [Set.mem_setOf_eq] at hv1 hv2
    rw [clip_eq_one_of_gt (by linarith), clip_eq_neg_one_of_lt hv2,
      clipDeriv_eq_zero_of_gt cNeg cPos (by linarith)]
    norm_num

/-! Part 4 assembly -/

private lemma part4 :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      IsAtomless μ →
      (∃ s : Set Ω, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) →
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p ≠ ⊤ →
        ∃ F : Lp ℝ 2 μ → Lp ℝ p μ,
          (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) ∧
          ∀ (U : Set (Lp ℝ 2 μ)), IsOpen U → U.Nonempty →
            ∀ G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ p μ,
              ¬ ∀ u ∈ U, NewtonAt F G u) ∧
      (∀ (cNeg cPos : ℝ) (F : Lp ℝ 2 μ → Lp ℝ 2 μ) (G : Lp ℝ 2 μ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        (∀ u, ∀ᵐ w ∂μ, F u w = clip (u w)) →
        (∀ v h, ∀ᵐ w ∂μ, (G v h) w = clipDeriv cNeg cPos (v w) * h w) →
        ∀ u : Lp ℝ 2 μ, ¬ NewtonAt F G u) := by
  intro Ω _ μ hat ⟨S₀, hS₀, hS₀_pos, hS₀_fin⟩
  refine ⟨?_, ?_⟩
  · intro p _ hp2 hp_ne_top
    let F : Lp ℝ 2 μ → Lp ℝ p μ := fun u => (memLp_clip_of_two_le hp2 hp_ne_top u).toLp _
    have hF : ∀ u, ∀ᵐ w ∂μ, F u w = clip (u w) := fun u =>
      (memLp_clip_of_two_le hp2 hp_ne_top u).coeFn_toLp
    refine ⟨F, hF, ?_⟩
    intro U hU hne G hN
    have hF_cont : Continuous F := continuous_clipOp_two_le hp2 hp_ne_top F hF
    obtain ⟨z, _, hz⟩ := exists_hasFDerivAt_of_newtonAt_on_open hU hne hF_cont.continuousOn hN
    let R := restrictOp hp2 hS₀ hS₀_fin
    have hcomp : HasFDerivAt (R ∘ F) (R.comp (G z)) z :=
      (R.hasFDerivAt).comp z hz
    have hRF : ∀ u, ∀ᵐ w ∂μ, (R ∘ F) u w = S₀.indicator (fun w => clip (u w)) w := by
      intro u
      filter_upwards [restrictOp_coeFn hp2 hS₀ hS₀_fin (F u), hF u] with w hw1 hw2
      dsimp only [Function.comp_apply, R]
      rw [hw1]
      by_cases hw : w ∈ S₀
      · simp [Set.indicator_of_mem hw, hw2]
      · simp [Set.indicator_of_notMem hw]
    exact not_hasFDerivAt_restrict_clip hat hS₀ hS₀_pos hS₀_fin (R ∘ F) hRF z (R.comp (G z)) hcomp
  · intro cNeg cPos F G hF hG u
    exact part4b hat hS₀ hS₀_pos hS₀_fin cNeg cPos F G hF hG u

end OMA.P_mo_286160_c3

theorem OMA.solution : type_of% @OMA.S_mo_286160_c3.main :=
  ⟨OMA.P_mo_286160_c3.part1,
   OMA.P_mo_286160_c3.part2,
   OMA.P_mo_286160_c3.part3,
   OMA.P_mo_286160_c3.part4⟩
