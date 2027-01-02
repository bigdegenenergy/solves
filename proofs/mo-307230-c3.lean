import OMAStatements.S_mo_307230_c3

open MeasureTheory Set Filter OMA.S_mo_307230_c3
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section
namespace OMA.P_mo_307230_c3

def p : ℝ := 3 / 2
abbrev D : Set ℝ := Ioo 0 4
abbrev A : Set ℝ := Ioo 2 4

def clip (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Ioo a b).indicator f

lemma clip_mem (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp (clip a b f) q volume := by
  have hs : Function.support (clip a b f) ⊆ Icc a b := by
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem (fun h => hn (Ioo_subset_Icc_self h)) _)
  obtain ⟨C, hC⟩ := (isCompact_Icc.bddAbove_image hf.norm.continuousOn :
    BddAbove ((fun x => ‖f x‖) '' Icc a b))
  refine (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).memLp_of_bound
    (hf.measurable.indicator measurableSet_Ioo).aestronglyMeasurable (max C 0) ?_
  filter_upwards with x
  by_cases hx : x ∈ Ioo a b
  · rw [clip, indicator_of_mem hx]
    exact (hC (mem_image_of_mem _ (Ioo_subset_Icc_self hx))).trans (le_max_left _ _)
  · simp [clip, hx]

lemma capacity_empty (hp : 0 < p) : capacity p (∅ : Set ℝ) = 0 := by
  have hz : Sobolev p (0 : ℝ → ℝ) (0 : ℝ → ℝ) := by
    refine ⟨MemLp.zero, MemLp.zero, ?_⟩
    intro φ hφ hc e
    simp
  apply le_antisymm _ bot_le
  unfold capacity
  refine iInf_le_of_le (∅ : Set ℝ) (iInf_le_of_le isOpen_empty ?_)
  refine iInf_le_of_le (empty_subset (∅ : Set ℝ)) ?_
  refine iInf_le_of_le (0 : ℝ → ℝ) (iInf_le_of_le (0 : ℝ → ℝ) ?_)
  refine iInf_le_of_le hz (iInf_le_of_le (Filter.Eventually.of_forall ?_) ?_)
  · simp
  · simp [ENNReal.zero_rpow_of_pos hp]

lemma interval_clip (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, clip a b f x) = ∫ x in a..b, f x := by
  rw [clip, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

/- Integration by parts identifies the weak derivative of the zero extension. -/
lemma clip_trace {a b : ℝ} (hab : a < b) {f d : ℝ → ℝ}
    (hd : Continuous d) (hf : ∀ x, HasDerivAt f (d x) x)
    (ha : f a = 0) (hb : f b = 0) :
    ZeroTrace p (Ioo a b) (clip a b f) (clip a b d) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hc : Continuous (clip a b f) := by
    classical
    apply continuous_indicator
    · rw [frontier_Ioo hab]
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact hfc.continuousOn
  have hzero (g : ℝ → ℝ) (x : ℝ) (hx : x ∉ Ioo a b) : clip a b g x = 0 :=
    indicator_of_notMem hx _
  refine ⟨⟨clip_mem a b hfc _, clip_mem a b hd _, ?_⟩, ?_, ?_,
    Filter.Eventually.of_forall (hzero f), Filter.Eventually.of_forall (hzero d)⟩
  · intro φ hφ _ e
    have hφd (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
      (hφ.differentiable (by simp) x).hasDerivAt
    have hφdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      hfc.continuousOn hφ.continuous.continuousOn (fun x _ => hf x) (fun x _ => hφd x)
      (hd.intervalIntegrable a b) (hφdc.intervalIntegrable a b)
    rw [hb, ha, zero_mul, zero_mul, sub_self] at hparts
    rw [intervalIntegral.integral_add
      (f := fun x => d x * φ x) (g := fun x => f x * deriv φ x)
      ((hd.mul hφ.continuous).intervalIntegrable a b)
      ((hfc.mul hφdc).intervalIntegrable a b)] at hparts
    simp only [Real.inner_apply, fderiv_eq_smul_deriv, smul_eq_mul]
    have h₁ : (fun x => clip a b f x * (e * deriv φ x)) =
        clip a b (fun x => e * (f x * deriv φ x)) := by
      ext x
      by_cases hx : x ∈ Ioo a b
      · simp only [clip, indicator_of_mem hx]
        ring
      · simp [clip, hx]
    have h₂ : (fun x => clip a b d x * e * φ x) =
        clip a b (fun x => e * (d x * φ x)) := by
      ext x
      by_cases hx : x ∈ Ioo a b
      · simp only [clip, indicator_of_mem hx]
        ring
      · simp [clip, hx]
    rw [h₁, h₂, interval_clip a b hab.le, interval_clip a b hab.le,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith [congrArg (e * ·) hparts]
  · intro ε hε
    exact ⟨∅, isOpen_empty, (capacity_empty (by norm_num [p])).symm ▸ hε, hc.continuousOn⟩
  · have he : {x | x ∉ Ioo a b ∧ clip a b f x ≠ 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      exact hzero f x
    rw [he]
    exact capacity_empty (by norm_num [p])

def cutoff : ContDiffBump (0 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩

/- The cutoff lets us test weak derivatives against affine functions on the support. -/
lemma affine_test {B : Set ℝ} (hB : B ⊆ Metric.ball (0 : ℝ) 5)
    {z Z : ℝ → ℝ} (hz : ZeroTrace p B z Z) (m c : ℝ) :
    (∫ x, m * z x) = -(∫ x, Z x * (m * x + c)) := by
  let φ : ℝ → ℝ := fun x => cutoff x * (m * x + c)
  have hAffine : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => m * x + c) := by fun_prop
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := cutoff.contDiff.mul hAffine
  have hc : HasCompactSupport φ := cutoff.hasCompactSupport.mul_right
  have hl {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) 5) : φ x = m * x + c := by
    dsimp [φ]
    rw [cutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  have hd {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) 5) : deriv φ x = m := by
    apply HasDerivAt.deriv
    have ha : HasDerivAt (fun y : ℝ => m * y + c) m x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul m).add_const c
    exact ha.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun _ hy => hl hy)
  have he := hz.1.2.2 φ hφ hc (1 : ℝ)
  simp only [fderiv_apply_one_eq_deriv, Real.inner_apply, mul_one] at he
  have h₁ : (fun x => z x * deriv φ x) =ᵐ[volume] fun x => m * z x := by
    filter_upwards [hz.2.2.2.1] with x hx
    by_cases h : x ∈ B
    · rw [hd (hB h), mul_comm]
    · simp [hx h]
  have h₂ : (fun x => Z x * φ x) =ᵐ[volume] fun x => Z x * (m * x + c) := by
    filter_upwards [hz.2.2.2.2] with x hx
    by_cases h : x ∈ B
    · rw [hl (hB h)]
    · simp [hx h]
  rwa [integral_congr_ae h₁, integral_congr_ae h₂] at he


lemma interval_ball {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4) :
    Ioo a b ⊆ Metric.ball (0 : ℝ) 5 := by
  intro x hx
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (ha.trans hx.1.le)]
  linarith [hx.2]

lemma integral_grad_zero {z Z : ℝ → ℝ} (hz : ZeroTrace p A z Z) : (∫ x, Z x) = 0 := by
  simpa using (affine_test (interval_ball (a := 2) (b := 4) (by norm_num) le_rfl) hz 0 1).symm

lemma gradient_integrable {z Z : ℝ → ℝ} (hz : ZeroTrace p A z Z) : Integrable Z := by
  have h := hz.1.2.1
  have hr : IntegrableOn Z A := by
    have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [A, Real.volume_Ioo]⟩
    exact (h.restrict A).integrable (by norm_num [p, ENNReal.le_ofReal_iff_toReal_le])
  have he : Z =ᵐ[volume] A.indicator Z := by
    filter_upwards [hz.2.2.2.2] with x hx
    by_cases hA : x ∈ A <;> simp [hA, hx]
  exact ((integrable_indicator_iff measurableSet_Ioo).2 hr).congr he.symm

def torsion (c R x : ℝ) : ℝ := (R ^ 3 - |c - x| ^ (3 : ℕ)) / 3
def torsionGrad (c x : ℝ) : ℝ := |c - x| * (c - x)
def candidate (x : ℝ) : ℝ := (4 * (x - 2) - (x - 2) ^ 3) / 3
def candidateGrad (x : ℝ) : ℝ := 4 / 3 - (x - 2) ^ 2

def u : ℝ → ℝ := clip 0 4 (torsion 2 2)
def U : ℝ → ℝ := clip 0 4 (torsionGrad 2)
def v : ℝ → ℝ := clip 2 4 candidate
def V : ℝ → ℝ := clip 2 4 candidateGrad
def g : ℝ → ℝ := clip 0 4 (fun x => 2 - x)
def localGrad : ℝ → ℝ := clip 2 4 (torsionGrad 3)

lemma torsion_deriv (c R x : ℝ) : HasDerivAt (torsion c R) (torsionGrad c x) x := by
  have h := (hasDerivAt_abs_rpow (c - x) (p := 3) (by norm_num)).comp x
    ((hasDerivAt_id' x).const_sub c)
  have he : ∀ y : ℝ, |c - y| ^ (3 : ℝ) = |c - y| ^ (3 : ℕ) := by simp
  simp only [Function.comp_def, he, show (3 : ℝ) - 2 = 1 by norm_num,
    Real.rpow_one] at h
  change HasDerivAt (fun y => (R ^ 3 - |c - y| ^ (3 : ℕ)) / 3) (|c - x| * (c - x)) x
  convert! (h.const_sub (R ^ 3)).div_const 3 using 1
  ring

lemma candidate_deriv (x : ℝ) : HasDerivAt candidate (candidateGrad x) x := by
  have h := (hasDerivAt_id' x).sub_const 2
  change HasDerivAt (fun y => (4 * (y - 2) - (y - 2) ^ 3) / 3) (4 / 3 - (x - 2) ^ 2) x
  convert! (((h.const_mul 4).sub (h.pow 3)).div_const 3) using 1
  ring

lemma trace_u : ZeroTrace p D u U := by
  exact clip_trace (by norm_num) (by unfold torsionGrad; fun_prop) (torsion_deriv 2 2)
    (by norm_num [torsion]) (by norm_num [torsion])

lemma trace_v : ZeroTrace p A v V := by
  exact clip_trace (by norm_num) (by unfold candidateGrad; fun_prop) candidate_deriv
    (by norm_num [candidate]) (by norm_num [candidate])

lemma trace_test : ZeroTrace p A (clip 2 4 (fun x => candidate x - torsion 3 1 x))
    (clip 2 4 (fun x => candidateGrad x - torsionGrad 3 x)) := by
  apply clip_trace (by norm_num)
  · unfold candidateGrad torsionGrad
    fun_prop
  · exact fun x => (candidate_deriv x).sub (torsion_deriv 3 1 x)
  · norm_num [candidate, torsion]
  · norm_num [candidate, torsion]

lemma flux_sqrt (x : ℝ) :
    flux p x = Real.sqrt (max x 0) - Real.sqrt (max (-x) 0) := by
  simp only [flux, p, Real.norm_eq_abs, smul_eq_mul, show (3 / 2 : ℝ) - 2 = -(1 / 2) by norm_num,
    Real.rpow_neg (abs_nonneg x), ← Real.sqrt_eq_rpow]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
      Real.sqrt_zero, sub_zero]
    by_cases h : x = 0
    · simp [h]
    · have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos_of_pos (lt_of_le_of_ne hx (Ne.symm h))).ne'
      field_simp
      nlinarith [Real.sq_sqrt hx]
  · have hn : 0 < -x := by linarith
    rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (by linarith : x ≤ 0),
      max_eq_left hn.le, Real.sqrt_zero, zero_sub]
    have hs : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos_of_pos hn).ne'
    field_simp
    nlinarith [Real.sq_sqrt hn.le]

lemma flux_cont : Continuous (flux p : ℝ → ℝ) := by
  rw [show (flux p : ℝ → ℝ) =
    (fun x => Real.sqrt (max x 0) - Real.sqrt (max (-x) 0)) from funext flux_sqrt]
  fun_prop

lemma flux_strict : StrictMono (flux p : ℝ → ℝ) := by
  intro x y hxy
  rw [flux_sqrt, flux_sqrt]
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hx.trans hxy.le
    simp only [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy), Real.sqrt_zero, sub_zero]
    exact Real.strictMonoOn_sqrt hx hy hxy
  · have hnx : x < 0 := lt_of_not_ge hx
    rw [max_eq_right hnx.le, max_eq_left (neg_nonneg.mpr hnx.le), Real.sqrt_zero, zero_sub]
    by_cases hy : y ≤ 0
    · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), Real.sqrt_zero, zero_sub]
      exact neg_lt_neg (Real.strictMonoOn_sqrt (neg_nonneg.mpr hy)
        (neg_nonneg.mpr hnx.le) (neg_lt_neg hxy))
    · have hpy := lt_of_not_ge hy
      rw [max_eq_left hpy.le, max_eq_right (neg_nonpos.mpr hpy.le), Real.sqrt_zero, sub_zero]
      have hpos := Real.sqrt_pos_of_pos (neg_pos.mpr hnx)
      linarith [Real.sqrt_nonneg y]

lemma flux_torsion (c x : ℝ) : flux p (torsionGrad c x) = c - x := by
  unfold torsionGrad
  by_cases h : 0 ≤ c - x
  · rw [abs_of_nonneg h, ← sq, flux_sqrt, max_eq_left (sq_nonneg _),
      max_eq_right (neg_nonpos.mpr (sq_nonneg _)), Real.sqrt_zero, sub_zero, Real.sqrt_sq h]
  · have hn : c - x ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos hn, neg_mul, ← sq, flux_sqrt, max_eq_right (neg_nonpos.mpr (sq_nonneg _)),
      neg_neg, max_eq_left (sq_nonneg _), Real.sqrt_zero, zero_sub, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hn, neg_neg]

lemma flux_U (x : ℝ) : flux p (U x) = g x := by
  by_cases h : x ∈ D
  · exact (by simpa [U, g, clip, D, h] using flux_torsion 2 x)
  · simp [U, g, clip, h, flux]

lemma solves : WeakSolution p D g u U := by
  refine ⟨trace_u, fun z Z _ => ?_⟩
  simp_rw [flux_U]

lemma one : IsOne p D g := by
  intro z Z hz
  have he := affine_test (interval_ball (a := 0) (b := 4) le_rfl le_rfl) hz (-1) 2
  simp only [neg_one_mul, integral_neg] at he
  simp only [Real.inner_apply]
  rw [neg_inj] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [hz.2.2.2.2] with x hx
  by_cases h : x ∈ D
  · simp [g, clip, h]
    ring
  · simp [hx h]

lemma residual (x : ℝ) (hx : x ∈ A) : U x - V x = -(4 / 3) := by
  have hD : x ∈ D := ⟨by linarith [hx.1], hx.2⟩
  have h : 2 - x ≤ 0 := by linarith [hx.1]
  simp only [U, V, clip, indicator_of_mem hD, indicator_of_mem hx,
    candidateGrad, torsionGrad, abs_of_nonpos h]
  ring

lemma tangent (x : ℝ) :
    ‖-(4 / 3 : ℝ)‖ ^ p - p * Real.sqrt (4 / 3) * (x - (-(4 / 3))) ≤ ‖x‖ ^ p := by
  have pow (y : ℝ) (hy : 0 ≤ y) : y ^ p = (Real.sqrt y) ^ (3 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num [p]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by norm_num : -(4 / 3 : ℝ) < 0),
    neg_neg, pow _ (by norm_num), pow _ (abs_nonneg x)]
  have hs := Real.sqrt_nonneg |x|
  have ht := Real.sqrt_nonneg (4 / 3)
  have hsq := Real.sq_sqrt (abs_nonneg x)
  have htq := Real.sq_sqrt (by norm_num : 0 ≤ (4 / 3 : ℝ))
  have hf := mul_nonneg (sq_nonneg (Real.sqrt |x| - Real.sqrt (4 / 3)))
    (show 0 ≤ Real.sqrt |x| + Real.sqrt (4 / 3) / 2 by positivity)
  have he := mul_nonneg (show 0 ≤ (3 / 2) * Real.sqrt (4 / 3) by positivity)
    (show 0 ≤ |x| + x by linarith [neg_abs_le x])
  dsimp [p]
  nlinarith [congrArg (fun y => Real.sqrt (4 / 3) * y) hsq,
    congrArg (fun y => Real.sqrt (4 / 3) * y) htq]

lemma energy_integrable {W : ℝ → ℝ} (hW : MemLp W (ENNReal.ofReal p) volume) :
    Integrable (fun x => ‖U x - W x‖ ^ p) := by
  have hi := (trace_u.1.2.1.sub hW).integrable_norm_rpow
    (by norm_num [p]) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (by norm_num [p] : 0 ≤ p), Pi.sub_apply] using hi

/- The residual is constant on the smaller interval. The integrated tangent term
vanishes because both competitor gradients have zero integral. -/
lemma nearest : IsProjection p A U v V := by
  refine ⟨trace_v, ?_⟩
  intro w W hw
  let k := -(p * Real.sqrt (4 / 3))
  have hl : Integrable (fun x => k * (V x - W x)) :=
    ((gradient_integrable trace_v).sub (gradient_integrable hw)).const_mul k
  have hz : (∫ x, k * (V x - W x)) = 0 := by
    rw [integral_const_mul, integral_sub (gradient_integrable trace_v) (gradient_integrable hw),
      integral_grad_zero trace_v, integral_grad_zero hw, sub_self, mul_zero]
  have hv := energy_integrable trace_v.1.2.1
  calc
    _ = ∫ x, ‖U x - V x‖ ^ p + k * (V x - W x) := by
      rw [integral_add hv hl, hz, add_zero]
    _ ≤ _ := by
      refine integral_mono_ae (hv.add hl) (energy_integrable hw.1.2.1) ?_
      filter_upwards [trace_v.2.2.2.2, hw.2.2.2.2] with x hx hy
      by_cases h : x ∈ A
      · have hr := residual x h
        have he : U x - W x - -(4 / 3) = V x - W x := by linarith
        simpa only [Pi.add_apply, hr, ← he, k, neg_mul, sub_eq_add_neg] using tangent (U x - W x)
      · simp [hx h, hy h]

/- Compare the projected gradient with the torsion gradient on the smaller interval.
Their difference gives a test whose flux pairing is strictly positive. -/
lemma fails : ¬ WeakSolution p A g v V := by
  intro h
  let z := clip 2 4 (fun x => candidate x - torsion 3 1 x)
  let Z := clip 2 4 (fun x => candidateGrad x - torsionGrad 3 x)
  let F := fun x => (flux p (candidateGrad x) - flux p (torsionGrad 3 x)) *
    (candidateGrad x - torsionGrad 3 x)
  have hc : Continuous F := by
    unfold F
    exact ((flux_cont.comp (by unfold candidateGrad; fun_prop)).sub
      (flux_cont.comp (by unfold torsionGrad; fun_prop))).mul
      ((by unfold candidateGrad; fun_prop : Continuous candidateGrad).sub
      (by unfold torsionGrad; fun_prop))
  have hh := h.2 z Z trace_test
  simp only [Real.inner_apply] at hh
  have hflux : ∀ x ∈ A, flux p (localGrad x) = g x + 1 := by
    intro x hx
    have hxD : x ∈ D := ⟨by linarith [hx.1], hx.2⟩
    simp only [localGrad, g, clip, indicator_of_mem hx, indicator_of_mem hxD, flux_torsion]
    ring
  have hleft : (fun x => flux p (V x) * Z x) =
      clip 2 4 (fun x => flux p (candidateGrad x) * (candidateGrad x - torsionGrad 3 x)) := by
    ext x
    by_cases hx : x ∈ A <;> simp [V, Z, clip, hx]
  have hright : (fun x => flux p (localGrad x) * Z x) =
      clip 2 4 (fun x => flux p (torsionGrad 3 x) * (candidateGrad x - torsionGrad 3 x)) := by
    ext x
    by_cases hx : x ∈ A <;> simp [localGrad, Z, clip, hx]
  have hl : Integrable (fun x => flux p (V x) * Z x) := by
    rw [hleft]
    apply memLp_one_iff_integrable.mp (clip_mem _ _ ?_ 1)
    exact (flux_cont.comp (by unfold candidateGrad; fun_prop)).mul
      ((by unfold candidateGrad; fun_prop : Continuous candidateGrad).sub
        (by unfold torsionGrad; fun_prop))
  have hr : Integrable (fun x => flux p (localGrad x) * Z x) := by
    rw [hright]
    apply memLp_one_iff_integrable.mp (clip_mem _ _ ?_ 1)
    exact (flux_cont.comp (by unfold torsionGrad; fun_prop)).mul
      ((by unfold candidateGrad; fun_prop : Continuous candidateGrad).sub
        (by unfold torsionGrad; fun_prop))
  have hz : Integrable Z := gradient_integrable trace_test
  have hgZ : (fun x => g x * Z x) =
      (fun x => flux p (localGrad x) * Z x - Z x) := by
    ext x
    by_cases hx : x ∈ A
    · rw [hflux x hx]
      ring
    · simp [Z, clip, hx]
  rw [hgZ, integral_sub hr hz, integral_grad_zero trace_test, sub_zero] at hh
  have he : (fun x => flux p (V x) * Z x - flux p (localGrad x) * Z x) = clip 2 4 F := by
    ext x
    have h₁ := congrFun hleft x
    have h₂ := congrFun hright x
    rw [h₁, h₂]
    by_cases hx : x ∈ A
    · simp only [F, clip, indicator_of_mem hx]
      ring
    · simp [clip, hx]
  have hzero : (∫ x, clip 2 4 F x) = 0 := by
    rw [← he, integral_sub hl hr, hh, sub_self]
  have hf (x : ℝ) : 0 ≤ F x := by
    rcases le_total (candidateGrad x) (torsionGrad 3 x) with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (flux_strict.monotone hle))
        (sub_nonpos.mpr hle)
    · exact mul_nonneg (sub_nonneg.mpr (flux_strict.monotone hge)) (sub_nonneg.mpr hge)
  have hnon : 0 ≤ (clip 2 4 F) := by
    intro x
    by_cases hx : x ∈ A <;> simp [clip, hx, hf]
  have hae := (integral_eq_zero_iff_of_nonneg hnon
    (memLp_one_iff_integrable.mp (clip_mem 2 4 hc 1))).mp hzero
  have hs : IsOpen (A ∩ {x | 0 < F x}) := isOpen_Ioo.inter (isOpen_lt continuous_const hc)
  have hpos : 0 < F (5 / 2) := by
    have hh : torsionGrad 3 (5 / 2) < candidateGrad (5 / 2) := by
      norm_num [torsionGrad, candidateGrad]
    exact mul_pos (sub_pos.mpr (flux_strict hh)) (sub_pos.mpr hh)
  have hne : (A ∩ {x | 0 < F x}).Nonempty := ⟨5 / 2, by norm_num [A, hpos]⟩
  have hnull := ae_iff.mp hae
  have hsub : A ∩ {x | 0 < F x} ⊆ {x | ¬ clip 2 4 F x = (0 : ℝ → ℝ) x} := by
    intro x hx
    change clip 2 4 F x ≠ 0
    rw [clip, indicator_of_mem hx.1]
    exact ne_of_gt hx.2
  exact (not_lt_of_ge ((measure_mono hsub).trans_eq hnull)) (hs.measure_pos volume hne)

lemma refute (q : Prop) : ¬ Preserves q := by
  intro h
  apply fails
  exact h ℝ D A isOpen_Ioo (Metric.isBounded_Ioo _ _)
    (Ioo_subset_Ioo (by norm_num) le_rfl) p (by norm_num [p]) (Or.inl isOpen_Ioo)
    g u v U V (clip_mem _ _ (by fun_prop) _) (fun _ => one) solves nearest

end OMA.P_mo_307230_c3

theorem OMA.solution : type_of% @OMA.S_mo_307230_c3.main :=
  ⟨OMA.P_mo_307230_c3.refute False, OMA.P_mo_307230_c3.refute True⟩
