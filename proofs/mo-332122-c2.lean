import OMAStatements.S_mo_332122_c2
import Mathlib

-- Credit: @bigdegenenergy
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_332122_c2

namespace OMA.P_mo_332122_c2

private def shift {n : ℕ} (T : ℝ) (k : Fin n → ℤ) (x : X n) : X n :=
  x + fun i => (k i : ℝ) * T

private def cube (n : ℕ) (T : ℝ) : Set (X n) :=
  Set.Icc 0 (fun _ => T)

private lemma periodic_fderiv {n : ℕ} {T : ℝ} {v : X n → ℂ} (hv : Periodic T v) :
    Periodic T (fderiv ℝ v) := by
  intro k x
  have h1 : fderiv ℝ (fun y : X n => v (y + fun i => (k i : ℝ) * T)) x =
      fderiv ℝ v (x + fun i => (k i : ℝ) * T) :=
    fderiv_comp_add_right _
  have h2 : (fun y : X n => v (y + fun i => (k i : ℝ) * T)) = v := funext (hv k)
  rw [h2] at h1
  exact h1.symm

private lemma holderConj_finrank (n : ℕ) (hn : 2 ≤ n) :
    NNReal.HolderConjugate (Module.finrank ℝ (X n) : ℝ≥0) (NNReal.conjExponent n) := by
  have hfin : Module.finrank ℝ (X n) = n := by simp [X]
  rw [hfin]
  have hn' : (1 : ℝ≥0) < (n : ℝ≥0) := by
    exact_mod_cast (by omega : 1 < n)
  exact NNReal.HolderConjugate.conjExponent hn'

private lemma exists_cutoff (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ (φ : X n → ℝ) (M : ℝ),
      ContDiff ℝ 1 φ ∧
      HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ 1) ∧
      (∀ x ∈ cube n T, φ x = 1) ∧
      (tsupport φ ⊆ Set.Icc (fun _ => -T) (fun _ => 2 * T)) ∧
      (0 ≤ M) ∧
      (∀ x, ‖fderiv ℝ φ x‖ ≤ M) := by
  let ψ : ContDiffBump (T / 2) := ⟨T / 2, T, by linarith, by linarith⟩
  let φ : X n → ℝ := fun x => ∏ i : Fin n, ψ (x i)
  have hψ_smooth : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff (n := (1 : ℕ∞))
  have hφ_smooth : ContDiff ℝ 1 φ := by
    change ContDiff ℝ 1 (fun x : X n => ∏ i : Fin n, ψ (x i))
    fun_prop
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => Finset.prod_nonneg fun i _ => ψ.nonneg
  have hφ_le_one : ∀ x, φ x ≤ 1 := fun x =>
    Finset.prod_le_one (fun i _ => ψ.nonneg) (fun i _ => ψ.le_one)
  have hφ_one : ∀ x ∈ cube n T, φ x = 1 := by
    intro x hx
    apply Finset.prod_eq_one
    intro i _
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have h0 : 0 ≤ x i := hx.1 i
    have h1 : x i ≤ T := hx.2 i
    change -(T / 2) ≤ x i - T / 2 ∧ x i - T / 2 ≤ T / 2
    constructor <;> linarith
  have hφ_tsupp : tsupport φ ⊆ Set.Icc (fun _ => -T) (fun _ => 2 * T) := by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hbad : ∃ i : Fin n, x i < -T ∨ 2 * T < x i := by
        by_contra hall
        push Not at hall
        apply hnot
        exact ⟨fun i => (hall i).1, fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hbad
      have hzero : ψ (x i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [Real.dist_eq]
        rcases hi with hlt | hgt
        · rw [abs_of_neg (by linarith)]
          change T ≤ -(x i - T / 2)
          linarith
        · rw [abs_of_pos (by linarith)]
          change T ≤ x i - T / 2
          linarith
      apply hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    · exact isClosed_Icc
  have hφ_supp : HasCompactSupport φ := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans hφ_tsupp)
  have hfd_cont : Continuous (fun x => ‖fderiv ℝ φ x‖) :=
    (hφ_smooth.continuous_fderiv one_ne_zero).norm
  have hfd_zero : ∀ x, x ∉ Set.Icc (fun _ => -T) (fun _ => 2 * T) → fderiv ℝ φ x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport φ := fun h => hx (hφ_tsupp h)
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hnot (tsupport_fderiv_subset ℝ h))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := fun _ : Fin n => -T) (b := fun _ : Fin n => 2 * T)).exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨φ, max M₀ 0, hφ_smooth, hφ_supp, hφ_nonneg, hφ_le_one, hφ_one, hφ_tsupp,
    le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Set.Icc (fun _ => -T) (fun _ => 2 * T)
  · have h := hM₀ x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · simp [hfd_zero x hx]

private lemma big_cube_subset_union (n : ℕ) {T : ℝ} (_hT : 0 < T) :
    Set.Icc (fun _ : Fin n => -T) (fun _ : Fin n => 2 * T) ⊆
      ⋃ k ∈ (Fintype.piFinset fun _ : Fin n => Finset.Icc (-1 : ℤ) 1),
        shift T k '' cube n T := by
  intro x hx
  have hcoord : ∀ i : Fin n, ∃ ki : ℤ, ki ∈ Finset.Icc (-1 : ℤ) 1 ∧
      0 ≤ x i - (ki : ℝ) * T ∧ x i - (ki : ℝ) * T ≤ T := by
    intro i
    have hlo : -T ≤ x i := hx.1 i
    have hhi : x i ≤ 2 * T := hx.2 i
    by_cases h1 : x i < 0
    · refine ⟨-1, by simp, ?_, ?_⟩ <;> push_cast <;> linarith
    · by_cases h2 : x i ≤ T
      · refine ⟨0, by simp, ?_, ?_⟩ <;> push_cast <;> linarith
      · refine ⟨1, by simp, ?_, ?_⟩ <;> push_cast <;> linarith
  choose k hk h0 h1 using hcoord
  refine Set.mem_iUnion₂.mpr ⟨k, Fintype.mem_piFinset.mpr hk, ?_⟩
  refine ⟨fun i => x i - (k i : ℝ) * T, ⟨h0, h1⟩, ?_⟩
  funext i
  simp [shift]

private lemma lintegral_shift_eq {n : ℕ} {T : ℝ} (k : Fin n → ℤ)
    {g : X n → ℝ≥0∞} (hg : Periodic T g) :
    ∫⁻ x in shift T k '' cube n T, g x ∂volume = ∫⁻ x in cube n T, g x ∂volume := by
  let c : X n := fun i => (k i : ℝ) * T
  have heq : shift T k '' cube n T = (· + c) '' cube n T := rfl
  rw [heq]
  have hmp : MeasurePreserving (fun x : X n => x + c) volume volume :=
    measurePreserving_add_right volume c
  have hmeas : MeasurableEmbedding (fun x : X n => x + c) :=
    measurableEmbedding_addRight c
  rw [← hmp.restrict_image_emb hmeas (cube n T) |>.lintegral_comp_emb hmeas]
  congr 1
  funext x
  exact hg k x

private lemma smooth_periodic_bound (n : ℕ) (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ v : X n → ℂ, ContDiff ℝ 1 v → Periodic T v →
      eLpNorm (fun x => v x * v x) (NNReal.conjExponent n) (cell n T) ≤
        C * (eLpNorm v 2 (cell n T) *
          (eLpNorm v 2 (cell n T) + eLpNorm (fderiv ℝ v) 2 (cell n T))) := by
  obtain ⟨φ, M, hφ_smooth, hφ_supp, hφ_nonneg, hφ_le_one, hφ_one, hφ_tsupp, hM_nonneg, hM_bound⟩ :=
    exists_cutoff n hT
  let q : ℝ≥0 := NNReal.conjExponent n
  let K : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-1 : ℤ) 1
  let CGNS : ℝ≥0∞ := (eLpNormLESNormFDerivOneConst (volume : Measure (X n)) q : ℝ≥0∞)
  let M' : ℝ≥0∞ := ENNReal.ofReal (max M 2)
  let C : ℝ≥0∞ := CGNS * (K.card : ℝ≥0∞) * M'
  refine ⟨C, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top K.card))
      ENNReal.ofReal_lt_top
  intro v hv_smooth hv_per
  let w : X n → ℂ := fun x => (φ x : ℂ) * (v x * v x)
  have hw_smooth : ContDiff ℝ 1 w := by
    have hφc : ContDiff ℝ 1 (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ_smooth
    exact hφc.mul (hv_smooth.mul hv_smooth)
  have hw_supp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx =>
      subset_closure fun hφ0 => hx (by simp [w, hφ0])
  have hw_eq_on : ∀ x ∈ cube n T, w x = v x * v x := by
    intro x hx
    simp [w, hφ_one x hx]
  have hstep1 : eLpNorm (fun x => v x * v x) q (cell n T) ≤ eLpNorm w q volume := by
    have h1 : eLpNorm (fun x => v x * v x) q (cell n T) = eLpNorm w q (cell n T) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
      exact (hw_eq_on x hx).symm
    rw [h1]
    exact eLpNorm_mono_measure w Measure.restrict_le_self
  have hstep2 : eLpNorm w q volume ≤ CGNS * eLpNorm (fderiv ℝ w) 1 volume :=
    eLpNorm_le_eLpNorm_fderiv_one volume hw_smooth hw_supp (holderConj_finrank n hn)
  have hfd_bound : ∀ x : X n,
      ‖fderiv ℝ w x‖ₑ ≤ ENNReal.ofReal M * (‖v x‖ₑ * ‖v x‖ₑ) +
        ENNReal.ofReal 2 * (‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ) := by
    intro x
    have hφd : DifferentiableAt ℝ φ x := hφ_smooth.differentiable one_ne_zero x
    have hvd : DifferentiableAt ℝ v x := hv_smooth.differentiable one_ne_zero x
    have hφcd : HasFDerivAt (fun y => (φ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hφd.hasFDerivAt
    have hvvd : HasFDerivAt (fun y => v y * v y) (v x • fderiv ℝ v x + v x • fderiv ℝ v x) x := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hvd.hasFDerivAt hvd.hasFDerivAt
      convert h <;> rfl
    have hwd : HasFDerivAt w
        ((φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x) +
          (v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))) x := by
      have h := HasFDerivAt.mul (𝕜 := ℝ) hφcd hvvd
      convert h <;> rfl
    rw [hwd.fderiv]
    have hsmul_le : ∀ (c : ℂ) (L : X n →L[ℝ] ℂ), ‖c • L‖ ≤ ‖c‖ * ‖L‖ := fun c L =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
        simpa [smul_apply, norm_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg c)
    have hofReal_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
    have hnorm : ‖(φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x) +
        (v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))‖ ≤
        M * (‖v x‖ * ‖v x‖) + 2 * (‖v x‖ * ‖fderiv ℝ v x‖) := by
      calc ‖(φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x) +
            (v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))‖
          ≤ ‖(φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x)‖ +
            ‖(v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))‖ := norm_add_le _ _
        _ ≤ ‖(φ x : ℂ)‖ * ‖v x • fderiv ℝ v x + v x • fderiv ℝ v x‖ +
            ‖v x * v x‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ φ x)‖ := by
              gcongr <;> exact hsmul_le _ _
        _ ≤ 1 * (‖v x‖ * ‖fderiv ℝ v x‖ + ‖v x‖ * ‖fderiv ℝ v x‖) +
            (‖v x‖ * ‖v x‖) * (‖Complex.ofRealCLM‖ * ‖fderiv ℝ φ x‖) := by
              gcongr
              · rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg x)]
                exact hφ_le_one x
              · exact (norm_add_le _ _).trans (by gcongr <;> exact hsmul_le _ _)
              · rw [norm_mul]
              · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * (‖v x‖ * ‖fderiv ℝ v x‖) + (‖v x‖ * ‖v x‖) * (1 * M) := by
              have h1 : 1 * (‖v x‖ * ‖fderiv ℝ v x‖ + ‖v x‖ * ‖fderiv ℝ v x‖) ≤
                  2 * (‖v x‖ * ‖fderiv ℝ v x‖) := by linarith
              have h2 : ‖Complex.ofRealCLM‖ * ‖fderiv ℝ φ x‖ ≤ 1 * M :=
                mul_le_mul hofReal_le (hM_bound x) (norm_nonneg _) zero_le_one
              exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = M * (‖v x‖ * ‖v x‖) + 2 * (‖v x‖ * ‖fderiv ℝ v x‖) := by ring
    calc ‖(φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x) +
          (v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))‖ₑ
        = ENNReal.ofReal ‖(φ x : ℂ) • (v x • fderiv ℝ v x + v x • fderiv ℝ v x) +
          (v x * v x) • (Complex.ofRealCLM.comp (fderiv ℝ φ x))‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (M * (‖v x‖ * ‖v x‖) + 2 * (‖v x‖ * ‖fderiv ℝ v x‖)) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal M * (‖v x‖ₑ * ‖v x‖ₑ) +
          ENNReal.ofReal 2 * (‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ) := by
          simp only [ENNReal.ofReal_add (by positivity : 0 ≤ M * (‖v x‖ * ‖v x‖))
              (by positivity : 0 ≤ 2 * (‖v x‖ * ‖fderiv ℝ v x‖)),
            ENNReal.ofReal_mul hM_nonneg,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (norm_nonneg (v x)),
            ofReal_norm]
  have hfd_zero : ∀ x, x ∉ Set.Icc (fun _ => -T) (fun _ => 2 * T) → fderiv ℝ w x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport w := by
      intro h
      apply hx
      apply hφ_tsupp
      have hsub : Function.support w ⊆ Function.support φ := by
        intro y hy hφ0
        apply hy
        simp [w, hφ0]
      exact closure_mono hsub h
    exact image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_fderiv_subset ℝ h))
  have hper_g : Periodic T (fun x =>
      ENNReal.ofReal M * (‖v x‖ₑ * ‖v x‖ₑ) +
      ENNReal.ofReal 2 * (‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ)) := by
    intro k x
    have hv' := hv_per k x
    have hd' := periodic_fderiv hv_per k x
    change ENNReal.ofReal M * (‖v (x + fun i => (k i : ℝ) * T)‖ₑ * ‖v (x + fun i => (k i : ℝ) * T)‖ₑ) +
      ENNReal.ofReal 2 * (‖v (x + fun i => (k i : ℝ) * T)‖ₑ * ‖fderiv ℝ v (x + fun i => (k i : ℝ) * T)‖ₑ) = _
    simp [hv', hd']
  let g : X n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal M * (‖v x‖ₑ * ‖v x‖ₑ) +
    ENNReal.ofReal 2 * (‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ)
  have hstep3 : eLpNorm (fderiv ℝ w) 1 volume ≤ (K.card : ℝ≥0∞) * ∫⁻ x, g x ∂(cell n T) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc ∫⁻ x, ‖fderiv ℝ w x‖ₑ ∂volume
        = ∫⁻ x in Set.Icc (fun _ => -T) (fun _ => 2 * T), ‖fderiv ℝ w x‖ₑ ∂volume := by
          rw [← lintegral_indicator isClosed_Icc.measurableSet]
          congr 1
          funext x
          by_cases hx : x ∈ Set.Icc (fun _ => -T) (fun _ => 2 * T)
          · simp [hx]
          · simp only [Set.indicator_of_notMem hx, hfd_zero x hx, ← ofReal_norm, norm_zero,
              ENNReal.ofReal_zero]
      _ ≤ ∫⁻ x in ⋃ k ∈ K, shift T k '' cube n T, ‖fderiv ℝ w x‖ₑ ∂volume :=
          lintegral_mono_set (big_cube_subset_union n hT)
      _ ≤ ∑ k ∈ K, ∫⁻ x in shift T k '' cube n T, ‖fderiv ℝ w x‖ₑ ∂volume := by
          have hmeas_s : ∀ k : Fin n → ℤ, MeasurableSet (shift T k '' cube n T) := fun k =>
            (measurableEmbedding_addRight _).measurableSet_image.mpr isClosed_Icc.measurableSet
          have hmeas_u : MeasurableSet (⋃ k ∈ K, shift T k '' cube n T) :=
            MeasurableSet.biUnion K.countable_toSet fun k _ => hmeas_s k
          rw [← lintegral_indicator hmeas_u]
          calc ∫⁻ x, (⋃ k ∈ K, shift T k '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x ∂volume
              ≤ ∫⁻ x, ∑ k ∈ K, (shift T k '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x ∂volume := by
                apply lintegral_mono
                intro x
                by_cases hx : x ∈ ⋃ k ∈ K, shift T k '' cube n T
                · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hx
                  rw [Set.indicator_of_mem hx]
                  calc ‖fderiv ℝ w x‖ₑ = (shift T k '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x :=
                        (Set.indicator_of_mem hxk (fun y => ‖fderiv ℝ w y‖ₑ)).symm
                    _ ≤ ∑ k' ∈ K, (shift T k' '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x :=
                        Finset.single_le_sum
                          (f := fun k' => (shift T k' '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x)
                          (fun _ _ => zero_le) hk
                · rw [Set.indicator_of_notMem hx]
                  exact zero_le
            _ = ∑ k ∈ K, ∫⁻ x, (shift T k '' cube n T).indicator (fun y => ‖fderiv ℝ w y‖ₑ) x ∂volume := by
                apply lintegral_finsetSum
                intro k _
                exact (hw_smooth.continuous_fderiv one_ne_zero).measurable.enorm.indicator (hmeas_s k)
            _ = ∑ k ∈ K, ∫⁻ x in shift T k '' cube n T, ‖fderiv ℝ w x‖ₑ ∂volume := by
                apply Finset.sum_congr rfl
                intro k _
                exact lintegral_indicator (hmeas_s k) _
      _ ≤ ∑ k ∈ K, ∫⁻ x in shift T k '' cube n T, g x ∂volume := by
          apply Finset.sum_le_sum
          intro k _
          exact lintegral_mono hfd_bound
      _ = ∑ k ∈ K, ∫⁻ x in cube n T, g x ∂volume := by
          apply Finset.sum_congr rfl
          intro k _
          exact lintegral_shift_eq k hper_g
      _ = (K.card : ℝ≥0∞) * ∫⁻ x, g x ∂(cell n T) := by
          simp [cell, cube, Finset.sum_const, nsmul_eq_mul]
  have hv_aem : AEMeasurable (fun x => ‖v x‖ₑ) (cell n T) :=
    hv_smooth.continuous.aestronglyMeasurable.enorm
  have hd_aem : AEMeasurable (fun x => ‖fderiv ℝ v x‖ₑ) (cell n T) :=
    (hv_smooth.continuous_fderiv one_ne_zero).aestronglyMeasurable.enorm
  have hl2_sq : ∫⁻ x, ‖v x‖ₑ * ‖v x‖ₑ ∂(cell n T) =
      eLpNorm v 2 (cell n T) * eLpNorm v 2 (cell n T) := by
    have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (f := v) (μ := cell n T)
    have h2 : (eLpNorm v 2 (cell n T)) ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂(cell n T) := by
      rw [h, ← ENNReal.rpow_mul]
      norm_num
    rw [show eLpNorm v 2 (cell n T) * eLpNorm v 2 (cell n T) =
      (eLpNorm v 2 (cell n T)) ^ (2 : ℝ) by norm_cast; ring, h2]
    congr 1
    funext x
    norm_cast
    ring
  have hl2_cs : ∫⁻ x, ‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ ∂(cell n T) ≤
      eLpNorm v 2 (cell n T) * eLpNorm (fderiv ℝ v) 2 (cell n T) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (cell n T)
      Real.HolderConjugate.two_two hv_aem hd_aem
    have hv2 : (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂(cell n T)) ^ (1 / (2 : ℝ)) =
        eLpNorm v 2 (cell n T) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      norm_num
    have hd2 : (∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ (2 : ℝ) ∂(cell n T)) ^ (1 / (2 : ℝ)) =
        eLpNorm (fderiv ℝ v) 2 (cell n T) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      norm_num
    rw [hv2, hd2] at h
    exact h
  have hstep4 : ∫⁻ x, g x ∂(cell n T) ≤
      M' * (eLpNorm v 2 (cell n T) * (eLpNorm v 2 (cell n T) + eLpNorm (fderiv ℝ v) 2 (cell n T))) := by
    have hadd : ∫⁻ x, g x ∂(cell n T) =
        ENNReal.ofReal M * ∫⁻ x, ‖v x‖ₑ * ‖v x‖ₑ ∂(cell n T) +
        ENNReal.ofReal 2 * ∫⁻ x, ‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ ∂(cell n T) := by
      have hm1 : AEMeasurable (fun x => ‖v x‖ₑ * ‖v x‖ₑ) (cell n T) := hv_aem.mul hv_aem
      have hm2 : AEMeasurable (fun x => ‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ) (cell n T) := hv_aem.mul hd_aem
      have hm1c : AEMeasurable (fun x => ENNReal.ofReal M * (‖v x‖ₑ * ‖v x‖ₑ)) (cell n T) :=
        hm1.const_mul _
      dsimp [g]
      rw [lintegral_add_left' hm1c, lintegral_const_mul'' _ hm1, lintegral_const_mul'' _ hm2]
    rw [hadd, hl2_sq]
    calc ENNReal.ofReal M * (eLpNorm v 2 (cell n T) * eLpNorm v 2 (cell n T)) +
          ENNReal.ofReal 2 * ∫⁻ x, ‖v x‖ₑ * ‖fderiv ℝ v x‖ₑ ∂(cell n T)
        ≤ M' * (eLpNorm v 2 (cell n T) * eLpNorm v 2 (cell n T)) +
          M' * (eLpNorm v 2 (cell n T) * eLpNorm (fderiv ℝ v) 2 (cell n T)) := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
            · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ = M' * (eLpNorm v 2 (cell n T) *
            (eLpNorm v 2 (cell n T) + eLpNorm (fderiv ℝ v) 2 (cell n T))) := by
            rw [← mul_add, ← mul_add]
  calc eLpNorm (fun x => v x * v x) q (cell n T)
      ≤ eLpNorm w q volume := hstep1
    _ ≤ CGNS * eLpNorm (fderiv ℝ w) 1 volume := hstep2
    _ ≤ CGNS * ((K.card : ℝ≥0∞) * ∫⁻ x, g x ∂(cell n T)) := by gcongr
    _ ≤ CGNS * ((K.card : ℝ≥0∞) * (M' *
          (eLpNorm v 2 (cell n T) * (eLpNorm v 2 (cell n T) + eLpNorm (fderiv ℝ v) 2 (cell n T))))) := by
          gcongr
    _ = C * (eLpNorm v 2 (cell n T) *
          (eLpNorm v 2 (cell n T) + eLpNorm (fderiv ℝ v) 2 (cell n T))) := by
          simp only [C, mul_assoc]

private lemma tendsto_eLpNorm_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : AEStronglyMeasurable g μ)
    (hlim : Tendsto (fun j => eLpNorm (f j - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have hle : ∀ j, eLpNorm (f j) 2 μ ≤ eLpNorm g 2 μ + eLpNorm (f j - g) 2 μ := by
    intro j
    have heq : f j = g + (f j - g) := by funext x; simp
    calc eLpNorm (f j) 2 μ = eLpNorm (g + (f j - g)) 2 μ := by congr 1
      _ ≤ eLpNorm g 2 μ + eLpNorm (f j - g) 2 μ :=
          eLpNorm_add_le hg ((hf j).sub hg) (by norm_num)
  have hge : ∀ j, eLpNorm g 2 μ - eLpNorm (f j - g) 2 μ ≤ eLpNorm (f j) 2 μ := by
    intro j
    have heq : g = f j - (f j - g) := by funext x; simp
    have htri : eLpNorm g 2 μ ≤ eLpNorm (f j) 2 μ + eLpNorm (f j - g) 2 μ := by
      calc eLpNorm g 2 μ = eLpNorm (f j - (f j - g)) 2 μ := by congr 1
        _ ≤ eLpNorm (f j) 2 μ + eLpNorm (f j - g) 2 μ :=
            eLpNorm_sub_le (hf j) ((hf j).sub hg) (by norm_num)
    exact tsub_le_iff_right.mpr htri
  have hlow : Tendsto (fun j => eLpNorm g 2 μ - eLpNorm (f j - g) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm g 2 μ)) hlim (Or.inr ENNReal.zero_ne_top)
    simpa using h
  have hhigh : Tendsto (fun j => eLpNorm g 2 μ + eLpNorm (f j - g) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
    have h := (tendsto_const_nhds (x := eLpNorm g 2 μ)).add hlim
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh hge hle

end OMA.P_mo_332122_c2

theorem OMA.solution : type_of% @OMA.S_mo_332122_c2.main := by
  intro n hn T hT
  obtain ⟨C, hC_lt, hC_bound⟩ := OMA.P_mo_332122_c2.smooth_periodic_bound n hn hT
  refine ⟨C, hC_lt, ?_⟩
  intro u D hH1
  obtain ⟨_, _, hu_lp, hD_lp, v, hv_smooth, hv_per, hv_lim, hd_lim⟩ := hH1
  let μ : Measure (X n) := cell n T
  let q : ℝ≥0 := NNReal.conjExponent n
  have hq_pos : 0 < (q : ℝ) := by
    exact (OMA.P_mo_332122_c2.holderConj_finrank n hn).coe.symm.pos
  have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hq_ne_top : (q : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hv_aem : ∀ j, AEStronglyMeasurable (v j) μ :=
    fun j => (hv_smooth j).continuous.aestronglyMeasurable
  have hd_aem : ∀ j, AEStronglyMeasurable (fderiv ℝ (v j)) μ :=
    fun j => ((hv_smooth j).continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hv_norm_lim : Tendsto (fun j => eLpNorm (v j) 2 μ) atTop (𝓝 (eLpNorm u 2 μ)) :=
    OMA.P_mo_332122_c2.tendsto_eLpNorm_two hv_aem hu_lp.aestronglyMeasurable hv_lim
  have hd_norm_lim : Tendsto (fun j => eLpNorm (fderiv ℝ (v j)) 2 μ) atTop (𝓝 (eLpNorm D 2 μ)) :=
    OMA.P_mo_332122_c2.tendsto_eLpNorm_two hd_aem hD_lp.aestronglyMeasurable hd_lim
  have htmeas : TendstoInMeasure μ v atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hv_aem hu_lp.aestronglyMeasurable hv_lim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htmeas.exists_seq_tendsto_ae
  have hu_sq_liminf : ∀ᵐ x ∂μ,
      ‖u x * u x‖ₑ ^ (q : ℝ) = liminf (fun k => ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ)) atTop := by
    filter_upwards [hφ_ae] with x hx
    have hsq : Tendsto (fun k => v (φ k) x * v (φ k) x) atTop (𝓝 (u x * u x)) := hx.mul hx
    have hen : Tendsto (fun k => ‖v (φ k) x * v (φ k) x‖ₑ) atTop (𝓝 ‖u x * u x‖ₑ) :=
      hsq.enorm
    have hpow : Tendsto (fun k => ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ)) atTop
        (𝓝 (‖u x * u x‖ₑ ^ (q : ℝ))) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp hen
    exact hpow.liminf_eq.symm
  have hfatou : ∫⁻ x, ‖u x * u x‖ₑ ^ (q : ℝ) ∂μ ≤
      liminf (fun k => ∫⁻ x, ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ) ∂μ) atTop := by
    calc ∫⁻ x, ‖u x * u x‖ₑ ^ (q : ℝ) ∂μ
        = ∫⁻ x, liminf (fun k => ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ)) atTop ∂μ :=
          lintegral_congr_ae hu_sq_liminf
      _ ≤ liminf (fun k => ∫⁻ x, ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ) ∂μ) atTop := by
          apply lintegral_liminf_le'
          intro k
          exact ((hv_aem (φ k)).mul (hv_aem (φ k))).enorm.pow_const _
  have hbound_k : ∀ k,
      ∫⁻ x, ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ) ∂μ ≤
      (C * (eLpNorm (v (φ k)) 2 μ * (eLpNorm (v (φ k)) 2 μ + eLpNorm (fderiv ℝ (v (φ k))) 2 μ))) ^ (q : ℝ) := by
    intro k
    have hk := hC_bound (v (φ k)) (hv_smooth (φ k)) (hv_per (φ k))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_ne_top, ENNReal.coe_toReal] at hk
    have h1 := ENNReal.rpow_le_rpow hk hq_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
    exact h1
  let rhs : ℕ → ℝ≥0∞ := fun j =>
    C * (eLpNorm (v j) 2 μ * (eLpNorm (v j) 2 μ + eLpNorm (fderiv ℝ (v j)) 2 μ))
  let rhs_lim : ℝ≥0∞ := C * (eLpNorm u 2 μ * (eLpNorm u 2 μ + eLpNorm D 2 μ))
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 rhs_lim) := by
    have hu_ne_top : eLpNorm u 2 μ ≠ ∞ := hu_lp.eLpNorm_lt_top.ne
    have hD_ne_top : eLpNorm D 2 μ ≠ ∞ := hD_lp.eLpNorm_lt_top.ne
    have hsum : Tendsto (fun j => eLpNorm (v j) 2 μ + eLpNorm (fderiv ℝ (v j)) 2 μ)
        atTop (𝓝 (eLpNorm u 2 μ + eLpNorm D 2 μ)) :=
      hv_norm_lim.add hd_norm_lim
    have hsum_ne_top : eLpNorm u 2 μ + eLpNorm D 2 μ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨hu_ne_top, hD_ne_top⟩
    have hprod : Tendsto (fun j => eLpNorm (v j) 2 μ *
        (eLpNorm (v j) 2 μ + eLpNorm (fderiv ℝ (v j)) 2 μ))
        atTop (𝓝 (eLpNorm u 2 μ * (eLpNorm u 2 μ + eLpNorm D 2 μ))) :=
      ENNReal.Tendsto.mul hv_norm_lim (Or.inr hsum_ne_top) hsum (Or.inr hu_ne_top)
    exact ENNReal.Tendsto.const_mul hprod (Or.inr hC_lt.ne)
  have hrhs_pow_tendsto : Tendsto (fun k => rhs (φ k) ^ (q : ℝ)) atTop (𝓝 (rhs_lim ^ (q : ℝ))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp (hrhs_tendsto.comp hφ_mono.tendsto_atTop)
  have hint_le : ∫⁻ x, ‖u x * u x‖ₑ ^ (q : ℝ) ∂μ ≤ rhs_lim ^ (q : ℝ) := by
    calc ∫⁻ x, ‖u x * u x‖ₑ ^ (q : ℝ) ∂μ
        ≤ liminf (fun k => ∫⁻ x, ‖v (φ k) x * v (φ k) x‖ₑ ^ (q : ℝ) ∂μ) atTop := hfatou
      _ ≤ liminf (fun k => rhs (φ k) ^ (q : ℝ)) atTop := by
          apply liminf_le_liminf (Eventually.of_forall hbound_k)
      _ = rhs_lim ^ (q : ℝ) := hrhs_pow_tendsto.liminf_eq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 hq_ne_top, ENNReal.coe_toReal]
  have hfin := ENNReal.rpow_le_rpow hint_le (one_div_nonneg.mpr hq_pos.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hfin
  exact hfin
