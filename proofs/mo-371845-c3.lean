import OMAStatements.S_mo_371845_c3

/-!
Complete proof of OMA.S_mo_371845_c3.main.

We reuse the logistic sigmoid ridge injectivity argument (sharp threshold limits
and characteristic-function uniqueness) from mo-371845-c2, generalized here to
arbitrary probability measures on Weights d. On top of that we prove:
1. Universal metric obstructions for every integral operator S : P2 d -> L2_nu:
   - Failure of HolderInverseOn on compactly supported measures for alpha > 1/2
     via convex mixtures (1 - t) * dirac 0 + t * dirac (R • e0).
   - Failure of UniformlyContinuousInverseOn on every W2-ball around diracZero
     via the Closed Graph Theorem on l1 and a parallelogram-law convex
     combination argument in the Hilbert space L2_nu.
2. Complete characterization for sigmoid S and quadratically augmented sigmoid T:
   - Nowhere W2-continuity and unboundedness of S⁻¹ on P2 d.
   - A continuous partition-of-unity coupling lemma showing weak convergence
     together with second-moment convergence implies W2-convergence.
   - Prokhorov compactness yielding uniform W2-continuity of S⁻¹ on compactly
     supported measures and global W2-continuity of T⁻¹ on all of P2 d.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace OMA.P_mo_371845_c3

open OMA.S_mo_371845_c3

section W2Basics

variable {d : ℕ}

local instance probOfP2 (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

private noncomputable def toPM (ρ : P2 d) : ProbabilityMeasure (Weights d) :=
  ⟨ρ.val, ρ.property.1⟩

private noncomputable def moment (ρ : P2 d) : ℝ := ∫ w, ‖w‖ ^ 2 ∂ρ.val

private lemma integrable_sq_norm (ρ : P2 d) :
    Integrable (fun w : Weights d => ‖w‖ ^ 2) ρ.val := by
  have hm : MemLp id (↑(2 : ℕ)) ρ.val := by simpa using ρ.property.2
  exact hm.integrable_norm_pow (by decide)

private lemma moment_nonneg (ρ : P2 d) : 0 ≤ moment ρ :=
  integral_nonneg fun _ => sq_nonneg _

private lemma memLp_id_two_add_measure {μ ν : Measure (Weights d)}
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) : MemLp id 2 (μ + ν) := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num),
    lintegral_add_measure]
  have h1 : ∫⁻ x, ‖id x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hμ.2
  have h2 : ∫⁻ x, ‖id x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν < ⊤ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mp hν.2
  exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩

private lemma memLp_id_two_zero_measure :
    MemLp (id : Weights d → Weights d) 2 (0 : Measure (Weights d)) :=
  ⟨aestronglyMeasurable_id, by simp⟩

private noncomputable def diracP2 (w : Weights d) : P2 d :=
  ⟨Measure.dirac w, inferInstance,
    MemLp.of_bound aestronglyMeasurable_id ‖w‖ (by simp [ae_dirac_eq])⟩

private lemma memLp_id_two_finsetSum_dirac (F : Finset ℕ) (a : ℕ → ℝ) (p : ℕ → Weights d) :
    MemLp (id : Weights d → Weights d) 2
      (∑ k ∈ F, ENNReal.ofReal (a k) • Measure.dirac (p k)) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    rw [Finset.sum_cons]
    exact memLp_id_two_add_measure
      ((diracP2 (p k)).property.2.smul_measure ENNReal.ofReal_ne_top) ih

private lemma measure_map_finsetSum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (f : α → β) (hf : Measurable f) (g : ι → Measure α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, Measure.map_add _ _ hf, ih]

private lemma moment_diracP2 (w : Weights d) : moment (diracP2 w) = ‖w‖ ^ 2 := by
  simp [moment, diracP2]

private noncomputable def mixMeasure (t : ℝ) (ρ τ : Measure (Weights d)) : Measure (Weights d) :=
  ENNReal.ofReal (1 - t) • ρ + ENNReal.ofReal t • τ

private noncomputable def mixP2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ρ τ : P2 d) : P2 d :=
  ⟨mixMeasure t ρ.val τ.val,
    ⟨by
      simp only [mixMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
        mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
      simp⟩,
    memLp_id_two_add_measure
      (ρ.property.2.smul_measure ENNReal.ofReal_ne_top)
      (τ.property.2.smul_measure ENNReal.ofReal_ne_top)⟩

private lemma integral_mixP2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {ρ τ : P2 d}
    {f : Weights d → ℝ} (hρ : Integrable f ρ.val) (hτ : Integrable f τ.val) :
    ∫ w, f w ∂(mixP2 t ht0 ht1 ρ τ).val = (1 - t) * ∫ w, f w ∂ρ.val + t * ∫ w, f w ∂τ.val := by
  change ∫ w, f w ∂(ENNReal.ofReal (1 - t) • ρ.val + ENNReal.ofReal t • τ.val) = _
  rw [integral_add_measure (hρ.smul_measure ENNReal.ofReal_ne_top)
      (hτ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]

private lemma moment_mixP2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ρ τ : P2 d) :
    moment (mixP2 t ht0 ht1 ρ τ) = (1 - t) * moment ρ + t * moment τ :=
  integral_mixP2 ht0 ht1 (integrable_sq_norm ρ) (integrable_sq_norm τ)

private lemma prod_isCoupling (ρ τ : P2 d) : IsCoupling (ρ.val.prod τ.val) ρ τ :=
  ⟨inferInstance, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

private lemma integrable_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    Integrable (g ∘ f) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hf)

private lemma integrable_fst_sq_of_isCoupling {γ : Measure (Weights d × Weights d)}
    {ρ τ : P2 d} (hγ : IsCoupling γ ρ τ) :
    Integrable (fun p : Weights d × Weights d => ‖p.1‖ ^ 2) γ :=
  integrable_comp_mp ⟨measurable_fst, hγ.2.1⟩ (integrable_sq_norm ρ)

private lemma integrable_snd_sq_of_isCoupling {γ : Measure (Weights d × Weights d)}
    {ρ τ : P2 d} (hγ : IsCoupling γ ρ τ) :
    Integrable (fun p : Weights d × Weights d => ‖p.2‖ ^ 2) γ :=
  integrable_comp_mp ⟨measurable_snd, hγ.2.2⟩ (integrable_sq_norm τ)

private lemma integral_fst_sq_of_isCoupling {γ : Measure (Weights d × Weights d)}
    {ρ τ : P2 d} (hγ : IsCoupling γ ρ τ) :
    ∫ p, ‖p.1‖ ^ 2 ∂γ = moment ρ := by
  unfold moment
  rw [← hγ.2.1,
    integral_map measurable_fst.aemeasurable
      (by fun_prop : Continuous fun w : Weights d => ‖w‖ ^ 2).aestronglyMeasurable]

private lemma integral_snd_sq_of_isCoupling {γ : Measure (Weights d × Weights d)}
    {ρ τ : P2 d} (hγ : IsCoupling γ ρ τ) :
    ∫ p, ‖p.2‖ ^ 2 ∂γ = moment τ := by
  unfold moment
  rw [← hγ.2.2,
    integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous fun w : Weights d => ‖w‖ ^ 2).aestronglyMeasurable]

private lemma integrable_sq_dist_of_isCoupling {γ : Measure (Weights d × Weights d)}
    {ρ τ : P2 d} (hγ : IsCoupling γ ρ τ) :
    Integrable (fun p : Weights d × Weights d => ‖p.1 - p.2‖ ^ 2) γ := by
  have h1 := integrable_fst_sq_of_isCoupling hγ
  have h2 := integrable_snd_sq_of_isCoupling hγ
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (by fun_prop : Continuous fun p : Weights d × Weights d => ‖p.1 - p.2‖ ^ 2).aestronglyMeasurable
  · simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p.1 - p.2‖)]
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
    have hsq : ‖p.1 - p.2‖ ^ 2 ≤ (‖p.1‖ + ‖p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]

private lemma W2_nonneg (ρ τ : P2 d) : 0 ≤ W2 ρ τ := Real.sqrt_nonneg _

private lemma W2_le_of_coupling {γ : Measure (Weights d × Weights d)} {ρ τ : P2 d}
    (hγ : IsCoupling γ ρ τ) :
    W2 ρ τ ≤ Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) := by
  apply Real.sqrt_le_sqrt
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨γ', _, rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  · exact ⟨γ, hγ, rfl⟩

private lemma le_W2_of_forall_coupling {ρ τ : P2 d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ γ, IsCoupling γ ρ τ → c ^ 2 ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) :
    c ≤ W2 ρ τ := by
  rw [← Real.sqrt_sq hc]
  apply Real.sqrt_le_sqrt
  refine le_csInf ⟨∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ρ.val.prod τ.val),
    ⟨ρ.val.prod τ.val, prod_isCoupling ρ τ, rfl⟩⟩ ?_
  rintro x ⟨γ, hγ, rfl⟩
  exact h γ hγ

private lemma W2_diracZero (ρ : P2 d) : W2 ρ diracZero = Real.sqrt (moment ρ) := by
  apply le_antisymm
  · have hγ := prod_isCoupling ρ diracZero
    have hint : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ρ.val.prod diracZero.val) = moment ρ := by
      rw [integral_prod _ (integrable_sq_dist_of_isCoupling hγ)]
      simp [diracZero, moment]
    simpa [hint] using W2_le_of_coupling hγ
  · apply le_W2_of_forall_coupling (Real.sqrt_nonneg _)
    intro γ hγ
    rw [Real.sq_sqrt (moment_nonneg ρ)]
    have hzero : ∀ᵐ p ∂γ, p.2 = 0 := by
      have hmeas : γ (Prod.snd ⁻¹' ({(0 : Weights d)}ᶜ)) = 0 := by
        rw [← Measure.map_apply measurable_snd (measurableSet_singleton 0).compl, hγ.2.2]
        simp [diracZero]
      rw [ae_iff]
      convert hmeas using 2
      ext p
      simp
    have heq : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ = ∫ p, ‖p.1‖ ^ 2 ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hzero] with p hp
      simp [hp]
    rw [heq, integral_fst_sq_of_isCoupling hγ]

private lemma abs_W2_diracZero_sub_le (ρ τ : P2 d) :
    |W2 ρ diracZero - W2 τ diracZero| ≤ W2 ρ τ := by
  rw [W2_diracZero, W2_diracZero]
  set a := Real.sqrt (moment ρ)
  set b := Real.sqrt (moment τ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = moment ρ := Real.sq_sqrt (moment_nonneg ρ)
  have hb2 : b ^ 2 = moment τ := Real.sq_sqrt (moment_nonneg τ)
  apply le_W2_of_forall_coupling (abs_nonneg _)
  intro γ hγ
  rw [sq_abs]
  have h1 := integrable_fst_sq_of_isCoupling hγ
  have h2 := integrable_snd_sq_of_isCoupling hγ
  have h12 := integrable_sq_dist_of_isCoupling hγ
  have hI1 : ∫ p, ‖p.1‖ ^ 2 ∂γ = a ^ 2 := by rw [integral_fst_sq_of_isCoupling hγ, ha2]
  have hI2 : ∫ p, ‖p.2‖ ^ 2 ∂γ = b ^ 2 := by rw [integral_snd_sq_of_isCoupling hγ, hb2]
  by_cases ha0 : a = 0
  · have hzero1 : ∀ᵐ p : Weights d × Weights d ∂γ, ‖p.1‖ = 0 := by
      have h0 : ∫ p : Weights d × Weights d, ‖p.1‖ ^ 2 ∂γ = 0 := by rw [hI1, ha0]; ring
      have hnn : (0 : Weights d × Weights d → ℝ) ≤ᵐ[γ] fun p => ‖p.1‖ ^ 2 :=
        ae_of_all γ fun p => sq_nonneg ‖p.1‖
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn h1).mp h0
      filter_upwards [hae] with p hp
      exact sq_eq_zero_iff.mp hp
    have heq : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ = ∫ p, ‖p.2‖ ^ 2 ∂γ := by
      refine integral_congr_ae ?_
      filter_upwards [hzero1] with p hp
      simp [norm_eq_zero.mp hp]
    rw [heq, hI2, ha0]
    nlinarith
  · by_cases hb0 : b = 0
    · have hzero2 : ∀ᵐ p : Weights d × Weights d ∂γ, ‖p.2‖ = 0 := by
        have h0 : ∫ p : Weights d × Weights d, ‖p.2‖ ^ 2 ∂γ = 0 := by rw [hI2, hb0]; ring
        have hnn : (0 : Weights d × Weights d → ℝ) ≤ᵐ[γ] fun p => ‖p.2‖ ^ 2 :=
          ae_of_all γ fun p => sq_nonneg ‖p.2‖
        have hae := (integral_eq_zero_iff_of_nonneg_ae hnn h2).mp h0
        filter_upwards [hae] with p hp
        exact sq_eq_zero_iff.mp hp
      have heq : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ = ∫ p, ‖p.1‖ ^ 2 ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards [hzero2] with p hp
        simp [norm_eq_zero.mp hp]
      rw [heq, hI1, hb0]
      nlinarith
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hpw : ∀ p : Weights d × Weights d,
          (1 - b / a) * ‖p.1‖ ^ 2 + (1 - a / b) * ‖p.2‖ ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := by
        intro p
        have htri : |‖p.1‖ - ‖p.2‖| ≤ ‖p.1 - p.2‖ := abs_norm_sub_norm_le p.1 p.2
        have hsq : (‖p.1‖ - ‖p.2‖) ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := by
          rw [← sq_abs (‖p.1‖ - ‖p.2‖)]
          exact pow_le_pow_left₀ (abs_nonneg _) htri 2
        have ham : 2 * ‖p.1‖ * ‖p.2‖ ≤ (b / a) * ‖p.1‖ ^ 2 + (a / b) * ‖p.2‖ ^ 2 := by
          have h0 : 0 ≤ (b * ‖p.1‖ - a * ‖p.2‖) ^ 2 / (a * b) := by positivity
          have hident : (b / a) * ‖p.1‖ ^ 2 + (a / b) * ‖p.2‖ ^ 2 - 2 * ‖p.1‖ * ‖p.2‖ =
              (b * ‖p.1‖ - a * ‖p.2‖) ^ 2 / (a * b) := by
            field_simp [hap.ne', hbp.ne']
            ring
          linarith
        linarith
      have hle := integral_mono ((h1.const_mul (1 - b / a)).add (h2.const_mul (1 - a / b))) h12 hpw
      simp only [Pi.add_apply] at hle
      rw [integral_add (h1.const_mul _) (h2.const_mul _),
        integral_const_mul, integral_const_mul, hI1, hI2] at hle
      have hcalc : (1 - b / a) * a ^ 2 + (1 - a / b) * b ^ 2 = (a - b) ^ 2 := by
        field_simp [hap.ne', hbp.ne']
        ring
      linarith

end W2Basics

section UniversalObstructions

variable {d D : ℕ}

local instance probOfP2' (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

private lemma not_holderInverseOn_supportedInBall
    (hd : 0 < d) (ν : Measure (Weights D))
    (σ : Weights D → Weights d → ℝ)
    (hInt : ∀ ρ : P2 d, ∀ᵐ x ∂ν, Integrable (σ x) ρ.val)
    (h : ∀ ρ : P2 d, MemLp (integralOp σ ρ) 2 ν)
    (R : ℝ) (hR : 0 < R) (α : ℝ) (hα : (1 : ℝ) / 2 < α) :
    ¬ HolderInverseOn (fun ρ => (h ρ).toLp (integralOp σ ρ)) (SupportedInBall R) α := by
  intro ⟨C, hC⟩
  set S := fun ρ : P2 d => (h ρ).toLp (integralOp σ ρ)
  let e0 : Weights d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let w : Weights d := R • e0
  have hw : ‖w‖ = R := by simp [w, norm_smul, he0, abs_of_pos hR]
  have h0_in : (diracZero : P2 d) ∈ SupportedInBall R := by
    change Measure.dirac (0 : Weights d) (Metric.closedBall 0 R)ᶜ = 0
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    simp [hR.le]
  have hw_in : diracP2 w ∈ SupportedInBall R := by
    change Measure.dirac w (Metric.closedBall 0 R)ᶜ = 0
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    simp [hw]
  have hmix_in : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      mixP2 t ht0 ht1 diracZero (diracP2 w) ∈ SupportedInBall R := by
    intro t ht0 ht1
    have h0m : (diracZero : P2 d).val (Metric.closedBall 0 R)ᶜ = 0 := h0_in
    have hwm : (diracP2 w).val (Metric.closedBall 0 R)ᶜ = 0 := hw_in
    change (ENNReal.ofReal (1 - t) • (diracZero : P2 d).val +
      ENNReal.ofReal t • (diracP2 w).val : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ = 0
    simp [h0m, hwm]
  have hS_mix : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      S (mixP2 t ht0 ht1 diracZero (diracP2 w)) - S diracZero =
      t • (S (diracP2 w) - S diracZero) := by
    intro t ht0 ht1
    set ρt := mixP2 t ht0 ht1 diracZero (diracP2 w)
    apply Lp.ext_iff.mpr
    filter_upwards [(h ρt).coeFn_toLp, (h diracZero).coeFn_toLp, (h (diracP2 w)).coeFn_toLp,
      Lp.coeFn_sub (S ρt) (S diracZero), Lp.coeFn_sub (S (diracP2 w)) (S diracZero),
      Lp.coeFn_smul t (S (diracP2 w) - S diracZero),
      hInt diracZero, hInt (diracP2 w)] with x hx1 hx2 hx3 hs1 hs2 hs3 hi0 hiw
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs1 hs2 hs3 ⊢
    rw [hs1, hs3, hs2, hx1, hx2, hx3]
    unfold integralOp
    rw [integral_mixP2 ht0 ht1 hi0 hiw]
    ring
  set M := ‖S (diracP2 w) - S diracZero‖
  have hM : 0 ≤ M := norm_nonneg _
  have hineq : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      R * Real.sqrt t ≤ C * (t * M) ^ α := by
    intro t ht0 ht1
    have hbound := hC (mixP2 t ht0.le ht1 diracZero (diracP2 w))
      (hmix_in t ht0.le ht1) diracZero h0_in
    rw [hS_mix t ht0.le ht1, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hbound
    have hw2 : W2 (mixP2 t ht0.le ht1 diracZero (diracP2 w)) diracZero = R * Real.sqrt t := by
      rw [W2_diracZero, moment_mixP2, moment_diracP2, hw]
      have hm0 : moment (diracZero (d := d)) = 0 := by simp [moment, diracZero]
      rw [hm0, mul_zero, zero_add, Real.sqrt_mul ht0.le, Real.sqrt_sq hR.le]
      ring
    rwa [hw2] at hbound
  by_cases hM0 : M = 0
  · have h1 := hineq 1 zero_lt_one le_rfl
    rw [hM0, mul_zero, Real.zero_rpow (by linarith), mul_zero, Real.sqrt_one, mul_one] at h1
    linarith
  · have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_cases hC0 : C ≤ 0
    · have h1 := hineq 1 zero_lt_one le_rfl
      have hpos : 0 ≤ (1 * M) ^ α := Real.rpow_nonneg (by positivity) _
      have hrhs : C * (1 * M) ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hpos
      rw [Real.sqrt_one, mul_one] at h1
      linarith
    · push Not at hC0
      set δ := α - (1 : ℝ) / 2
      have hδ : 0 < δ := by simp only [δ]; linarith
      set K := C * M ^ α
      have hKp : 0 < K := mul_pos hC0 (Real.rpow_pos_of_pos hMp α)
      set t := min (1 : ℝ) ((R / (2 * K)) ^ (1 / δ))
      have ht0 : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
      have ht1 : t ≤ 1 := min_le_left _ _
      have htle : t ≤ (R / (2 * K)) ^ (1 / δ) := min_le_right _ _
      have htδ : t ^ δ ≤ R / (2 * K) := by
        calc t ^ δ ≤ ((R / (2 * K)) ^ (1 / δ)) ^ δ := Real.rpow_le_rpow ht0.le htle hδ.le
          _ = (R / (2 * K)) ^ ((1 / δ) * δ) := (Real.rpow_mul (by positivity) _ _).symm
          _ = R / (2 * K) := by rw [one_div_mul_cancel hδ.ne', Real.rpow_one]
      have h1 := hineq t ht0 ht1
      rw [Real.mul_rpow ht0.le hM, Real.sqrt_eq_rpow] at h1
      have hsplit : t ^ α = t ^ ((1 : ℝ) / 2) * t ^ δ := by
        rw [← Real.rpow_add ht0]
        congr 1; simp only [δ]; ring
      rw [hsplit] at h1
      have h1' : R * t ^ ((1 : ℝ) / 2) ≤ (K * t ^ δ) * t ^ ((1 : ℝ) / 2) := by
        have : C * (t ^ ((1 : ℝ) / 2) * t ^ δ * M ^ α) = (K * t ^ δ) * t ^ ((1 : ℝ) / 2) := by
          simp only [K]; ring
        linarith
      have hsqrt_pos : 0 < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
      have hRle : R ≤ K * t ^ δ := le_of_mul_le_mul_right h1' hsqrt_pos
      have hKt : K * t ^ δ ≤ R / 2 := by
        calc K * t ^ δ ≤ K * (R / (2 * K)) := mul_le_mul_of_nonneg_left htδ hKp.le
          _ = R / 2 := by field_simp [hKp.ne']
      linarith

private noncomputable def radius4 (r : ℝ) (k : ℕ) : ℝ := r * (4 : ℝ) ^ (k + 1)

private lemma radius4_pos {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 < radius4 r k := by
  unfold radius4; positivity

private lemma radius4_ge {r : ℝ} (hr : 0 < r) (k : ℕ) : 4 * r ≤ radius4 r k := by
  unfold radius4
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  nlinarith

private noncomputable def atomicMeasure (r : ℝ) (z : ℕ → Weights d) (c : ℕ → ℝ) :
    Measure (Weights d) :=
  let p : ℕ → ℝ := fun k => c k / (radius4 r k) ^ 2
  ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac 0 +
    Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k))

private noncomputable def atomicP2 {r : ℝ} (hr : 0 < r) (z : ℕ → Weights d)
    (hz : ∀ k, ‖z k‖ = radius4 r k) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hcsum : Summable c) (hcle : ∑' k, c k ≤ r ^ 2) : P2 d := by
  let p : ℕ → ℝ := fun k => c k / (radius4 r k) ^ 2
  have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg (hc0 k) (sq_nonneg _)
  have hp_le : ∀ k, p k ≤ c k / (16 * r ^ 2) := by
    intro k
    have hrad := radius4_ge hr k
    have hsq : 16 * r ^ 2 ≤ (radius4 r k) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (hc0 k) (by positivity) hsq
  have hpsum : Summable p :=
    Summable.of_nonneg_of_le hp0 hp_le (hcsum.div_const _)
  have hptsum_le : ∑' k, p k ≤ 1 / 16 := by
    calc ∑' k, p k ≤ ∑' k, (c k / (16 * r ^ 2)) := hpsum.tsum_le_tsum hp_le (hcsum.div_const _)
      _ = (∑' k, c k) / (16 * r ^ 2) := tsum_div_const
      _ ≤ r ^ 2 / (16 * r ^ 2) := div_le_div_of_nonneg_right hcle (by positivity)
      _ = 1 / 16 := by field_simp [hr.ne']
  have h1m : 0 ≤ 1 - ∑' k, p k := by linarith
  have hprob : IsProbabilityMeasure (atomicMeasure r z c) := by
    refine ⟨?_⟩
    change (ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac (0 : Weights d) +
      Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k)) : Measure (Weights d))
      Set.univ = 1
    rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hpsum, ← ENNReal.ofReal_add h1m (tsum_nonneg hp0)]
    simp
  have hmem : MemLp id 2 (atomicMeasure r z c) := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    change ∫⁻ w, (‖w‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂(ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac 0 +
      Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k))) < ⊤
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_sum_measure]
    have h0 : (‖(0 : Weights d)‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = 0 := by simp
    rw [h0, smul_zero, zero_add]
    have hterm : ∀ k, ∫⁻ w, (‖w‖ₑ : ℝ≥0∞) ^ (2 : ℝ) ∂(ENNReal.ofReal (p k) • Measure.dirac (z k)) =
        ENNReal.ofReal (c k) := by
      intro k
      rw [lintegral_smul_measure, lintegral_dirac]
      have hne : (‖z k‖ₑ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((radius4 r k) ^ 2) := by
        rw [← ofReal_norm, hz k, ENNReal.rpow_two, ← ENNReal.ofReal_pow (radius4_pos hr k).le]
      rw [hne, smul_eq_mul, ← ENNReal.ofReal_mul (hp0 k)]
      congr 1
      have hpos := radius4_pos hr k
      simp only [p]
      field_simp [hpos.ne']
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hcsum]
    exact ENNReal.ofReal_lt_top
  exact ⟨atomicMeasure r z c, hprob, hmem⟩

private lemma atomicP2_val {r : ℝ} (hr : 0 < r) (z : ℕ → Weights d)
    (hz : ∀ k, ‖z k‖ = radius4 r k) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hcsum : Summable c) (hcle : ∑' k, c k ≤ r ^ 2) :
    (atomicP2 hr z hz c hc0 hcsum hcle).val = atomicMeasure r z c := rfl

private lemma summable_of_tsum_ofReal_lt_top {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hlt : (∑' k, ENNReal.ofReal (f k)) < ⊤) : Summable f := by
  refine summable_of_sum_le (c := (∑' k, ENNReal.ofReal (f k)).toReal) hf0 fun s => ?_
  have h1 : ENNReal.ofReal (∑ k ∈ s, f k) ≤ ∑' k, ENNReal.ofReal (f k) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hf0 k)]
    exact ENNReal.sum_le_tsum s
  have h2 := ENNReal.toReal_mono hlt.ne h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hf0 k)] at h2

private lemma atomicP2_integral_eq {r : ℝ} (hr : 0 < r) (z : ℕ → Weights d)
    (hz : ∀ k, ‖z k‖ = radius4 r k) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hcsum : Summable c) (hcle : ∑' k, c k ≤ r ^ 2)
    (g : Weights d → ℝ) (hg : Integrable g (atomicP2 hr z hz c hc0 hcsum hcle).val) :
    Summable (fun k => c k * |((g (z k) - g 0) / (radius4 r k) ^ 2)|) ∧
    ∫ w, g w ∂(atomicP2 hr z hz c hc0 hcsum hcle).val - g 0 =
      ∑' k, c k * ((g (z k) - g 0) / (radius4 r k) ^ 2) := by
  let p : ℕ → ℝ := fun k => c k / (radius4 r k) ^ 2
  have hp0 : ∀ k, 0 ≤ p k := fun k => div_nonneg (hc0 k) (sq_nonneg _)
  have hp_le : ∀ k, p k ≤ c k / (16 * r ^ 2) := fun k =>
    div_le_div_of_nonneg_left (hc0 k) (by positivity) (by nlinarith [radius4_ge hr k])
  have hpsum : Summable p := Summable.of_nonneg_of_le hp0 hp_le (hcsum.div_const _)
  have hptsum_le : ∑' k, p k ≤ 1 / 16 := by
    calc ∑' k, p k ≤ (∑' k, c k) / (16 * r ^ 2) := by
          simpa [tsum_div_const] using hpsum.tsum_le_tsum hp_le (hcsum.div_const _)
      _ ≤ r ^ 2 / (16 * r ^ 2) := div_le_div_of_nonneg_right hcle (by positivity)
      _ = 1 / 16 := by field_simp [hr.ne']
  have h1m : 0 ≤ 1 - ∑' k, p k := by linarith
  rw [atomicP2_val] at hg ⊢
  have hg_add : Integrable g (ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac 0 +
      Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k))) := hg
  have hg0 : Integrable g (ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac 0) :=
    hg_add.mono_measure (Measure.le_add_right le_rfl)
  have hgsum : Integrable g (Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k))) :=
    hg_add.mono_measure (Measure.le_add_left le_rfl)
  have hsumm_abs : Summable (fun k => p k * |g (z k)|) := by
    have hlt := hgsum.2
    unfold HasFiniteIntegral at hlt
    rw [lintegral_sum_measure] at hlt
    have hterm : ∀ k, ∫⁻ w, ‖g w‖ₑ ∂(ENNReal.ofReal (p k) • Measure.dirac (z k)) =
        ENNReal.ofReal (p k * |g (z k)|) := by
      intro k
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul (hp0 k)]
    simp_rw [hterm] at hlt
    exact summable_of_tsum_ofReal_lt_top (fun k => mul_nonneg (hp0 k) (abs_nonneg _)) hlt
  have hsumm_g0 : Summable (fun k => p k * |g 0|) := hpsum.mul_right |g 0|
  have hsumm_diff : Summable (fun k => c k * |((g (z k) - g 0) / (radius4 r k) ^ 2)|) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc0 k) (abs_nonneg _)) ?_
      (hsumm_abs.add hsumm_g0)
    intro k
    have hpos := radius4_pos hr k
    rw [abs_div, abs_of_pos (sq_pos_of_pos hpos)]
    have : c k * (|g (z k) - g 0| / (radius4 r k) ^ 2) = p k * |g (z k) - g 0| := by
      simp only [p]; ring
    rw [this]
    simpa [mul_add] using mul_le_mul_of_nonneg_left (abs_sub _ _) (hp0 k)
  refine ⟨hsumm_diff, ?_⟩
  change ∫ w, g w ∂(ENNReal.ofReal (1 - ∑' k, p k) • Measure.dirac 0 +
      Measure.sum (fun k => ENNReal.ofReal (p k) • Measure.dirac (z k))) - g 0 = _
  rw [integral_add_measure hg0 hgsum, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal h1m, smul_eq_mul, integral_sum_measure hgsum]
  have hterm2 : ∀ k, ∫ w, g w ∂(ENNReal.ofReal (p k) • Measure.dirac (z k)) = p k * g (z k) := by
    intro k
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp0 k), smul_eq_mul]
  simp_rw [hterm2]
  have hsumm_gz : Summable (fun k => p k * g (z k)) := by
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 _)] using hsumm_abs
  have hsumm_p0 : Summable (fun k => p k * g 0) := hpsum.mul_right (g 0)
  have hsub : (1 - ∑' k, p k) * g 0 + (∑' k, p k * g (z k)) - g 0 =
      ∑' k, (p k * g (z k) - p k * g 0) := by
    rw [hsumm_gz.tsum_sub hsumm_p0, tsum_mul_right]
    ring
  rw [hsub]
  congr 1
  ext k
  simp only [p]
  ring

private lemma tendsto_tsum_zero_of_dominated {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (hb0 : ∀ k, 0 ≤ b k) (hb_summ : Summable b)
    (hdom : ∀ m k, |a m k| ≤ b k)
    (hpt : ∀ k, Tendsto (fun m => a m k) atTop (𝓝 0)) :
    Tendsto (fun m => ∑' k, a m k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, b k) atTop (𝓝 (∑' k, b k)) :=
    hb_summ.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by positivity)
  have htailN : ∑' k, b k - ∑ k ∈ Finset.range N, b k < ε / 2 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at hdist
    · exact hdist
    · exact sub_nonneg.mpr (hb_summ.sum_le_tsum (Finset.range N) (fun k _ => hb0 k))
  have hfin_lim : Tendsto (fun m => ∑ k ∈ Finset.range N, a m k) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ ∈ Finset.range N, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun k _ => hpt k
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (by positivity)
  refine ⟨M1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsumm_m : Summable (fun k => a m k) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdom m k) hb_summ)
  have hsplit : ∑' k, a m k =
      (∑ k ∈ Finset.range N, a m k) + ∑' k, a m (k + N) :=
    (hsumm_m.sum_add_tsum_nat_add N).symm
  have htail_eq : ∑' k, b (k + N) = ∑' k, b k - ∑ k ∈ Finset.range N, b k :=
    eq_sub_of_add_eq' (hb_summ.sum_add_tsum_nat_add N)
  have htail_bound : |∑' k, a m (k + N)| ≤ ∑' k, b (k + N) := by
    have hs1 : Summable (fun k => |a m (k + N)|) :=
      (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hdom m) hb_summ).comp_injective
        (add_left_injective N)
    have hs2 : Summable (fun k => b (k + N)) := hb_summ.comp_injective (add_left_injective N)
    calc |∑' k, a m (k + N)|
        ≤ ∑' k, |a m (k + N)| := by
          simpa [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (f := fun k => a m (k + N)) (by simpa [Real.norm_eq_abs] using hs1)
      _ ≤ ∑' k, b (k + N) := hs1.tsum_le_tsum (fun k => hdom m (k + N)) hs2
  have hfin_lt : |∑ k ∈ Finset.range N, a m k| < ε / 2 := by
    simpa [Real.dist_eq] using hM1 m hm
  rw [hsplit]
  calc |(∑ k ∈ Finset.range N, a m k) + ∑' k, a m (k + N)|
      ≤ |∑ k ∈ Finset.range N, a m k| + |∑' k, a m (k + N)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma uniform_bound_scaled_diffs
    (ν : Measure (Weights D))
    (σ : Weights D → Weights d → ℝ)
    (hInt : ∀ ρ : P2 d, ∀ᵐ x ∂ν, Integrable (σ x) ρ.val)
    (h : ∀ ρ : P2 d, MemLp (integralOp σ ρ) 2 ν)
    {r : ℝ} (hr : 0 < r) (z : ℕ → Weights d) (hz : ∀ k, ‖z k‖ = radius4 r k) :
    ∃ M : ℝ, ∀ k : ℕ,
      ‖((radius4 r k) ^ 2)⁻¹ • ((h (diracP2 (z k))).toLp (integralOp σ (diracP2 (z k))) -
        (h diracZero).toLp (integralOp σ diracZero))‖ ≤ M := by
  set S := fun ρ : P2 d => (h ρ).toLp (integralOp σ ρ)
  let f : ℕ → Weights D → ℝ := fun k x => (σ x (z k) - σ x 0) / (radius4 r k) ^ 2
  let E := lp (fun _ : ℕ => ℝ) 1
  have hE_summ : ∀ a : E, Summable (fun k => |a k|) := by
    intro a
    have ha := (memℓp_gen_iff (p := (1 : ℝ≥0∞)) (by norm_num)).mp a.2
    simpa [Real.norm_eq_abs] using ha
  have hE_norm : ∀ a : E, ‖a‖ = ∑' k, |a k| := by
    intro a
    simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let posVal : (a : E) → Lp ℝ 2 ν := fun a =>
    let sp := ∑' k, max (a k) 0
    if hsp : sp = 0 then 0
    else (sp / r ^ 2) •
      (S (atomicP2 hr z hz (fun k => (r ^ 2 / sp) * max (a k) 0)
        (fun k => by
          have : 0 ≤ sp := tsum_nonneg fun j => le_max_right _ _
          exact mul_nonneg (div_nonneg hr2.le this) (le_max_right _ _))
        (by
          have hsm : Summable (fun k => max (a k) 0) :=
            Summable.of_nonneg_of_le (fun k => le_max_right _ _)
              (fun k => max_le (le_abs_self _) (abs_nonneg _)) (hE_summ a)
          exact hsm.mul_left _)
        (by
          have hsm : Summable (fun k => max (a k) 0) :=
            Summable.of_nonneg_of_le (fun k => le_max_right _ _)
              (fun k => max_le (le_abs_self _) (abs_nonneg _)) (hE_summ a)
          rw [tsum_mul_left]
          have : (r ^ 2 / sp) * sp = r ^ 2 := by field_simp [hsp]
          exact le_of_eq this)) - S diracZero)
  have hpos_ae : ∀ a : E, ∀ᵐ x ∂ν,
      Summable (fun k => max (a k) 0 * |f k x|) ∧
      (posVal a : Weights D → ℝ) x = ∑' k, max (a k) 0 * f k x := by
    intro a
    set sp := ∑' k, max (a k) 0
    have hsm : Summable (fun k => max (a k) 0) :=
      Summable.of_nonneg_of_le (fun k => le_max_right _ _)
        (fun k => max_le (le_abs_self _) (abs_nonneg _)) (hE_summ a)
    by_cases hsp : sp = 0
    · have ha0 : ∀ k, max (a k) 0 = 0 := fun k =>
        le_antisymm ((hsm.le_tsum k (fun j _ => le_max_right _ _)).trans (le_of_eq hsp))
          (le_max_right _ _)
      have hzero : posVal a = 0 := by simp [posVal, sp, hsp]
      rw [hzero]
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
      refine ⟨by simp [ha0], ?_⟩
      simp only [ha0, zero_mul, tsum_zero]
      exact hx
    · have hsp_pos : 0 < sp := lt_of_le_of_ne (tsum_nonneg fun k => le_max_right _ _) (Ne.symm hsp)
      set c : ℕ → ℝ := fun k => (r ^ 2 / sp) * max (a k) 0
      have hc0 : ∀ k, 0 ≤ c k := fun k =>
        mul_nonneg (div_nonneg hr2.le hsp_pos.le) (le_max_right _ _)
      have hcsum : Summable c := hsm.mul_left _
      have hcle : ∑' k, c k ≤ r ^ 2 := by
        rw [tsum_mul_left]
        have : (r ^ 2 / sp) * sp = r ^ 2 := by field_simp [hsp]
        exact le_of_eq this
      set ρa := atomicP2 hr z hz c hc0 hcsum hcle
      have hval : posVal a = (sp / r ^ 2) • (S ρa - S diracZero) := by
        simp [posVal, sp, hsp, ρa, c]
      rw [hval]
      filter_upwards [Lp.coeFn_smul (sp / r ^ 2) (S ρa - S diracZero),
        Lp.coeFn_sub (S ρa) (S diracZero), (h ρa).coeFn_toLp, (h diracZero).coeFn_toLp,
        hInt ρa] with x h1 h2 h3 h4 hint
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, h3, h4]
      obtain ⟨hs1, heq1⟩ := atomicP2_integral_eq hr z hz c hc0 hcsum hcle (σ x) hint
      have hs2 : Summable (fun k => max (a k) 0 * |f k x|) := by
        have hmul := hs1.mul_left (sp / r ^ 2)
        refine hmul.congr fun k => ?_
        simp only [c, f]
        field_simp [hsp_pos.ne', hr2.ne']
      refine ⟨hs2, ?_⟩
      have hdir : integralOp σ diracZero x = σ x 0 := by simp [integralOp, diracZero]
      rw [hdir, integralOp, heq1, ← tsum_mul_left]
      congr 1
      ext k
      simp only [c, f]
      field_simp [hsp_pos.ne', hr2.ne']
  let Tfun : E → Lp ℝ 2 ν := fun a => posVal a - posVal (-a)
  have hT_ae : ∀ a : E, ∀ᵐ x ∂ν,
      Summable (fun k => |a k| * |f k x|) ∧
      (Tfun a : Weights D → ℝ) x = ∑' k, a k * f k x := by
    intro a
    filter_upwards [Lp.coeFn_sub (posVal a) (posVal (-a)), hpos_ae a, hpos_ae (-a)] with x hsub hp hn
    simp only [Pi.sub_apply] at hsub
    have hneg_max : ∀ k, max ((-a : E) k) 0 = max (-a k) 0 := fun k => rfl
    simp_rw [hneg_max] at hn
    have habs : Summable (fun k => |a k| * |f k x|) := by
      refine (hp.1.add hn.1).congr fun k => ?_
      have hsum : max (a k) 0 + max (-a k) 0 = |a k| := by
        rcases le_total 0 (a k) with hk | hk
        · rw [max_eq_left hk, max_eq_right (by linarith), abs_of_nonneg hk]; ring
        · rw [max_eq_right hk, max_eq_left (by linarith), abs_of_nonpos hk]; ring
      rw [← add_mul, hsum]
    refine ⟨habs, ?_⟩
    rw [hsub, hp.2, hn.2]
    have hs1 : Summable (fun k => max (a k) 0 * f k x) := by
      refine Summable.of_norm ?_
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (a _) 0)] using hp.1
    have hs2 : Summable (fun k => max (-a k) 0 * f k x) := by
      refine Summable.of_norm ?_
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (-a _) 0)] using hn.1
    rw [← hs1.tsum_sub hs2]
    congr 1
    ext k
    have hdiff : max (a k) 0 - max (-a k) 0 = a k := by
      rcases le_total 0 (a k) with hk | hk
      · rw [max_eq_left hk, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hk, max_eq_left (by linarith)]; ring
    rw [← sub_mul, hdiff]
  let T : E →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := Tfun
      map_add' := fun a b => by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_add (Tfun a) (Tfun b), hT_ae (a + b), hT_ae a, hT_ae b] with
          x hadd hab ha hb
        simp only [Pi.add_apply] at hadd
        rw [hadd, hab.2, ha.2, hb.2]
        have hsa : Summable (fun k => a k * f k x) := by
          refine Summable.of_norm ?_; simpa [Real.norm_eq_abs, abs_mul] using ha.1
        have hsb : Summable (fun k => b k * f k x) := by
          refine Summable.of_norm ?_; simpa [Real.norm_eq_abs, abs_mul] using hb.1
        rw [← hsa.tsum_add hsb]
        congr 1; ext k; change (a k + b k) * f k x = a k * f k x + b k * f k x; ring
      map_smul' := fun c a => by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_smul c (Tfun a), hT_ae (c • a), hT_ae a] with x hsm hca ha
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hsm ⊢
        rw [hsm, hca.2, ha.2, ← tsum_mul_left]
        congr 1; ext k; change (c * a k) * f k x = c * (a k * f k x); ring }
  have hT_cont : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun u x0 y hu hTu => ?_
    set dseq : ℕ → E := fun n => u n - x0
    have hd0 : Tendsto dseq atTop (𝓝 0) := by
      simpa [dseq, sub_self] using hu.sub (tendsto_const_nhds (x := x0))
    have hTd : Tendsto (fun n => T (dseq n)) atTop (𝓝 (y - T x0)) := by
      have : (fun n => T (dseq n)) = fun n => T (u n) - T x0 := by
        ext n; simp [dseq, map_sub]
      rw [this]
      exact hTu.sub (tendsto_const_nhds (x := T x0))
    have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖dseq n‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hd0) _ hpos
      exact ⟨N, fun n hn => by simpa [dist_zero_right] using (hN n hn).le⟩
    choose Nseq hNseq using hex
    let φ : ℕ → ℕ := Nat.rec (Nseq 0) (fun m prev => max (prev + 1) (Nseq (m + 1)))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m => by
      simp only [φ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_bound : ∀ m, ‖dseq (φ m)‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      cases m with
      | zero => exact hNseq 0 (Nseq 0) le_rfl
      | succ m => exact hNseq (m + 1) _ (le_max_right _ _)
    have hTd_sub : Tendsto (fun m => T (dseq (φ m))) atTop (𝓝 (y - T x0)) :=
      hTd.comp hφ_strict.tendsto_atTop
    obtain ⟨ψ, hψ_strict, hψ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hTd_sub).exists_seq_tendsto_ae
    let idx : ℕ → ℕ := fun m => φ (ψ m)
    have hidx_bound : ∀ m, ‖dseq (idx m)‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      calc ‖dseq (φ (ψ m))‖ ≤ (1 / 2 : ℝ) ^ (ψ m + 1) := hφ_bound (ψ m)
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (hψ_strict.id_le m))
    have hhalf : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
      simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
    have hnorm_lim : Tendsto (fun m => ‖dseq (idx m)‖) atTop (𝓝 0) :=
      squeeze_zero (fun m => norm_nonneg _) hidx_bound (by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (1 / 2 : ℝ)
        simpa [pow_succ'] using h0)
    have hdk_zero : ∀ k, Tendsto (fun m => dseq (idx m) k) atTop (𝓝 0) := by
      intro k
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hnorm_lim) δ hδ
      refine ⟨M0, fun m hm => ?_⟩
      rw [dist_zero_right]
      have h1 : ‖dseq (idx m)‖ < δ := by
        have h0 := hM0 m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
      exact (lp.norm_apply_le_norm (by norm_num) (dseq (idx m)) k).trans_lt h1
    let bfun : ℕ → ℝ := fun k => ∑' m : ℕ, |dseq (idx m) k|
    have hbfun_nonneg : ∀ k, 0 ≤ bfun k := fun k => tsum_nonneg fun _ => abs_nonneg _
    have hbfun_summ_m : ∀ k, Summable (fun m => |dseq (idx m) k|) := by
      intro k
      refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_) hhalf
      have hle : ‖dseq (idx m) k‖ ≤ ‖dseq (idx m)‖ :=
        lp.norm_apply_le_norm (by norm_num) (dseq (idx m)) k
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (hidx_bound m)
    have hprod : Summable (fun p : ℕ × ℕ => |dseq (idx p.1) p.2|) := by
      refine (summable_prod_of_nonneg (fun p => abs_nonneg _)).mpr
        ⟨fun m => hE_summ (dseq (idx m)), ?_⟩
      refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun k => abs_nonneg _) (fun m => ?_)
        hhalf
      dsimp only
      rw [← hE_norm]
      exact hidx_bound m
    have hb_summ : Summable bfun :=
      ((summable_prod_of_nonneg (fun p : ℕ × ℕ => abs_nonneg _)).mp hprod.prod_symm).2
    have hb_mem : Memℓp bfun 1 := by
      rw [memℓp_gen_iff (by norm_num)]
      simpa [Real.norm_eq_abs, abs_of_nonneg (hbfun_nonneg _)] using hb_summ
    let bE : E := ⟨bfun, hb_mem⟩
    have hT_all : ∀ᵐ x ∂ν, ∀ m, (T (dseq (idx m)) : Weights D → ℝ) x = ∑' k, dseq (idx m) k * f k x :=
      ae_all_iff.mpr fun m => (hT_ae (dseq (idx m))).mono fun x hx => hx.2
    have hzero_ae : ∀ᵐ x ∂ν, ((y - T x0 : Lp ℝ 2 ν) : Weights D → ℝ) x = 0 := by
      filter_upwards [hψ_ae, hT_all, hT_ae bE] with x hx_lim hx_all hxb
      have hb_f : Summable (fun k => bfun k * |f k x|) := by
        simpa [bE, abs_of_nonneg (hbfun_nonneg _)] using hxb.1
      have htsum_zero : Tendsto (fun m => ∑' k, dseq (idx m) k * f k x) atTop (𝓝 0) :=
        tendsto_tsum_zero_of_dominated
          (fun k => mul_nonneg (hbfun_nonneg k) (abs_nonneg _)) hb_f
          (fun m k => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((hbfun_summ_m k).le_tsum m (fun _ _ => abs_nonneg _)) (abs_nonneg _))
          (fun k => by simpa using (hdk_zero k).mul_const (f k x))
      have hx_lim' : Tendsto (fun m => ∑' k, dseq (idx m) k * f k x) atTop
          (𝓝 (((y - T x0 : Lp ℝ 2 ν) : Weights D → ℝ) x)) := by
        have hfun : (fun m => (T (dseq (φ (ψ m))) : Weights D → ℝ) x) =
            fun m => ∑' k, dseq (idx m) k * f k x := funext fun m => hx_all m
        rwa [hfun] at hx_lim
      exact tendsto_nhds_unique hx_lim' htsum_zero
    have hsub0 : y - T x0 = 0 := by
      apply Lp.ext_iff.mpr
      filter_upwards [hzero_ae, Lp.coeFn_zero ℝ 2 ν] with x hx hz0
      rw [hx, hz0]; rfl
    exact sub_eq_zero.mp hsub0
  let Tclm : E →L[ℝ] Lp ℝ 2 ν := ⟨T, hT_cont⟩
  refine ⟨‖Tclm‖, fun k => ?_⟩
  have hsingle : T (lp.single 1 k (1 : ℝ)) =
      ((radius4 r k) ^ 2)⁻¹ • (S (diracP2 (z k)) - S diracZero) := by
    apply Lp.ext_iff.mpr
    filter_upwards [hT_ae (lp.single 1 k (1 : ℝ)),
      Lp.coeFn_smul ((radius4 r k) ^ 2)⁻¹ (S (diracP2 (z k)) - S diracZero),
      Lp.coeFn_sub (S (diracP2 (z k))) (S diracZero),
      (h (diracP2 (z k))).coeFn_toLp, (h diracZero).coeFn_toLp] with x h1 h2 h3 h4 h5
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h2 h3
    rw [h2, h3, h4, h5]
    change (Tfun (lp.single 1 k (1 : ℝ)) : Weights D → ℝ) x = _
    rw [h1.2]
    rw [tsum_eq_single k]
    · simp [lp.single_apply, f, integralOp, diracP2, diracZero, div_eq_inv_mul]
    · intro j hj
      simp [lp.single_apply, hj]
  rw [← hsingle]
  calc ‖T (lp.single 1 k (1 : ℝ))‖ = ‖Tclm (lp.single 1 k (1 : ℝ))‖ := rfl
    _ ≤ ‖Tclm‖ * ‖lp.single (E := fun _ : ℕ => ℝ) 1 k (1 : ℝ)‖ := Tclm.le_opNorm _
    _ = ‖Tclm‖ := by simp [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]

private lemma hilbert_disjoint_convex_close {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : ℕ → H) (M : ℝ) (hM : ∀ k, ‖u k‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (F1 F2 : Finset ℕ) (w1 w2 : ℕ → ℝ),
      Disjoint F1 F2 ∧
      (∀ k ∈ F1, 0 ≤ w1 k) ∧ (∑ k ∈ F1, w1 k = 1) ∧
      (∀ k ∈ F2, 0 ≤ w2 k) ∧ (∑ k ∈ F2, w2 k = 1) ∧
      ‖∑ k ∈ F1, w1 k • u k - ∑ k ∈ F2, w2 k • u k‖ < ε := by
  let C : ℕ → Set H := fun m =>
    {x : H | ∃ (F : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ F, m ≤ k) ∧
      (∀ k ∈ F, 0 ≤ w k) ∧ (∑ k ∈ F, w k = 1) ∧ x = ∑ k ∈ F, w k • u k}
  have hC_nonempty : ∀ m, (C m).Nonempty := fun m =>
    ⟨u m, {m}, fun _ => 1, by simp, by simp, by simp, by simp⟩
  have hC_mono : ∀ {m1 m2}, m1 ≤ m2 → C m2 ⊆ C m1 := by
    intro m1 m2 hle x ⟨F, w, hF, hw0, hw1, hx⟩
    exact ⟨F, w, fun k hk => hle.trans (hF k hk), hw0, hw1, hx⟩
  have hC_mid : ∀ m {x y}, x ∈ C m → y ∈ C m → ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ C m := by
    intro m x y ⟨F1, w1, hF1, hw10, hw11, hx⟩ ⟨F2, w2, hF2, hw20, hw21, hy⟩
    classical
    refine ⟨F1 ∪ F2, fun k =>
      (if k ∈ F1 then (1 / 2 : ℝ) * w1 k else 0) + (if k ∈ F2 then (1 / 2 : ℝ) * w2 k else 0),
      ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact hF1 k h1
      · exact hF2 k h2
    · intro k _
      apply add_nonneg
      · by_cases h1 : k ∈ F1
        · simp only [h1, ite_true]; exact mul_nonneg (by norm_num) (hw10 k h1)
        · simp [h1]
      · by_cases h2 : k ∈ F2
        · simp only [h2, ite_true]; exact mul_nonneg (by norm_num) (hw20 k h2)
        · simp [h2]
    · rw [Finset.sum_add_distrib]
      have s1 : ∑ k ∈ F1 ∪ F2, (if k ∈ F1 then (1 / 2 : ℝ) * w1 k else 0) =
          (1 / 2 : ℝ) * ∑ k ∈ F1, w1 k := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_left, ← Finset.mul_sum]
      have s2 : ∑ k ∈ F1 ∪ F2, (if k ∈ F2 then (1 / 2 : ℝ) * w2 k else 0) =
          (1 / 2 : ℝ) * ∑ k ∈ F2, w2 k := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_right, ← Finset.mul_sum]
      rw [s1, s2, hw11, hw21]; norm_num
    · rw [hx, hy]
      simp_rw [add_smul, Finset.sum_add_distrib]
      have s1 : ∑ k ∈ F1 ∪ F2, (if k ∈ F1 then (1 / 2 : ℝ) * w1 k else 0) • u k =
          (1 / 2 : ℝ) • ∑ k ∈ F1, w1 k • u k := by
        have : ∀ k, (if k ∈ F1 then (1 / 2 : ℝ) * w1 k else 0) • u k =
            if k ∈ F1 then ((1 / 2 : ℝ) * w1 k) • u k else 0 := by
          intro k; split_ifs <;> simp
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_left, Finset.smul_sum, mul_smul]
      have s2 : ∑ k ∈ F1 ∪ F2, (if k ∈ F2 then (1 / 2 : ℝ) * w2 k else 0) • u k =
          (1 / 2 : ℝ) • ∑ k ∈ F2, w2 k • u k := by
        have : ∀ k, (if k ∈ F2 then (1 / 2 : ℝ) * w2 k else 0) • u k =
            if k ∈ F2 then ((1 / 2 : ℝ) * w2 k) • u k else 0 := by
          intro k; split_ifs <;> simp
        simp_rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.union_inter_cancel_right, Finset.smul_sum, mul_smul]
      rw [s1, s2]
  let dseq : ℕ → ℝ := fun m => sInf ((fun x : H => ‖x‖ ^ 2) '' C m)
  have hd_bdd : ∀ m, BddBelow ((fun x : H => ‖x‖ ^ 2) '' C m) := fun m =>
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
  have hd_mono : Monotone dseq := by
    intro m1 m2 hle
    exact csInf_le_csInf (hd_bdd m1) ((hC_nonempty m2).image _) (Set.image_mono (hC_mono hle))
  have hd_le : ∀ m, dseq m ≤ M ^ 2 := by
    intro m
    calc dseq m ≤ ‖u m‖ ^ 2 := csInf_le (hd_bdd m) ⟨u m, ⟨{m}, fun _ => 1, by simp, by simp, by simp, by simp⟩, rfl⟩
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM m) 2
  have hd_bddAbove : BddAbove (Set.range dseq) := ⟨M ^ 2, by rintro _ ⟨m, rfl⟩; exact hd_le m⟩
  set L := ⨆ m, dseq m
  have hL_lim : Tendsto dseq atTop (𝓝 L) := tendsto_atTop_ciSup hd_mono hd_bddAbove
  have hη : 0 < ε ^ 2 / 8 := by positivity
  obtain ⟨m1, hm1⟩ := (Metric.tendsto_atTop.mp hL_lim) (ε ^ 2 / 8) hη
  have hdm1 : L - ε ^ 2 / 8 < dseq m1 := by
    have h1 := hm1 m1 le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hdm1_le : dseq m1 ≤ L := le_ciSup hd_bddAbove m1
  have hlt1 : dseq m1 < dseq m1 + ε ^ 2 / 8 := by linarith
  obtain ⟨_, ⟨x1, hx1, rfl⟩, hx1_lt⟩ := exists_lt_of_csInf_lt ((hC_nonempty m1).image _) hlt1
  obtain ⟨F1, w1, hF1, hw10, hw11, hx1_eq⟩ := hx1
  let m2 := F1.sup id + 1
  have hm12 : m1 ≤ m2 := by
    by_cases hne : F1.Nonempty
    · obtain ⟨k, hk⟩ := hne
      calc m1 ≤ k := hF1 k hk
        _ ≤ F1.sup id := Finset.le_sup (f := id) hk
        _ ≤ m2 := Nat.le_succ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hw11
  have hdm2_le : dseq m2 ≤ L := le_ciSup hd_bddAbove m2
  have hlt2 : dseq m2 < dseq m2 + ε ^ 2 / 8 := by linarith
  obtain ⟨_, ⟨x2, hx2, rfl⟩, hx2_lt⟩ := exists_lt_of_csInf_lt ((hC_nonempty m2).image _) hlt2
  obtain ⟨F2, w2, hF2, hw20, hw21, hx2_eq⟩ := hx2
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : k ≤ F1.sup id := Finset.le_sup (f := id) hk1
    have h2 : F1.sup id + 1 ≤ k := hF2 k hk2
    omega
  have hmid : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 ∈ C m1 :=
    hC_mid m1 ⟨F1, w1, hF1, hw10, hw11, hx1_eq⟩ (hC_mono hm12 ⟨F2, w2, hF2, hw20, hw21, hx2_eq⟩)
  have hmid_ge : dseq m1 ≤ ‖(1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2‖ ^ 2 :=
    csInf_le (hd_bdd m1) ⟨_, hmid, rfl⟩
  have hmid_norm : ‖(1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2‖ ^ 2 = (1 / 4 : ℝ) * ‖x1 + x2‖ ^ 2 := by
    rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hpara : ‖x1 + x2‖ ^ 2 + ‖x1 - x2‖ ^ 2 = 2 * ‖x1‖ ^ 2 + 2 * ‖x2‖ ^ 2 := by
    have hp := parallelogram_law_with_norm ℝ x1 x2
    linarith
  have hdiff_sq : ‖x1 - x2‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖x1‖ ^ 2 < L + ε ^ 2 / 8 := by linarith
    have h2 : ‖x2‖ ^ 2 < L + ε ^ 2 / 8 := by linarith
    have h3 : 4 * (L - ε ^ 2 / 8) < ‖x1 + x2‖ ^ 2 := by linarith
    linarith
  have hdiff : ‖x1 - x2‖ < ε := by
    nlinarith [norm_nonneg (x1 - x2), hε]
  refine ⟨F1, F2, w1, w2, hdisj, hw10, hw11, hw20, hw21, ?_⟩
  rwa [← hx1_eq, ← hx2_eq]

private lemma not_uniformlyContinuousInverseOn_ball
    (hd : 0 < d) (ν : Measure (Weights D))
    (σ : Weights D → Weights d → ℝ)
    (hInt : ∀ ρ : P2 d, ∀ᵐ x ∂ν, Integrable (σ x) ρ.val)
    (h : ∀ ρ : P2 d, MemLp (integralOp σ ρ) 2 ν)
    (r : ℝ) (hr : 0 < r) :
    ¬ UniformlyContinuousInverseOn (fun ρ => (h ρ).toLp (integralOp σ ρ))
      {ρ : P2 d | W2 ρ diracZero ≤ r} := by
  intro hunif
  set S := fun ρ : P2 d => (h ρ).toLp (integralOp σ ρ)
  let e0 : Weights d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let zPos : ℕ → Weights d := fun k => radius4 r k • e0
  let zNeg : ℕ → Weights d := fun k => -(radius4 r k • e0)
  have hzPos : ∀ k, ‖zPos k‖ = radius4 r k := fun k => by
    simp [zPos, norm_smul, he0, abs_of_pos (radius4_pos hr k)]
  have hzNeg : ∀ k, ‖zNeg k‖ = radius4 r k := fun k => by
    simp [zNeg, norm_smul, he0, abs_of_pos (radius4_pos hr k)]
  obtain ⟨M1, hM1⟩ := uniform_bound_scaled_diffs ν σ hInt h hr zPos hzPos
  obtain ⟨M2, hM2⟩ := uniform_bound_scaled_diffs ν σ hInt h hr zNeg hzNeg
  let u : ℕ → Lp ℝ 2 ν := fun k =>
    ((radius4 r k) ^ 2)⁻¹ • (S (diracP2 (zPos k)) - S (diracP2 (zNeg k)))
  have hu_bound : ∀ k, ‖u k‖ ≤ M1 + M2 := by
    intro k
    have hsplit : u k =
        ((radius4 r k) ^ 2)⁻¹ • (S (diracP2 (zPos k)) - S diracZero) -
        ((radius4 r k) ^ 2)⁻¹ • (S (diracP2 (zNeg k)) - S diracZero) := by
      simp only [u, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add (hM1 k) (hM2 k))
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif ((3 / 4 : ℝ) * r) (by positivity)
  have hε : 0 < 2 * δ / r ^ 2 := by positivity
  obtain ⟨F1, F2, w1, w2, hdisj, hw10, hw11, hw20, hw21, hclose⟩ :=
    hilbert_disjoint_convex_close u (M1 + M2) hu_bound (2 * δ / r ^ 2) hε
  let a1 : ℕ → ℝ := fun k => r ^ 2 * w1 k / (2 * (radius4 r k) ^ 2)
  let a2 : ℕ → ℝ := fun k => r ^ 2 * w2 k / (2 * (radius4 r k) ^ 2)
  have ha1_nonneg : ∀ k ∈ F1, 0 ≤ a1 k := fun k hk =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hw10 k hk)) (by positivity)
  have ha2_nonneg : ∀ k ∈ F2, 0 ≤ a2 k := fun k hk =>
    div_nonneg (mul_nonneg (sq_nonneg _) (hw20 k hk)) (by positivity)
  have ha1_sum_le : ∑ k ∈ F1, a1 k ≤ 1 / 32 := by
    calc ∑ k ∈ F1, a1 k
        ≤ ∑ k ∈ F1, w1 k / 32 := Finset.sum_le_sum fun k hk => by
          have hsq : 16 * r ^ 2 ≤ (radius4 r k) ^ 2 := by nlinarith [radius4_ge hr k]
          have hden : 32 * r ^ 2 ≤ 2 * (radius4 r k) ^ 2 := by linarith
          calc a1 k = r ^ 2 * w1 k / (2 * (radius4 r k) ^ 2) := rfl
            _ ≤ r ^ 2 * w1 k / (32 * r ^ 2) :=
                div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hw10 k hk)) (by positivity) hden
            _ = w1 k / 32 := by field_simp [hr.ne']
      _ = (∑ k ∈ F1, w1 k) / 32 := (Finset.sum_div _ _ _).symm
      _ = 1 / 32 := by rw [hw11]
  have ha2_sum_le : ∑ k ∈ F2, a2 k ≤ 1 / 32 := by
    calc ∑ k ∈ F2, a2 k
        ≤ ∑ k ∈ F2, w2 k / 32 := Finset.sum_le_sum fun k hk => by
          have hsq : 16 * r ^ 2 ≤ (radius4 r k) ^ 2 := by nlinarith [radius4_ge hr k]
          have hden : 32 * r ^ 2 ≤ 2 * (radius4 r k) ^ 2 := by linarith
          calc a2 k = r ^ 2 * w2 k / (2 * (radius4 r k) ^ 2) := rfl
            _ ≤ r ^ 2 * w2 k / (32 * r ^ 2) :=
                div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hw20 k hk)) (by positivity) hden
            _ = w2 k / 32 := by field_simp [hr.ne']
      _ = (∑ k ∈ F2, w2 k) / 32 := (Finset.sum_div _ _ _).symm
      _ = 1 / 32 := by rw [hw21]
  set c0 := 1 - ∑ k ∈ F1, a1 k - ∑ k ∈ F2, a2 k
  have hc0 : 0 ≤ c0 := by linarith
  have mk_fin : ∀ (p1 p2 : ℕ → Weights d),
      (∀ k, ‖p1 k‖ = radius4 r k) → (∀ k, ‖p2 k‖ = radius4 r k) →
      ∃ ρ : P2 d,
        ρ.val = ENNReal.ofReal c0 • Measure.dirac 0 +
          (∑ k ∈ F1, ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) +
          (∑ k ∈ F2, ENNReal.ofReal (a2 k) • Measure.dirac (p2 k)) ∧
        moment ρ = r ^ 2 := by
    intro p1 p2 hp1 hp2
    let μ : Measure (Weights d) :=
      ENNReal.ofReal c0 • Measure.dirac 0 +
        (∑ k ∈ F1, ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) +
        (∑ k ∈ F2, ENNReal.ofReal (a2 k) • Measure.dirac (p2 k))
    have hprob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg ha1_nonneg, ← ENNReal.ofReal_sum_of_nonneg ha2_nonneg,
        ← ENNReal.ofReal_add hc0 (Finset.sum_nonneg ha1_nonneg),
        ← ENNReal.ofReal_add (add_nonneg hc0 (Finset.sum_nonneg ha1_nonneg))
          (Finset.sum_nonneg ha2_nonneg)]
      have : c0 + ∑ k ∈ F1, a1 k + ∑ k ∈ F2, a2 k = 1 := by simp only [c0]; ring
      rw [this]; simp
    have hmem : MemLp id 2 μ :=
      memLp_id_two_add_measure
        (memLp_id_two_add_measure ((diracZero.property.2).smul_measure ENNReal.ofReal_ne_top)
          (memLp_id_two_finsetSum_dirac F1 a1 p1))
        (memLp_id_two_finsetSum_dirac F2 a2 p2)
    refine ⟨⟨μ, hprob, hmem⟩, rfl, ?_⟩
    have hint_sq : Integrable (fun w : Weights d => ‖w‖ ^ 2) μ := integrable_sq_norm ⟨μ, hprob, hmem⟩
    have hi0 : Integrable (fun w : Weights d => ‖w‖ ^ 2) (ENNReal.ofReal c0 • Measure.dirac 0) :=
      hint_sq.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
    have hi1 : Integrable (fun w : Weights d => ‖w‖ ^ 2)
        (∑ k ∈ F1, ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) :=
      hint_sq.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
    have hi2 : Integrable (fun w : Weights d => ‖w‖ ^ 2)
        (∑ k ∈ F2, ENNReal.ofReal (a2 k) • Measure.dirac (p2 k)) :=
      hint_sq.mono_measure (Measure.le_add_left le_rfl)
    have hidir : ∀ w0 : Weights d, Integrable (fun w : Weights d => ‖w‖ ^ 2) (Measure.dirac w0) :=
      fun w0 => integrable_sq_norm (diracP2 w0)
    change ∫ w, ‖w‖ ^ 2 ∂μ = r ^ 2
    rw [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
      integral_smul_measure, integral_dirac, norm_zero, zero_pow (by decide), smul_zero, zero_add,
      integral_finsetSum_measure (fun k _ => (hidir (p1 k)).smul_measure ENNReal.ofReal_ne_top),
      integral_finsetSum_measure (fun k _ => (hidir (p2 k)).smul_measure ENNReal.ofReal_ne_top)]
    have hs1 : ∑ k ∈ F1, ∫ w, ‖w‖ ^ 2 ∂(ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) =
        r ^ 2 / 2 := by
      have hterm : ∀ k ∈ F1, ∫ w, ‖w‖ ^ 2 ∂(ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) =
          (r ^ 2 / 2) * w1 k := by
        intro k hk
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha1_nonneg k hk),
          smul_eq_mul, hp1 k]
        have hpos := radius4_pos hr k
        simp only [a1]
        field_simp [hpos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hw11, mul_one]
    have hs2 : ∑ k ∈ F2, ∫ w, ‖w‖ ^ 2 ∂(ENNReal.ofReal (a2 k) • Measure.dirac (p2 k)) =
        r ^ 2 / 2 := by
      have hterm : ∀ k ∈ F2, ∫ w, ‖w‖ ^ 2 ∂(ENNReal.ofReal (a2 k) • Measure.dirac (p2 k)) =
          (r ^ 2 / 2) * w2 k := by
        intro k hk
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha2_nonneg k hk),
          smul_eq_mul, hp2 k]
        have hpos := radius4_pos hr k
        simp only [a2]
        field_simp [hpos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hw21, mul_one]
    rw [hs1, hs2]; ring
  obtain ⟨ρ, hρ_val, hρ_mom⟩ := mk_fin zPos zNeg hzPos hzNeg
  obtain ⟨τ, hτ_val, hτ_mom⟩ := mk_fin zNeg zPos hzNeg hzPos
  have hρ_ball : W2 ρ diracZero ≤ r := by
    rw [W2_diracZero, hρ_mom, Real.sqrt_sq hr.le]
  have hτ_ball : W2 τ diracZero ≤ r := by
    rw [W2_diracZero, hτ_mom, Real.sqrt_sq hr.le]
  have hS_diff : S ρ - S τ = (r ^ 2 / 2) • (∑ k ∈ F1, w1 k • u k - ∑ k ∈ F2, w2 k • u k) := by
    apply Lp.ext_iff.mpr
    have hsum_ae : ∀ (s : Finset ℕ) (g : ℕ → Lp ℝ 2 ν),
        (∑ k ∈ s, g k : Lp ℝ 2 ν) =ᵐ[ν] fun x => ∑ k ∈ s, (g k : Weights D → ℝ) x := by
      intro s g
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x hx
        simpa using hx
      | cons k s hk ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (g k) (∑ j ∈ s, g j), ih] with x hadd hih
        simp only [Pi.add_apply, Finset.sum_cons] at hadd ⊢
        rw [hadd, hih]
    have hu_ae : ∀ k, (u k : Weights D → ℝ) =ᵐ[ν]
        fun x => ((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k)) := by
      intro k
      filter_upwards [Lp.coeFn_smul ((radius4 r k) ^ 2)⁻¹ (S (diracP2 (zPos k)) - S (diracP2 (zNeg k))),
        Lp.coeFn_sub (S (diracP2 (zPos k))) (S (diracP2 (zNeg k))),
        (h (diracP2 (zPos k))).coeFn_toLp, (h (diracP2 (zNeg k))).coeFn_toLp] with x h1 h2 h3 h4
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, h3, h4]
      simp [integralOp, diracP2]
    have hsm1 : ∀ k, ((w1 k • u k : Lp ℝ 2 ν) : Weights D → ℝ) =ᵐ[ν]
        fun x => w1 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k))) := fun k => by
      filter_upwards [Lp.coeFn_smul (w1 k) (u k), hu_ae k] with x h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, h2]
    have hsm2 : ∀ k, ((w2 k • u k : Lp ℝ 2 ν) : Weights D → ℝ) =ᵐ[ν]
        fun x => w2 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k))) := fun k => by
      filter_upwards [Lp.coeFn_smul (w2 k) (u k), hu_ae k] with x h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, h2]
    filter_upwards [Lp.coeFn_sub (S ρ) (S τ), (h ρ).coeFn_toLp, (h τ).coeFn_toLp,
      Lp.coeFn_smul (r ^ 2 / 2) (∑ k ∈ F1, w1 k • u k - ∑ k ∈ F2, w2 k • u k),
      Lp.coeFn_sub (∑ k ∈ F1, w1 k • u k) (∑ k ∈ F2, w2 k • u k),
      hsum_ae F1 (fun k => w1 k • u k), hsum_ae F2 (fun k => w2 k • u k),
      ae_all_iff.mpr hsm1, ae_all_iff.mpr hsm2] with x hs hr1 ht1 hsm hsub hf1 hf2 hall1 hall2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hsm hsub
    rw [hs, hr1, ht1, hsm, hsub, hf1, hf2]
    have hint_fin : ∀ (p1 p2 : ℕ → Weights d),
        ∫ w, σ x w ∂(ENNReal.ofReal c0 • Measure.dirac 0 +
          (∑ k ∈ F1, ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) +
          (∑ k ∈ F2, ENNReal.ofReal (a2 k) • Measure.dirac (p2 k))) =
        c0 * σ x 0 + (∑ k ∈ F1, a1 k * σ x (p1 k)) + (∑ k ∈ F2, a2 k * σ x (p2 k)) := by
      intro p1 p2
      have hdir : ∀ w0 : Weights d, Integrable (σ x) (Measure.dirac w0) :=
        fun w0 => integrable_dirac (by simp)
      have hi0 : Integrable (σ x) (ENNReal.ofReal c0 • Measure.dirac 0) :=
        (hdir 0).smul_measure ENNReal.ofReal_ne_top
      have hi1 : Integrable (σ x) (∑ k ∈ F1, ENNReal.ofReal (a1 k) • Measure.dirac (p1 k)) :=
        integrable_finsetSum_measure.mpr fun k _ => (hdir (p1 k)).smul_measure ENNReal.ofReal_ne_top
      have hi2 : Integrable (σ x) (∑ k ∈ F2, ENNReal.ofReal (a2 k) • Measure.dirac (p2 k)) :=
        integrable_finsetSum_measure.mpr fun k _ => (hdir (p2 k)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1,
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc0, smul_eq_mul,
        integral_finsetSum_measure (fun k _ => (hdir (p1 k)).smul_measure ENNReal.ofReal_ne_top),
        integral_finsetSum_measure (fun k _ => (hdir (p2 k)).smul_measure ENNReal.ofReal_ne_top)]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha1_nonneg k hk), smul_eq_mul]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha2_nonneg k hk), smul_eq_mul]
    unfold integralOp
    rw [hρ_val, hτ_val, hint_fin zPos zNeg, hint_fin zNeg zPos]
    have hs1 : ∑ k ∈ F1, ((w1 k • u k : Lp ℝ 2 ν) : Weights D → ℝ) x =
        ∑ k ∈ F1, w1 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k))) :=
      Finset.sum_congr rfl fun k _ => hall1 k
    have hs2 : ∑ k ∈ F2, ((w2 k • u k : Lp ℝ 2 ν) : Weights D → ℝ) x =
        ∑ k ∈ F2, w2 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k))) :=
      Finset.sum_congr rfl fun k _ => hall2 k
    rw [hs1, hs2, mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hdiff1 : ∑ k ∈ F1, a1 k * σ x (zPos k) - ∑ k ∈ F1, a1 k * σ x (zNeg k) =
        ∑ k ∈ F1, (r ^ 2 / 2) * (w1 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [a1]; ring
    have hdiff2 : ∑ k ∈ F2, a2 k * σ x (zNeg k) - ∑ k ∈ F2, a2 k * σ x (zPos k) =
        -(∑ k ∈ F2, (r ^ 2 / 2) * (w2 k * (((radius4 r k) ^ 2)⁻¹ * (σ x (zPos k) - σ x (zNeg k))))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [a2]; ring
    linarith
  have hS_lt : ‖S ρ - S τ‖ < δ := by
    rw [hS_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (r ^ 2 / 2) * ‖∑ k ∈ F1, w1 k • u k - ∑ k ∈ F2, w2 k • u k‖
        < (r ^ 2 / 2) * (2 * δ / r ^ 2) := mul_lt_mul_of_pos_left hclose (by positivity)
      _ = δ := by field_simp [hr.ne']
  have hW2_lt : W2 ρ τ < (3 / 4 : ℝ) * r := hδ_spec ρ hρ_ball τ hτ_ball hS_lt
  have hW2_ge : (3 / 4 : ℝ) * r ≤ W2 ρ τ := by
    apply le_W2_of_forall_coupling (by positivity)
    intro γ hγ
    let : IsProbabilityMeasure γ := hγ.1
    let suppτ : Set (Weights d) :=
      {0} ∪ (zNeg '' (F1 : Set ℕ)) ∪ (zPos '' (F2 : Set ℕ))
    have hsuppτ_meas : MeasurableSet suppτ := by
      refine ((measurableSet_singleton 0).union ?_).union ?_
      · exact (Set.toFinite _).measurableSet
      · exact (Set.toFinite _).measurableSet
    have hτ_supp : τ.val suppτᶜ = 0 := by
      rw [hτ_val]
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.smul_apply, smul_eq_mul]
      have h0 : Measure.dirac (0 : Weights d) suppτᶜ = 0 := by
        rw [Measure.dirac_apply' _ hsuppτ_meas.compl]
        simp [suppτ]
      have h1 : ∀ k ∈ F1, Measure.dirac (zNeg k) suppτᶜ = 0 := fun k hk => by
        rw [Measure.dirac_apply' _ hsuppτ_meas.compl]
        have : zNeg k ∈ suppτ := Or.inl (Or.inr ⟨k, hk, rfl⟩)
        simp [this]
      have h2 : ∀ k ∈ F2, Measure.dirac (zPos k) suppτᶜ = 0 := fun k hk => by
        rw [Measure.dirac_apply' _ hsuppτ_meas.compl]
        have : zPos k ∈ suppτ := Or.inr ⟨k, hk, rfl⟩
        simp [this]
      rw [h0, mul_zero, zero_add,
        Finset.sum_eq_zero (fun k hk => by rw [h1 k hk, mul_zero]),
        Finset.sum_eq_zero (fun k hk => by rw [h2 k hk, mul_zero]), add_zero]
    have hdist_pos : ∀ k ∈ F1, ∀ y ∈ suppτ, (3 / 4 : ℝ) * radius4 r k ≤ ‖zPos k - y‖ := by
      intro k hk y hy
      rcases hy with (rfl | ⟨j, _, rfl⟩) | ⟨j, hj2, rfl⟩
      · simp [hzPos k]; linarith [radius4_pos hr k]
      · have : zPos k - zNeg j = (radius4 r k + radius4 r j) • e0 := by
          simp only [zPos, zNeg, sub_neg_eq_add, add_smul]
        rw [this, norm_smul, he0, mul_one, Real.norm_eq_abs,
          abs_of_pos (add_pos (radius4_pos hr k) (radius4_pos hr j))]
        linarith [radius4_pos hr k, radius4_pos hr j]
      · have hne : k ≠ j := fun hkj => Finset.disjoint_left.mp hdisj hk (hkj ▸ hj2)
        have : zPos k - zPos j = (radius4 r k - radius4 r j) • e0 := by
          simp only [zPos, sub_smul]
        rw [this, norm_smul, he0, mul_one, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : 4 * radius4 r k ≤ radius4 r j := by
            unfold radius4
            have hpow : (4 : ℝ) ^ (k + 2) ≤ (4 : ℝ) ^ (j + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            calc 4 * (r * 4 ^ (k + 1)) = r * 4 ^ (k + 2) := by rw [pow_succ']; ring
              _ ≤ r * 4 ^ (j + 1) := mul_le_mul_of_nonneg_left hpow hr.le
          rw [abs_of_neg (by linarith [radius4_pos hr k])]
          linarith [radius4_pos hr k]
        · have hle : 4 * radius4 r j ≤ radius4 r k := by
            unfold radius4
            have hpow : (4 : ℝ) ^ (j + 2) ≤ (4 : ℝ) ^ (k + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            calc 4 * (r * 4 ^ (j + 1)) = r * 4 ^ (j + 2) := by rw [pow_succ']; ring
              _ ≤ r * 4 ^ (k + 1) := mul_le_mul_of_nonneg_left hpow hr.le
          rw [abs_of_pos (by linarith [radius4_pos hr j])]
          linarith [radius4_pos hr j]
    have hdist_neg : ∀ k ∈ F2, ∀ y ∈ suppτ, (3 / 4 : ℝ) * radius4 r k ≤ ‖zNeg k - y‖ := by
      intro k hk y hy
      rcases hy with (rfl | ⟨j, hj1, rfl⟩) | ⟨j, _, rfl⟩
      · simp [hzNeg k]; linarith [radius4_pos hr k]
      · have hne : k ≠ j := fun hkj => Finset.disjoint_right.mp hdisj hk (hkj ▸ hj1)
        have : zNeg k - zNeg j = (radius4 r j - radius4 r k) • e0 := by
          simp only [zNeg, sub_neg_eq_add, neg_add_eq_sub, sub_smul]
        rw [this, norm_smul, he0, mul_one, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : 4 * radius4 r k ≤ radius4 r j := by
            unfold radius4
            have hpow : (4 : ℝ) ^ (k + 2) ≤ (4 : ℝ) ^ (j + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            calc 4 * (r * 4 ^ (k + 1)) = r * 4 ^ (k + 2) := by rw [pow_succ']; ring
              _ ≤ r * 4 ^ (j + 1) := mul_le_mul_of_nonneg_left hpow hr.le
          rw [abs_of_pos (by linarith [radius4_pos hr k])]
          linarith [radius4_pos hr k]
        · have hle : 4 * radius4 r j ≤ radius4 r k := by
            unfold radius4
            have hpow : (4 : ℝ) ^ (j + 2) ≤ (4 : ℝ) ^ (k + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            calc 4 * (r * 4 ^ (j + 1)) = r * 4 ^ (j + 2) := by rw [pow_succ']; ring
              _ ≤ r * 4 ^ (k + 1) := mul_le_mul_of_nonneg_left hpow hr.le
          rw [abs_of_neg (by linarith [radius4_pos hr j])]
          linarith [radius4_pos hr j]
      · have : zNeg k - zPos j = -((radius4 r k + radius4 r j) • e0) := by
          simp only [zNeg, zPos, add_smul, neg_add]
          abel
        rw [this, norm_neg, norm_smul, he0, mul_one, Real.norm_eq_abs,
          abs_of_pos (add_pos (radius4_pos hr k) (radius4_pos hr j))]
        linarith [radius4_pos hr k, radius4_pos hr j]
    have hγ_snd : ∀ᵐ p ∂γ, p.2 ∈ suppτ := by
      have hm : γ (Prod.snd ⁻¹' suppτᶜ) = 0 := by
        rw [← Measure.map_apply measurable_snd hsuppτ_meas.compl, hγ.2.2, hτ_supp]
      rw [ae_iff]
      convert hm using 2
      ext p; simp
    have hlower_ae : ∀ᵐ p ∂γ, ((3 / 4 : ℝ) * ‖p.1‖) ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := by
      let suppρ : Set (Weights d) := {0} ∪ (zPos '' (F1 : Set ℕ)) ∪ (zNeg '' (F2 : Set ℕ))
      have hsm : MeasurableSet suppρ :=
        ((measurableSet_singleton 0).union (Set.toFinite _).measurableSet).union
          (Set.toFinite _).measurableSet
      have hρ_supp : ρ.val suppρᶜ = 0 := by
        rw [hρ_val]
        simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
          Measure.smul_apply, smul_eq_mul]
        have h0 : Measure.dirac (0 : Weights d) suppρᶜ = 0 := by
          rw [Measure.dirac_apply' _ hsm.compl]; simp [suppρ]
        have h1 : ∀ k ∈ F1, Measure.dirac (zPos k) suppρᶜ = 0 := fun k hk => by
          rw [Measure.dirac_apply' _ hsm.compl]
          have : zPos k ∈ suppρ := Or.inl (Or.inr ⟨k, hk, rfl⟩)
          simp [this]
        have h2 : ∀ k ∈ F2, Measure.dirac (zNeg k) suppρᶜ = 0 := fun k hk => by
          rw [Measure.dirac_apply' _ hsm.compl]
          have : zNeg k ∈ suppρ := Or.inr ⟨k, hk, rfl⟩
          simp [this]
        rw [h0, mul_zero, zero_add,
          Finset.sum_eq_zero (fun k hk => by rw [h1 k hk, mul_zero]),
          Finset.sum_eq_zero (fun k hk => by rw [h2 k hk, mul_zero]), add_zero]
      have hγ_fst : ∀ᵐ p ∂γ, p.1 ∈ suppρ := by
        have hm : γ (Prod.fst ⁻¹' suppρᶜ) = 0 := by
          rw [← Measure.map_apply measurable_fst hsm.compl, hγ.2.1, hρ_supp]
        rw [ae_iff]
        convert hm using 2
        ext p; simp
      filter_upwards [hγ_fst, hγ_snd] with p hp1 hp2
      rcases hp1 with (h0 | ⟨k, hk, hkeq⟩) | ⟨k, hk, hkeq⟩
      · have hp0 : p.1 = 0 := Set.mem_singleton_iff.mp h0
        simp [hp0]
      · rw [← hkeq, hzPos k]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (radius4_pos hr k).le)
          (hdist_pos k hk p.2 hp2) 2
      · rw [← hkeq, hzNeg k]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (radius4_pos hr k).le)
          (hdist_neg k hk p.2 hp2) 2
    have hmono := integral_mono_ae ((integrable_fst_sq_of_isCoupling hγ).const_mul ((3 / 4 : ℝ) ^ 2))
      (integrable_sq_dist_of_isCoupling hγ) (by
        filter_upwards [hlower_ae] with p hp
        simpa [mul_pow] using hp)
    rw [integral_const_mul, integral_fst_sq_of_isCoupling hγ, hρ_mom] at hmono
    simpa [mul_pow] using hmono
  linarith

end UniversalObstructions

section SigmoidAndAugmented

variable {d : ℕ}

local instance probOfP2'' (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

/-!
The following lemmas on the logistic sigmoid and its ridge integral operator
adapt the injectivity proof from mo-371845-c2 to arbitrary probability measures
on Weights d.
-/

private lemma sc : Continuous sigmoid := by
  unfold sigmoid
  exact Continuous.inv₀ (by fun_prop) (by intro t; positivity)

private lemma sb (t : ℝ) : ‖sigmoid t‖ ≤ 1 := by
  unfold sigmoid
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp [Real.exp_nonneg])

private lemma sigmoid_nonneg (t : ℝ) : 0 ≤ sigmoid t := by
  unfold sigmoid; positivity

private noncomputable def responseMeas (μ : Measure (Weights d)) (x : Input d) : ℝ :=
  ∫ w, sigmoid (⟪w, x.2⟫ - x.1) ∂μ

private lemma rcMeas (μ : Measure (Weights d)) [IsProbabilityMeasure μ] :
    Continuous (responseMeas μ) := by
  unfold responseMeas
  refine continuous_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · intro x
    exact (sc.comp (by fun_prop : Continuous fun w : Weights d => ⟪w, x.2⟫ - x.1)).aestronglyMeasurable
  · exact fun x => ae_of_all _ fun w => sb _
  · exact ae_of_all _ fun w => sc.comp (by fun_prop : Continuous fun x : Input d => ⟪w, x.2⟫ - x.1)

private lemma rbMeas (μ : Measure (Weights d)) [IsProbabilityMeasure μ] (x : Input d) :
    ‖responseMeas μ x‖ ≤ 1 := by
  unfold responseMeas
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun w => sigmoid (⟪w, x.2⟫ - x.1)) (ae_of_all _ fun w => sb _)

private lemma splitAug (ρ : P2 d) :
    augmented ρ = fun x => response ρ x + moment ρ := by
  funext x
  unfold augmented response moment
  refine integral_add ?_ (integrable_sq_norm ρ)
  exact (integrable_const (1 : ℝ)).mono'
    (sc.comp (by fun_prop : Continuous fun w : Weights d => ⟪w, x.2⟫ - x.1)).aestronglyMeasurable
    (ae_of_all _ fun w => sb _)

private lemma sharp (a : ℝ) :
    Tendsto (fun n : ℕ => sigmoid ((n : ℝ) * (n * a + 1))) atTop
      (𝓝 (if 0 ≤ a then 1 else 0)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  split_ifs with ha
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) * (n * a + 1)) atTop atTop := by
      apply tendsto_atTop_mono _ hn
      intro n
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) ha]
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    simpa [sigmoid, Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add he).inv₀ (by norm_num)
  · have ht : Tendsto (fun n : ℕ => -((n : ℝ) * (n * a + 1))) atTop atTop := by
      apply tendsto_atTop_mono' _ _ hn
      filter_upwards [(hn.atTop_mul_const (neg_pos.mpr (lt_of_not_ge ha))).eventually
        (eventually_ge_atTop 2)] with n h
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp ht))

private noncomputable def probe (v : Weights d) (t : ℝ) (n : ℕ) : Input d :=
  (-((n : ℝ) * (n * t + 1)), (-((n : ℝ) ^ 2)) • v)

private lemma cdfMeas (μ : Measure (Weights d)) [IsProbabilityMeasure μ] (v : Weights d) (t : ℝ) :
    Tendsto (fun n => responseMeas μ (probe v t n)) atTop
      (𝓝 ((μ.map (fun w => ⟪w, v⟫)).real (Set.Iic t))) := by
  have hp : Measurable (fun w : Weights d => ⟪w, v⟫) := by fun_prop
  rw [measureReal_def, Measure.map_apply hp measurableSet_Iic, ← measureReal_def,
    ← integral_indicator_one (measurableSet_Iic.preimage hp)]
  unfold responseMeas
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
    (fun n => ae_of_all _ fun w => sb _) ?_
  · intro n
    exact (sc.comp (by fun_prop : Continuous fun w : Weights d =>
      ⟪w, (probe v t n).2⟫ - (probe v t n).1)).aestronglyMeasurable
  · refine ae_of_all _ fun w => ?_
    simp only [probe, real_inner_smul_right, Set.indicator, Set.mem_preimage, Set.mem_Iic,
      Pi.one_apply]
    convert sharp (t - ⟪w, v⟫) using 2
    · congr 1; ring
    · simp [sub_nonneg]

private lemma injMeas {μ τ : Measure (Weights d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    (h : responseMeas μ = responseMeas τ) : μ = τ := by
  apply Measure.ext_of_charFun
  funext v
  let p := fun w : Weights d => ⟪w, v⟫
  have hp : Measurable p := by unfold p; fun_prop
  have he : μ.map p = τ.map p := by
    apply Measure.ext_of_Iic
    intro t
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    have hh := cdfMeas μ v t
    rw [h] at hh
    exact tendsto_nhds_unique hh (cdfMeas τ v t)
  let f := fun y : ℝ => Complex.exp (y * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  have hi := congrArg (fun m : Measure ℝ => ∫ y, f y ∂m) he
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_map hp.aemeasurable hf.aestronglyMeasurable] at hi
  exact hi

private lemma not_continuousInverseAt_sigmoid
    (hd : 0 < d) (ν : Measure (Input d)) [IsProbabilityMeasure ν]
    (h : ∀ ρ : P2 d, MemLp (response ρ) 2 ν) (ρ : P2 d) :
    ¬ ContinuousInverseAt (fun μ => (h μ).toLp (response μ)) ρ := by
  intro hcont
  set S := fun μ : P2 d => (h μ).toLp (response μ)
  let e0 : Weights d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  set M0 := moment ρ
  have hM0 : 0 ≤ M0 := moment_nonneg ρ
  set ε := (Real.sqrt (M0 + 1) - Real.sqrt M0) / 2
  have hε : 0 < ε := by
    have hlt : Real.sqrt M0 < Real.sqrt (M0 + 1) := Real.sqrt_lt_sqrt hM0 (by linarith)
    simp only [ε]; linarith
  obtain ⟨δ, hδ, hδ_spec⟩ := hcont ε hε
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, 0 < n ∧ (2 : ℝ) / (n : ℝ) ^ 2 < δ ∧
      Real.sqrt (M0 + 1) - ε < Real.sqrt ((1 - 1 / (n : ℝ) ^ 2) * M0 + 1) := by
    have hsq_top : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hlim1 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq_top
    have hlim2 : Tendsto (fun n : ℕ => Real.sqrt ((1 - 1 / (n : ℝ) ^ 2) * M0 + 1)) atTop
        (𝓝 (Real.sqrt (M0 + 1))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq_top
      have h2 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ) ^ 2) * M0 + 1) atTop (𝓝 (M0 + 1)) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const M0).add
          (tendsto_const_nhds (x := (1 : ℝ)))
      exact Real.continuous_sqrt.continuousAt.tendsto.comp h2
    have hev1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / (n : ℝ) ^ 2 < δ :=
      hlim1.eventually (gt_mem_nhds hδ)
    have hev2 : ∀ᶠ n : ℕ in atTop, Real.sqrt (M0 + 1) - ε <
        Real.sqrt ((1 - 1 / (n : ℝ) ^ 2) * M0 + 1) :=
      hlim2.eventually (lt_mem_nhds (by linarith))
    obtain ⟨n, hn0, h1, h2⟩ := ((eventually_gt_atTop 0).and (hev1.and hev2)).exists
    exact ⟨n, hn0, h1, h2⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set t : ℝ := 1 / (n : ℝ) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  let w : Weights d := (n : ℝ) • e0
  have hw : ‖w‖ = (n : ℝ) := by simp [w, norm_smul, he0]
  let τ : P2 d := mixP2 t ht0 ht1 ρ (diracP2 w)
  have hS_bound : ‖S τ - S ρ‖ < δ := by
    have h2t0 : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht0
    have hle : ‖S τ - S ρ‖ ≤ ‖Lp.const 2 ν (2 * t)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (S τ) (S ρ), (h τ).coeFn_toLp, (h ρ).coeFn_toLp,
        Lp.coeFn_const 2 ν (2 * t)] with x hsub h1 h2 hc
      simp only [Pi.sub_apply] at hsub
      simp only [Function.const_apply] at hc
      rw [hsub, h1, h2, hc]
      have hi1 : Integrable (fun u : Weights d => sigmoid (⟪u, x.2⟫ - x.1)) ρ.val :=
        (integrable_const (1 : ℝ)).mono'
          (sc.comp (by fun_prop : Continuous fun u : Weights d => ⟪u, x.2⟫ - x.1)).aestronglyMeasurable
          (ae_of_all _ fun _ => sb _)
      have hi2 : Integrable (fun u : Weights d => sigmoid (⟪u, x.2⟫ - x.1)) (diracP2 w).val :=
        integrable_dirac (by simp)
      have hresp : response τ x - response ρ x =
          t * (response (diracP2 w) x - response ρ x) := by
        unfold response
        rw [integral_mixP2 ht0 ht1 hi1 hi2]
        ring
      rw [hresp, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0,
        Real.norm_eq_abs, abs_of_nonneg h2t0]
      have hb1 : ‖response (diracP2 w) x‖ ≤ 1 := rbMeas (diracP2 w).val x
      have hb2 : ‖response ρ x‖ ≤ 1 := rbMeas ρ.val x
      have hsub_le : |response (diracP2 w) x - response ρ x| ≤ 2 := by
        have := norm_sub_le (response (diracP2 w) x) (response ρ x)
        rw [Real.norm_eq_abs] at this
        linarith
      nlinarith
    have hconst : ‖Lp.const 2 ν (2 * t)‖ = 2 * t := by
      simp [Lp.norm_const 2 ν (2 * t) (by norm_num), Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hconst] at hle
    have : 2 * t = 2 / (n : ℝ) ^ 2 := by simp [t]; ring
    linarith
  have hW2_lt : W2 τ ρ < ε := hδ_spec τ hS_bound
  have hmom_τ : moment τ = (1 - t) * M0 + 1 := by
    rw [moment_mixP2, moment_diracP2, hw]
    have : t * (n : ℝ) ^ 2 = 1 := by simp only [t]; field_simp [hn_pos.ne']
    simp only [M0]; linarith
  have hW2_ge : ε ≤ W2 τ ρ := by
    have h1 := abs_W2_diracZero_sub_le τ ρ
    rw [W2_diracZero, W2_diracZero, hmom_τ] at h1
    have h2 : Real.sqrt ((1 - t) * M0 + 1) - Real.sqrt M0 ≤ W2 τ ρ :=
      (le_abs_self _).trans h1
    have h3 : ε < Real.sqrt ((1 - t) * M0 + 1) - Real.sqrt M0 := by
      have : Real.sqrt (M0 + 1) - ε = Real.sqrt M0 + ε := by simp only [ε]; ring
      linarith
    linarith
  linarith

end SigmoidAndAugmented

section PartitionCoupling

variable {d : ℕ}

local instance probOfP2''' (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

private lemma measure_withDensity_ofReal_univ (μ : Measure (Weights d)) [IsProbabilityMeasure μ]
    {f : Weights d → ℝ} (hf0 : ∀ w, 0 ≤ f w) (hf_int : Integrable f μ) :
    μ.withDensity (fun w => ENNReal.ofReal (f w)) Set.univ = ENNReal.ofReal (∫ w, f w ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf0)]

private lemma W2_sq_le_partition_coupling
    {R r : ℝ} (hr : 0 < r) (centers : Finset (Weights d))
    (hcenters_sub : ∀ z ∈ centers, z ∈ Metric.closedBall (0 : Weights d) R)
    (φ : Weights d → Weights d → ℝ) (φ0 : Weights d → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z)) (hφ0_cont : Continuous φ0)
    (hφ_nonneg : ∀ z w, 0 ≤ φ z w) (hφ0_nonneg : ∀ w, 0 ≤ φ0 w)
    (hφ_le1 : ∀ z ∈ centers, ∀ w, φ z w ≤ 1) (hφ0_le1 : ∀ w, φ0 w ≤ 1)
    (hsum_one : ∀ w, φ0 w + ∑ z ∈ centers, φ z w = 1)
    (hφ_supp : ∀ z w, w ∉ Metric.ball z r → φ z w = 0)
    (ρ τ : P2 d) :
    W2 ρ τ ^ 2 ≤
      4 * r ^ 2 +
      2 * (∫ w, φ0 w * ‖w‖ ^ 2 ∂ρ.val +
        (R + r) ^ 2 * ∑ z ∈ centers,
          (∫ w, φ z w ∂ρ.val - min (∫ w, φ z w ∂ρ.val) (∫ w, φ z w ∂τ.val))) +
      2 * (∫ w, φ0 w * ‖w‖ ^ 2 ∂τ.val +
        (R + r) ^ 2 * ∑ z ∈ centers,
          (∫ w, φ z w ∂τ.val - min (∫ w, φ z w ∂ρ.val) (∫ w, φ z w ∂τ.val))) := by
  let ρi : Weights d → Measure (Weights d) := fun z =>
    ρ.val.withDensity (fun w => ENNReal.ofReal (φ z w))
  let τi : Weights d → Measure (Weights d) := fun z =>
    τ.val.withDensity (fun w => ENNReal.ofReal (φ z w))
  let ρ0 : Measure (Weights d) := ρ.val.withDensity (fun w => ENNReal.ofReal (φ0 w))
  let τ0 : Measure (Weights d) := τ.val.withDensity (fun w => ENNReal.ofReal (φ0 w))
  let p : Weights d → ℝ := fun z => ∫ w, φ z w ∂ρ.val
  let q : Weights d → ℝ := fun z => ∫ w, φ z w ∂τ.val
  let c : Weights d → ℝ := fun z => min (p z) (q z)
  have hφ_int_ρ : ∀ z ∈ centers, Integrable (φ z) ρ.val := fun z hz =>
    (integrable_const (1 : ℝ)).mono' (hφ_cont z).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg z w)]; exact hφ_le1 z hz w)
  have hφ_int_τ : ∀ z ∈ centers, Integrable (φ z) τ.val := fun z hz =>
    (integrable_const (1 : ℝ)).mono' (hφ_cont z).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg z w)]; exact hφ_le1 z hz w)
  have hφ0_int_ρ : Integrable φ0 ρ.val :=
    (integrable_const (1 : ℝ)).mono' hφ0_cont.aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0_nonneg w)]; exact hφ0_le1 w)
  have hφ0_int_τ : Integrable φ0 τ.val :=
    (integrable_const (1 : ℝ)).mono' hφ0_cont.aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0_nonneg w)]; exact hφ0_le1 w)
  have hρi_univ : ∀ z ∈ centers, (ρi z) Set.univ = ENNReal.ofReal (p z) := fun z hz =>
    measure_withDensity_ofReal_univ ρ.val (hφ_nonneg z) (hφ_int_ρ z hz)
  have hτi_univ : ∀ z ∈ centers, (τi z) Set.univ = ENNReal.ofReal (q z) := fun z hz =>
    measure_withDensity_ofReal_univ τ.val (hφ_nonneg z) (hφ_int_τ z hz)
  have hρ0_univ : ρ0 Set.univ = ENNReal.ofReal (∫ w, φ0 w ∂ρ.val) :=
    measure_withDensity_ofReal_univ ρ.val hφ0_nonneg hφ0_int_ρ
  have hτ0_univ : τ0 Set.univ = ENNReal.ofReal (∫ w, φ0 w ∂τ.val) :=
    measure_withDensity_ofReal_univ τ.val hφ0_nonneg hφ0_int_τ
  have hp0 : ∀ z, 0 ≤ p z := fun z => integral_nonneg (hφ_nonneg z)
  have hq0 : ∀ z, 0 ≤ q z := fun z => integral_nonneg (hφ_nonneg z)
  have hc0 : ∀ z, 0 ≤ c z := fun z => le_min (hp0 z) (hq0 z)
  have hρi_fin : ∀ z ∈ centers, IsFiniteMeasure (ρi z) := fun z hz =>
    ⟨by rw [hρi_univ z hz]; exact ENNReal.ofReal_lt_top⟩
  have hτi_fin : ∀ z ∈ centers, IsFiniteMeasure (τi z) := fun z hz =>
    ⟨by rw [hτi_univ z hz]; exact ENNReal.ofReal_lt_top⟩
  have hdecomp_ρ : ρ0 + ∑ z ∈ centers, ρi z = ρ.val := by
    ext s hs
    simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, ρ0, ρi,
      withDensity_apply _ hs]
    rw [← lintegral_finsetSum centers (fun z _ => (hφ_cont z).measurable.ennreal_ofReal),
      ← lintegral_add_left hφ0_cont.measurable.ennreal_ofReal]
    have h1 : ∀ w, ENNReal.ofReal (φ0 w) + ∑ z ∈ centers, ENNReal.ofReal (φ z w) = 1 := fun w => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hφ_nonneg z w),
        ← ENNReal.ofReal_add (hφ0_nonneg w) (Finset.sum_nonneg fun z _ => hφ_nonneg z w),
        hsum_one w]
      simp
    simp [h1]
  have hdecomp_τ : τ0 + ∑ z ∈ centers, τi z = τ.val := by
    ext s hs
    simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, τ0, τi,
      withDensity_apply _ hs]
    rw [← lintegral_finsetSum centers (fun z _ => (hφ_cont z).measurable.ennreal_ofReal),
      ← lintegral_add_left hφ0_cont.measurable.ennreal_ofReal]
    have h1 : ∀ w, ENNReal.ofReal (φ0 w) + ∑ z ∈ centers, ENNReal.ofReal (φ z w) = 1 := fun w => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hφ_nonneg z w),
        ← ENNReal.ofReal_add (hφ0_nonneg w) (Finset.sum_nonneg fun z _ => hφ_nonneg z w),
        hsum_one w]
      simp
    simp [h1]
  let γi : Weights d → Measure (Weights d × Weights d) := fun z =>
    if 0 < c z then ENNReal.ofReal (c z / (p z * q z)) • ((ρi z).prod (τi z)) else 0
  let αp : Weights d → ℝ := fun z => if 0 < c z then 1 - c z / p z else 1
  let αq : Weights d → ℝ := fun z => if 0 < c z then 1 - c z / q z else 1
  have hαp0 : ∀ z, 0 ≤ αp z := fun z => by
    simp only [αp]; split_ifs with hcz
    · have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
      rw [sub_nonneg, div_le_one hpz]; exact min_le_left _ _
    · exact zero_le_one
  have hαq0 : ∀ z, 0 ≤ αq z := fun z => by
    simp only [αq]; split_ifs with hcz
    · have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
      rw [sub_nonneg, div_le_one hqz]; exact min_le_right _ _
    · exact zero_le_one
  let ρrem : Measure (Weights d) := ρ0 + ∑ z ∈ centers, ENNReal.ofReal (αp z) • ρi z
  let τrem : Measure (Weights d) := τ0 + ∑ z ∈ centers, ENNReal.ofReal (αq z) • τi z
  have htot_ρ : (∫ w, φ0 w ∂ρ.val) + ∑ z ∈ centers, p z = 1 := by
    rw [← integral_finsetSum centers hφ_int_ρ,
      ← integral_add hφ0_int_ρ (integrable_finsetSum centers hφ_int_ρ)]
    simp [hsum_one]
  have htot_τ : (∫ w, φ0 w ∂τ.val) + ∑ z ∈ centers, q z = 1 := by
    rw [← integral_finsetSum centers hφ_int_τ,
      ← integral_add hφ0_int_τ (integrable_finsetSum centers hφ_int_τ)]
    simp [hsum_one]
  have hρrem_univ : ρrem Set.univ = ENNReal.ofReal (1 - ∑ z ∈ centers, c z) := by
    simp only [ρrem, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul, hρ0_univ]
    have hterm : ∀ z ∈ centers, ENNReal.ofReal (αp z) * (ρi z) Set.univ =
        ENNReal.ofReal (p z - c z) := fun z hz => by
      rw [hρi_univ z hz, ← ENNReal.ofReal_mul (hαp0 z)]
      congr 1
      simp only [αp]; split_ifs with hcz
      · have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
        field_simp [hpz.ne']
      · have hcz0 : c z = 0 := le_antisymm (not_lt.mp hcz) (hc0 z)
        simp [hcz0]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => sub_nonneg.mpr (min_le_left _ _)),
      ← ENNReal.ofReal_add (integral_nonneg hφ0_nonneg)
        (Finset.sum_nonneg fun z _ => sub_nonneg.mpr (min_le_left _ _))]
    congr 1
    rw [Finset.sum_sub_distrib]
    linarith
  have hτrem_univ : τrem Set.univ = ENNReal.ofReal (1 - ∑ z ∈ centers, c z) := by
    simp only [τrem, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.smul_apply, smul_eq_mul, hτ0_univ]
    have hterm : ∀ z ∈ centers, ENNReal.ofReal (αq z) * (τi z) Set.univ =
        ENNReal.ofReal (q z - c z) := fun z hz => by
      rw [hτi_univ z hz, ← ENNReal.ofReal_mul (hαq0 z)]
      congr 1
      simp only [αq]; split_ifs with hcz
      · have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
        field_simp [hqz.ne']
      · have hcz0 : c z = 0 := le_antisymm (not_lt.mp hcz) (hc0 z)
        simp [hcz0]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => sub_nonneg.mpr (min_le_right _ _)),
      ← ENNReal.ofReal_add (integral_nonneg hφ0_nonneg)
        (Finset.sum_nonneg fun z _ => sub_nonneg.mpr (min_le_right _ _))]
    congr 1
    rw [Finset.sum_sub_distrib]
    linarith
  set M := 1 - ∑ z ∈ centers, c z
  have hM0 : 0 ≤ M := by
    have hcle : ∑ z ∈ centers, c z ≤ ∑ z ∈ centers, p z :=
      Finset.sum_le_sum fun z _ => min_le_left _ _
    have h0nn : 0 ≤ ∫ w, φ0 w ∂ρ.val := integral_nonneg hφ0_nonneg
    linarith
  have hρrem_fin : IsFiniteMeasure ρrem := ⟨by rw [hρrem_univ]; exact ENNReal.ofReal_lt_top⟩
  have hτrem_fin : IsFiniteMeasure τrem := ⟨by rw [hτrem_univ]; exact ENNReal.ofReal_lt_top⟩
  let γrem : Measure (Weights d × Weights d) :=
    if 0 < M then ENNReal.ofReal M⁻¹ • (ρrem.prod τrem) else 0
  let γ : Measure (Weights d × Weights d) := γrem + ∑ z ∈ centers, γi z
  have hγi_fst : ∀ z ∈ centers, (γi z).map Prod.fst =
      (if 0 < c z then ENNReal.ofReal (c z / p z) • ρi z else 0) := by
    intro z hz
    let : IsFiniteMeasure (ρi z) := hρi_fin z hz
    let : IsFiniteMeasure (τi z) := hτi_fin z hz
    simp only [γi]; split_ifs with hcz
    · rw [Measure.map_smul, Measure.map_fst_prod, hτi_univ z hz, smul_smul,
        ← ENNReal.ofReal_mul (by
          have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
          have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
          positivity)]
      have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
      congr 2; field_simp [hqz.ne']
    · simp
  have hγi_snd : ∀ z ∈ centers, (γi z).map Prod.snd =
      (if 0 < c z then ENNReal.ofReal (c z / q z) • τi z else 0) := by
    intro z hz
    let : IsFiniteMeasure (ρi z) := hρi_fin z hz
    let : IsFiniteMeasure (τi z) := hτi_fin z hz
    simp only [γi]; split_ifs with hcz
    · rw [Measure.map_smul, Measure.map_snd_prod, hρi_univ z hz, smul_smul,
        ← ENNReal.ofReal_mul (by
          have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
          have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
          positivity)]
      have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
      congr 2; field_simp [hpz.ne']
    · simp
  have hγrem_fst : γrem.map Prod.fst = ρrem := by
    simp only [γrem]; split_ifs with hMp
    · rw [Measure.map_smul, Measure.map_fst_prod, hτrem_univ, smul_smul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hMp.le), inv_mul_cancel₀ hMp.ne',
        ENNReal.ofReal_one, one_smul]
    · have hMzero : M = 0 := le_antisymm (not_lt.mp hMp) hM0
      have : ρrem = 0 := Measure.measure_univ_eq_zero.mp (by rw [hρrem_univ, hMzero, ENNReal.ofReal_zero])
      simp [this]
  have hγrem_snd : γrem.map Prod.snd = τrem := by
    simp only [γrem]; split_ifs with hMp
    · rw [Measure.map_smul, Measure.map_snd_prod, hρrem_univ, smul_smul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hMp.le), inv_mul_cancel₀ hMp.ne',
        ENNReal.ofReal_one, one_smul]
    · have hMzero : M = 0 := le_antisymm (not_lt.mp hMp) hM0
      have : τrem = 0 := Measure.measure_univ_eq_zero.mp (by rw [hτrem_univ, hMzero, ENNReal.ofReal_zero])
      simp [this]
  have hγ_fst : γ.map Prod.fst = ρ.val := by
    rw [Measure.map_add _ _ measurable_fst, hγrem_fst, measure_map_finsetSum centers Prod.fst measurable_fst γi,
      Finset.sum_congr rfl hγi_fst]
    simp only [ρrem, add_assoc]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ z ∈ centers,
        ENNReal.ofReal (αp z) • ρi z + (if 0 < c z then ENNReal.ofReal (c z / p z) • ρi z else 0) =
        ρi z := fun z _ => by
      simp only [αp]; split_ifs with hcz
      · have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
        rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one hpz).mpr (min_le_left _ _)))
          (div_nonneg hcz.le hpz.le), sub_add_cancel, ENNReal.ofReal_one, one_smul]
      · rw [ENNReal.ofReal_one, one_smul, add_zero]
    rw [Finset.sum_congr rfl hterm, hdecomp_ρ]
  have hγ_snd : γ.map Prod.snd = τ.val := by
    rw [Measure.map_add _ _ measurable_snd, hγrem_snd, measure_map_finsetSum centers Prod.snd measurable_snd γi,
      Finset.sum_congr rfl hγi_snd]
    simp only [τrem, add_assoc]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ z ∈ centers,
        ENNReal.ofReal (αq z) • τi z + (if 0 < c z then ENNReal.ofReal (c z / q z) • τi z else 0) =
        τi z := fun z _ => by
      simp only [αq]; split_ifs with hcz
      · have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
        rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one hqz).mpr (min_le_right _ _)))
          (div_nonneg hcz.le hqz.le), sub_add_cancel, ENNReal.ofReal_one, one_smul]
      · rw [ENNReal.ofReal_one, one_smul, add_zero]
    rw [Finset.sum_congr rfl hterm, hdecomp_τ]
  have hγ_prob : IsProbabilityMeasure γ := ⟨by
    have h1 := congrArg (fun m : Measure (Weights d) => m Set.univ) hγ_fst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h1
    simpa using h1⟩
  have hγ : IsCoupling γ ρ τ := ⟨hγ_prob, hγ_fst, hγ_snd⟩
  have hsq_int : Integrable (fun x : Weights d × Weights d => ‖x.1 - x.2‖ ^ 2) γ :=
    integrable_sq_dist_of_isCoupling hγ
  have hsq_rem : Integrable (fun x : Weights d × Weights d => ‖x.1 - x.2‖ ^ 2) γrem :=
    hsq_int.mono_measure (Measure.le_add_right le_rfl)
  have hsq_sum : Integrable (fun x : Weights d × Weights d => ‖x.1 - x.2‖ ^ 2) (∑ z ∈ centers, γi z) :=
    hsq_int.mono_measure (Measure.le_add_left le_rfl)
  have hsq_i : ∀ z ∈ centers, Integrable (fun x : Weights d × Weights d => ‖x.1 - x.2‖ ^ 2) (γi z) :=
    fun z hz => hsq_sum.mono_measure (Finset.single_le_sum (f := γi) (fun _ _ => Measure.zero_le _) hz)
  have hW2_sq : W2 ρ τ ^ 2 ≤ ∫ x, ‖x.1 - x.2‖ ^ 2 ∂γ := by
    have h1 := W2_le_of_coupling hγ
    calc W2 ρ τ ^ 2 ≤ (Real.sqrt (∫ x, ‖x.1 - x.2‖ ^ 2 ∂γ)) ^ 2 :=
          pow_le_pow_left₀ (W2_nonneg _ _) h1 2
      _ = ∫ x, ‖x.1 - x.2‖ ^ 2 ∂γ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hsum_i_le : ∑ z ∈ centers, ∫ x, ‖x.1 - x.2‖ ^ 2 ∂(γi z) ≤ 4 * r ^ 2 := by
    have hterm : ∀ z ∈ centers, ∫ x, ‖x.1 - x.2‖ ^ 2 ∂(γi z) ≤ 4 * r ^ 2 * c z := by
      intro z hz
      let : IsFiniteMeasure (ρi z) := hρi_fin z hz
      let : IsFiniteMeasure (τi z) := hτi_fin z hz
      simp only [γi]; split_ifs with hcz
      · have hρi_ball : (ρi z) (Metric.ball z r)ᶜ = 0 := by
          rw [withDensity_apply _ Metric.isOpen_ball.measurableSet.compl]
          refine setLIntegral_eq_zero Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
          simp [hφ_supp z w hw]
        have hτi_ball : (τi z) (Metric.ball z r)ᶜ = 0 := by
          rw [withDensity_apply _ Metric.isOpen_ball.measurableSet.compl]
          refine setLIntegral_eq_zero Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
          simp [hφ_supp z w hw]
        have hae_ball : ∀ᵐ x ∂((ρi z).prod (τi z)), x.1 ∈ Metric.ball z r ∧ x.2 ∈ Metric.ball z r := by
          have h1 : ((ρi z).prod (τi z)) ((Metric.ball z r)ᶜ ×ˢ Set.univ) = 0 := by
            rw [Measure.prod_prod, hρi_ball, zero_mul]
          have h2 : ((ρi z).prod (τi z)) (Set.univ ×ˢ (Metric.ball z r)ᶜ) = 0 := by
            rw [Measure.prod_prod, hτi_ball, mul_zero]
          have h3 : ((ρi z).prod (τi z))
              ((Metric.ball z r)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Metric.ball z r)ᶜ) = 0 :=
            le_antisymm ((measure_union_le _ _).trans (by rw [h1, h2, add_zero])) zero_le
          rw [ae_iff]
          refine measure_mono_null (fun x hx => ?_) h3
          simp only [Set.mem_ofPred_eq, not_and_or] at hx
          rcases hx with h | h
          · exact Or.inl ⟨h, trivial⟩
          · exact Or.inr ⟨trivial, h⟩
        set lam : ℝ≥0∞ := ENNReal.ofReal (c z / (p z * q z))
        set νz : Measure (Weights d × Weights d) := lam • ((ρi z).prod (τi z))
        have hγi_univ : νz Set.univ = ENNReal.ofReal (c z) := by
          simp only [νz, lam, Measure.smul_apply, smul_eq_mul]
          rw [← Set.univ_prod_univ, Measure.prod_prod, hρi_univ z hz, hτi_univ z hz]
          have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
          have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
          rw [← ENNReal.ofReal_mul (hp0 z), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hpz.ne', hqz.ne']
        have hfin_gi : IsFiniteMeasure νz := ⟨by rw [hγi_univ]; exact ENNReal.ofReal_lt_top⟩
        have hsq_z : Integrable (fun x : Weights d × Weights d => ‖x.1 - x.2‖ ^ 2) νz := by
          simpa [γi, hcz, νz, lam] using hsq_i z hz
        have hle_const : ∫ x, ‖x.1 - x.2‖ ^ 2 ∂νz ≤ ∫ _, (4 * r ^ 2 : ℝ) ∂νz := by
          refine integral_mono_ae hsq_z (integrable_const _) ?_
          have hae2 := Measure.ae_smul_measure hae_ball lam
          filter_upwards [hae2] with x ⟨hx1, hx2⟩
          rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
          have htri : ‖x.1 - x.2‖ ≤ 2 * r := by
            calc ‖x.1 - x.2‖ = ‖(x.1 - z) - (x.2 - z)‖ := by abel_nf
              _ ≤ ‖x.1 - z‖ + ‖x.2 - z‖ := norm_sub_le _ _
              _ ≤ r + r := add_le_add hx1.le hx2.le
              _ = 2 * r := by ring
          calc ‖x.1 - x.2‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            _ = 4 * r ^ 2 := by ring
        rw [integral_const, measureReal_def, hγi_univ, ENNReal.toReal_ofReal hcz.le, smul_eq_mul] at hle_const
        linarith
      · simp [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * r ^ 2) (hc0 z)]
    calc ∑ z ∈ centers, ∫ x, ‖x.1 - x.2‖ ^ 2 ∂(γi z)
        ≤ ∑ z ∈ centers, 4 * r ^ 2 * c z := Finset.sum_le_sum hterm
      _ = 4 * r ^ 2 * ∑ z ∈ centers, c z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * r ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * r ^ 2 := mul_one _
  have hrem_le : ∫ x, ‖x.1 - x.2‖ ^ 2 ∂γrem ≤
      2 * ∫ w, ‖w‖ ^ 2 ∂ρrem + 2 * ∫ w, ‖w‖ ^ 2 ∂τrem := by
    have hsmul_le : ∀ (a : ℝ≥0∞) (μ : Measure (Weights d)), a ≤ 1 → a • μ ≤ μ := fun a μ ha =>
      Measure.le_iff'.mpr fun s => by
        rw [Measure.smul_apply, smul_eq_mul]
        calc a * μ s ≤ 1 * μ s := by gcongr
          _ = μ s := one_mul _
    have hρrem_le : ρrem ≤ ρ.val := by
      rw [← hdecomp_ρ]
      refine add_le_add le_rfl (Finset.sum_le_sum fun z _ => hsmul_le _ _ ?_)
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [αp]; split_ifs with hcz
      · have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
        linarith [div_nonneg hcz.le hpz.le]
      · exact le_rfl
    have hτrem_le : τrem ≤ τ.val := by
      rw [← hdecomp_τ]
      refine add_le_add le_rfl (Finset.sum_le_sum fun z _ => hsmul_le _ _ ?_)
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [αq]; split_ifs with hcz
      · have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
        linarith [div_nonneg hcz.le hqz.le]
      · exact le_rfl
    have h1 : Integrable (fun x : Weights d × Weights d => ‖x.1‖ ^ 2) γrem :=
      integrable_comp_mp ⟨measurable_fst, hγrem_fst⟩ ((integrable_sq_norm ρ).mono_measure hρrem_le)
    have h2 : Integrable (fun x : Weights d × Weights d => ‖x.2‖ ^ 2) γrem :=
      integrable_comp_mp ⟨measurable_snd, hγrem_snd⟩ ((integrable_sq_norm τ).mono_measure hτrem_le)
    have hle := integral_mono hsq_rem ((h1.const_mul 2).add (h2.const_mul 2)) fun x => by
      simp only [Pi.add_apply]
      have htri : ‖x.1 - x.2‖ ≤ ‖x.1‖ + ‖x.2‖ := norm_sub_le x.1 x.2
      have hsq : ‖x.1 - x.2‖ ^ 2 ≤ (‖x.1‖ + ‖x.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖x.1‖ - ‖x.2‖)]
    simp only [Pi.add_apply] at hle
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul] at hle
    have hI1 : ∫ x, ‖x.1‖ ^ 2 ∂γrem = ∫ w, ‖w‖ ^ 2 ∂ρrem := by
      rw [← hγrem_fst,
        integral_map measurable_fst.aemeasurable
          (by fun_prop : Continuous fun w : Weights d => ‖w‖ ^ 2).aestronglyMeasurable]
    have hI2 : ∫ x, ‖x.2‖ ^ 2 ∂γrem = ∫ w, ‖w‖ ^ 2 ∂τrem := by
      rw [← hγrem_snd,
        integral_map measurable_snd.aemeasurable
          (by fun_prop : Continuous fun w : Weights d => ‖w‖ ^ 2).aestronglyMeasurable]
    rw [hI1, hI2] at hle
    exact hle
  have hrem_sq_aux : ∀ (μ : P2 d) (μi : Weights d → Measure (Weights d)) (μ0 : Measure (Weights d))
      (pv αv : Weights d → ℝ),
      (∀ z, μi z = μ.val.withDensity (fun w => ENNReal.ofReal (φ z w))) →
      (μ0 = μ.val.withDensity (fun w => ENNReal.ofReal (φ0 w))) →
      (μ0 + ∑ z ∈ centers, μi z = μ.val) →
      (∀ z ∈ centers, Integrable (φ z) μ.val) →
      (∀ z, pv z = ∫ w, φ z w ∂μ.val) →
      (∀ z, 0 ≤ αv z) →
      (∀ z ∈ centers, αv z * pv z = pv z - c z) →
      ∫ w, ‖w‖ ^ 2 ∂(μ0 + ∑ z ∈ centers, ENNReal.ofReal (αv z) • μi z) ≤
        ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val + (R + r) ^ 2 * ∑ z ∈ centers, (pv z - c z) := by
    intro μ μi μ0 pv αv hμi hμ0 hdec hφint hpv hα0 hαmul
    have hi0 : Integrable (fun w : Weights d => ‖w‖ ^ 2) μ0 :=
      (integrable_sq_norm μ).mono_measure (by rw [← hdec]; exact Measure.le_add_right le_rfl)
    have hisum : ∀ z ∈ centers, Integrable (fun w : Weights d => ‖w‖ ^ 2) (ENNReal.ofReal (αv z) • μi z) :=
      fun z hz => ((integrable_sq_norm μ).mono_measure (by
        rw [← hdec]
        exact (Finset.single_le_sum (f := μi) (fun _ _ => Measure.zero_le _) hz).trans
          (Measure.le_add_left le_rfl))).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi0 (integrable_finsetSum_measure.mpr hisum),
      integral_finsetSum_measure hisum]
    have h0_eq : ∫ w, ‖w‖ ^ 2 ∂μ0 = ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val := by
      rw [hμ0, integral_withDensity_eq_integral_toReal_smul hφ0_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext w
      rw [ENNReal.toReal_ofReal (hφ0_nonneg w), smul_eq_mul]
    rw [h0_eq]
    refine add_le_add le_rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hα0 z), smul_eq_mul, hμi z,
      integral_withDensity_eq_integral_toReal_smul (hφ_cont z).measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hterm_eq : ∫ w, (ENNReal.ofReal (φ z w)).toReal • ‖w‖ ^ 2 ∂μ.val =
        ∫ w, φ z w * ‖w‖ ^ 2 ∂μ.val := by
      congr 1; ext w; rw [ENNReal.toReal_ofReal (hφ_nonneg z w), smul_eq_mul]
    rw [hterm_eq]
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcenters_sub z hz
    have hle_R : ∫ w, φ z w * ‖w‖ ^ 2 ∂μ.val ≤ (R + r) ^ 2 * pv z := by
      rw [hpv z, ← integral_const_mul]
      refine integral_mono
        ((integrable_sq_norm μ).mono' ((hφ_cont z).mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg z w) (sq_nonneg _))]
            simpa using mul_le_mul_of_nonneg_right (hφ_le1 z hz w) (sq_nonneg ‖w‖)))
        ((hφint z hz).const_mul _) fun w => ?_
      by_cases hw : w ∈ Metric.ball z r
      · rw [Metric.mem_ball, dist_eq_norm] at hw
        have hwR : ‖w‖ ≤ R + r := by
          calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ r + R := add_le_add hw.le hzR
            _ = R + r := add_comm _ _
        have hsq : ‖w‖ ^ 2 ≤ (R + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwR 2
        nlinarith [hφ_nonneg z w]
      · rw [hφ_supp z w hw]; simp
    calc αv z * ∫ w, φ z w * ‖w‖ ^ 2 ∂μ.val
        ≤ αv z * ((R + r) ^ 2 * pv z) := mul_le_mul_of_nonneg_left hle_R (hα0 z)
      _ = (R + r) ^ 2 * (αv z * pv z) := by ring
      _ = (R + r) ^ 2 * (pv z - c z) := by rw [hαmul z hz]
  have hρrem_sq : ∫ w, ‖w‖ ^ 2 ∂ρrem ≤
      ∫ w, φ0 w * ‖w‖ ^ 2 ∂ρ.val + (R + r) ^ 2 * ∑ z ∈ centers, (p z - c z) :=
    hrem_sq_aux ρ ρi ρ0 p αp (fun _ => rfl) rfl hdecomp_ρ hφ_int_ρ (fun _ => rfl) hαp0 fun z _ => by
      simp only [αp]; split_ifs with hcz
      · have hpz : 0 < p z := lt_of_lt_of_le hcz (min_le_left _ _)
        field_simp [hpz.ne']
      · have hcz0 : c z = 0 := le_antisymm (not_lt.mp hcz) (hc0 z)
        simp [hcz0]
  have hτrem_sq : ∫ w, ‖w‖ ^ 2 ∂τrem ≤
      ∫ w, φ0 w * ‖w‖ ^ 2 ∂τ.val + (R + r) ^ 2 * ∑ z ∈ centers, (q z - c z) :=
    hrem_sq_aux τ τi τ0 q αq (fun _ => rfl) rfl hdecomp_τ hφ_int_τ (fun _ => rfl) hαq0 fun z _ => by
      simp only [αq]; split_ifs with hcz
      · have hqz : 0 < q z := lt_of_lt_of_le hcz (min_le_right _ _)
        field_simp [hqz.ne']
      · have hcz0 : c z = 0 := le_antisymm (not_lt.mp hcz) (hc0 z)
        simp [hcz0]
  calc W2 ρ τ ^ 2 ≤ ∫ x, ‖x.1 - x.2‖ ^ 2 ∂γ := hW2_sq
    _ = ∫ x, ‖x.1 - x.2‖ ^ 2 ∂γrem + ∑ z ∈ centers, ∫ x, ‖x.1 - x.2‖ ^ 2 ∂(γi z) := by
        rw [integral_add_measure hsq_rem hsq_sum, integral_finsetSum_measure hsq_i]
    _ ≤ (2 * ∫ w, ‖w‖ ^ 2 ∂ρrem + 2 * ∫ w, ‖w‖ ^ 2 ∂τrem) + 4 * r ^ 2 :=
        add_le_add hrem_le hsum_i_le
    _ ≤ _ := by linarith

private lemma tendsto_W2_zero_of_weak_and_moment
    {ρs τs : ℕ → P2 d} {μ : P2 d}
    (hρw : Tendsto (fun n => toPM (ρs n)) atTop (𝓝 (toPM μ)))
    (hτw : Tendsto (fun n => toPM (τs n)) atTop (𝓝 (toPM μ)))
    (hρm : Tendsto (fun n => moment (ρs n)) atTop (𝓝 (moment μ)))
    (hτm : Tendsto (fun n => moment (τs n)) atTop (𝓝 (moment μ))) :
    Tendsto (fun n => W2 (ρs n) (τs n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set r : ℝ := ε / 4
  have hr : 0 < r := by positivity
  set η : ℝ := ε ^ 2 / 16
  have hη : 0 < η := by positivity
  have htail_lim : Tendsto (fun k : ℕ => ∫ w, (Metric.closedBall (0 : Weights d) (k : ℝ))ᶜ.indicator
      (fun u => ‖u‖ ^ 2) w ∂μ.val) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Weights d, (0 : ℝ) ∂μ.val := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖u‖ ^ 2) ?_ (integrable_sq_norm μ)
      ?_ (ae_of_all _ fun w => ?_)
    · intro k
      exact ((by fun_prop : Continuous fun u : Weights d => ‖u‖ ^ 2).aestronglyMeasurable).indicator
        Metric.isClosed_closedBall.measurableSet.compl
    · intro k
      refine ae_of_all _ fun w => ?_
      by_cases hw : w ∈ (Metric.closedBall (0 : Weights d) (k : ℝ))ᶜ
      · simp [Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem hw]
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hmem : w ∈ Metric.closedBall (0 : Weights d) (k : ℝ) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact le_trans hN.le (Nat.cast_le.mpr hk)
      simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  obtain ⟨Knat, hKnat⟩ := (Metric.tendsto_atTop.mp htail_lim) (η / 2) (by positivity)
  set R : ℝ := (Knat : ℝ) + 1
  have hμ_tail : ∫ w, (Metric.closedBall (0 : Weights d) R)ᶜ.indicator (fun u => ‖u‖ ^ 2) w ∂μ.val <
      η / 2 := by
    have hK := hKnat Knat le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => sq_nonneg _) w)] at hK
    have hsub : ∫ w, (Metric.closedBall (0 : Weights d) R)ᶜ.indicator (fun u => ‖u‖ ^ 2) w ∂μ.val ≤
        ∫ w, (Metric.closedBall (0 : Weights d) (Knat : ℝ))ᶜ.indicator (fun u => ‖u‖ ^ 2) w ∂μ.val := by
      refine integral_mono
        ((integrable_sq_norm μ).indicator Metric.isClosed_closedBall.measurableSet.compl)
        ((integrable_sq_norm μ).indicator Metric.isClosed_closedBall.measurableSet.compl)
        fun w => ?_
      by_cases hw : w ∈ (Metric.closedBall (0 : Weights d) R)ᶜ
      · have hw' : w ∈ (Metric.closedBall (0 : Weights d) (Knat : ℝ))ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw ⊢
          linarith
        simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
      · rw [Set.indicator_of_notMem hw]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) w
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : Weights d) R) := isCompact_closedBall 0 R
  obtain ⟨centers, hcenters_sub, hcover⟩ := hcomp.elim_nhds_subcover
    (fun z => Metric.ball z r) (fun z _ => Metric.ball_mem_nhds z hr)
  let ψ : Weights d → Weights d → ℝ := fun z w => max 0 (r - ‖w - z‖)
  let ψ0 : Weights d → ℝ := fun w => max 0 (‖w‖ - R)
  let denom : Weights d → ℝ := fun w => ψ0 w + ∑ z ∈ centers, ψ z w
  have hdenom_pos : ∀ w, 0 < denom w := by
    intro w
    by_cases hw : w ∈ Metric.closedBall (0 : Weights d) R
    · obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (hcover hw)
      have hψz : 0 < ψ z w := by
        simp only [ψ, lt_max_iff]
        right
        rw [Metric.mem_ball, dist_eq_norm] at hwz
        linarith
      have hsum_ge : ψ z w ≤ ∑ z' ∈ centers, ψ z' w :=
        Finset.single_le_sum (f := fun z' => ψ z' w) (fun z' _ => le_max_left 0 _) hz
      have hψ0_ge : 0 ≤ ψ0 w := le_max_left 0 _
      linarith
    · have hlt : R < ‖w‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
      have hψ0 : 0 < ψ0 w := by simp [ψ0, hlt]
      have hsum_ge : 0 ≤ ∑ z' ∈ centers, ψ z' w := Finset.sum_nonneg fun z' _ => le_max_left 0 _
      linarith
  have hdenom_cont : Continuous denom := by
    refine Continuous.add (by fun_prop) (continuous_finsetSum centers fun z _ => by fun_prop)
  let φ : Weights d → Weights d → ℝ := fun z w => ψ z w / denom w
  let φ0 : Weights d → ℝ := fun w => ψ0 w / denom w
  have hφ_cont : ∀ z, Continuous (φ z) := fun z =>
    Continuous.div (by fun_prop) hdenom_cont (fun w => (hdenom_pos w).ne')
  have hφ0_cont : Continuous φ0 :=
    Continuous.div (by fun_prop) hdenom_cont (fun w => (hdenom_pos w).ne')
  have hφ_nonneg : ∀ z w, 0 ≤ φ z w := fun z w =>
    div_nonneg (le_max_left 0 _) (hdenom_pos w).le
  have hφ0_nonneg : ∀ w, 0 ≤ φ0 w := fun w =>
    div_nonneg (le_max_left 0 _) (hdenom_pos w).le
  have hφ_le1 : ∀ z ∈ centers, ∀ w, φ z w ≤ 1 := fun z hz w => by
    rw [div_le_one (hdenom_pos w)]
    have h1 : ψ z w ≤ ∑ z' ∈ centers, ψ z' w :=
      Finset.single_le_sum (f := fun z' => ψ z' w) (fun z' _ => le_max_left 0 _) hz
    linarith [le_max_left (0 : ℝ) (‖w‖ - R)]
  have hφ0_le1 : ∀ w, φ0 w ≤ 1 := fun w => by
    rw [div_le_one (hdenom_pos w)]
    have hsum_ge : 0 ≤ ∑ z' ∈ centers, ψ z' w := Finset.sum_nonneg fun z' _ => le_max_left 0 _
    linarith
  have hsum_one : ∀ w, φ0 w + ∑ z ∈ centers, φ z w = 1 := fun w => by
    simp only [φ0, φ]
    rw [← Finset.sum_div, ← add_div, div_self (hdenom_pos w).ne']
  have hφ_supp : ∀ z w, w ∉ Metric.ball z r → φ z w = 0 := fun z w hw => by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw
    simp [φ, ψ, max_eq_left (sub_nonpos.mpr hw)]
  have hφ0_supp : ∀ w, w ∈ Metric.closedBall (0 : Weights d) R → φ0 w = 0 := fun w hw => by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    simp [φ0, ψ0, max_eq_left (sub_nonpos.mpr hw)]
  have hφ_bcf : ∀ z ∈ centers, ∃ f : Weights d →ᵇ ℝ, ∀ w, f w = φ z w := fun z hz =>
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (φ z) (hφ_cont z) 1 (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg z w)]; exact hφ_le1 z hz w), fun _ => rfl⟩
  have hφsq_bcf : ∀ z ∈ centers, ∃ f : Weights d →ᵇ ℝ, ∀ w, f w = φ z w * ‖w‖ ^ 2 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcenters_sub z hz
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w => φ z w * ‖w‖ ^ 2) ((hφ_cont z).mul (by fun_prop)) ((R + r) ^ 2) (fun w => ?_),
      fun _ => rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg z w) (sq_nonneg _))]
    by_cases hw : w ∈ Metric.ball z r
    · rw [Metric.mem_ball, dist_eq_norm] at hw
      have hwR : ‖w‖ ≤ R + r := by
        calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ r + R := add_le_add hw.le hzR
          _ = R + r := add_comm _ _
      calc φ z w * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (hφ_le1 z hz w) (sq_nonneg _)
        _ = ‖w‖ ^ 2 := one_mul _
        _ ≤ (R + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwR 2
    · rw [hφ_supp z w hw, zero_mul]
      positivity
  have hφ_lim_ρ : ∀ z ∈ centers, Tendsto (fun n => ∫ w, φ z w ∂(ρs n).val) atTop
      (𝓝 (∫ w, φ z w ∂μ.val)) := by
    intro z hz
    obtain ⟨f, hf⟩ := hφ_bcf z hz
    simpa [toPM, hf] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρw) f
  have hφ_lim_τ : ∀ z ∈ centers, Tendsto (fun n => ∫ w, φ z w ∂(τs n).val) atTop
      (𝓝 (∫ w, φ z w ∂μ.val)) := by
    intro z hz
    obtain ⟨f, hf⟩ := hφ_bcf z hz
    simpa [toPM, hf] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hτw) f
  have hsplit_φ0 : ∀ (ν : P2 d), ∫ w, φ0 w * ‖w‖ ^ 2 ∂ν.val =
      moment ν - ∑ z ∈ centers, ∫ w, φ z w * ‖w‖ ^ 2 ∂ν.val := by
    intro ν
    have hi : ∀ z ∈ centers, Integrable (fun w => φ z w * ‖w‖ ^ 2) ν.val := fun z hz => by
      refine (integrable_sq_norm ν).mono' ((hφ_cont z).mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg z w) (sq_nonneg _))]
      simpa using mul_le_mul_of_nonneg_right (hφ_le1 z hz w) (sq_nonneg ‖w‖)
    have hsum_int : ∑ z ∈ centers, ∫ w, φ z w * ‖w‖ ^ 2 ∂ν.val =
        ∫ w, (∑ z ∈ centers, φ z w * ‖w‖ ^ 2) ∂ν.val := (integral_finsetSum centers hi).symm
    rw [hsum_int, moment, ← integral_sub (integrable_sq_norm ν) (integrable_finsetSum centers hi)]
    congr 1; ext w
    rw [← Finset.sum_mul]
    have := hsum_one w
    nlinarith
  have hφ0sq_lim_ρ : Tendsto (fun n => ∫ w, φ0 w * ‖w‖ ^ 2 ∂(ρs n).val) atTop
      (𝓝 (∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val)) := by
    simp_rw [hsplit_φ0]
    refine hρm.sub (tendsto_finsetSum centers fun z hz => ?_)
    obtain ⟨f, hf⟩ := hφsq_bcf z hz
    simpa [toPM, hf] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρw) f
  have hφ0sq_lim_τ : Tendsto (fun n => ∫ w, φ0 w * ‖w‖ ^ 2 ∂(τs n).val) atTop
      (𝓝 (∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val)) := by
    simp_rw [hsplit_φ0]
    refine hτm.sub (tendsto_finsetSum centers fun z hz => ?_)
    obtain ⟨f, hf⟩ := hφsq_bcf z hz
    simpa [toPM, hf] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hτw) f
  have hμ_φ0_lt : ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val < η / 2 := by
    have hle : ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val ≤
        ∫ w, (Metric.closedBall (0 : Weights d) R)ᶜ.indicator (fun u => ‖u‖ ^ 2) w ∂μ.val := by
      refine integral_mono
        ((integrable_sq_norm μ).mono' (hφ0_cont.mul (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0_nonneg w) (sq_nonneg _))]
            simpa using mul_le_mul_of_nonneg_right (hφ0_le1 w) (sq_nonneg ‖w‖)))
        ((integrable_sq_norm μ).indicator Metric.isClosed_closedBall.measurableSet.compl)
        fun w => ?_
      by_cases hw : w ∈ Metric.closedBall (0 : Weights d) R
      · rw [hφ0_supp w hw, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) w
      · rw [Set.indicator_of_mem (Set.mem_compl hw)]
        simpa using mul_le_mul_of_nonneg_right (hφ0_le1 w) (sq_nonneg ‖w‖)
    linarith
  have hsum_diff_ρ : Tendsto (fun n => ∑ z ∈ centers,
      (∫ w, φ z w ∂(ρs n).val - min (∫ w, φ z w ∂(ρs n).val) (∫ w, φ z w ∂(τs n).val)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ ∈ centers, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum centers fun z hz => ?_
    have hmin := (hφ_lim_ρ z hz).min (hφ_lim_τ z hz)
    simpa [min_self] using (hφ_lim_ρ z hz).sub hmin
  have hsum_diff_τ : Tendsto (fun n => ∑ z ∈ centers,
      (∫ w, φ z w ∂(τs n).val - min (∫ w, φ z w ∂(ρs n).val) (∫ w, φ z w ∂(τs n).val)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ ∈ centers, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum centers fun z hz => ?_
    have hmin := (hφ_lim_ρ z hz).min (hφ_lim_τ z hz)
    simpa [min_self] using (hφ_lim_τ z hz).sub hmin
  have hrhs_lim : Tendsto (fun n =>
      4 * r ^ 2 +
      2 * (∫ w, φ0 w * ‖w‖ ^ 2 ∂(ρs n).val +
        (R + r) ^ 2 * ∑ z ∈ centers,
          (∫ w, φ z w ∂(ρs n).val - min (∫ w, φ z w ∂(ρs n).val) (∫ w, φ z w ∂(τs n).val))) +
      2 * (∫ w, φ0 w * ‖w‖ ^ 2 ∂(τs n).val +
        (R + r) ^ 2 * ∑ z ∈ centers,
          (∫ w, φ z w ∂(τs n).val - min (∫ w, φ z w ∂(ρs n).val) (∫ w, φ z w ∂(τs n).val))))
      atTop (𝓝 (4 * r ^ 2 + 4 * ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val)) := by
    have h1 := ((hφ0sq_lim_ρ.add (hsum_diff_ρ.const_mul ((R + r) ^ 2))).const_mul 2)
    have h2 := ((hφ0sq_lim_τ.add (hsum_diff_τ.const_mul ((R + r) ^ 2))).const_mul 2)
    have h3 := (tendsto_const_nhds (x := 4 * r ^ 2)).add h1 |>.add h2
    convert h3 using 2
    ring
  have hlim_lt : 4 * r ^ 2 + 4 * ∫ w, φ0 w * ‖w‖ ^ 2 ∂μ.val < ε ^ 2 := by
    have hr4 : 4 * r ^ 2 = ε ^ 2 / 4 := by simp only [r]; ring
    have hη4 : 4 * (η / 2) = ε ^ 2 / 8 := by simp only [η]; ring
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrhs_lim.eventually (gt_mem_nhds hlim_lt))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (W2_nonneg _ _)]
  have hbound := W2_sq_le_partition_coupling hr centers hcenters_sub φ φ0
    hφ_cont hφ0_cont hφ_nonneg hφ0_nonneg hφ_le1 hφ0_le1 hsum_one hφ_supp (ρs n) (τs n)
  have hsq_lt : W2 (ρs n) (τs n) ^ 2 < ε ^ 2 := hbound.trans_lt (hN n hn)
  nlinarith [W2_nonneg (ρs n) (τs n), hε]

end PartitionCoupling

section ContinuityTheorems

variable {d : ℕ}

local instance probOfP2'''' (ρ : P2 d) : IsProbabilityMeasure ρ.val := ρ.property.1

private lemma isTight_of_moment_le {S : Set (ProbabilityMeasure (Weights d))} {C : ℝ}
    (hC : ∀ μ ∈ S, ∫ w, ‖w‖ ^ 2 ∂(μ : Measure (Weights d)) ≤ C)
    (hInt : ∀ μ ∈ S, Integrable (fun w : Weights d => ‖w‖ ^ 2) (μ : Measure (Weights d))) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Weights d)) : Measure (Weights d)) | μ ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => by simp [hεtop]⟩
  have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  set R : ℝ := Real.sqrt (max C 0 / ε.toReal) + 1
  have hR_pos : 0 < R := by positivity
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hmarkov : R ^ 2 * ((μ : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ).toReal ≤
      ∫ w, ‖w‖ ^ 2 ∂(μ : Measure (Weights d)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => sq_nonneg ‖w‖)
      (hInt μ hμ) (R ^ 2)
    have hsub : (Metric.closedBall (0 : Weights d) R)ᶜ ⊆ {w : Weights d | R ^ 2 ≤ ‖w‖ ^ 2} := by
      intro w hw
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
        Set.mem_ofPred_eq] at hw ⊢
      exact pow_le_pow_left₀ hR_pos.le hw.le 2
    have hmle : ((μ : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ).toReal ≤
        ((μ : Measure (Weights d)) {w : Weights d | R ^ 2 ≤ ‖w‖ ^ 2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    calc R ^ 2 * ((μ : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ).toReal
        ≤ R ^ 2 * ((μ : Measure (Weights d)) {w : Weights d | R ^ 2 ≤ ‖w‖ ^ 2}).toReal :=
          mul_le_mul_of_nonneg_left hmle (sq_nonneg _)
      _ ≤ ∫ w, ‖w‖ ^ 2 ∂(μ : Measure (Weights d)) := by
          simpa [measureReal_def] using h1
  have hR2 : max C 0 / ε.toReal < R ^ 2 := by
    have hsq : Real.sqrt (max C 0 / ε.toReal) ^ 2 = max C 0 / ε.toReal :=
      Real.sq_sqrt (div_nonneg (le_max_right _ _) hεpos.le)
    nlinarith [Real.sqrt_nonneg (max C 0 / ε.toReal)]
  have htoReal : ((μ : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ).toReal ≤ ε.toReal := by
    have hle : ((μ : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ).toReal ≤ max C 0 / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
      have := (hC μ hμ).trans (le_max_left C 0)
      linarith
    have hle2 : max C 0 / R ^ 2 ≤ ε.toReal := by
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
      have h1 : max C 0 < ε.toReal * R ^ 2 := by
        rwa [div_lt_iff₀ hεpos, mul_comm] at hR2
      linarith
    exact hle.trans hle2
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hεtop).mp htoReal

private lemma lp_norm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂ν := by
  have hdiff_mem : MemLp (fun x => f x - g x) 2 ν := hf.sub hg
  have hnorm_eq : ‖hf.toLp f - hg.toLp g‖ = (eLpNorm (fun x => f x - g x) 2 ν).toReal := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with
      x h1 h2 h3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, h3]
  rw [hnorm_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  have hhalf2 : ((2 : ℝ)⁻¹ * (2 : ℕ)) = 1 := by norm_num
  rw [hhalf2, Real.rpow_one]
  have hlin : ∫⁻ x, ‖f x - g x‖ₑ ^ (2 : ℝ) ∂ν =
      ∫⁻ x, ENNReal.ofReal (‖f x - g x‖ ^ 2) ∂ν := by
    congr 1; ext x
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal (hdiff_mem.integrable_norm_pow (by decide))
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private lemma continuousInverse_augmented
    (ν : Measure (Input d)) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (k : ∀ ρ : P2 d, MemLp (augmented ρ) 2 ν) :
    ContinuousInverse (fun ρ => (k ρ).toLp (augmented ρ)) := by
  intro ρ
  by_contra hnc
  unfold ContinuousInverseAt at hnc
  push Not at hnc
  obtain ⟨ε, hε, hseq⟩ := hnc
  have hex : ∀ n : ℕ, ∃ τ : P2 d,
      ‖(k τ).toLp (augmented τ) - (k ρ).toLp (augmented ρ)‖ < 1 / ((n : ℝ) + 1) ∧ ε ≤ W2 τ ρ :=
    fun n => hseq (1 / ((n : ℝ) + 1)) (by positivity)
  choose τs hτ_norm hτ_W2 using hex
  set T := fun μ : P2 d => (k μ).toLp (augmented μ)
  have hT_lim : Tendsto (fun n => T (τs n)) atTop (𝓝 (T ρ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖T (τs n) - T ρ‖ < 1 / ((n : ℝ) + 1) := hτ_norm n
      _ ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.succ_le_succ hn
      _ < δ := hN
  have hmom_le : ∀ n, moment (τs n) ≤ ‖T (τs n)‖ := by
    intro n
    have hm : 0 ≤ moment (τs n) := moment_nonneg (τs n)
    have hl : ‖Lp.const 2 ν (moment (τs n))‖ ≤ ‖T (τs n)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_const 2 ν (moment (τs n)), (k (τs n)).coeFn_toLp] with x hx hy
      rw [hx, hy, splitAug]
      have hp : 0 ≤ response (τs n) x := integral_nonneg fun w => sigmoid_nonneg _
      simp [Real.norm_eq_abs, abs_of_nonneg hm, abs_of_nonneg (add_nonneg hp hm), hp]
    simpa [Lp.norm_const 2 ν (moment (τs n)) (by norm_num), Real.norm_eq_abs,
      abs_of_nonneg hm] using hl
  have hmom_bdd : ∃ C : ℝ, ∀ n, moment (τs n) ≤ C := by
    refine ⟨‖T ρ‖ + 1, fun n => ?_⟩
    have h1 : ‖T (τs n)‖ ≤ ‖T ρ‖ + 1 := by
      have hsub := norm_sub_norm_le (T (τs n)) (T ρ)
      have hlt : ‖T (τs n) - T ρ‖ < 1 := (hτ_norm n).trans_le (by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    exact (hmom_le n).trans h1
  obtain ⟨C, hC⟩ := hmom_bdd
  let pmSeq : ℕ → ProbabilityMeasure (Weights d) := fun n => toPM (τs n)
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Weights d)) : Measure (Weights d)) | μ ∈ Set.range pmSeq} :=
    isTight_of_moment_le (C := C)
      (by rintro _ ⟨n, rfl⟩; exact hC n)
      (by rintro _ ⟨n, rfl⟩; exact integrable_sq_norm (τs n))
  have hcomp : IsCompact (closure (Set.range pmSeq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨μlim, -, φ1, hφ1_strict, hφ1_lim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  have hmom_comp : IsCompact (Set.Icc (0 : ℝ) C) := isCompact_Icc
  obtain ⟨m, -, φ2, hφ2_strict, hm_lim⟩ :=
    hmom_comp.tendsto_subseq (fun n => ⟨moment_nonneg (τs (φ1 n)), hC (φ1 n)⟩)
  let idx : ℕ → ℕ := fun n => φ1 (φ2 n)
  have hidx_strict : StrictMono idx := hφ1_strict.comp hφ2_strict
  have hpm_lim : Tendsto (fun n => pmSeq (idx n)) atTop (𝓝 μlim) :=
    hφ1_lim.comp hφ2_strict.tendsto_atTop
  have hT_sub : Tendsto (fun n => T (τs (idx n))) atTop (𝓝 (T ρ)) :=
    hT_lim.comp hidx_strict.tendsto_atTop
  have hresp_pt : ∀ x : Input d,
      Tendsto (fun n => response (τs (idx n)) x) atTop (𝓝 (responseMeas (μlim : Measure (Weights d)) x)) := by
    intro x
    let g : Weights d →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => sigmoid (⟪w, x.2⟫ - x.1)) (sc.comp (by fun_prop)) 1 (fun w => sb _)
    simpa [response, responseMeas, g, pmSeq, toPM] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpm_lim) g
  have haug_pt : ∀ x : Input d,
      Tendsto (fun n => augmented (τs (idx n)) x) atTop
        (𝓝 (responseMeas (μlim : Measure (Weights d)) x + m)) := by
    intro x
    simp_rw [splitAug]
    exact (hresp_pt x).add hm_lim
  have hlim_mem : MemLp (fun x => responseMeas (μlim : Measure (Weights d)) x + m) 2 ν := by
    have h1 : MemLp (responseMeas (μlim : Measure (Weights d))) 2 ν :=
      MemLp.of_bound (rcMeas (μlim : Measure (Weights d))).aestronglyMeasurable 1
        (ae_of_all _ (rbMeas (μlim : Measure (Weights d))))
    exact h1.add (memLp_const m)
  have haug_L2 : Tendsto (fun n => T (τs (idx n))) atTop
      (𝓝 (hlim_mem.toLp (fun x => responseMeas (μlim : Measure (Weights d)) x + m))) := by
    have hlim_sq : Tendsto (fun n => ∫ x, ‖augmented (τs (idx n)) x -
        (responseMeas (μlim : Measure (Weights d)) x + m)‖ ^ 2 ∂ν) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Input d, (0 : ℝ) ∂ν := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 + |C| + |m|) ^ 2) ?_
        (integrable_const _) ?_ (ae_of_all _ fun x => ?_)
      · intro n
        have hc1 : Continuous (augmented (τs (idx n))) := by
          rw [splitAug]; exact (rcMeas (τs (idx n)).val).add continuous_const
        have hc2 : Continuous (fun x => responseMeas (μlim : Measure (Weights d)) x + m) :=
          (rcMeas (μlim : Measure (Weights d))).add continuous_const
        exact ((hc1.sub hc2).norm.pow 2).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), splitAug]
        have hb1 : ‖response (τs (idx n)) x‖ ≤ 1 := rbMeas (τs (idx n)).val x
        have hb2 : ‖responseMeas (μlim : Measure (Weights d)) x‖ ≤ 1 :=
          rbMeas (μlim : Measure (Weights d)) x
        have hm1 : |moment (τs (idx n))| ≤ |C| := by
          rw [abs_of_nonneg (moment_nonneg _)]
          exact (hC (idx n)).trans (le_abs_self C)
        have htri : ‖response (τs (idx n)) x + moment (τs (idx n)) -
            (responseMeas (μlim : Measure (Weights d)) x + m)‖ ≤ 2 + |C| + |m| := by
          rw [Real.norm_eq_abs] at hb1 hb2 ⊢
          have h1 := abs_sub (response (τs (idx n)) x) (responseMeas (μlim : Measure (Weights d)) x)
          have h2 := abs_sub (moment (τs (idx n))) m
          have h3 : response (τs (idx n)) x + moment (τs (idx n)) -
              (responseMeas (μlim : Measure (Weights d)) x + m) =
              (response (τs (idx n)) x - responseMeas (μlim : Measure (Weights d)) x) +
              (moment (τs (idx n)) - m) := by ring
          rw [h3]
          linarith [abs_add_le (response (τs (idx n)) x - responseMeas (μlim : Measure (Weights d)) x)
            (moment (τs (idx n)) - m)]
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      · have hsub := (haug_pt x).sub
          (tendsto_const_nhds (x := responseMeas (μlim : Measure (Weights d)) x + m))
        simpa [sub_self] using hsub.norm.pow 2
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_sq) (δ ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖T (τs (idx n)) - hlim_mem.toLp (fun x =>
        responseMeas (μlim : Measure (Weights d)) x + m)‖ ^ 2 < δ ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq (k (τs (idx n))) hlim_mem]
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
      exact h1
    nlinarith [norm_nonneg (T (τs (idx n)) - hlim_mem.toLp (fun x =>
      responseMeas (μlim : Measure (Weights d)) x + m)), hδ]
  have hL2_eq : T ρ = hlim_mem.toLp (fun x => responseMeas (μlim : Measure (Weights d)) x + m) :=
    tendsto_nhds_unique hT_sub haug_L2
  have hfun_eq : augmented ρ = fun x => responseMeas (μlim : Measure (Weights d)) x + m := by
    have hc1 : Continuous (augmented ρ) := by
      rw [splitAug]; exact (rcMeas ρ.val).add continuous_const
    have hc2 : Continuous (fun x => responseMeas (μlim : Measure (Weights d)) x + m) :=
      (rcMeas (μlim : Measure (Weights d))).add continuous_const
    apply (Continuous.ae_eq_iff_eq ν hc1 hc2).mp
    exact ((k ρ).coeFn_toLp).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) hL2_eq)).trans hlim_mem.coeFn_toLp)
  rw [splitAug] at hfun_eq
  have hm_eq : m = moment ρ := by
    have h0 := congrFun hfun_eq (0, 0)
    simp only [response, responseMeas, inner_zero_right, sub_zero, integral_const,
      probReal_univ, one_smul] at h0
    linarith
  have hresp_eq : responseMeas ρ.val = responseMeas (μlim : Measure (Weights d)) := by
    funext x
    have hx := congrFun hfun_eq x
    rw [hm_eq] at hx
    exact add_right_cancel hx
  have hμ_eq : (μlim : Measure (Weights d)) = ρ.val := (injMeas hresp_eq).symm
  have hpm_eq : μlim = toPM ρ := Subtype.ext hμ_eq
  rw [hpm_eq] at hpm_lim
  rw [hm_eq] at hm_lim
  have hW2_lim : Tendsto (fun n => W2 (τs (idx n)) ρ) atTop (𝓝 0) :=
    tendsto_W2_zero_of_weak_and_moment (ρs := fun n => τs (idx n)) (τs := fun _ => ρ)
      hpm_lim tendsto_const_nhds hm_lim tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hW2_lim) ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (W2_nonneg _ _)] at hlt
  linarith [hτ_W2 (idx N)]

private lemma uniformlyContinuousInverseOn_supportedInBall
    (ν : Measure (Input d)) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    (h : ∀ ρ : P2 d, MemLp (response ρ) 2 ν) (R : ℝ) :
    UniformlyContinuousInverseOn (fun ρ => (h ρ).toLp (response ρ)) (SupportedInBall R) := by
  by_cases hR0 : R < 0
  · intro ε _
    refine ⟨1, zero_lt_one, fun ρ hρ => ?_⟩
    exfalso
    have hball : Metric.closedBall (0 : Weights d) R = ∅ := Metric.closedBall_eq_empty.mpr hR0
    have hρ' : ρ.val (Metric.closedBall 0 R)ᶜ = 0 := hρ
    simp [hball] at hρ'
  push Not at hR0
  by_contra hnu
  unfold UniformlyContinuousInverseOn at hnu
  push Not at hnu
  obtain ⟨ε, hε, hseq⟩ := hnu
  have hex : ∀ n : ℕ, ∃ ρ ∈ SupportedInBall R, ∃ τ ∈ SupportedInBall R,
      ‖(h ρ).toLp (response ρ) - (h τ).toLp (response τ)‖ < 1 / ((n : ℝ) + 1) ∧ ε ≤ W2 ρ τ :=
    fun n => hseq (1 / ((n : ℝ) + 1)) (by positivity)
  choose ρs hρ_supp τs hτ_supp hnorm hW2_ge using hex
  set S := fun μ : P2 d => (h μ).toLp (response μ)
  let pmρ : ℕ → ProbabilityMeasure (Weights d) := fun n => toPM (ρs n)
  let pmτ : ℕ → ProbabilityMeasure (Weights d) := fun n => toPM (τs n)
  have htight_ρ : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Weights d)) : Measure (Weights d)) | μ ∈ Set.range pmρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ _
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (ρs n).val (Metric.closedBall 0 R)ᶜ ≤ δ
    rw [hρ_supp n]; exact zero_le
  have htight_τ : IsTightMeasureSet
      {((μ : ProbabilityMeasure (Weights d)) : Measure (Weights d)) | μ ∈ Set.range pmτ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ _
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (τs n).val (Metric.closedBall 0 R)ᶜ ≤ δ
    rw [hτ_supp n]; exact zero_le
  obtain ⟨μ1, -, φ1, hφ1_strict, hφ1_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight_ρ).tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨μ2, -, φ2, hφ2_strict, hφ2_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight_τ).tendsto_subseq
      (fun n => subset_closure ⟨φ1 n, rfl⟩)
  let idx : ℕ → ℕ := fun n => φ1 (φ2 n)
  have hidx_strict : StrictMono idx := hφ1_strict.comp hφ2_strict
  have hpm1_lim : Tendsto (fun n => pmρ (idx n)) atTop (𝓝 μ1) :=
    hφ1_lim.comp hφ2_strict.tendsto_atTop
  have hpm2_lim : Tendsto (fun n => pmτ (idx n)) atTop (𝓝 μ2) := hφ2_lim
  have hS_lim : ∀ (μs : ℕ → P2 d) (μ : ProbabilityMeasure (Weights d)),
      Tendsto (fun n => toPM (μs n)) atTop (𝓝 μ) →
      ∃ hm : MemLp (responseMeas (μ : Measure (Weights d))) 2 ν,
        Tendsto (fun n => S (μs n)) atTop (𝓝 (hm.toLp (responseMeas (μ : Measure (Weights d))))) := by
    intro μs μ hlim
    have hm : MemLp (responseMeas (μ : Measure (Weights d))) 2 ν :=
      MemLp.of_bound (rcMeas (μ : Measure (Weights d))).aestronglyMeasurable 1
        (ae_of_all _ (rbMeas (μ : Measure (Weights d))))
    refine ⟨hm, ?_⟩
    have hpt : ∀ x : Input d, Tendsto (fun n => response (μs n) x) atTop
        (𝓝 (responseMeas (μ : Measure (Weights d)) x)) := by
      intro x
      let g : Weights d →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun w => sigmoid (⟪w, x.2⟫ - x.1)) (sc.comp (by fun_prop)) 1 (fun w => sb _)
      simpa [response, responseMeas, g, toPM] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g
    have hsq : Tendsto (fun n => ∫ x, ‖response (μs n) x -
        responseMeas (μ : Measure (Weights d)) x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Input d, (0 : ℝ) ∂ν := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ)) ?_ (integrable_const _)
        ?_ (ae_of_all _ fun x => ?_)
      · intro n
        exact (((rcMeas (μs n).val).sub (rcMeas (μ : Measure (Weights d)))).norm.pow 2).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb1 : ‖response (μs n) x‖ ≤ 1 := rbMeas (μs n).val x
        have hb2 : ‖responseMeas (μ : Measure (Weights d)) x‖ ≤ 1 :=
          rbMeas (μ : Measure (Weights d)) x
        have htri : ‖response (μs n) x - responseMeas (μ : Measure (Weights d)) x‖ ≤ 2 := by
          have := norm_sub_le (response (μs n) x) (responseMeas (μ : Measure (Weights d)) x)
          linarith
        calc ‖response (μs n) x - responseMeas (μ : Measure (Weights d)) x‖ ^ 2
            ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 4 := by norm_num
      · have hsub := (hpt x).sub (tendsto_const_nhds (x := responseMeas (μ : Measure (Weights d)) x))
        simpa [sub_self] using hsub.norm.pow 2
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq) (δ ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hlt : ‖S (μs n) - hm.toLp (responseMeas (μ : Measure (Weights d)))‖ ^ 2 < δ ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq (h (μs n)) hm]
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
      exact h1
    nlinarith [norm_nonneg (S (μs n) - hm.toLp (responseMeas (μ : Measure (Weights d)))), hδ]
  obtain ⟨hm1, hS1_lim⟩ := hS_lim (fun n => ρs (idx n)) μ1 hpm1_lim
  obtain ⟨hm2, hS2_lim⟩ := hS_lim (fun n => τs (idx n)) μ2 hpm2_lim
  have hdiff_zero : Tendsto (fun n => S (ρs (idx n)) - S (τs (idx n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    calc ‖S (ρs (idx n)) - S (τs (idx n))‖ < 1 / ((idx n : ℝ) + 1) := hnorm (idx n)
      _ ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.succ_le_succ (hn.trans (hidx_strict.id_le n))
      _ < δ := hN
  have hsub_eq : hm1.toLp (responseMeas (μ1 : Measure (Weights d))) -
      hm2.toLp (responseMeas (μ2 : Measure (Weights d))) = 0 :=
    tendsto_nhds_unique (hS1_lim.sub hS2_lim) hdiff_zero
  have hL2_eq := sub_eq_zero.mp hsub_eq
  have hresp_eq : responseMeas (μ1 : Measure (Weights d)) =
      responseMeas (μ2 : Measure (Weights d)) := by
    apply (Continuous.ae_eq_iff_eq ν (rcMeas _) (rcMeas _)).mp
    exact (hm1.coeFn_toLp).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) hL2_eq)).trans hm2.coeFn_toLp)
  have hμ_eq : μ2 = μ1 := Subtype.ext (injMeas hresp_eq).symm
  rw [hμ_eq] at hpm2_lim
  have hμ1_supp : (μ1 : Measure (Weights d)) (Metric.closedBall 0 R)ᶜ = 0 := by
    let distFun : Weights d →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun w => min 1 (max 0 (‖w‖ - R))) (by fun_prop) 1 (fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left 0 _))]
          exact min_le_left _ _)
    have hlim_d := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpm1_lim) distFun
    have hzero_n : ∀ n, ∫ w, distFun w ∂(ρs (idx n)).val = 0 := by
      intro n
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ w ∂(ρs (idx n)).val, w ∈ Metric.closedBall 0 R := by
        rw [ae_iff]; exact hρ_supp (idx n)
      filter_upwards [hae] with w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      change min 1 (max 0 (‖w‖ - R)) = 0
      rw [max_eq_left (sub_nonpos.mpr hw), min_eq_right zero_le_one]
    have hzero_lim : ∫ w, distFun w ∂(μ1 : Measure (Weights d)) = 0 :=
      tendsto_nhds_unique hlim_d (by simp [pmρ, toPM, hzero_n])
    have hae_d : ∀ᵐ w ∂(μ1 : Measure (Weights d)), distFun w = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun w => le_min zero_le_one (le_max_left 0 _))
        (distFun.integrable _)).mp hzero_lim
    rw [ae_iff] at hae_d
    refine measure_mono_null (fun w hw => ?_) hae_d
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
    change min 1 (max 0 (‖w‖ - R)) ≠ 0
    have hpos : 0 < min 1 (max 0 (‖w‖ - R)) := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hw))
    exact hpos.ne'
  have hμ1_mem : MemLp id 2 (μ1 : Measure (Weights d)) := by
    refine MemLp.of_bound aestronglyMeasurable_id R ?_
    have hae : ∀ᵐ w ∂(μ1 : Measure (Weights d)), w ∈ Metric.closedBall 0 R := by
      rw [ae_iff]; exact hμ1_supp
    filter_upwards [hae] with w hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  let μP2 : P2 d := ⟨(μ1 : Measure (Weights d)), μ1.prop, hμ1_mem⟩
  let truncSq : Weights d →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w => min (‖w‖ ^ 2) (R ^ 2)) (by fun_prop) (R ^ 2) (fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
        exact min_le_right _ _)
  have hmom_trunc : ∀ ρ : P2 d, ρ ∈ SupportedInBall R →
      moment ρ = ∫ w, truncSq w ∂ρ.val := by
    intro ρ hρ
    refine integral_congr_ae ?_
    have hae : ∀ᵐ w ∂ρ.val, w ∈ Metric.closedBall 0 R := by
      rw [ae_iff]; exact hρ
    filter_upwards [hae] with w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hsq : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    simp [truncSq, min_eq_left hsq]
  have hmom1_lim : Tendsto (fun n => moment (ρs (idx n))) atTop (𝓝 (moment μP2)) := by
    rw [hmom_trunc μP2 hμ1_supp]
    have heq : (fun n => moment (ρs (idx n))) = fun n => ∫ w, truncSq w ∂(ρs (idx n)).val :=
      funext fun n => hmom_trunc (ρs (idx n)) (hρ_supp (idx n))
    rw [heq]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpm1_lim) truncSq
  have hmom2_lim : Tendsto (fun n => moment (τs (idx n))) atTop (𝓝 (moment μP2)) := by
    rw [hmom_trunc μP2 hμ1_supp]
    have heq : (fun n => moment (τs (idx n))) = fun n => ∫ w, truncSq w ∂(τs (idx n)).val :=
      funext fun n => hmom_trunc (τs (idx n)) (hτ_supp (idx n))
    rw [heq]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpm2_lim) truncSq
  have hW2_lim : Tendsto (fun n => W2 (ρs (idx n)) (τs (idx n))) atTop (𝓝 0) :=
    tendsto_W2_zero_of_weak_and_moment (μ := μP2) hpm1_lim hpm2_lim hmom1_lim hmom2_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hW2_lim) ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (W2_nonneg _ _)] at hlt
  linarith [hW2_ge (idx N)]

end ContinuityTheorems

end OMA.P_mo_371845_c3

open OMA.S_mo_371845_c3 OMA.P_mo_371845_c3

theorem OMA.solution : type_of% @OMA.S_mo_371845_c3.main := by
  refine ⟨?_, ?_⟩
  · intro d hd D ν _ σ hInt h
    exact ⟨fun r hr => not_uniformlyContinuousInverseOn_ball hd ν σ hInt h r hr,
      fun R hR α hα => not_holderInverseOn_supportedInBall hd ν σ hInt h R hR α hα⟩
  · intro d hd ν hν hopen
    let : IsProbabilityMeasure ν := hν
    let : ν.IsOpenPosMeasure := hopen
    have h (ρ : P2 d) : MemLp (response ρ) 2 ν := by
      let : IsProbabilityMeasure ρ.val := ρ.property.1
      exact MemLp.of_bound (rcMeas ρ.val).aestronglyMeasurable 1 (ae_of_all _ (rbMeas ρ.val))
    have k (ρ : P2 d) : MemLp (augmented ρ) 2 ν := by
      rw [splitAug]
      exact (h ρ).add (memLp_const _)
    refine ⟨h, k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ τ he
      let : IsProbabilityMeasure ρ.val := ρ.property.1
      let : IsProbabilityMeasure τ.val := τ.property.1
      apply Subtype.ext
      apply injMeas
      apply (Continuous.ae_eq_iff_eq ν (rcMeas ρ.val) (rcMeas τ.val)).mp
      exact ((h ρ).coeFn_toLp).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) he)).trans (h τ).coeFn_toLp)
    · exact fun ρ => not_continuousInverseAt_sigmoid hd ν h ρ
    · intro hb
      obtain ⟨C, hc⟩ := hb 1
      let v : Weights d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have hv : ‖v‖ = 1 := by simp [v]
      let w : Weights d := (|C| + 1) • v
      let ρ : P2 d := diracP2 w
      let : IsProbabilityMeasure ρ.val := ρ.property.1
      have hl : ‖(h ρ).toLp (response ρ)‖ ≤ ‖Lp.const 2 ν (1 : ℝ)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [(h ρ).coeFn_toLp, Lp.coeFn_const 2 ν (1 : ℝ)] with x hx hy
        have hrb : ‖response ρ x‖ ≤ 1 := rbMeas ρ.val x
        simpa [hx, hy] using hrb
      have hC := hc ρ (by simpa [Lp.norm_const 2 ν (1 : ℝ) (by norm_num)] using hl)
      rw [W2_diracZero, moment_diracP2, Real.sqrt_sq (norm_nonneg w)] at hC
      simp [w, norm_smul, hv, abs_of_pos (show 0 < |C| + 1 by positivity)] at hC
      linarith [le_abs_self C]
    · exact fun R => uniformlyContinuousInverseOn_supportedInBall ν h R
    · intro ρ τ he
      let : IsProbabilityMeasure ρ.val := ρ.property.1
      let : IsProbabilityMeasure τ.val := τ.property.1
      have ac (μ : P2 d) : Continuous (augmented μ) := by
        let : IsProbabilityMeasure μ.val := μ.property.1
        rw [splitAug]; exact (rcMeas μ.val).add continuous_const
      have e := (Continuous.ae_eq_iff_eq ν (ac ρ) (ac τ)).mp
        (((k ρ).coeFn_toLp).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 ν => ⇑z) he)).trans (k τ).coeFn_toLp))
      rw [splitAug, splitAug] at e
      have e0 : moment ρ = moment τ := by
        simpa [response] using congrFun e (0, 0)
      apply Subtype.ext
      apply injMeas
      funext x
      have hx := congrFun e x
      rw [e0] at hx
      exact add_right_cancel hx
    · intro R
      refine ⟨Real.sqrt (max R 0), fun ρ hr => ?_⟩
      have hm : 0 ≤ moment ρ := moment_nonneg ρ
      have hl : ‖Lp.const 2 ν (moment ρ)‖ ≤ ‖(k ρ).toLp (augmented ρ)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [Lp.coeFn_const 2 ν (moment ρ), (k ρ).coeFn_toLp] with x hx hy
        rw [hx, hy, splitAug]
        have hp : 0 ≤ response ρ x := integral_nonneg fun w => sigmoid_nonneg _
        simp [Real.norm_eq_abs, abs_of_nonneg hm, abs_of_nonneg (add_nonneg hp hm), hp]
      have hmom : moment ρ ≤ R := by
        simpa [Lp.norm_const 2 ν (moment ρ) (by norm_num), Real.norm_eq_abs,
          abs_of_nonneg hm] using hl.trans hr
      rw [W2_diracZero]
      exact Real.sqrt_le_sqrt (hmom.trans (le_max_left R 0))
    · exact continuousInverse_augmented ν k
