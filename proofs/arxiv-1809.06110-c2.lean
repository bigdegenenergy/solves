import OMAStatements.S_arxiv_1809_06110_c2

open OMA.S_arxiv_1809_06110_c2

namespace OMA.P_arxiv_1809_06110_c2

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

lemma finrank_space : Module.finrank ℝ Space = 3 := by simp [Space]

lemma ball_inv (r : ℝ) : IntegrableOn (fun v : Space => 1 / ‖v‖) (Metric.ball 0 r) := by
  rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => 1 / t), finrank_space]
  have h : IntegrableOn (fun y : ℝ => y) (Ioo 0 r) :=
    (continuous_id.integrableOn_Icc (a := (0:ℝ)) (b := r)).mono_set Ioo_subset_Icc_self
  refine h.congr_fun ?_ measurableSet_Ioo
  intro y hy
  have : y ≠ 0 := ne_of_gt hy.1
  simp only [smul_eq_mul]
  field_simp
  

lemma ball_inv' (c a : Space) (r : ℝ) :
    IntegrableOn (fun v : Space => 1 / ‖v - c‖) (Metric.ball a r) := by
  have h := ball_inv (r + dist a c)
  have h2 : IntegrableOn (fun v : Space => 1 / ‖v - c‖) ((fun v => v - c) ⁻¹' (Metric.ball 0 (r + dist a c))) := by
    have := (measurePreserving_sub_right (volume : Measure Space) c).integrableOn_comp_preimage
      (MeasurableEquiv.subRight c).measurableEmbedding (f := fun v : Space => 1 / ‖v‖)
      (s := Metric.ball 0 (r + dist a c))
    exact this.2 h
  refine h2.mono_set ?_
  intro v hv
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right] at hv ⊢
  rw [← dist_eq_norm]
  linarith [dist_triangle v a c]

lemma li_one {ι : Type} [Fintype ι] (i : ι) (c : Space) :
    LocallyIntegrable (fun x : ι → Space => 1 / ‖x i - c‖) := by
  intro x
  refine ⟨Set.univ.pi (fun j => Metric.ball (x j) 1),
    set_pi_mem_nhds Set.finite_univ (fun j _ => Metric.ball_mem_nhds _ one_pos), ?_⟩
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  have : ∀ j, IsFiniteMeasure ((volume : Measure Space).restrict (Metric.ball (x j) 1)) := fun j =>
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h := ball_inv' c (x i) 1
  exact integrable_comp_eval (μ := fun j => (volume : Measure Space).restrict (Metric.ball (x j) 1)) (i := i) h

lemma int_one {ι : Type} [Fintype ι] (i : ι) (c : Space) (g : (ι → Space) → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x : ι → Space => 1 / ‖x i - c‖ * g x) := by
  have := (li_one i c).integrable_smul_left_of_hasCompactSupport hg hc
  simpa [smul_eq_mul, mul_comm] using this

noncomputable def shear {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) :
    (ι → Space) ≃ₗ[ℝ] (ι → Space) where
  toFun x := x - Pi.single i (x j)
  invFun x := x + Pi.single i (x j)
  map_add' x y := by
    ext k : 1
    by_cases hk : k = i
    · subst hk; simp; abel
    · simp [hk]
  map_smul' a x := by
    ext k : 1
    by_cases hk : k = i
    · subst hk; simp [smul_sub]
    · simp [hk]
  left_inv x := by simp [h.symm]
  right_inv x := by simp [h.symm]

lemma int_two {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (h : i ≠ j) (g : (ι → Space) → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x : ι → Space => 1 / ‖x i - x j‖ * g x) := by
  set e := (shear i j h).toContinuousLinearEquiv with he
  have h1 : Integrable (fun x : ι → Space => 1 / ‖x i - 0‖ * (g ∘ e.symm) x) :=
    int_one i 0 _ (hg.comp e.symm.continuous) (hc.comp_homeomorph e.symm.toHomeomorph)
  have hdet : LinearMap.det ((shear i j h : (ι → Space) ≃ₗ[ℝ] (ι → Space)) : (ι → Space) →ₗ[ℝ] (ι → Space)) ≠ 0 :=
    (LinearEquiv.isUnit_det' _).ne_zero
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ι → Space)) hdet
  have h2 : Integrable (fun x : ι → Space => 1 / ‖x i - 0‖ * (g ∘ e.symm) x)
      (Measure.map (fun x => e x) volume) := by
    have : (fun x => e x) = ((shear i j h : (ι → Space) ≃ₗ[ℝ] (ι → Space)) : (ι → Space) →ₗ[ℝ] (ι → Space)) := rfl
    rw [this, hm]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have h3 := h2.comp_measurable e.continuous.measurable
  refine h3.congr (Eventually.of_forall fun x => ?_)
  have e1 : (e x) i = x i - x j := by
    show (x - Pi.single i (x j) : ι → Space) i = _
    simp
  simp [Function.comp, e1]

/-- smooth and compactly supported -/
def Nice {ι : Type} [Fintype ι] (f : Wave ι) : Prop :=
  (∀ s, ContDiff ℝ ∞ (fun x => f x s)) ∧ ∀ s, HasCompactSupport (fun x => f x s)

def Anti {ι : Type} [Fintype ι] [DecidableEq ι] (f : Wave ι) : Prop :=
  ∀ (π : Equiv.Perm ι) x s, f (x ∘ π) (s ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * f x s

noncomputable def W {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (y : κ → Space) (z : κ → ℕ) (a : ℝ) (f : Wave ι) : ℝ :=
  ∑ s, ∫ x, (kinetic f x s + (coulomb y z x - a) * ‖f x s‖ ^ 2)

section basic
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma Nice.sq_cont {f : Wave ι} (hf : Nice f) (s) : Continuous (fun x => ‖f x s‖ ^ 2) :=
  ((hf.1 s).continuous.norm).pow 2

lemma Nice.sq_comp {f : Wave ι} (hf : Nice f) (s) : HasCompactSupport (fun x => ‖f x s‖ ^ 2) :=
  (hf.2 s).comp_left (g := fun w : ℂ => ‖w‖ ^ 2) (by simp)

lemma Nice.sq_int {f : Wave ι} (hf : Nice f) (s) : Integrable (fun x => ‖f x s‖ ^ 2) :=
  (hf.sq_cont s).integrable_of_hasCompactSupport (hf.sq_comp s)

lemma Nice.der_int {f : Wave ι} (hf : Nice f) (s) (v : ι → Space) :
    Integrable (fun x => ‖fderiv ℝ (fun x' => f x' s) x v‖ ^ 2) := by
  have h1 : Continuous (fderiv ℝ (fun x' => f x' s)) := (hf.1 s).continuous_fderiv (by simp)
  have h2 : HasCompactSupport (fderiv ℝ (fun x' => f x' s)) := (hf.2 s).fderiv ℝ
  refine Continuous.integrable_of_hasCompactSupport ((h1.clm_apply continuous_const).norm.pow 2) ?_
  exact h2.comp_left (g := fun w : (ι → Space) →L[ℝ] ℂ => ‖w v‖ ^ 2) (by simp)

lemma Nice.kin_int {f : Wave ι} (hf : Nice f) (s) : Integrable (fun x => kinetic f x s) := by
  unfold kinetic
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hf.der_int s _

lemma coul_int' {ι' : Type} [Fintype ι'] [DecidableEq ι'] (j' : ι' → ι) (hj : Function.Injective j')
    (y : κ → Space) (z : κ → ℕ) {g : (ι → Space) → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => coulomb y z (fun i => x (j' i)) * g x) := by
  have h0 : Integrable g := hg.integrable_of_hasCompactSupport hc
  have h1 : Integrable (fun x : ι → Space => ∑ i, ∑ m, (z m : ℝ) * (1 / ‖x (j' i) - y m‖ * g x)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ =>
      (int_one (j' i) (y m) g hg hc).const_mul _
  have h2 : Integrable (fun x : ι → Space =>
      ∑ i, ∑ j, (if i = j then 0 else 1 / ‖x (j' i) - x (j' j)‖ * g x)) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simpa [h] using int_two (j' i) (j' j) (fun hh => h (hj hh)) g hg hc
  refine (((h1.neg).add (h2.const_mul (1/2))).add (h0.const_mul
    ((1 / 2) * ∑ m, ∑ l, (if m = l then 0 else (z m : ℝ) * (z l : ℝ) / ‖y m - y l‖)))).congr
    (Eventually.of_forall fun x => ?_)
  simp only [coulomb, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, Finset.sum_mul, mul_assoc,
    ite_mul, zero_mul]
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma coul_int (y : κ → Space) (z : κ → ℕ) {g : (ι → Space) → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => coulomb y z x * g x) :=
  coul_int' (fun i => i) (fun _ _ h => h) y z hg hc

lemma Nice.dens_int {f : Wave ι} (hf : Nice f) (y : κ → Space) (z : κ → ℕ) (a : ℝ) (s) :
    Integrable (fun x => kinetic f x s + (coulomb y z x - a) * ‖f x s‖ ^ 2) := by
  refine ((hf.kin_int s).add ((coul_int y z (hf.sq_cont s) (hf.sq_comp s)).sub
    ((hf.sq_int s).const_mul a))).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

lemma W_eq {f : Wave ι} (hf : Nice f) (y : κ → Space) (z : κ → ℕ) (a : ℝ) :
    W y z a f = energy y z f - a * ∑ s, ∫ x, ‖f x s‖ ^ 2 := by
  unfold W energy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul, ← integral_sub]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  · exact (hf.kin_int s).add (coul_int y z (hf.sq_cont s) (hf.sq_comp s))
  · exact (hf.sq_int s).const_mul a

lemma Nice.smul {f : Wave ι} (hf : Nice f) (c : ℂ) : Nice (fun x s => c * f x s) :=
  ⟨fun s => contDiff_const.mul (hf.1 s), fun s => (hf.2 s).mul_left⟩

lemma Anti.smul {f : Wave ι} (hf : Anti f) (c : ℂ) : Anti (fun x s => c * f x s) := by
  intro π x s
  simp only [hf π x s]; ring

lemma kin_smul {f : Wave ι} (hf : Nice f) (c : ℂ) (x s) :
    kinetic (fun x s => c * f x s) x s = ‖c‖ ^ 2 * kinetic f x s := by
  unfold kinetic
  have hd : DifferentiableAt ℝ (fun x' => f x' s) x := ((hf.1 s).differentiable (by simp)) x
  simp only [fderiv_const_mul hd, _root_.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

lemma W_smul {f : Wave ι} (hf : Nice f) (c : ℂ) (y : κ → Space) (z : κ → ℕ) (a : ℝ) :
    W y z a (fun x s => c * f x s) = ‖c‖ ^ 2 * W y z a f := by
  unfold W
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [kin_smul hf, norm_mul, mul_pow]
  ring

lemma nsq_pos {f : Wave ι} (hf : Nice f) (x0 s0) (h : f x0 s0 ≠ 0) :
    0 < ∑ s, ∫ x, ‖f x s‖ ^ 2 := by
  refine Finset.sum_pos' (fun s _ => integral_nonneg fun x => by positivity) ⟨s0, Finset.mem_univ _, ?_⟩
  exact (hf.sq_cont s0).integral_pos_of_hasCompactSupport_nonneg_nonzero (hf.sq_comp s0)
    (fun x => by positivity) (x := x0) (by simpa using h)

/-- normalization -/
lemma normalize {f : Wave ι} (hf : Nice f) (ha : Anti f) (x0 s0) (h : f x0 s0 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ IsState (fun x s => c * f x s) := by
  have hp := nsq_pos hf x0 s0 h
  set n := ∑ s, ∫ x, ‖f x s‖ ^ 2 with hn
  refine ⟨((1 / Real.sqrt n : ℝ) : ℂ), ?_, ?_⟩
  · simp only [ne_eq, Complex.ofReal_eq_zero]; positivity
  · refine ⟨(hf.smul _).1, (hf.smul _).2, ha.smul _, ?_⟩
    have : ∀ s, ∫ x, ‖((1 / Real.sqrt n : ℝ) : ℂ) * f x s‖ ^ 2 = (1 / n) * ∫ x, ‖f x s‖ ^ 2 := by
      intro s
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
        Real.sq_sqrt hp.le]
    simp only [this, ← Finset.mul_sum, ← hn]
    field_simp

lemma state_W {ψ : Wave ι} (h : IsState ψ) (y : κ → Space) (z : κ → ℕ) (a : ℝ) :
    W y z a ψ = energy y z ψ - a := by
  rw [W_eq ⟨h.smooth, h.compact⟩, h.normalized, mul_one]

lemma state_ne {ψ : Wave ι} (h : IsState ψ) : ∃ x s, ψ x s ≠ 0 := by
  by_contra hc
  push Not at hc
  have := h.normalized
  simp [hc] at this

lemma ground_lower {N : ℕ} {y : κ → Space} (hy : Function.Injective y) {z : κ → ℕ} {a : ℝ}
    (h : (a : EReal) ≤ groundEnergy N y z) {g : Wave (Fin N)} (hg : Nice g) (ha : Anti g) :
    0 ≤ W y z a g := by
  by_cases h0 : ∃ x s, g x s ≠ 0
  · obtain ⟨x0, s0, h0⟩ := h0
    obtain ⟨c, hc, hs⟩ := normalize hg ha x0 s0 h0
    rw [groundEnergy, if_pos hy] at h
    have h1 := h.trans (iInf_le _ ⟨_, hs⟩)
    rw [EReal.coe_le_coe_iff] at h1
    have h2 := state_W hs y z a
    rw [W_smul hg] at h2
    have h3 : 0 ≤ ‖c‖ ^ 2 * W y z a g := by rw [h2]; linarith
    have h4 : 0 < ‖c‖ ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right h3 h4
  · push Not at h0
    have : g = fun x s => 0 * g x s := by ext x s; simp [h0]
    rw [this, W_smul hg]; simp

lemma ground_upper {N : ℕ} {y : κ → Space} (hy : Function.Injective y) {z : κ → ℕ} {b : ℝ}
    {g : Wave (Fin N)} (hg : Nice g) (ha : Anti g) (hn : ∃ x s, g x s ≠ 0) (h : W y z b g ≤ 0) :
    groundEnergy N y z ≤ b := by
  obtain ⟨x0, s0, h0⟩ := hn
  obtain ⟨c, hc, hs⟩ := normalize hg ha x0 s0 h0
  rw [groundEnergy, if_pos hy]
  refine (iInf_le _ ⟨_, hs⟩).trans ?_
  rw [EReal.coe_le_coe_iff]
  have h2 := state_W hs y z b
  rw [W_smul hg] at h2
  have h3 : ‖c‖ ^ 2 * W y z b g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  simp only
  linarith

lemma ground_exists {N : ℕ} {y : κ → Space} (hy : Function.Injective y) {z : κ → ℕ} {b : ℝ}
    (h : groundEnergy N y z < b) : ∃ g : Wave (Fin N), Nice g ∧ Anti g ∧ (∃ x s, g x s ≠ 0) ∧
      W y z b g ≤ 0 := by
  rw [groundEnergy, if_pos hy, iInf_lt_iff] at h
  obtain ⟨⟨ψ, hψ⟩, h⟩ := h
  rw [EReal.coe_lt_coe_iff] at h
  refine ⟨ψ, ⟨hψ.smooth, hψ.compact⟩, hψ.antisymm, state_ne hψ, ?_⟩
  rw [state_W hψ]
  simp only at h
  linarith

lemma le_ground {N : ℕ} {y : κ → Space} {z : κ → ℕ} {a : ℝ}
    (h : Function.Injective y → ∀ g : Wave (Fin N), Nice g → Anti g → 0 ≤ W y z a g) :
    (a : EReal) ≤ groundEnergy N y z := by
  rw [groundEnergy]
  split_ifs with hy
  · refine le_iInf fun ⟨ψ, hψ⟩ => ?_
    rw [EReal.coe_le_coe_iff]
    have := h hy ψ ⟨hψ.smooth, hψ.compact⟩ hψ.antisymm
    rw [state_W hψ] at this
    simp only
    linarith
  · exact le_top

end basic

section transport
variable {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq κ]

lemma sum_basis_real (l : Space →L[ℝ] ℝ) (b : OrthonormalBasis (Fin 3) ℝ Space) :
    ∑ k, (l (b k)) ^ 2 = ‖(InnerProductSpace.toDual ℝ Space).symm l‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [InnerProductSpace.toDual_symm_apply, Real.norm_eq_abs, sq_abs]

lemma sum_basis (D : Space →L[ℝ] ℂ) (A : Space ≃ₗᵢ[ℝ] Space) :
    ∑ k : Fin 3, ‖D (A (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2
      = ∑ k : Fin 3, ‖D (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
  have h : ∀ b : OrthonormalBasis (Fin 3) ℝ Space, ∑ k, ‖D (b k)‖ ^ 2
      = ‖(InnerProductSpace.toDual ℝ Space).symm (Complex.reCLM.comp D)‖ ^ 2
        + ‖(InnerProductSpace.toDual ℝ Space).symm (Complex.imCLM.comp D)‖ ^ 2 := by
    intro b
    rw [← sum_basis_real _ b, ← sum_basis_real _ b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have h1 := h (EuclideanSpace.basisFun (Fin 3) ℝ)
  have h2 := h ((EuclideanSpace.basisFun (Fin 3) ℝ).map A)
  simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] at h1 h2
  rw [h1, h2]

/-- change of labels and rigid motion -/
noncomputable def pull (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) (f : Wave ι') : Wave ι :=
  fun x s => f (fun i' => A (x (e i')) + v) (fun i' => s (e i'))

noncomputable def mv (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    (ι → Space) ≃ᵐ (ι' → Space) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι => Space) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : ι' =>
      A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight v))

lemma mv_apply (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) (x : ι → Space) :
    mv e A v x = fun i' => A (x (e i')) + v := rfl

lemma mv_mp (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    MeasurePreserving (mv e A v) volume volume := by
  refine MeasurePreserving.trans (μb := (volume : Measure (ι' → Space)))
    (volume_measurePreserving_piCongrLeft (fun _ : ι => Space) e).symm ?_
  exact measurePreserving_pi (ι := ι') (α := fun _ => Space) (β := fun _ => Space)
    (fun _ => (volume : Measure Space)) (fun _ => (volume : Measure Space))
    (f := fun _ u => A u + v)
    (fun _ => (measurePreserving_add_right (volume : Measure Space) v).comp A.measurePreserving)

noncomputable def linPart (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) : (ι → Space) →L[ℝ] (ι' → Space) :=
  ContinuousLinearMap.pi fun i' =>
    (A.toContinuousLinearEquiv : Space →L[ℝ] Space).comp (ContinuousLinearMap.proj (e i'))

lemma mv_deriv (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) (x : ι → Space) :
    HasFDerivAt (fun x : ι → Space => fun i' => A (x (e i')) + v) (linPart e A) x := by
  have : (fun x : ι → Space => fun i' => A (x (e i')) + v)
      = fun x => linPart e A x + fun _ => v := by
    ext x i' : 2; rfl
  rw [this]
  exact (linPart e A).hasFDerivAt.add_const _

lemma mv_smooth (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    ContDiff ℝ ∞ (fun x : ι → Space => fun i' => A (x (e i')) + v) := by
  have : (fun x : ι → Space => fun i' => A (x (e i')) + v)
      = fun x => linPart e A x + fun _ => v := by
    ext x i' : 2; rfl
  rw [this]
  exact (linPart e A).contDiff.add contDiff_const

lemma linPart_single (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (i : ι') (w : Space) :
    linPart e A (Pi.single (e i) w) = Pi.single i (A w) := by
  ext j : 1
  show A ((Pi.single (e i) w : ι → Space) (e j)) = _
  by_cases h : j = i
  · subst h; simp
  · have h' : e j ≠ e i := fun hh => h (e.injective hh)
    simp [h, h']

lemma Nice.pull {f : Wave ι'} (hf : Nice f) (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Nice (pull e A v f) := by
  refine ⟨fun s => (hf.1 _).comp (mv_smooth e A v), fun s => ?_⟩
  have hinv : Function.LeftInverse
      (fun u : ι' → Space => fun i => A.symm (u (e.symm i) - v))
      (fun x : ι → Space => fun i' => A (x (e i')) + v) := by
    intro x; ext i : 1; simp
  exact (hf.2 _).comp_isClosedEmbedding
    (hinv.isClosedEmbedding (by fun_prop) (mv_smooth e A v).continuous)

lemma Anti.pull {f : Wave ι'} (hf : Anti f) (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Anti (pull e A v f) := by
  intro π x s
  have h := hf ((e.trans π).trans e.symm) (fun i' => A (x (e i')) + v) (fun i' => s (e i'))
  have hs : Equiv.Perm.sign ((e.trans π).trans e.symm) = Equiv.Perm.sign π := by
    have := Equiv.Perm.sign_symm_trans_trans π e.symm
    simpa using this
  rw [hs] at h
  unfold P_arxiv_1809_06110_c2.pull
  rw [← h]
  congr 1 <;> · ext i : 1; simp

lemma pull_ne {f : Wave ι'} (hf : ∃ x s, f x s ≠ 0) (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space)
    (v : Space) : ∃ x s, pull e A v f x s ≠ 0 := by
  obtain ⟨x, s, h⟩ := hf
  refine ⟨fun i => A.symm (x (e.symm i) - v), fun i => s (e.symm i), ?_⟩
  simpa [pull] using h

lemma kin_pull {f : Wave ι'} (hf : Nice f) (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space)
    (x : ι → Space) (s : ι → Bool) :
    kinetic (pull e A v f) x s
      = kinetic f (fun i' => A (x (e i')) + v) (fun i' => s (e i')) := by
  unfold kinetic
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fun x' => f x' (fun i' => s (e i'))) (fun i' => A (x (e i')) + v) :=
    ((hf.1 _).differentiable (by simp)) _
  have h1 : fderiv ℝ (fun x' => pull e A v f x' s) x
      = (fderiv ℝ (fun x' => f x' (fun i' => s (e i'))) (fun i' => A (x (e i')) + v)).comp
        (linPart e A) := 
    (HasFDerivAt.comp (g := fun x' => f x' (fun i' => s (e i')))
      (f := fun x : ι → Space => fun i' => A (x (e i')) + v) x hd.hasFDerivAt (mv_deriv e A v x)).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, linPart_single]
  exact sum_basis ((fderiv ℝ (fun x' => f x' (fun i' => s (e i'))) (fun i' => A (x (e i')) + v)).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι' => Space) i)) A

lemma coul_pull (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) (y : κ → Space) (z : κ → ℕ)
    (x : ι → Space) :
    coulomb (fun m => A (y m) + v) z (fun i' => A (x (e i')) + v) = coulomb y z x := by
  unfold coulomb
  simp only [add_sub_add_right_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [← e.sum_comp (fun i => ∑ m, (z m : ℝ) / ‖x i - y m‖),
    ← e.sum_comp (fun i => ∑ j, (if i = j then 0 else 1 / ‖x i - x j‖))]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp (fun j => (if e i = j then 0 else 1 / ‖x (e i) - x j‖))]
  simp only [e.injective.eq_iff]

lemma W_pull {f : Wave ι'} (hf : Nice f) (e : ι' ≃ ι) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space)
    (y : κ → Space) (z : κ → ℕ) (a : ℝ) :
    W y z a (pull e A v f) = W (fun m => A (y m) + v) z a f := by
  unfold W
  rw [← (e.symm.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (mv_mp e A v).integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mv_apply, kin_pull hf, coul_pull]
  rfl

end transport

section split
variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- interaction of the two clusters -/
noncomputable def inter (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ)
    (x₁ : ι₁ → Space) (x₂ : ι₂ → Space) : ℝ :=
  -(∑ i, ∑ l, (z₂ l : ℝ) / ‖x₁ i - y₂ l‖) - (∑ j, ∑ m, (z₁ m : ℝ) / ‖x₂ j - y₁ m‖)
    + (∑ i, ∑ j, 1 / ‖x₁ i - x₂ j‖) + ∑ m, ∑ l, (z₁ m : ℝ) * (z₂ l : ℝ) / ‖y₁ m - y₂ l‖

lemma coul_sum (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ)
    (x₁ : ι₁ → Space) (x₂ : ι₂ → Space) :
    coulomb (Sum.elim y₁ y₂) (Sum.elim z₁ z₂) (Sum.elim x₁ x₂)
      = coulomb y₁ z₁ x₁ + coulomb y₂ z₂ x₂ + inter y₁ y₂ z₁ z₂ x₁ x₂ := by
  have e1 : ∑ j, ∑ i, 1 / ‖x₂ j - x₁ i‖ = ∑ i, ∑ j, 1 / ‖x₁ i - x₂ j‖ := by
    rw [Finset.sum_comm]
    simp only [norm_sub_rev]
  have e2 : ∑ l, ∑ m, (z₂ l : ℝ) * (z₁ m : ℝ) / ‖y₂ l - y₁ m‖
      = ∑ m, ∑ l, (z₁ m : ℝ) * (z₂ l : ℝ) / ‖y₁ m - y₂ l‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [norm_sub_rev, mul_comm]
  unfold coulomb inter
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, e1, e2]
  ring

def toSum (p : (ι₁ → Space) × (ι₂ → Space)) : ι₁ ⊕ ι₂ → Space := Sum.elim p.1 p.2

lemma int_sum {G : (ι₁ ⊕ ι₂ → Space) → ℝ} (hG : Integrable G) :
    Integrable (fun p : (ι₁ → Space) × (ι₂ → Space) => G (Sum.elim p.1 p.2))
      (volume.prod volume) ∧
    ∫ x, G x = ∫ p : (ι₁ → Space) × (ι₂ → Space), G (Sum.elim p.1 p.2) ∂(volume.prod volume) := by
  have hm := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι₁ ⊕ ι₂ => Space)
  have he : ∀ p, (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => Space)).symm p
      = Sum.elim p.1 p.2 := by
    intro p; ext i : 1; cases i <;> rfl
  constructor
  · have := (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hG
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp, he]
  · rw [← hm.integral_comp']
    simp only [he]
    rfl

lemma sum_spin (G : (ι₁ ⊕ ι₂ → Bool) → ℝ) :
    ∑ s, G s = ∑ s₁ : ι₁ → Bool, ∑ s₂ : ι₂ → Bool, G (Sum.elim s₁ s₂) := by
  rw [← (Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma fub1 {F : Wave (ι₁ ⊕ ι₂)} {G : (ι₁ ⊕ ι₂ → Space) → (ι₁ ⊕ ι₂ → Bool) → ℝ}
    (hG : ∀ s, Integrable (fun x => G x s))
    (h : ∀ x₂ s₂, 0 ≤ ∑ s₁, ∫ x₁, G (Sum.elim x₁ x₂) (Sum.elim s₁ s₂)) :
    0 ≤ ∑ s, ∫ x, G x s := by
  rw [sum_spin, Finset.sum_comm]
  refine Finset.sum_nonneg fun s₂ _ => ?_
  have : ∀ s₁, ∫ x, G x (Sum.elim s₁ s₂)
      = ∫ x₂, ∫ x₁, G (Sum.elim x₁ x₂) (Sum.elim s₁ s₂) := by
    intro s₁
    rw [(int_sum (hG _)).2, integral_prod_symm _ (int_sum (hG _)).1]
  simp only [this]
  rw [← integral_finsetSum _ fun s₁ _ => (int_sum (hG (Sum.elim s₁ s₂))).1.integral_prod_right]
  exact integral_nonneg fun x₂ => h x₂ s₂

lemma fub2 {G : (ι₁ ⊕ ι₂ → Space) → (ι₁ ⊕ ι₂ → Bool) → ℝ}
    (hG : ∀ s, Integrable (fun x => G x s))
    (h : ∀ x₁ s₁, 0 ≤ ∑ s₂, ∫ x₂, G (Sum.elim x₁ x₂) (Sum.elim s₁ s₂)) :
    0 ≤ ∑ s, ∫ x, G x s := by
  rw [sum_spin]
  refine Finset.sum_nonneg fun s₁ _ => ?_
  have : ∀ s₂, ∫ x, G x (Sum.elim s₁ s₂)
      = ∫ x₁, ∫ x₂, G (Sum.elim x₁ x₂) (Sum.elim s₁ s₂) := by
    intro s₂
    rw [(int_sum (hG _)).2, integral_prod _ (int_sum (hG _)).1]
  simp only [this]
  rw [← integral_finsetSum _ fun s₂ _ => (int_sum (hG (Sum.elim s₁ s₂))).1.integral_prod_left]
  exact integral_nonneg fun x₁ => h x₁ s₁

def sl1 (f : Wave (ι₁ ⊕ ι₂)) (x₂ : ι₂ → Space) (s₂ : ι₂ → Bool) : Wave ι₁ :=
  fun x₁ s₁ => f (Sum.elim x₁ x₂) (Sum.elim s₁ s₂)
def sl2 (f : Wave (ι₁ ⊕ ι₂)) (x₁ : ι₁ → Space) (s₁ : ι₁ → Bool) : Wave ι₂ :=
  fun x₂ s₂ => f (Sum.elim x₁ x₂) (Sum.elim s₁ s₂)

noncomputable def L1 : (ι₁ → Space) →L[ℝ] (ι₁ ⊕ ι₂ → Space) :=
  ContinuousLinearMap.pi fun i => match i with
    | Sum.inl i => ContinuousLinearMap.proj i
    | Sum.inr _ => 0
noncomputable def L2 : (ι₂ → Space) →L[ℝ] (ι₁ ⊕ ι₂ → Space) :=
  ContinuousLinearMap.pi fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr i => ContinuousLinearMap.proj i

lemma elim1 (x₂ : ι₂ → Space) : (fun x₁ : ι₁ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space))
    = fun x₁ => L1 x₁ + Sum.elim (0 : ι₁ → Space) x₂ := by
  ext x₁ i : 2; cases i <;> simp [L1]
lemma elim2 (x₁ : ι₁ → Space) : (fun x₂ : ι₂ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space))
    = fun x₂ => L2 x₂ + Sum.elim x₁ (0 : ι₂ → Space) := by
  ext x₂ i : 2; cases i <;> simp [L2]

lemma L1_single (i : ι₁) (w : Space) :
    (L1 (Pi.single i w) : ι₁ ⊕ ι₂ → Space) = Pi.single (Sum.inl i) w := by
  ext j : 1
  rcases j with j | j
  · by_cases h : j = i
    · subst h; simp [L1]
    · simp [L1, h]
  · simp [L1]
lemma L2_single (i : ι₂) (w : Space) :
    (L2 (Pi.single i w) : ι₁ ⊕ ι₂ → Space) = Pi.single (Sum.inr i) w := by
  ext j : 1
  rcases j with j | j
  · simp [L2]
  · by_cases h : j = i
    · subst h; simp [L2]
    · simp [L2, h]

lemma Nice.sl1 {f : Wave (ι₁ ⊕ ι₂)} (hf : Nice f) (x₂ s₂) : Nice (sl1 f x₂ s₂) := by
  have hc : ContDiff ℝ ∞ (fun x₁ : ι₁ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) := by
    rw [elim1]; exact (L1 (ι₁ := ι₁) (ι₂ := ι₂)).contDiff.add contDiff_const
  refine ⟨fun s => (hf.1 _).comp hc, fun s => ?_⟩
  have hinv : Function.LeftInverse (fun u : ι₁ ⊕ ι₂ → Space => fun i => u (Sum.inl i))
      (fun x₁ : ι₁ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) := fun x => rfl
  exact (hf.2 _).comp_isClosedEmbedding (hinv.isClosedEmbedding (by fun_prop) hc.continuous)

lemma Nice.sl2 {f : Wave (ι₁ ⊕ ι₂)} (hf : Nice f) (x₁ s₁) : Nice (sl2 f x₁ s₁) := by
  have hc : ContDiff ℝ ∞ (fun x₂ : ι₂ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) := by
    rw [elim2]; exact (L2 (ι₁ := ι₁) (ι₂ := ι₂)).contDiff.add contDiff_const
  refine ⟨fun s => (hf.1 _).comp hc, fun s => ?_⟩
  have hinv : Function.LeftInverse (fun u : ι₁ ⊕ ι₂ → Space => fun i => u (Sum.inr i))
      (fun x₂ : ι₂ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) := fun x => rfl
  exact (hf.2 _).comp_isClosedEmbedding (hinv.isClosedEmbedding (by fun_prop) hc.continuous)

lemma kin_sl1 {f : Wave (ι₁ ⊕ ι₂)} (hf : Nice f) (x₁ x₂ s₁ s₂) :
    kinetic (sl1 f x₂ s₂) x₁ s₁ = ∑ i : ι₁, ∑ k : Fin 3, ‖fderiv ℝ
      (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂)
      (Pi.single (Sum.inl i) (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2 := by
  unfold kinetic
  have hd : DifferentiableAt ℝ (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂) :=
    ((hf.1 _).differentiable (by simp)) _
  have h0 : HasFDerivAt (fun x₁ : ι₁ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) L1 x₁ := by
    rw [elim1]; exact (L1 (ι₁ := ι₁) (ι₂ := ι₂)).hasFDerivAt.add_const _
  have h1 : fderiv ℝ (fun x' => sl1 f x₂ s₂ x' s₁) x₁
      = (fderiv ℝ (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂)).comp L1 :=
    (HasFDerivAt.comp (g := fun x' => f x' (Sum.elim s₁ s₂))
      (f := fun x₁ => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) x₁ hd.hasFDerivAt h0).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, L1_single]

lemma kin_sl2 {f : Wave (ι₁ ⊕ ι₂)} (hf : Nice f) (x₁ x₂ s₁ s₂) :
    kinetic (sl2 f x₁ s₁) x₂ s₂ = ∑ i : ι₂, ∑ k : Fin 3, ‖fderiv ℝ
      (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂)
      (Pi.single (Sum.inr i) (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2 := by
  unfold kinetic
  have hd : DifferentiableAt ℝ (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂) :=
    ((hf.1 _).differentiable (by simp)) _
  have h0 : HasFDerivAt (fun x₂ : ι₂ → Space => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) L2 x₂ := by
    rw [elim2]; exact (L2 (ι₁ := ι₁) (ι₂ := ι₂)).hasFDerivAt.add_const _
  have h1 : fderiv ℝ (fun x' => sl2 f x₁ s₁ x' s₂) x₂
      = (fderiv ℝ (fun x' => f x' (Sum.elim s₁ s₂)) (Sum.elim x₁ x₂)).comp L2 :=
    (HasFDerivAt.comp (g := fun x' => f x' (Sum.elim s₁ s₂))
      (f := fun x₂ => (Sum.elim x₁ x₂ : ι₁ ⊕ ι₂ → Space)) x₂ hd.hasFDerivAt h0).fderiv
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, L2_single]

/-- the splitting lemma, with a sign `ε` -/
lemma split_W {f : Wave (ι₁ ⊕ ι₂)} (hf : Nice f) (ε a a₁ a₂ : ℝ)
    (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ)
    (h1 : ∀ x₂ s₂, 0 ≤ ε * W y₁ z₁ a₁ (sl1 f x₂ s₂))
    (h2 : ∀ x₁ s₁, 0 ≤ ε * W y₂ z₂ a₂ (sl2 f x₁ s₁))
    (hI : ∀ x₁ x₂ s, f (Sum.elim x₁ x₂) s ≠ 0 →
      0 ≤ ε * (inter y₁ y₂ z₁ z₂ x₁ x₂ - (a - a₁ - a₂))) :
    0 ≤ ε * W (Sum.elim y₁ y₂) (Sum.elim z₁ z₂) a f := by
  set D1 : (ι₁ ⊕ ι₂ → Space) → (ι₁ ⊕ ι₂ → Bool) → ℝ := fun x s =>
    ε * ((∑ i : ι₁, ∑ k : Fin 3, ‖fderiv ℝ (fun x' => f x' s) x
      (Pi.single (Sum.inl i) (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2)
      + (coulomb y₁ z₁ (fun i => x (Sum.inl i)) * ‖f x s‖ ^ 2 - a₁ * ‖f x s‖ ^ 2)) with hD1
  set D2 : (ι₁ ⊕ ι₂ → Space) → (ι₁ ⊕ ι₂ → Bool) → ℝ := fun x s =>
    ε * ((∑ i : ι₂, ∑ k : Fin 3, ‖fderiv ℝ (fun x' => f x' s) x
      (Pi.single (Sum.inr i) (EuclideanSpace.single k (1 : ℝ)))‖ ^ 2)
      + (coulomb y₂ z₂ (fun i => x (Sum.inr i)) * ‖f x s‖ ^ 2 - a₂ * ‖f x s‖ ^ 2)) with hD2
  have i1 : ∀ s, Integrable (fun x => D1 x s) := fun s =>
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hf.der_int s _).add
      ((coul_int' Sum.inl Sum.inl_injective y₁ z₁ (hf.sq_cont s) (hf.sq_comp s)).sub
        ((hf.sq_int s).const_mul a₁))).const_mul ε
  have i2 : ∀ s, Integrable (fun x => D2 x s) := fun s =>
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hf.der_int s _).add
      ((coul_int' Sum.inr Sum.inr_injective y₂ z₂ (hf.sq_cont s) (hf.sq_comp s)).sub
        ((hf.sq_int s).const_mul a₂))).const_mul ε
  have n1 : 0 ≤ ∑ s, ∫ x, D1 x s := by
    refine fub1 (F := f) i1 fun x₂ s₂ => ?_
    have := h1 x₂ s₂
    unfold W at this
    rw [Finset.mul_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun s₁ _ => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x₁ => ?_)
    simp only [hD1, kin_sl1 hf, Sum.elim_inl, sub_mul]
    rfl
  have n2 : 0 ≤ ∑ s, ∫ x, D2 x s := by
    refine fub2 i2 fun x₁ s₁ => ?_
    have := h2 x₁ s₁
    unfold W at this
    rw [Finset.mul_sum] at this
    refine this.trans_eq (Finset.sum_congr rfl fun s₂ _ => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x₂ => ?_)
    simp only [hD2, kin_sl2 hf, Sum.elim_inr, sub_mul]
    rfl
  have : (∑ s, ∫ x, D1 x s) + (∑ s, ∫ x, D2 x s)
      ≤ ε * W (Sum.elim y₁ y₂) (Sum.elim z₁ z₂) a f := by
    unfold W
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_const_mul, ← integral_add (i1 s) (i2 s)]
    refine integral_mono ((i1 s).add (i2 s)) ((hf.dens_int _ _ _ s).const_mul ε) fun x => ?_
    obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = Sum.elim x₁ x₂ :=
      ⟨fun i => x (Sum.inl i), fun i => x (Sum.inr i), by ext i : 1; cases i <;> rfl⟩
    have hq : 0 ≤ ε * (inter y₁ y₂ z₁ z₂ x₁ x₂ - (a - a₁ - a₂)) * ‖f (Sum.elim x₁ x₂) s‖ ^ 2 := by
      by_cases h0 : f (Sum.elim x₁ x₂) s = 0
      · simp [h0]
      · exact mul_nonneg (hI x₁ x₂ s h0) (by positivity)
    simp only [hD1, hD2, kinetic, coul_sum, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type]
    linarith
  linarith

lemma Anti.sl1 {f : Wave (ι₁ ⊕ ι₂)} (hf : Anti f) (x₂ s₂) : Anti (sl1 f x₂ s₂) := by
  intro π x s
  have h := hf (Equiv.Perm.sumCongr π 1) (Sum.elim x x₂) (Sum.elim s s₂)
  rw [Equiv.Perm.sign_sumCongr, map_one, mul_one] at h
  unfold P_arxiv_1809_06110_c2.sl1
  rw [← h]
  congr 1 <;> · ext i : 1; cases i <;> rfl

lemma Anti.sl2 {f : Wave (ι₁ ⊕ ι₂)} (hf : Anti f) (x₁ s₁) : Anti (sl2 f x₁ s₁) := by
  intro π x s
  have h := hf (Equiv.Perm.sumCongr 1 π) (Sum.elim x₁ x) (Sum.elim s₁ s)
  rw [Equiv.Perm.sign_sumCongr, map_one, one_mul] at h
  unfold P_arxiv_1809_06110_c2.sl2
  rw [← h]
  congr 1 <;> · ext i : 1; cases i <;> rfl

end split

section ims

lemma cutoff : ∃ (c : Bool → ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ b, ContDiff ℝ ∞ (c b)) ∧
    (∀ t, c false t ^ 2 + c true t ^ 2 = 1) ∧ (∀ t, 2 / 3 ≤ t → c false t = 0) ∧
    (∀ t, t ≤ 1 / 3 → c true t = 0) ∧ ∀ b t, |deriv (c b) t| ≤ C := by
  set θ : ℝ → ℝ := fun t => Real.pi / 2 * Real.smoothTransition (3 * t - 1) with hθ
  have sθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have θ0 : ∀ t, t ≤ 1 / 3 → θ t = 0 := by
    intro t ht
    simp only [hθ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have θ1 : ∀ t, 2 / 3 ≤ t → θ t = Real.pi / 2 := by
    intro t ht
    simp only [hθ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have bd : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∃ C, ∀ t, |deriv (fun t => f (θ t)) t| ≤ C := by
    intro f hf
    have h1 : Continuous (deriv (fun t => f (θ t))) := (hf.comp sθ).continuous_deriv (by simp)
    have h2 : HasCompactSupport (deriv (fun t => f (θ t))) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) fun t ht => ?_
      have : ∃ k, (fun t => f (θ t)) =ᶠ[𝓝 t] fun _ => k := by
        by_cases h : t < 0
        · refine ⟨f 0, ?_⟩
          filter_upwards [Iio_mem_nhds h] with u hu
          rw [θ0 u (by have : u < 0 := hu; linarith)]
        · have h' : 1 < t := by
            by_contra h3
            exact ht ⟨not_lt.1 h, not_lt.1 h3⟩
          refine ⟨f (Real.pi / 2), ?_⟩
          filter_upwards [Ioi_mem_nhds h'] with u hu
          rw [θ1 u (by have : 1 < u := hu; linarith)]
      obtain ⟨k, hk⟩ := this
      rw [hk.deriv_eq]; simp
    obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support h2
    exact ⟨C, fun t => by simpa using hC t⟩
  obtain ⟨C1, h1⟩ := bd Real.cos Real.contDiff_cos
  obtain ⟨C2, h2⟩ := bd Real.sin Real.contDiff_sin
  refine ⟨fun b t => if b then Real.sin (θ t) else Real.cos (θ t), max C1 C2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (abs_nonneg _).trans ((h1 0).trans (le_max_left _ _))
  · intro b
    cases b
    · show ContDiff ℝ ∞ (fun t => Real.cos (θ t))
      exact Real.contDiff_cos.comp sθ
    · show ContDiff ℝ ∞ (fun t => Real.sin (θ t))
      exact Real.contDiff_sin.comp sθ
  · intro t; simp
  · intro t ht; simp [θ1 t ht]
  · intro t ht; simp [θ0 t ht]
  · intro b t
    cases b
    · simpa using (h1 t).trans (le_max_left _ _)
    · simpa using (h2 t).trans (le_max_right _ _)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def J (c : Bool → ℝ → ℝ) (L : ℝ) (a : ι → Bool) (x : ι → Space) : ℝ :=
  ∏ i, c (a i) ((x i) 0 / L)

lemma J_smooth {c : Bool → ℝ → ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b)) (L : ℝ) (a : ι → Bool) :
    ContDiff ℝ ∞ (J c L a) := by
  unfold J
  refine contDiff_prod fun i _ => (hc _).comp ?_
  have : ContDiff ℝ ∞ (fun x : ι → Space => (x i) 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Space) i)).contDiff
  exact this.div_const L

lemma J_sq {c : Bool → ℝ → ℝ} (h1 : ∀ t, c false t ^ 2 + c true t ^ 2 = 1) (L : ℝ)
    (x : ι → Space) : ∑ a : ι → Bool, J c L a x ^ 2 = 1 := by
  unfold J
  simp only [← Finset.prod_pow]
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun i b => c b ((x i) 0 / L) ^ 2)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool, add_comm, h1]

lemma J_der {c : Bool → ℝ → ℝ} {C : ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b))
    (h1 : ∀ t, c false t ^ 2 + c true t ^ 2 = 1) (hC : ∀ b t, |deriv (c b) t| ≤ C)
    {L : ℝ} (hL : 0 < L) (a : ι → Bool) (x : ι → Space) (i : ι) (k : Fin 3) :
    (fderiv ℝ (J c L a) x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))) ^ 2 ≤ (C / L) ^ 2 := by
  have hc1 : ∀ b t, |c b t| ≤ 1 := by
    intro b t
    rw [← sq_le_one_iff_abs_le_one]
    cases b <;> nlinarith [h1 t, sq_nonneg (c false t), sq_nonneg (c true t)]
  set v : ι → Space := Pi.single i (EuclideanSpace.single k (1 : ℝ)) with hv
  set w : ℝ := (EuclideanSpace.single k (1 : ℝ) : Space) 0 with hw
  have hw1 : |w| ≤ 1 := by
    rw [hw, PiLp.single_apply]
    split_ifs <;> simp
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hJ : HasFDerivAt (J c L a) (fderiv ℝ (J c L a) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((J_smooth hc L a).differentiable (by simp) x).hasFDerivAt
  have d1 : HasDerivAt (J c L a ∘ fun t : ℝ => x + t • v) (fderiv ℝ (J c L a) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • v) 0 hJ hl
  change HasDerivAt (fun t : ℝ => J c L a (x + t • v)) (fderiv ℝ (J c L a) x v) 0 at d1
  set P := ∏ j ∈ Finset.univ.erase i, c (a j) ((x j) 0 / L) with hP
  have e : (fun t : ℝ => J c L a (x + t • v)) = fun t => P * c (a i) ((x i 0 + t * w) / L) := by
    ext t
    unfold J
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hv, this]
    · simp [hv, hw]
  have d2 : HasDerivAt (fun t : ℝ => P * c (a i) ((x i 0 + t * w) / L))
      (P * (deriv (c (a i)) ((x i 0 + 0 * w) / L) * (w / L))) 0 := by
    refine HasDerivAt.const_mul P ?_
    have h3 : HasDerivAt (fun t : ℝ => (x i 0 + t * w) / L) (w / L) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w).const_add (x i 0)).div_const L
    exact (((hc (a i)).differentiable (by simp) _).hasDerivAt).comp 0 h3
  rw [e] at d1
  rw [d1.unique d2]
  have hP1 : |P| ≤ 1 := by
    rw [hP, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hc1 _ _
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hL]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC true 0)
  calc |P| * (|deriv (c (a i)) ((x i 0 + 0 * w) / L)| * (|w| / L))
      ≤ 1 * (C * (1 / L)) := by
        gcongr
        exact hC _ _
    _ = C / L := by ring

lemma alg {α : Type} [Fintype α] (u v : α → ℝ) (p q : ℂ) (h1 : ∑ a, u a ^ 2 = 1)
    (h2 : ∑ a, u a * v a = 0) :
    ∑ a, ‖u a • p + v a • q‖ ^ 2 = ‖p‖ ^ 2 + (∑ a, v a ^ 2) * ‖q‖ ^ 2 := by
  have : ∀ a, ‖u a • p + v a • q‖ ^ 2 = u a ^ 2 * ‖p‖ ^ 2
      + (u a * v a) * (2 * (p.re * q.re + p.im * q.im)) + v a ^ 2 * ‖q‖ ^ 2 := by
    intro a
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2]
  ring

lemma J_orth {c : Bool → ℝ → ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b))
    (h1 : ∀ t, c false t ^ 2 + c true t ^ 2 = 1) (L : ℝ) (x v : ι → Space) :
    ∑ a : ι → Bool, J c L a x * fderiv ℝ (J c L a) x v = 0 := by
  have hd : ∀ a : ι → Bool, HasFDerivAt (J c L a) (fderiv ℝ (J c L a) x) x := fun a =>
    ((J_smooth hc L a).differentiable (by simp) x).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun (a : ι → Bool) _ => (hd a).mul (hd a)
  have e : (fun x : ι → Space => ∑ a : ι → Bool, (J c L a * J c L a) x) = fun _ => (1 : ℝ) := by
    ext x
    rw [← J_sq h1 L x]
    exact Finset.sum_congr rfl fun a _ => by simp [sq]
  have h' := h.unique (e ▸ hasFDerivAt_const (1 : ℝ) x)
  have h3 := congrArg (fun T : (ι → Space) →L[ℝ] ℝ => T v) h'
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply,
    Finset.sum_add_distrib] at h3
  linarith

/-- localized wave -/
noncomputable def loc (c : Bool → ℝ → ℝ) (L : ℝ) (a : ι → Bool) (f : Wave ι) : Wave ι :=
  fun x s => J c L a x • f x s

lemma loc_nice {c : Bool → ℝ → ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b)) (L : ℝ) (a : ι → Bool)
    {f : Wave ι} (hf : Nice f) : Nice (loc c L a f) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have h1 := J_smooth hc L a
    have h2 := hf.1 s
    exact ContDiff.smul h1 h2
  · refine HasCompactSupport.intro (hf.2 s) fun x hx => ?_
    have : f x s = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => f x s) hx
    simp [loc, this]

lemma ims {c : Bool → ℝ → ℝ} {C : ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b))
    (h1 : ∀ t, c false t ^ 2 + c true t ^ 2 = 1) (hC : ∀ b t, |deriv (c b) t| ≤ C)
    {L : ℝ} (hL : 0 < L) {f : Wave ι} (hf : Nice f) (y : κ → Space) (z : κ → ℕ) (A b : ℝ)
    (hb : b ≤ A - (Fintype.card (ι → Bool) * (Fintype.card ι * 3)) * (C / L) ^ 2) :
    ∑ a : ι → Bool, W y z A (loc c L a f) ≤ W y z b f := by
  unfold W
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_finsetSum _ fun a _ => (loc_nice hc L a hf).dens_int y z A s]
  refine integral_mono (integrable_finsetSum _ fun a _ => (loc_nice hc L a hf).dens_int y z A s)
    (hf.dens_int y z b s) fun x => ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have n : ∑ a : ι → Bool, ‖loc c L a f x s‖ ^ 2 = ‖f x s‖ ^ 2 := by
    simp only [loc, norm_smul, mul_pow, ← Finset.sum_mul, Real.norm_eq_abs, sq_abs, J_sq h1, one_mul]
  have k : ∑ a : ι → Bool, kinetic (loc c L a f) x s ≤ kinetic f x s
      + ((Fintype.card (ι → Bool) * (Fintype.card ι * 3)) * (C / L) ^ 2) * ‖f x s‖ ^ 2 := by
    unfold kinetic
    have e : ∀ v : ι → Space, ∑ a : ι → Bool, ‖fderiv ℝ (fun x' => loc c L a f x' s) x v‖ ^ 2
        = ‖fderiv ℝ (fun x' => f x' s) x v‖ ^ 2
          + (∑ a : ι → Bool, (fderiv ℝ (J c L a) x v) ^ 2) * ‖f x s‖ ^ 2 := by
      intro v
      rw [← alg (fun a : ι → Bool => J c L a x) (fun a => fderiv ℝ (J c L a) x v) _ _ (J_sq h1 L x)
        (J_orth hc h1 L x v)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : HasFDerivAt (fun x' => loc c L a f x' s) _ x :=
        ((J_smooth hc L a).differentiable (by simp) x).hasFDerivAt.smul
          (((hf.1 s).differentiable (by simp) x).hasFDerivAt)
      rw [hd.fderiv]
      simp
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (ι → Bool))) (t := (Finset.univ : Finset (Fin 3)))]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    gcongr
    calc ∑ i : ι, ∑ k : Fin 3, ∑ a : ι → Bool,
          (fderiv ℝ (J c L a) x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))) ^ 2
        ≤ ∑ i : ι, ∑ k : Fin 3, ∑ a : ι → Bool, (C / L) ^ 2 := by
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun a _ => J_der hc h1 hC hL a x i k
      _ = _ := by simp; ring
  rw [n]
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖f x s‖)]

end ims

section antisym
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def dens (y : κ → Space) (z : κ → ℕ) (a : ℝ) (f : Wave ι) (x : ι → Space)
    (s : ι → Bool) : ℝ := kinetic f x s + (coulomb y z x - a) * ‖f x s‖ ^ 2

lemma dens_congr {f g : Wave ι} (y : κ → Space) (z : κ → ℕ) (a : ℝ) {x : ι → Space} {s : ι → Bool}
    (h : (fun u => f u s) =ᶠ[𝓝 x] fun u => g u s) : dens y z a f x s = dens y z a g x s := by
  have h0 : f x s = g x s := h.self_of_nhds
  unfold dens kinetic
  rw [h.fderiv_eq, h0]

lemma dens_smul {f : Wave ι} (hf : Nice f) (c : ℂ) (y : κ → Space) (z : κ → ℕ) (a : ℝ) (x s) :
    dens y z a (fun x s => c * f x s) x s = ‖c‖ ^ 2 * dens y z a f x s := by
  unfold dens
  rw [kin_smul hf, norm_mul, mul_pow]
  ring

/-- permuted wave -/
noncomputable def pw (σ : Equiv.Perm ι) (f : Wave ι) : Wave ι :=
  pull σ (LinearIsometryEquiv.refl ℝ Space) 0 f

lemma pw_apply (σ : Equiv.Perm ι) (f : Wave ι) (x s) :
    pw σ f x s = f (x ∘ σ) (s ∘ σ) := by
  simp [pw, pull, Function.comp_def]

lemma W_pw {f : Wave ι} (hf : Nice f) (σ : Equiv.Perm ι) (y : κ → Space) (z : κ → ℕ) (a : ℝ) :
    W y z a (pw σ f) = W y z a f := by
  unfold pw
  rw [W_pull hf]
  simp

noncomputable def asym (f : Wave ι) : Wave ι :=
  fun x s => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * pw σ f x s

lemma sgn_sq (σ : Equiv.Perm ι) : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma asym_anti (f : Wave ι) : Anti (asym f) := by
  intro π x s
  unfold asym
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft π)
    (fun σ => ((Equiv.Perm.sign π : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * pw σ f x s))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [pw_apply, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul,
    Equiv.Perm.coe_mul, ← Function.comp_assoc]
  linear_combination (-(((Equiv.Perm.sign σ : ℤ) : ℂ) * f ((x ∘ π) ∘ σ) ((s ∘ π) ∘ σ))) * sgn_sq π

lemma pw_nice {f : Wave ι} (hf : Nice f) (σ : Equiv.Perm ι) : Nice (pw σ f) := hf.pull σ _ 0

lemma asym_nice {f : Wave ι} (hf : Nice f) : Nice (asym f) := by
  have hn : ∀ σ : Equiv.Perm ι, Nice (pw σ f) := fun σ => hf.pull σ _ 0
  refine ⟨fun s => ContDiff.sum fun σ _ => contDiff_const.mul ((hn σ).1 s), fun s => ?_⟩
  refine HasCompactSupport.intro
    (isCompact_iUnion fun σ : Equiv.Perm ι => ((hn σ).2 s)) fun x hx => ?_
  unfold asym
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h1 : x ∉ tsupport (fun x => pw σ f x s) := fun h => hx (mem_iUnion.2 ⟨σ, h⟩)
  have : pw σ f x s = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => pw σ f x s) h1
  rw [this, mul_zero]

variable {side : ι → Bool} {B : Bool → Set Space}

lemma asym_local {f : Wave ι}
    (hH : ∀ h : Equiv.Perm ι, (∀ i, side (h i) = side i) → ∀ x s,
      f (x ∘ h) (s ∘ h) = ((Equiv.Perm.sign h : ℤ) : ℂ) * f x s)
    (hB : ∀ x s, f x s ≠ 0 → ∀ i, x i ∈ B (side i))
    (hc : ∀ b, IsClosed (B b)) (hd : Disjoint (B false) (B true))
    (σ₀ : Equiv.Perm ι) (x : ι → Space) (hx : ∀ i, x (σ₀ i) ∈ B (side i)) :
    ∀ᶠ u in 𝓝 x, ∀ s, ∀ h : Equiv.Perm ι,
      ((Equiv.Perm.sign (σ₀ * h) : ℤ) : ℂ) * pw (σ₀ * h) f u s
        = if (∀ i, side (h i) = side i) then ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * pw σ₀ f u s else 0 := by
  have key : ∀ h : Equiv.Perm ι, ∀ᶠ u in 𝓝 x, ∀ s,
      ((Equiv.Perm.sign (σ₀ * h) : ℤ) : ℂ) * pw (σ₀ * h) f u s
        = if (∀ i, side (h i) = side i) then ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * pw σ₀ f u s else 0 := by
    intro h
    split_ifs with hs
    · refine Eventually.of_forall fun u s => ?_
      have h1 := hH h hs (u ∘ σ₀) (s ∘ σ₀)
      simp only [pw_apply, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul]
      rw [← Function.comp_assoc, ← Function.comp_assoc, h1, mul_assoc, ← mul_assoc _ _ (f _ _),
        sgn_sq, one_mul]
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      have h1 : x (σ₀ (h i)) ∉ B (side i) := by
        intro h2
        have h3 := hx (h i)
        cases h4 : side i <;> cases h5 : side (h i) <;> rw [h4] at h2 <;> rw [h5] at h3
        · exact hi (h5.trans h4.symm)
        · exact Set.disjoint_left.1 hd h2 h3
        · exact Set.disjoint_left.1 hd h3 h2
        · exact hi (h5.trans h4.symm)
      have h2 : ∀ᶠ u : ι → Space in 𝓝 x, u (σ₀ (h i)) ∈ (B (side i))ᶜ :=
        (continuous_apply (σ₀ (h i))).continuousAt.eventually_mem
          ((hc (side i)).isOpen_compl.mem_nhds h1)
      filter_upwards [h2] with u hu s
      have : pw (σ₀ * h) f u s = 0 := by
        by_contra h3
        rw [pw_apply] at h3
        exact hu (hB _ _ h3 i)
      rw [this, mul_zero]
  have := Filter.eventually_all.2 key
  filter_upwards [this] with u hu s h
  exact hu h s

lemma asym_zero {f : Wave ι}
    (hB : ∀ x s, f x s ≠ 0 → ∀ i, x i ∈ B (side i))
    (hc : ∀ b, IsClosed (B b)) 
    (σ : Equiv.Perm ι) (x : ι → Space) (hx : ¬ ∀ i, x (σ i) ∈ B (side i)) :
    ∀ᶠ u in 𝓝 x, ∀ s, pw σ f u s = 0 := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have h2 : ∀ᶠ u : ι → Space in 𝓝 x, u (σ i) ∈ (B (side i))ᶜ :=
    (continuous_apply (σ i)).continuousAt.eventually_mem
      ((hc (side i)).isOpen_compl.mem_nhds hi)
  filter_upwards [h2] with u hu s
  by_contra h3
  rw [pw_apply] at h3
  exact hu (hB _ _ h3 i)

lemma dens_zero (y : κ → Space) (z : κ → ℕ) (a : ℝ) {f : Wave ι} {x : ι → Space} {s}
    (h : ∀ᶠ u in 𝓝 x, f u s = 0) : dens y z a f x s = 0 := by
  have h1 : dens y z a f x s = dens y z a (fun _ _ => (0 : ℂ)) x s := dens_congr y z a h
  rw [h1]; simp [dens, kinetic]

lemma norm_sgn (σ : Equiv.Perm ι) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma asym_dens {f : Wave ι} (hf : Nice f)
    (hH : ∀ h : Equiv.Perm ι, (∀ i, side (h i) = side i) → ∀ x s,
      f (x ∘ h) (s ∘ h) = ((Equiv.Perm.sign h : ℤ) : ℂ) * f x s)
    (hB : ∀ x s, f x s ≠ 0 → ∀ i, x i ∈ B (side i))
    (hc : ∀ b, IsClosed (B b)) (hd : Disjoint (B false) (B true))
    (y : κ → Space) (z : κ → ℕ) (a : ℝ) (x s) :
    dens y z a (asym f) x s
      = ((Finset.univ.filter fun h : Equiv.Perm ι => ∀ i, side (h i) = side i).card : ℝ)
        * ∑ σ, dens y z a (pw σ f) x s := by
  set K := (Finset.univ.filter fun h : Equiv.Perm ι => ∀ i, side (h i) = side i).card with hK
  by_cases h0 : ∃ σ₀ : Equiv.Perm ι, ∀ i, x (σ₀ i) ∈ B (side i)
  · obtain ⟨σ₀, hx⟩ := h0
    have hl := asym_local hH hB hc hd σ₀ x hx
    have e1 : dens y z a (asym f) x s = (K : ℝ) ^ 2 * dens y z a (pw σ₀ f) x s := by
      have : (fun u => asym f u s) =ᶠ[𝓝 x]
          fun u => ((K : ℂ) * ((Equiv.Perm.sign σ₀ : ℤ) : ℂ)) * pw σ₀ f u s := by
        filter_upwards [hl] with u hu
        unfold asym
        rw [← Equiv.sum_comp (Equiv.mulLeft σ₀)]
        simp only [Equiv.coe_mulLeft, hu s]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [dens_congr (g := fun u s => ((K : ℂ) * ((Equiv.Perm.sign σ₀ : ℤ) : ℂ)) * pw σ₀ f u s) y z a this,
        dens_smul (pw_nice hf σ₀), norm_mul, norm_sgn, mul_one, Complex.norm_natCast]
    have e2 : ∑ σ, dens y z a (pw σ f) x s = (K : ℝ) * dens y z a (pw σ₀ f) x s := by
      rw [← Equiv.sum_comp (Equiv.mulLeft σ₀)]
      have : ∀ h : Equiv.Perm ι, dens y z a (pw (σ₀ * h) f) x s
          = if (∀ i, side (h i) = side i) then dens y z a (pw σ₀ f) x s else 0 := by
        intro h
        have h1 : dens y z a (pw (σ₀ * h) f) x s
            = dens y z a (fun u s => ((Equiv.Perm.sign (σ₀ * h) : ℤ) : ℂ) * pw (σ₀ * h) f u s) x s := by
          rw [dens_smul (pw_nice hf (σ₀ * h)), norm_sgn, one_pow, one_mul]
        rw [h1]
        split_ifs with hs
        · rw [dens_congr (g := fun u s => ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * pw σ₀ f u s) y z a,
            dens_smul (pw_nice hf σ₀), norm_sgn, one_pow, one_mul]
          filter_upwards [hl] with u hu
          rw [hu s h, if_pos hs]
        · refine dens_zero y z a ?_
          filter_upwards [hl] with u hu
          rw [hu s h, if_neg hs]
      simp only [Equiv.coe_mulLeft, this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e1, e2]; ring
  · push Not at h0
    have hz : ∀ σ : Equiv.Perm ι, ∀ᶠ u in 𝓝 x, ∀ s, pw σ f u s = 0 := fun σ =>
      asym_zero hB hc σ x (by push Not; exact h0 σ)
    rw [dens_zero y z a, Finset.sum_eq_zero, mul_zero]
    · intro σ _
      refine dens_zero y z a ?_
      filter_upwards [hz σ] with u hu using hu s
    · filter_upwards [Filter.eventually_all.2 hz] with u hu
      unfold asym
      exact Finset.sum_eq_zero fun σ _ => by rw [hu σ s, mul_zero]

lemma asym_W {f : Wave ι} (hf : Nice f)
    (hH : ∀ h : Equiv.Perm ι, (∀ i, side (h i) = side i) → ∀ x s,
      f (x ∘ h) (s ∘ h) = ((Equiv.Perm.sign h : ℤ) : ℂ) * f x s)
    (hB : ∀ x s, f x s ≠ 0 → ∀ i, x i ∈ B (side i))
    (hc : ∀ b, IsClosed (B b)) (hd : Disjoint (B false) (B true))
    (y : κ → Space) (z : κ → ℕ) (a : ℝ) (h0 : W y z a f ≤ 0) :
    W y z a (asym f) ≤ 0 := by
  have e : W y z a (asym f)
      = ((Finset.univ.filter fun h : Equiv.Perm ι => ∀ i, side (h i) = side i).card : ℝ)
        * ∑ σ : Equiv.Perm ι, W y z a (pw σ f) := by
    show ∑ s, ∫ x, dens y z a (asym f) x s = _
    simp only [asym_dens hf hH hB hc hd]
    have : ∀ σ : Equiv.Perm ι, W y z a (pw σ f) = ∑ s, ∫ x, dens y z a (pw σ f) x s := fun _ => rfl
    simp only [this]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, integral_finsetSum]
    exact fun σ _ => (pw_nice hf σ).dens_int y z a s
  rw [e]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun σ _ => ?_)
  rw [W_pw hf]; exact h0

lemma asym_ne {f : Wave ι}
    (hH : ∀ h : Equiv.Perm ι, (∀ i, side (h i) = side i) → ∀ x s,
      f (x ∘ h) (s ∘ h) = ((Equiv.Perm.sign h : ℤ) : ℂ) * f x s)
    (hB : ∀ x s, f x s ≠ 0 → ∀ i, x i ∈ B (side i))
    (hc : ∀ b, IsClosed (B b)) (hd : Disjoint (B false) (B true))
    (hn : ∃ x s, f x s ≠ 0) : ∃ x s, asym f x s ≠ 0 := by
  obtain ⟨x, s, h⟩ := hn
  refine ⟨x, s, ?_⟩
  have hl := (asym_local hH hB hc hd 1 x (fun i => hB x s h i)).self_of_nhds s
  have hl' : ∀ h : Equiv.Perm ι, ((Equiv.Perm.sign h : ℤ) : ℂ) * pw h f x s
        = if (∀ i, side (h i) = side i) then ((Equiv.Perm.sign (1 : Equiv.Perm ι) : ℤ) : ℂ) * pw 1 f x s
          else 0 := by
    intro h
    have := hl h
    rwa [one_mul] at this
  unfold asym
  rw [Finset.sum_congr rfl fun h _ => hl' h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ ?_
  · rw [Nat.cast_ne_zero]
    exact Finset.card_ne_zero.2 ⟨1, by simp⟩
  · simpa [pw_apply] using h

end antisym

section geometry

lemma rot_iso (U : SO3) : ∃ A : Space ≃ₗᵢ[ℝ] Space, ∀ v, A v = rot U v := by
  have hU : U.1.transpose * U.1 = 1 := by
    have h := (Matrix.mem_specialOrthogonalGroup_iff.1 U.2).1
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 h
  have hn : ∀ v : Space, ‖Matrix.toEuclideanLin U.1 v‖ = ‖v‖ := by
    intro v
    have h1 : ‖Matrix.toEuclideanLin U.1 v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have e1 : ∑ i, (Matrix.toEuclideanLin U.1 v) i ^ 2
          = (U.1.mulVec v.ofLp) ⬝ᵥ (U.1.mulVec v.ofLp) := by
        simp [dotProduct, sq, Matrix.toEuclideanLin_apply]
      have e2 : ∑ i, v i ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by simp [dotProduct, sq]
      rw [e1, e2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨Matrix.toEuclideanLin U.1, hn⟩ rfl, fun v => ?_⟩
  rfl

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]

lemma sum_bd {α β : Type} [Fintype α] [Fintype β] (n : α → β → ℝ) (w : β → ℕ) {d : ℝ} (hd : 0 < d)
    (h : ∀ i l, d ≤ n i l) :
    ∑ i, ∑ l, (w l : ℝ) / n i l ≤ Fintype.card α * (∑ l, (w l : ℝ)) / d := by
  calc ∑ i, ∑ l, (w l : ℝ) / n i l ≤ ∑ _i : α, ∑ l, (w l : ℝ) / d := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        exact div_le_div_of_nonneg_left (by positivity) hd (h i l)
    _ = _ := by
        simp only [← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma inter_lower (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ)
    (x₁ : ι₁ → Space) (x₂ : ι₂ → Space) {d : ℝ} (hd : 0 < d)
    (h1 : ∀ i l, d ≤ ‖x₁ i - y₂ l‖) (h2 : ∀ j m, d ≤ ‖x₂ j - y₁ m‖) :
    -((Fintype.card ι₁ * (∑ l, (z₂ l : ℝ)) + Fintype.card ι₂ * (∑ m, (z₁ m : ℝ))) / d)
      ≤ inter y₁ y₂ z₁ z₂ x₁ x₂ := by
  have a1 := sum_bd (fun i l => ‖x₁ i - y₂ l‖) z₂ hd h1
  have a2 := sum_bd (fun i l => ‖x₂ i - y₁ l‖) z₁ hd h2
  have a3 : 0 ≤ ∑ i, ∑ j, 1 / ‖x₁ i - x₂ j‖ := by positivity
  have a4 : 0 ≤ ∑ m, ∑ l, (z₁ m : ℝ) * (z₂ l : ℝ) / ‖y₁ m - y₂ l‖ := by positivity
  unfold inter
  rw [add_div]
  linarith

lemma inter_upper (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ)
    (x₁ : ι₁ → Space) (x₂ : ι₂ → Space) {d : ℝ} (hd : 0 < d)
    (h1 : ∀ i j, d ≤ ‖x₁ i - x₂ j‖) (h2 : ∀ m l, d ≤ ‖y₁ m - y₂ l‖) :
    inter y₁ y₂ z₁ z₂ x₁ x₂
      ≤ (Fintype.card ι₁ * Fintype.card ι₂ + (∑ m, (z₁ m : ℝ)) * (∑ l, (z₂ l : ℝ))) / d := by
  have a1 : 0 ≤ ∑ i, ∑ l, (z₂ l : ℝ) / ‖x₁ i - y₂ l‖ := by positivity
  have a2 : 0 ≤ ∑ j, ∑ m, (z₁ m : ℝ) / ‖x₂ j - y₁ m‖ := by positivity
  have a3 := sum_bd (fun i j => ‖x₁ i - x₂ j‖) (fun _ => 1) hd h1
  simp only [Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at a3
  have a4 : ∑ m, ∑ l, (z₁ m : ℝ) * (z₂ l : ℝ) / ‖y₁ m - y₂ l‖
      ≤ (∑ m, (z₁ m : ℝ)) * (∑ l, (z₂ l : ℝ)) / d := by
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    exact div_le_div_of_nonneg_left (by positivity) hd (h2 m l)
  unfold inter
  rw [add_div]
  linarith

lemma fin_rad {α : Type} [Fintype α] (y : α → Space) : ∃ r : ℝ, 0 ≤ r ∧ ∀ m, ‖y m‖ ≤ r :=
  ⟨∑ m, ‖y m‖, by positivity, fun m =>
    Finset.single_le_sum (f := fun m => ‖y m‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ m)⟩

lemma supp_rad {f : Wave ι₁} (hf : Nice f) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x s, f x s ≠ 0 → ∀ i, ‖x i‖ ≤ r := by
  have h : ∀ s, ∃ r : ℝ, 0 ≤ r ∧ ∀ x, f x s ≠ 0 → ‖x‖ ≤ r := by
    intro s
    obtain ⟨r, hr⟩ := (hf.2 s).isBounded.subset_closedBall 0
    refine ⟨max r 0, le_max_right _ _, fun x hx => ?_⟩
    have := hr (subset_tsupport (fun x => f x s) hx)
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  choose r hr0 hr using h
  refine ⟨∑ s, r s, Finset.sum_nonneg fun s _ => hr0 s, fun x s hx i => ?_⟩
  exact (norm_le_pi_norm x i).trans ((hr s x hx).trans
    (Finset.single_le_sum (f := r) (fun s _ => hr0 s) (Finset.mem_univ s)))

/-- lower bounds are invariant under rigid motions -/
lemma lower_move {N : ℕ} {y : κ₁ → Space} (hy : Function.Injective y) {z : κ₁ → ℕ} {a : ℝ}
    (h : (a : EReal) ≤ groundEnergy N y z) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space)
    {g : Wave (Fin N)} (hg : Nice g) (ha : Anti g) :
    0 ≤ W (fun m => A (y m) + v) z a g := by
  rw [← W_pull hg (Equiv.refl _)]
  exact ground_lower hy h (hg.pull _ _ _) (ha.pull _ _ _)

/-- moving a wave -/
lemma upper_move {f : Wave ι₁} (hf : Nice f) (ha : Anti f) (hn : ∃ x s, f x s ≠ 0) {r : ℝ}
    (hr : ∀ x s, f x s ≠ 0 → ∀ i, ‖x i‖ ≤ r) (y : κ₁ → Space) (z : κ₁ → ℕ) (b : ℝ)
    (h : W y z b f ≤ 0) (A : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    ∃ g : Wave ι₁, Nice g ∧ Anti g ∧ (∃ x s, g x s ≠ 0) ∧ W (fun m => A (y m) + v) z b g ≤ 0 ∧
      ∀ x s, g x s ≠ 0 → ∀ i, ‖x i - v‖ ≤ r := by
  refine ⟨pull (Equiv.refl _) A.symm (-(A.symm v)) f, hf.pull _ _ _, ha.pull _ _ _,
    pull_ne hn _ _ _, ?_, ?_⟩
  · rw [W_pull hf]
    simpa using h
  · intro x s hx i
    have := hr _ _ hx i
    simp only [Equiv.refl_apply, ← sub_eq_add_neg, ← map_sub, LinearIsometryEquiv.norm_map] at this
    exact this

/-- product wave -/
noncomputable def prd (f : Wave ι₁) (g : Wave ι₂) : Wave (ι₁ ⊕ ι₂) :=
  fun x s => f (fun i => x (Sum.inl i)) (fun i => s (Sum.inl i))
    * g (fun i => x (Sum.inr i)) (fun i => s (Sum.inr i))

lemma prd_nice {f : Wave ι₁} {g : Wave ι₂} (hf : Nice f) (hg : Nice g) : Nice (prd f g) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · refine ((hf.1 _).comp ?_).mul ((hg.1 _).comp ?_)
    · exact contDiff_pi.2 fun i => contDiff_apply ℝ Space (Sum.inl i)
    · exact contDiff_pi.2 fun i => contDiff_apply ℝ Space (Sum.inr i)
  · have hc : Continuous (fun p : (ι₁ → Space) × (ι₂ → Space) => (Sum.elim p.1 p.2 : ι₁ ⊕ ι₂ → Space)) := by
      refine continuous_pi fun i => ?_
      cases i <;> simp <;> fun_prop
    refine HasCompactSupport.intro (((hf.2 (fun i => s (Sum.inl i))).prod
      (hg.2 (fun i => s (Sum.inr i)))).image hc) fun x hx => ?_
    by_contra h0
    refine hx ⟨(fun i => x (Sum.inl i), fun i => x (Sum.inr i)),
      ⟨subset_tsupport _ (left_ne_zero_of_mul h0), subset_tsupport _ (right_ne_zero_of_mul h0)⟩, ?_⟩
    ext i : 1; cases i <;> rfl

lemma prd_H {f : Wave ι₁} {g : Wave ι₂} (hf : Anti f) (hg : Anti g) (h : Equiv.Perm (ι₁ ⊕ ι₂))
    (hh : ∀ i, Sum.isRight (h i) = Sum.isRight i) (x s) :
    prd f g (x ∘ h) (s ∘ h) = ((Equiv.Perm.sign h : ℤ) : ℂ) * prd f g x s := by
  have h1 : h ∈ (Equiv.Perm.sumCongrHom ι₁ ι₂).range := by
    refine Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
    rintro _ ⟨i, rfl⟩
    have := hh (Sum.inl i)
    cases h2 : h (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j => rw [h2] at this; simp at this
  obtain ⟨⟨p, q⟩, rfl⟩ := h1
  have e1 := hf p (fun i => x (Sum.inl i)) (fun i => s (Sum.inl i))
  have e2 := hg q (fun i => x (Sum.inr i)) (fun i => s (Sum.inr i))
  have e3 : prd f g (x ∘ (Equiv.Perm.sumCongrHom ι₁ ι₂ (p, q))) (s ∘ (Equiv.Perm.sumCongrHom ι₁ ι₂ (p, q)))
      = f ((fun i => x (Sum.inl i)) ∘ p) ((fun i => s (Sum.inl i)) ∘ p)
        * g ((fun i => x (Sum.inr i)) ∘ q) ((fun i => s (Sum.inr i)) ∘ q) := rfl
  rw [e3, e1, e2, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sign_sumCongr]
  unfold prd
  push_cast
  ring

lemma prd_W {f : Wave ι₁} {g : Wave ι₂} (hf : Nice f) (hg : Nice g)
    (y₁ : κ₁ → Space) (y₂ : κ₂ → Space) (z₁ : κ₁ → ℕ) (z₂ : κ₂ → ℕ) (a a₁ a₂ : ℝ)
    (h1 : W y₁ z₁ a₁ f ≤ 0) (h2 : W y₂ z₂ a₂ g ≤ 0)
    (hI : ∀ x₁ x₂ s₁ s₂, f x₁ s₁ ≠ 0 → g x₂ s₂ ≠ 0 → inter y₁ y₂ z₁ z₂ x₁ x₂ ≤ a - a₁ - a₂) :
    W (Sum.elim y₁ y₂) (Sum.elim z₁ z₂) a (prd f g) ≤ 0 := by
  have := split_W (prd_nice hf hg) (-1) a a₁ a₂ y₁ y₂ z₁ z₂ ?_ ?_ ?_
  · linarith
  · intro x₂ s₂
    have e : sl1 (prd f g) x₂ s₂ = fun x s => g x₂ s₂ * f x s := by
      ext x s; exact mul_comm _ _
    rw [e, W_smul hf]
    nlinarith [sq_nonneg ‖g x₂ s₂‖]
  · intro x₁ s₁
    have e : sl2 (prd f g) x₁ s₁ = fun x s => f x₁ s₁ * g x s := rfl
    rw [e, W_smul hg]
    nlinarith [sq_nonneg ‖f x₁ s₁‖]
  · intro x₁ x₂ s h
    have := hI x₁ x₂ _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    linarith

end geometry

section bounds
variable {M₁ M₂ : ℕ}

lemma nuclei_eq (y₁ : Fin M₁ → Space) (y₂ : Fin M₂ → Space) (τ : Placement) :
    ∃ A₁ A₂ : Space ≃ₗᵢ[ℝ] Space, nuclei y₁ y₂ τ = Sum.elim (fun m => A₁ (y₁ m) + 0)
      (fun m => A₂ (y₂ m) + EuclideanSpace.single 0 (τ.1 : ℝ)) := by
  obtain ⟨A₁, h1⟩ := rot_iso τ.2.1
  obtain ⟨A₂, h2⟩ := rot_iso τ.2.2
  refine ⟨A₁, A₂, ?_⟩
  simp only [nuclei, h1, h2, add_zero]

lemma upper {N₁ N₂ : ℕ} (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ)
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) {b₁ b₂ δ : ℝ} (hδ : 0 < δ)
    (h1 : groundEnergy N₁ y₁ z₁ < b₁) (h2 : groundEnergy N₂ y₂ z₂ < b₂) :
    ∃ R : ℝ, ∀ τ : Placement, R ≤ (τ.1 : ℝ) →
      placementEnergy (N₁ + N₂) y₁ z₁ y₂ z₂ τ ≤ ((b₁ + b₂ + δ : ℝ) : EReal) := by
  obtain ⟨f, f1, f2, f3, f4⟩ := ground_exists hy₁ h1
  obtain ⟨g, g1, g2, g3, g4⟩ := ground_exists hy₂ h2
  obtain ⟨r1, r10, hr1⟩ := supp_rad f1
  obtain ⟨r2, r20, hr2⟩ := supp_rad g1
  obtain ⟨r3, r30, hr3⟩ := fin_rad y₁
  obtain ⟨r4, r40, hr4⟩ := fin_rad y₂
  set Q : ℝ := (Fintype.card (Fin N₁) * Fintype.card (Fin N₂)
    + (∑ m, (z₁ m : ℝ)) * (∑ l, (z₂ l : ℝ))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set r := r1 + r2 + r3 + r4 with hr
  refine ⟨2 * r + (Q / δ + 1), fun τ hτ => ?_⟩
  obtain ⟨A₁, A₂, hN⟩ := nuclei_eq y₁ y₂ τ
  set v : Space := EuclideanSpace.single 0 (τ.1 : ℝ) with hv
  have hvn : ‖v‖ = (τ.1 : ℝ) := by
    rw [hv, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos τ.1.2]
  set d : ℝ := Q / δ + 1 with hd
  have hd0 : 0 < d := by positivity
  have far : ∀ p q : Space, ‖p‖ ≤ r → ‖q - v‖ ≤ r → d ≤ ‖p - q‖ := by
    intro p q hp hq
    have e : v = p - (p - q) - (q - v) := by abel
    have : ‖v‖ ≤ ‖p‖ + ‖p - q‖ + ‖q - v‖ := by
      conv_lhs => rw [e]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    linarith
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := upper_move f1 f2 f3 (r := r)
    (fun x s h i => (hr1 x s h i).trans (by linarith)) y₁ z₁ b₁ f4 A₁ 0
  obtain ⟨G, G1, G2, G3, G4, G5⟩ := upper_move g1 g2 g3 (r := r)
    (fun x s h i => (hr2 x s h i).trans (by linarith)) y₂ z₂ b₂ g4 A₂ v
  simp only [sub_zero] at F5
  have n1 : ∀ m, ‖A₁ (y₁ m) + 0‖ ≤ r := by
    intro m; rw [add_zero, LinearIsometryEquiv.norm_map]; linarith [hr3 m]
  have n2 : ∀ m, ‖A₂ (y₂ m) + v - v‖ ≤ r := by
    intro m; rw [add_sub_cancel_right, LinearIsometryEquiv.norm_map]; linarith [hr4 m]
  have hinj : Function.Injective (nuclei y₁ y₂ τ) := by
    rw [hN]
    refine Function.Injective.sumElim ?_ ?_ ?_
    · intro a b h; exact hy₁ (A₁.injective (by simpa using h))
    · intro a b h; exact hy₂ (A₂.injective (by simpa using h))
    · intro a b h
      have := far _ _ (n1 a) (n2 b)
      rw [h, sub_self, norm_zero] at this
      linarith
  have hQd : Q / d ≤ δ := by
    rw [div_le_iff₀ hd0, hd]
    have : δ * (Q / δ + 1) = Q + δ := by field_simp
    linarith
  have hW := prd_W F1 G1 _ _ z₁ z₂ (b₁ + b₂ + δ) b₁ b₂ F4 G4 (by
    intro x₁ x₂ s₁ s₂ h3 h4
    have := inter_upper (fun m => A₁ (y₁ m) + 0) (fun m => A₂ (y₂ m) + v) z₁ z₂ x₁ x₂ hd0
      (fun i j => far _ _ (F5 _ _ h3 i) (G5 _ _ h4 j)) (fun m l => far _ _ (n1 m) (n2 l))
    linarith)
  rw [← hN] at hW
  have hH := prd_H F2 G2
  have hB : ∀ x s, prd F G x s ≠ 0 → ∀ i, x i ∈
      (fun b : Bool => if b then Metric.closedBall v r else Metric.closedBall (0 : Space) r)
        (Sum.isRight i) := by
    intro x s h i
    cases i with
    | inl i => simpa using F5 _ _ (left_ne_zero_of_mul h) i
    | inr i => simpa [dist_eq_norm] using G5 _ _ (right_ne_zero_of_mul h) i
  have hc : ∀ b : Bool, IsClosed
      ((fun b : Bool => if b then Metric.closedBall v r else Metric.closedBall (0 : Space) r) b) := by
    intro b; cases b <;> simp [Metric.isClosed_closedBall]
  have hdis : Disjoint
      ((fun b : Bool => if b then Metric.closedBall v r else Metric.closedBall (0 : Space) r) false)
      ((fun b : Bool => if b then Metric.closedBall v r else Metric.closedBall (0 : Space) r) true) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [if_true, Bool.false_eq_true, if_false, mem_closedBall_zero_iff, mem_closedBall_iff_norm] at hp hq
    have := far p p (by simpa using hp) hq
    rw [sub_self, norm_zero] at this
    linarith
  have hne : ∃ x s, prd F G x s ≠ 0 := by
    obtain ⟨x₁, s₁, h3⟩ := F3
    obtain ⟨x₂, s₂, h4⟩ := G3
    exact ⟨Sum.elim x₁ x₂, Sum.elim s₁ s₂, mul_ne_zero h3 h4⟩
  have P1 := asym_W (prd_nice F1 G1) hH hB hc hdis _ _ _ hW
  have P2 := asym_ne hH hB hc hdis hne
  have P3 := asym_nice (prd_nice F1 G1)
  have P4 := asym_anti (prd F G)
  refine ground_upper hinj (P3.pull finSumFinEquiv.symm.symm (LinearIsometryEquiv.refl ℝ Space) 0)
    (P4.pull _ _ _) (pull_ne P2 _ _ _) ?_
  rw [W_pull P3]
  simpa using P1

lemma ereal_split {A : ℝ} {x y : EReal} (h : (A : EReal) < x + y) :
    ∃ a b : ℝ, (a : EReal) ≤ x ∧ (b : EReal) ≤ y ∧ A ≤ a + b := by
  by_contra hc
  push Not at hc
  refine absurd (EReal.add_le_of_forall_lt (c := (A : EReal)) fun a ha b hb => ?_) (not_le.2 h)
  induction a with
  | bot => simp
  | top => exact absurd ha (by simp)
  | coe a =>
    induction b with
    | bot => simp
    | top => exact absurd hb (by simp)
    | coe b =>
      have := hc a b ha.le hb.le
      exact_mod_cast this.le

lemma e_split {N : ℕ} (a : Fin N → Bool) : ∃ (N₁ N₂ : ℕ) (e : Fin N₁ ⊕ Fin N₂ ≃ Fin N),
    N₁ + N₂ = N ∧ (∀ i, a (e (Sum.inl i)) = false) ∧ ∀ i, a (e (Sum.inr i)) = true := by
  let e0 := Equiv.sumCompl (fun i : Fin N => a i = false)
  let e1 := (Fintype.equivFin {i : Fin N // a i = false})
  let e2 := (Fintype.equivFin {i : Fin N // ¬ a i = false})
  let e := (e1.symm.sumCongr e2.symm).trans e0
  refine ⟨_, _, e, ?_, fun i => ?_, fun i => ?_⟩
  · simpa using Fintype.card_congr e
  · exact (e1.symm i).2
  · have h := (e2.symm i).2
    rw [Bool.not_eq_false] at h
    exact h

lemma lower {N : ℕ} (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ)
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) {A δ : ℝ} (hδ : 0 < δ)
    (hA : (A : EReal) < dissociationEnergy N y₁ z₁ y₂ z₂) :
    ∃ R : ℝ, ∀ τ : Placement, R ≤ (τ.1 : ℝ) →
      ((A - δ : ℝ) : EReal) ≤ placementEnergy N y₁ z₁ y₂ z₂ τ := by
  obtain ⟨c, C, hC0, c1, c2, c3, c4, c5⟩ := cutoff
  obtain ⟨r3, r30, hr3⟩ := fin_rad y₁
  obtain ⟨r4, r40, hr4⟩ := fin_rad y₂
  set r := r3 + r4 with hr
  set Q : ℝ := N * (∑ l, (z₂ l : ℝ)) + N * (∑ m, (z₁ m : ℝ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set K : ℝ := (Fintype.card (Fin N → Bool) * (Fintype.card (Fin N) * 3)) with hK
  have hK0 : 0 ≤ K := by positivity
  set d : ℝ := 2 * Q / δ + 1 with hd
  have hd0 : 0 < d := by positivity
  refine ⟨3 * (r + d) + (2 * (K * C ^ 2) / δ + 1), fun τ hτ => ?_⟩
  obtain ⟨A₁, A₂, hN⟩ := nuclei_eq y₁ y₂ τ
  set L : ℝ := (τ.1 : ℝ) with hL
  have t0 : 0 ≤ 2 * (K * C ^ 2) / δ := by positivity
  have hL1 : 3 * (r + d) ≤ L := by linarith
  have hL2 : 2 * (K * C ^ 2) / δ + 1 ≤ L := by nlinarith
  have hL0 : 0 < L := τ.1.2
  have hL3 : 1 ≤ L := by linarith
  have hQd : Q / d ≤ δ / 2 := by
    rw [div_le_iff₀ hd0, hd]
    have : δ / 2 * (2 * Q / δ + 1) = Q + δ / 2 := by field_simp
    linarith
  have hKL : K * (C / L) ^ 2 ≤ δ / 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : 2 * (K * C ^ 2) ≤ δ * L := by
      have : 2 * (K * C ^ 2) / δ ≤ L := by linarith
      rw [div_le_iff₀ hδ] at this; linarith
    have h2 : L ≤ L ^ 2 := by nlinarith
    nlinarith
  refine le_ground fun _ ψ h1 h2 => ?_
  refine le_trans (Finset.sum_nonneg fun a _ => ?_)
    (ims c1 c2 c5 hL0 h1 (nuclei y₁ y₂ τ) (Sum.elim z₁ z₂) (A - δ / 2) (A - δ)
      (by rw [← hK]; linarith))
  obtain ⟨N₁, N₂, e, hNN, ea, eb⟩ := e_split a
  obtain ⟨a₁, a₂, ha₁, ha₂, hA'⟩ := ereal_split (hA.trans_le (iInf_le _ ⟨(N₁, N₂), hNN⟩))
  simp only at ha₁ ha₂
  have hg : Nice (loc c L a ψ) := loc_nice c1 L a h1
  have hW := W_pull hg e.symm (LinearIsometryEquiv.refl ℝ Space) 0 (nuclei y₁ y₂ τ)
    (Sum.elim z₁ z₂) (A - δ / 2)
  simp only [LinearIsometryEquiv.coe_refl, id_eq, add_zero] at hW
  rw [← hW, hN]
  have hN1 : (N₁ : ℝ) ≤ N := by exact_mod_cast (by omega : N₁ ≤ N)
  have hN2 : (N₂ : ℝ) ≤ N := by exact_mod_cast (by omega : N₂ ≤ N)
  set ψ' := pull e.symm (LinearIsometryEquiv.refl ℝ Space) 0 ψ with hψ'
  have p1 : Nice ψ' := h1.pull _ _ _
  have p2 : Anti ψ' := h2.pull _ _ _
  set g := pull e.symm (LinearIsometryEquiv.refl ℝ Space) 0 (loc c L a ψ) with hgdef
  have hgN : Nice g := hg.pull _ _ _
  have hg' : ∀ (x₁ : Fin N₁ → Space) (x₂ : Fin N₂ → Space) s, g (Sum.elim x₁ x₂) s
      = (((∏ i, c false (x₁ i 0 / L)) * ∏ i, c true (x₂ i 0 / L) : ℝ) : ℂ)
        * ψ' (Sum.elim x₁ x₂) s := by
    intro x₁ x₂ s
    simp only [hgdef, hψ', pull, loc, J, Complex.real_smul]
    congr 2
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp [ea, eb]
  have hfin := split_W hgN 1 (A - δ / 2) a₁ a₂ (fun m => A₁ (y₁ m) + 0)
    (fun m => A₂ (y₂ m) + EuclideanSpace.single 0 L) z₁ z₂ ?_ ?_ ?_
  · simpa using hfin
  · intro x₂ s₂
    rw [one_mul]
    refine lower_move hy₁ ha₁ A₁ 0 (hgN.sl1 x₂ s₂) ?_
    intro π x s
    have := p2.sl1 x₂ s₂ π x s
    simp only [sl1] at this ⊢
    rw [hg', hg', this]
    have e1 : ∏ i, c false ((x ∘ π) i 0 / L) = ∏ i, c false (x i 0 / L) :=
      Equiv.prod_comp π (fun i => c false (x i 0 / L))
    rw [e1]; ring
  · intro x₁ s₁
    rw [one_mul]
    refine lower_move hy₂ ha₂ A₂ _ (hgN.sl2 x₁ s₁) ?_
    intro π x s
    have := p2.sl2 x₁ s₁ π x s
    simp only [sl2] at this ⊢
    rw [hg', hg', this]
    have e1 : ∏ i, c true ((x ∘ π) i 0 / L) = ∏ i, c true (x i 0 / L) :=
      Equiv.prod_comp π (fun i => c true (x i 0 / L))
    rw [e1]; ring
  · intro x₁ x₂ s h
    rw [hg'] at h
    have h3 := left_ne_zero_of_mul h
    rw [Complex.ofReal_ne_zero] at h3
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    rw [Finset.prod_ne_zero_iff] at h4 h5
    have coord : ∀ p : Space, |p 0| ≤ ‖p‖ := fun p => by
      simpa using EuclideanSpace.norm_eq p ▸ (PiLp.norm_apply_le p 0)
    have g1 : ∀ i l, d ≤ ‖x₁ i - (A₂ (y₂ l) + EuclideanSpace.single 0 L)‖ := by
      intro i l
      have k1 : x₁ i 0 / L < 2 / 3 := by
        by_contra hh
        exact h4 i (Finset.mem_univ _) (c3 _ (not_lt.1 hh))
      rw [div_lt_iff₀ hL0] at k1
      have k2 := coord (x₁ i - (A₂ (y₂ l) + EuclideanSpace.single 0 L))
      have k3 := coord (A₂ (y₂ l))
      rw [LinearIsometryEquiv.norm_map] at k3
      have k4 := hr4 l
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply, if_true] at k2
      have k5 := (abs_le.1 k3).1
      have k6 := neg_abs_le (x₁ i 0 - (A₂ (y₂ l) 0 + L))
      linarith
    have g2 : ∀ i l, d ≤ ‖x₂ i - (A₁ (y₁ l) + 0)‖ := by
      intro i l
      have k1 : 1 / 3 < x₂ i 0 / L := by
        by_contra hh
        exact h5 i (Finset.mem_univ _) (c4 _ (not_lt.1 hh))
      rw [lt_div_iff₀ hL0] at k1
      rw [add_zero]
      have k2 := coord (x₂ i - A₁ (y₁ l))
      have k3 := coord (A₁ (y₁ l))
      rw [LinearIsometryEquiv.norm_map] at k3
      have k4 := hr3 l
      simp only [PiLp.sub_apply] at k2
      have k5 := (abs_le.1 k3).2
      have k6 := le_abs_self (x₂ i 0 - A₁ (y₁ l) 0)
      linarith
    have hi := inter_lower (fun m => A₁ (y₁ m) + 0) (fun m => A₂ (y₂ m) + EuclideanSpace.single 0 L)
      z₁ z₂ x₁ x₂ hd0 g1 g2
    have hq : (Fintype.card (Fin N₁) * (∑ l, (z₂ l : ℝ)) + Fintype.card (Fin N₂) * (∑ m, (z₁ m : ℝ))) / d
        ≤ Q / d := by
      rw [hQ, Fintype.card_fin, Fintype.card_fin]
      gcongr
    linarith

end bounds

section so3

noncomputable def circ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : Circle :=
  ⟨⟨c, s⟩, by
    rw [Submonoid.unitSphere, ← Submonoid.mem_carrier]
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_mk]
    linarith⟩

lemma circ_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

noncomputable def Rz (z : Circle) : SO3 :=
  ⟨!![(z : ℂ).re, -(z : ℂ).im, 0; (z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1], by
    have h := circ_sq z
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose] <;> nlinarith
    · simp [Matrix.det_fin_three]; nlinarith⟩

noncomputable def Rx (z : Circle) : SO3 :=
  ⟨!![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re], by
    have h := circ_sq z
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose] <;> nlinarith
    · simp [Matrix.det_fin_three]; nlinarith⟩

lemma joined_of (R : Circle → SO3) (hc : Continuous R) (h1 : R 1 = 1) (z : Circle) :
    Joined (1 : SO3) (R z) := by
  have := (PathConnectedSpace.joined (1 : Circle) z).map hc
  rwa [h1] at this

lemma cRe : Continuous fun z : Circle => (z : ℂ).re := Complex.continuous_re.comp continuous_subtype_val
lemma cIm : Continuous fun z : Circle => (z : ℂ).im := Complex.continuous_im.comp continuous_subtype_val

lemma joined_Rz (z : Circle) : Joined (1 : SO3) (Rz z) := by
  refine joined_of Rz (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) ?_ z
  · fin_cases i <;> fin_cases j <;> simp <;>
      first | exact cRe | exact cIm | exact cIm.neg | exact continuous_const
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rz]

lemma joined_Rx (z : Circle) : Joined (1 : SO3) (Rx z) := by
  refine joined_of Rx (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) ?_ z
  · fin_cases i <;> fin_cases j <;> simp <;>
      first | exact cRe | exact cIm | exact cIm.neg | exact continuous_const
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Rx]

lemma joined_cancel {a g : SO3} (ha : Joined 1 a) (h : Joined 1 (a * g)) : Joined 1 g := by
  have h1 := h.map (continuous_const_mul a⁻¹)
  have h2 := ha.map (continuous_const_mul a⁻¹)
  simp only [mul_one, inv_mul_cancel, inv_mul_cancel_left] at h1 h2
  exact h2.symm.trans h1

/-- a plane rotation which kills the first coordinate -/
lemma givens (p q : ℝ) : ∃ z : Circle, (z : ℂ).re * p - (z : ℂ).im * q = 0 ∧
    0 ≤ (z : ℂ).im * p + (z : ℂ).re * q := by
  by_cases h : p ^ 2 + q ^ 2 = 0
  · have hp : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact ⟨1, by simp [hp, hq], by simp [hp, hq]⟩
  · have h0 : 0 < p ^ 2 + q ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := Real.sqrt (p ^ 2 + q ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hr2 : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt h0.le
    refine ⟨circ (q / r) (p / r) ?_, ?_, ?_⟩
    · field_simp; linarith
    · show q / r * p - p / r * q = 0
      ring
    · show 0 ≤ p / r * p + q / r * q
      have : p / r * p + q / r * q = (p ^ 2 + q ^ 2) / r := by ring
      rw [this]; positivity

lemma so3_rows (g : SO3) : g.1 * g.1.transpose = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 h
lemma so3_cols (g : SO3) : g.1.transpose * g.1 = 1 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 h

lemma joined_axis (g : SO3) (h02 : g.1 0 2 = 0) (h12 : g.1 1 2 = 0) (h22 : g.1 2 2 = 1) :
    Joined 1 g := by
  have e1 := congrFun (congrFun (so3_rows g) 2) 2
  have e2 := congrFun (congrFun (so3_cols g) 0) 0
  have e3 := congrFun (congrFun (so3_cols g) 1) 1
  have e4 := (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h02, h12, h22,
    Matrix.one_apply_eq] at e1 e2 e3
  have h20 : g.1 2 0 = 0 := by nlinarith [sq_nonneg (g.1 2 0), sq_nonneg (g.1 2 1)]
  have h21 : g.1 2 1 = 0 := by nlinarith [sq_nonneg (g.1 2 0), sq_nonneg (g.1 2 1)]
  rw [Matrix.det_fin_three] at e4
  simp only [h02, h12, h22, h20, h21] at e2 e3 e4
  have hs : (g.1 0 0 - g.1 1 1) ^ 2 + (g.1 0 1 + g.1 1 0) ^ 2 = 0 := by nlinarith
  have ha : g.1 1 1 = g.1 0 0 := by
    nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]
  have hb : g.1 0 1 = -g.1 1 0 := by
    nlinarith [sq_nonneg (g.1 0 0 - g.1 1 1), sq_nonneg (g.1 0 1 + g.1 1 0)]
  have : g = Rz (circ (g.1 0 0) (g.1 1 0) (by nlinarith)) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rz, circ, h02, h12, h22, h20, h21, ha, hb]
  rw [this]
  exact joined_Rz _

lemma joined_one (g : SO3) : Joined 1 g := by
  obtain ⟨z, hz, -⟩ := givens (g.1 0 2) (g.1 1 2)
  refine joined_cancel (joined_Rz z) ?_
  set g1 := Rz z * g with hg1
  have a1 : g1.1 0 2 = 0 := by
    have m : g1.1 = (Rz z).1 * g.1 := rfl
    rw [m]; simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]
    linarith
  obtain ⟨w, hw, hw'⟩ := givens (g1.1 1 2) (g1.1 2 2)
  refine joined_cancel (joined_Rx w) ?_
  set g2 := Rx w * g1 with hg2
  have m : g2.1 = (Rx w).1 * g1.1 := rfl
  have b0 : g2.1 0 2 = 0 := by
    rw [m]; simp [Rx, Matrix.mul_apply, Fin.sum_univ_three, a1]
  have b1 : g2.1 1 2 = 0 := by
    rw [m]; simp [Rx, Matrix.mul_apply, Fin.sum_univ_three]; linarith
  have b2 : 0 ≤ g2.1 2 2 := by
    rw [m]; simp [Rx, Matrix.mul_apply, Fin.sum_univ_three]; linarith
  have e2 := congrFun (congrFun (so3_cols g2) 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, b0, b1,
    Matrix.one_apply_eq] at e2
  exact joined_axis g2 b0 b1 (by nlinarith)

lemma placement_joined (τ₀ τ₁ : Placement) : Joined τ₀ τ₁ := by
  have h : ∀ a b : SO3, Joined a b := fun a b => (joined_one a).symm.trans (joined_one b)
  have h0 : Joined τ₀.1 τ₁.1 := by
    have := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, mem_Ioi.2 one_pos⟩)
    exact PathConnectedSpace.joined _ _
  exact ⟨h0.somePath.prod ((h _ _).somePath.prod (h _ _).somePath)⟩

end so3

section fin
variable {M₁ M₂ : ℕ}

lemma ground_lt_top {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {y : κ → Space}
    (hy : Function.Injective y) (z : κ → ℕ) {g : Wave (Fin N)} (hg : Nice g) (ha : Anti g)
    (hn : ∃ x s, g x s ≠ 0) : groundEnergy N y z < ⊤ := by
  obtain ⟨x0, s0, h0⟩ := hn
  obtain ⟨c, hc, hs⟩ := normalize hg ha x0 s0 h0
  rw [groundEnergy, if_pos hy]
  exact (iInf_le _ ⟨_, hs⟩).trans_lt (EReal.coe_lt_top _)

lemma parts_exist {N₁ N₂ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {y : κ → Space} {z : κ → ℕ}
    (h : groundEnergy (N₁ + N₂) y z < ⊤) :
    (∃ g : Wave (Fin N₁), Nice g ∧ Anti g ∧ ∃ x s, g x s ≠ 0) ∧
    (∃ g : Wave (Fin N₂), Nice g ∧ Anti g ∧ ∃ x s, g x s ≠ 0) := by
  rw [groundEnergy] at h
  split_ifs at h with hy
  · obtain ⟨⟨ψ, hψ⟩, -⟩ := iInf_lt_iff.1 h
    have h1 : Nice ψ := ⟨hψ.smooth, hψ.compact⟩
    have h2 : Anti ψ := hψ.antisymm
    have p1 := h1.pull finSumFinEquiv.symm (LinearIsometryEquiv.refl ℝ Space) 0
    have p2 := h2.pull finSumFinEquiv.symm (LinearIsometryEquiv.refl ℝ Space) 0
    obtain ⟨x, s, h3⟩ := pull_ne (state_ne hψ) finSumFinEquiv.symm (LinearIsometryEquiv.refl ℝ Space) 0
    obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = Sum.elim x₁ x₂ :=
      ⟨fun i => x (Sum.inl i), fun i => x (Sum.inr i), by ext i : 1; cases i <;> rfl⟩
    obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, s = Sum.elim s₁ s₂ :=
      ⟨fun i => s (Sum.inl i), fun i => s (Sum.inr i), by ext i : 1; cases i <;> rfl⟩
    exact ⟨⟨_, p1.sl1 x₂ s₂, p2.sl1 x₂ s₂, x₁, s₁, h3⟩, ⟨_, p1.sl2 x₁ s₁, p2.sl2 x₁ s₁, x₂, s₂, h3⟩⟩
  · exact absurd h (lt_irrefl _)

lemma ereal_split' {x y c : EReal} (hx : x < ⊤) (hy : y < ⊤) (h : x + y < c) :
    ∃ a b δ : ℝ, 0 < δ ∧ x < a ∧ y < b ∧ ((a + b + δ : ℝ) : EReal) < c := by
  have : ∃ a' > x, ∃ b' > y, a' + b' < c := by
    by_contra hc
    push Not at hc
    exact absurd (EReal.le_add_of_forall_gt (Or.inr hy.ne) (Or.inl hx.ne) hc) (not_le.2 h)
  obtain ⟨a', ha, b', hb, hab⟩ := this
  have ha' : a' ≠ ⊥ := (bot_le.trans_lt ha).ne'
  have hb' : b' ≠ ⊥ := (bot_le.trans_lt hb).ne'
  induction a' with
  | bot => exact absurd rfl ha'
  | top => rw [EReal.top_add_of_ne_bot hb'] at hab; exact absurd hab (not_lt.2 le_top)
  | coe a =>
    induction b' with
    | bot => exact absurd rfl hb'
    | top => rw [EReal.add_top_of_ne_bot ha'] at hab; exact absurd hab (not_lt.2 le_top)
    | coe b =>
      obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hab
      have h1' : a + b < t := by exact_mod_cast h1
      refine ⟨a, b, t - (a + b), by linarith, ha, hb, ?_⟩
      rwa [show a + b + (t - (a + b)) = t by ring]

/-- cut a path at distance `R` -/
noncomputable def cutP {τ₀ τ₁ : Placement} (R : ℝ) (hR : 0 < R) (h0 : (τ₀.1 : ℝ) ≤ R)
    (h1 : (τ₁.1 : ℝ) ≤ R) (γ : Path τ₀ τ₁) : Path τ₀ τ₁ where
  toFun t := (⟨min ((γ t).1 : ℝ) R, lt_min (γ t).1.2 hR⟩, (γ t).2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp γ.continuous)
    exact ((continuous_subtype_val.comp (continuous_fst.comp γ.continuous))).min continuous_const
  source' := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [h0]
    · simp
  target' := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [h1]
    · simp

lemma path_bdd {τ₀ τ₁ : Placement} (γ : Path τ₀ τ₁) : ∃ C : ℝ, ∀ t, ((γ t).1 : ℝ) ≤ C := by
  have hc : Continuous fun t => ((γ t).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp γ.continuous)
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  exact ⟨C, fun t => hC ⟨t, rfl⟩⟩

end fin

theorem main_thm {M₁ M₂ : ℕ} (N : ℕ) (y₁ : Fin M₁ → Space) (z₁ : Fin M₁ → ℕ)
    (y₂ : Fin M₂ → Space) (z₂ : Fin M₂ → ℕ)
    (hy₁ : Function.Injective y₁) (hy₂ : Function.Injective y₂) (τ₀ τ₁ : Placement)
    (hb : max (placementEnergy N y₁ z₁ y₂ z₂ τ₀) (placementEnergy N y₁ z₁ y₂ z₂ τ₁)
      < passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁)
    (hne : passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁ ≠ dissociationEnergy N y₁ z₁ y₂ z₂) :
    ∃ (γ : ℕ → Path τ₀ τ₁) (C : ℝ),
      Filter.Tendsto (fun n => ⨆ t, placementEnergy N y₁ z₁ y₂ z₂ (γ n t)) Filter.atTop
        (𝓝 (passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁)) ∧
      ∀ n t, ((γ n t).1 : ℝ) ≤ C := by
  set E := placementEnergy N y₁ z₁ y₂ z₂ with hE
  set c := passLevel N y₁ z₁ y₂ z₂ τ₀ τ₁ with hc
  have hcle : ∀ γ : Path τ₀ τ₁, c ≤ ⨆ t, E (γ t) := fun γ => iInf_le _ γ
  have hc0 : c = sInf (range fun γ : Path τ₀ τ₁ => ⨆ t, E (γ t)) := rfl
  have hemp : Nonempty (Path τ₀ τ₁) := placement_joined τ₀ τ₁
  by_cases htop : c = ⊤
  · obtain ⟨γ⟩ := hemp
    obtain ⟨C, hC⟩ := path_bdd γ
    refine ⟨fun _ => γ, C, ?_, fun _ t => hC t⟩
    have : ⨆ t, E (γ t) = c := le_antisymm (htop ▸ le_top) (hcle γ)
    simp only [this]
    exact tendsto_const_nhds
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sInf
    (S := range fun γ : Path τ₀ τ₁ => ⨆ t, E (γ t)) (range_nonempty _) (OrderBot.bddBelow _)
  rw [← hc0] at hu
  choose γ hγ using hu'
  have hlim : Tendsto (fun n => ⨆ t, E (γ n t)) atTop (𝓝 c) := by
    refine hu.congr fun n => ?_
    exact (hγ n).symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_real_btwn.1 hq1
    have hpq : p < q := by exact_mod_cast hp2
    obtain ⟨R, hR⟩ := lower y₁ z₁ y₂ z₂ hy₁ hy₂ (sub_pos.2 hpq) hq2
    rw [sub_sub_cancel] at hR
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hp1)
    refine ⟨fun n => γ (n + n₀), R, hlim.comp (tendsto_add_atTop_nat n₀), fun n t => ?_⟩
    by_contra hcon
    have h1 := hR _ (not_le.1 hcon).le
    have h2 := hn₀ (n + n₀) (Nat.le_add_left _ _)
    exact absurd ((h1.trans (le_iSup (fun t => E (γ (n + n₀) t)) t)).trans_lt h2) (lt_irrefl _)
  · obtain ⟨⟨⟨N₁, N₂⟩, hNN⟩, hd⟩ := iInf_lt_iff.1 hgt
    simp only at hNN hd
    subst hNN
    have hfin : groundEnergy (N₁ + N₂) (nuclei y₁ y₂ τ₀) (Sum.elim z₁ z₂) < ⊤ :=
      ((le_max_left _ _).trans_lt hb).trans_le le_top
    obtain ⟨⟨g1, k1, k2, k3⟩, ⟨g2, l1, l2, l3⟩⟩ := parts_exist hfin
    obtain ⟨a, b, δ, hδ, ha, hb', hab⟩ := ereal_split' (ground_lt_top hy₁ z₁ k1 k2 k3)
      (ground_lt_top hy₂ z₂ l1 l2 l3) hd
    obtain ⟨R₀, hR₀⟩ := upper y₁ z₁ y₂ z₂ hy₁ hy₂ hδ ha hb'
    set R := max R₀ (max (τ₀.1 : ℝ) (τ₁.1 : ℝ)) with hR
    have r0 : (τ₀.1 : ℝ) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have r1 : (τ₁.1 : ℝ) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have rp : 0 < R := lt_of_lt_of_le τ₀.1.2 r0
    refine ⟨fun n => cutP R rp r0 r1 (γ n), R, ?_, fun n t => min_le_right _ _⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => hcle _) fun n => ?_
    refine iSup_le fun t => ?_
    by_cases ht : ((γ n t).1 : ℝ) ≤ R
    · have : cutP R rp r0 r1 (γ n) t = γ n t :=
        Prod.ext (Subtype.ext (min_eq_left ht)) rfl
      rw [this]
      exact le_iSup (fun t => E (γ n t)) t
    · have h1 := hR₀ (cutP R rp r0 r1 (γ n) t) (by
        have : ((cutP R rp r0 r1 (γ n) t).1 : ℝ) = R := min_eq_right (not_le.1 ht).le
        rw [this]; exact le_max_left _ _)
      exact (h1.trans hab.le).trans (hcle _)

end OMA.P_arxiv_1809_06110_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110_c2.main := by
  intro M₁ M₂ N y₁ z₁ y₂ z₂ hy₁ hy₂ τ₀ τ₁ _ _ hb hne
  exact OMA.P_arxiv_1809_06110_c2.main_thm N y₁ z₁ y₂ z₂ hy₁ hy₂ τ₀ τ₁ hb hne
