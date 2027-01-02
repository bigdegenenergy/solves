import OMAStatements.S_mo_31560_c3

/-!
Disproof of mo-31560-c3 (https://mathoverflow.net/questions/31560).
The hyperplane union definition M is reused from mo-31560-c2.

In C^2, let S0 = {(w, -1) : |w| = 1}. The union M(2, S0) = {z : |z_0| = |z_1|} is closed,
and its complement M(2, S0)^c = Upos U Uneg is the disjoint union of two open components
Upos = {|z_1| < |z_0|} and Uneg = {|z_0| < |z_1|}, each diffeomorphic to C^* x D.
Direct integration on radial homotopies and the exponential covering map shows that any
smooth closed 1-form on M(2, S0)^c with vanishing periods on the two loops (e^{it}, 0) and
(0, e^{it}) is exact, so H^1(M(2, S0)^c, C) embeds into C^2 and is finite-dimensional.
However, every logarithmic 1-form (a . dz) / (a . z) for a in S0 has equal periods 2 pi i
on both loops, whereas the closed 1-form equal to dz_0 / z_0 on Upos and 0 on Uneg has
periods (2 pi i, 0). Hence the logarithmic 1-forms do not span H^1(M(2, S0)^c, C).
-/

namespace OMA.P_mo_31560_c3

open Matrix OMA.S_mo_31560_c3

abbrev E2 := Fin 2 → ℂ

/-- The family of normals `(w, -1)` with `‖w‖ = 1` in `ℂ²`. -/
def S0 : Set E2 := {a | ∃ w : ℂ, ‖w‖ = 1 ∧ a = ![w, -1]}

def Upos : Set E2 := {z | ‖z 1‖ < ‖z 0‖}
def Uneg : Set E2 := {z | ‖z 0‖ < ‖z 1‖}

lemma dot_vec2 (a b x y : ℂ) : (![a, b] : E2) ⬝ᵥ ![x, y] = a * x + b * y := by
  simp [dotProduct, Fin.sum_univ_two]

lemma dot_vec2_right (a b : ℂ) (z : E2) : (![a, b] : E2) ⬝ᵥ z = a * z 0 + b * z 1 := by
  simp [dotProduct, Fin.sum_univ_two]

lemma M_S0_eq : M 2 S0 = {z : E2 | ‖z 0‖ = ‖z 1‖} := by
  ext z
  simp only [M, S0, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨a, ⟨w, hw, rfl⟩, hz⟩
    rw [dot_vec2_right] at hz
    have hz1 : z 1 = w * z 0 := by linear_combination -hz
    rw [hz1, norm_mul, hw, one_mul]
  · intro hnorm
    by_cases h0 : z 0 = 0
    · have h1 : z 1 = 0 := by
        rw [h0, norm_zero] at hnorm
        exact norm_eq_zero.mp hnorm.symm
      refine ⟨![1, -1], ⟨1, by simp, rfl⟩, ?_⟩
      rw [dot_vec2_right, h0, h1]; ring
    · refine ⟨![z 1 / z 0, -1], ⟨z 1 / z 0, ?_, rfl⟩, ?_⟩
      · rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (by intro h; exact h0 (norm_eq_zero.mp (hnorm.trans (norm_eq_zero.mpr h)))))]
      · rw [dot_vec2_right]
        field_simp [h0]
        ring

lemma compl_M_S0_eq : (M 2 S0)ᶜ = Upos ∪ Uneg := by
  ext z
  simp only [Set.mem_compl_iff, M_S0_eq, Set.mem_setOf_eq, Set.mem_union, Upos, Uneg]
  exact ne_iff_lt_or_gt.trans or_comm

lemma isOpen_Upos : IsOpen Upos :=
  isOpen_lt (continuous_norm.comp (continuous_apply 1)) (continuous_norm.comp (continuous_apply 0))

lemma isOpen_Uneg : IsOpen Uneg :=
  isOpen_lt (continuous_norm.comp (continuous_apply 0)) (continuous_norm.comp (continuous_apply 1))

lemma isClosed_M_S0 : IsClosed (M 2 S0) := by
  rw [M_S0_eq]
  exact isClosed_eq (continuous_norm.comp (continuous_apply 0))
    (continuous_norm.comp (continuous_apply 1))

lemma compl_M_S0_nonempty : (M 2 S0)ᶜ.Nonempty := by
  refine ⟨![1, 0], ?_⟩
  rw [compl_M_S0_eq]
  left
  simp [Upos]

lemma S0_ne_zero : ∀ a ∈ S0, a ≠ 0 := by
  rintro a ⟨w, -, rfl⟩ h
  have := congrFun h 1
  simp at this

lemma S0_distinct_hyp :
    ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b →
      {z : E2 | a ⬝ᵥ z = 0} ≠ {z : E2 | b ⬝ᵥ z = 0} := by
  rintro a ⟨w₁, -, rfl⟩ b ⟨w₂, -, rfl⟩ hne heq
  apply hne
  have hmem : (![1, w₁] : E2) ∈ {z : E2 | (![w₁, -1] : E2) ⬝ᵥ z = 0} := by
    simp [dot_vec2]
  rw [heq] at hmem
  simp only [Set.mem_setOf_eq, dot_vec2] at hmem
  have hw : w₁ = w₂ := by linear_combination -hmem
  subst hw
  rfl

lemma S0_infinite : S0.Infinite := by
  let f : ℝ → E2 := fun t => ![⟨t, Real.sqrt (1 - t ^ 2)⟩, -1]
  have hsub : f '' Set.Ioo (0 : ℝ) 1 ⊆ S0 := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, Real.sqrt (1 - t ^ 2)⟩, ?_, rfl⟩
    have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : ‖(⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith [Real.mul_self_sqrt hnn]
    nlinarith [norm_nonneg (⟨t, Real.sqrt (1 - t ^ 2)⟩ : ℂ)]
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ _ t₂ _ heq
    have h0 := congrFun heq 0
    simp only [f, Matrix.cons_val_zero] at h0
    exact congrArg Complex.re h0
  exact ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).image hinj).mono hsub

lemma dotCLM_apply (n : ℕ) (a v : Fin n → ℂ) : dotCLM n a v = a ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

/-- Smoothness upgrade from `HasFDerivAt` with smooth derivative on an open set. -/
lemma contDiffOn_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ z ∈ U, HasFDerivAt f (f' z) z) (hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' U) :
    ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  intro z hz
  refine (contDiffAt_infty.mpr fun n => ?_).contDiffWithinAt
  have hsucc : ContDiffAt ℝ (↑n + 1) f z :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨f', ⟨U, hU.mem_nhds hz, hf⟩,
        (hf'.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)⟩
  exact hsucc.of_le (by exact_mod_cast Nat.le_succ n)

/-! Loops and period functionals -/

noncomputable def γpos (t : ℝ) : E2 := ![Complex.exp (t * Complex.I), 0]
noncomputable def γpos' (t : ℝ) : E2 := ![Complex.I * Complex.exp (t * Complex.I), 0]
noncomputable def γneg (t : ℝ) : E2 := ![0, Complex.exp (t * Complex.I)]
noncomputable def γneg' (t : ℝ) : E2 := ![0, Complex.I * Complex.exp (t * Complex.I)]

lemma γpos_mem_Upos (t : ℝ) : γpos t ∈ Upos := by
  simp [γpos, Upos, Complex.norm_exp_ofReal_mul_I]

lemma γneg_mem_Uneg (t : ℝ) : γneg t ∈ Uneg := by
  simp [γneg, Uneg, Complex.norm_exp_ofReal_mul_I]

lemma γpos_mem (t : ℝ) : γpos t ∈ (M 2 S0)ᶜ := by
  rw [compl_M_S0_eq]; exact Or.inl (γpos_mem_Upos t)

lemma γneg_mem (t : ℝ) : γneg t ∈ (M 2 S0)ᶜ := by
  rw [compl_M_S0_eq]; exact Or.inr (γneg_mem_Uneg t)

lemma hasDerivAt_exp_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t := h1.mul_const _
  have h3 := h2.cexp
  simpa [mul_comm] using h3

lemma hasDerivAt_γpos (t : ℝ) : HasDerivAt γpos (γpos' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_exp_mul_I t
  · exact hasDerivAt_const t (0 : ℂ)

lemma hasDerivAt_γneg (t : ℝ) : HasDerivAt γneg (γneg' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (0 : ℂ)
  · exact hasDerivAt_exp_mul_I t

lemma continuous_γpos : Continuous γpos :=
  continuous_pi fun i => by fin_cases i <;> [ (change Continuous (fun t : ℝ => Complex.exp (t * Complex.I)); fun_prop); exact continuous_const ]

lemma continuous_γpos' : Continuous γpos' :=
  continuous_pi fun i => by fin_cases i <;> [ (change Continuous (fun t : ℝ => Complex.I * Complex.exp (t * Complex.I)); fun_prop); exact continuous_const ]

lemma continuous_γneg : Continuous γneg :=
  continuous_pi fun i => by fin_cases i <;> [ exact continuous_const; (change Continuous (fun t : ℝ => Complex.exp (t * Complex.I)); fun_prop) ]

lemma continuous_γneg' : Continuous γneg' :=
  continuous_pi fun i => by fin_cases i <;> [ exact continuous_const; (change Continuous (fun t : ℝ => Complex.I * Complex.exp (t * Complex.I)); fun_prop) ]

lemma continuous_eval_form {U : Set E2} (hU : IsOpen U)
    (α : closedForms1 2 U hU) {γ γ' : ℝ → E2} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hmem : ∀ t, γ t ∈ U) :
    Continuous (fun t : ℝ => α.1 ⟨γ t, hmem t⟩ (γ' t)) := by
  have hEq : (fun t : ℝ => α.1 ⟨γ t, hmem t⟩ (γ' t)) =
      fun t => extendZero U α.1 (γ t) (γ' t) := by
    ext t; simp [extendZero, hmem t]
  rw [hEq]
  have hc1 : Continuous (fun t => extendZero U α.1 (γ t)) :=
    α.2.1.continuousOn.comp_continuous hγ hmem
  exact hc1.clm_apply hγ'

noncomputable def periodPos :
    ↥(closedForms1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl) →ₗ[ℂ] ℂ where
  toFun α := ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t)
  map_add' α β := by
    have hα := (continuous_eval_form isClosed_M_S0.isOpen_compl α continuous_γpos continuous_γpos' γpos_mem).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have hβ := (continuous_eval_form isClosed_M_S0.isOpen_compl β continuous_γpos continuous_γpos' γpos_mem).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    exact intervalIntegral.integral_add hα hβ
  map_smul' c α := by
    change ∫ t in (0 : ℝ)..(2 * Real.pi), c * α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t) =
      c * ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t)
    exact intervalIntegral.integral_const_mul c _

noncomputable def periodNeg :
    ↥(closedForms1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl) →ₗ[ℂ] ℂ where
  toFun α := ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t)
  map_add' α β := by
    have hα := (continuous_eval_form isClosed_M_S0.isOpen_compl α continuous_γneg continuous_γneg' γneg_mem).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have hβ := (continuous_eval_form isClosed_M_S0.isOpen_compl β continuous_γneg continuous_γneg' γneg_mem).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    exact intervalIntegral.integral_add hα hβ
  map_smul' c α := by
    change ∫ t in (0 : ℝ)..(2 * Real.pi), c * α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t) =
      c * ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t)
    exact intervalIntegral.integral_const_mul c _

lemma periodPos_exact_eq_zero :
    exactForms1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl ≤ LinearMap.ker periodPos := by
  rintro α ⟨f, hf, hEq⟩
  rw [LinearMap.mem_ker]
  change ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t) = 0
  have hd : ∀ t : ℝ, HasDerivAt (f ∘ γpos) (α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t)) t := by
    intro t
    have hfd : HasFDerivAt f (fderiv ℝ f (γpos t)) (γpos t) :=
      ((hf.contDiffAt (isClosed_M_S0.isOpen_compl.mem_nhds (γpos_mem t))).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t (hasDerivAt_γpos t)
    rwa [← hEq ⟨γpos t, γpos_mem t⟩] at hcomp
  have hint : IntervalIntegrable (fun t => α.1 ⟨γpos t, γpos_mem t⟩ (γpos' t))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_eval_form isClosed_M_S0.isOpen_compl α continuous_γpos continuous_γpos' γpos_mem).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
  rw [hsub]
  have h2pi : γpos (2 * Real.pi) = γpos 0 := by
    ext i; fin_cases i
    · simp [γpos, Complex.exp_two_pi_mul_I]
    · simp [γpos]
  simp [Function.comp_apply, h2pi]

lemma periodNeg_exact_eq_zero :
    exactForms1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl ≤ LinearMap.ker periodNeg := by
  rintro α ⟨f, hf, hEq⟩
  rw [LinearMap.mem_ker]
  change ∫ t in (0 : ℝ)..(2 * Real.pi), α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t) = 0
  have hd : ∀ t : ℝ, HasDerivAt (f ∘ γneg) (α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t)) t := by
    intro t
    have hfd : HasFDerivAt f (fderiv ℝ f (γneg t)) (γneg t) :=
      ((hf.contDiffAt (isClosed_M_S0.isOpen_compl.mem_nhds (γneg_mem t))).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t (hasDerivAt_γneg t)
    rwa [← hEq ⟨γneg t, γneg_mem t⟩] at hcomp
  have hint : IntervalIntegrable (fun t => α.1 ⟨γneg t, γneg_mem t⟩ (γneg' t))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_eval_form isClosed_M_S0.isOpen_compl α continuous_γneg continuous_γneg' γneg_mem).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
  rw [hsub]
  have h2pi : γneg (2 * Real.pi) = γneg 0 := by
    ext i; fin_cases i
    · simp [γneg]
    · simp [γneg, Complex.exp_two_pi_mul_I]
  simp [Function.comp_apply, h2pi]

noncomputable def periodPosQ :
    DeRhamH1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ periodPos periodPos_exact_eq_zero

noncomputable def periodNegQ :
    DeRhamH1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl →ₗ[ℂ] ℂ :=
  Submodule.liftQ _ periodNeg periodNeg_exact_eq_zero

lemma periodPos_logForm (a : E2) (ha : a ∈ S0) :
    periodPos (logForm1 2 S0 isClosed_M_S0 a ha) = (2 * Real.pi : ℂ) * Complex.I := by
  rcases ha with ⟨w, hw, rfl⟩
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hfn : (fun t : ℝ => (logForm1 2 S0 isClosed_M_S0 ![w, -1] ⟨w, hw, rfl⟩).1
      ⟨γpos t, γpos_mem t⟩ (γpos' t)) = fun _ => Complex.I := by
    ext t
    change ((![w, -1] : E2) ⬝ᵥ γpos t)⁻¹ * dotCLM 2 ![w, -1] (γpos' t) = Complex.I
    rw [dotCLM_apply]
    simp only [γpos, γpos', dot_vec2]
    have hexp : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hw0, hexp]
    ring
  change ∫ t in (0 : ℝ)..(2 * Real.pi), _ = _
  rw [hfn, intervalIntegral.integral_const]
  simp [Complex.real_smul]

lemma periodNeg_logForm (a : E2) (ha : a ∈ S0) :
    periodNeg (logForm1 2 S0 isClosed_M_S0 a ha) = (2 * Real.pi : ℂ) * Complex.I := by
  rcases ha with ⟨w, hw, rfl⟩
  have hfn : (fun t : ℝ => (logForm1 2 S0 isClosed_M_S0 ![w, -1] ⟨w, hw, rfl⟩).1
      ⟨γneg t, γneg_mem t⟩ (γneg' t)) = fun _ => Complex.I := by
    ext t
    change ((![w, -1] : E2) ⬝ᵥ γneg t)⁻¹ * dotCLM 2 ![w, -1] (γneg' t) = Complex.I
    rw [dotCLM_apply]
    simp only [γneg, γneg', dot_vec2]
    have hexp : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp]
    ring
  change ∫ t in (0 : ℝ)..(2 * Real.pi), _ = _
  rw [hfn, intervalIntegral.integral_const]
  simp [Complex.real_smul]

/-- The closed 1-form equal to `dz₀ / z₀` on `Upos` and `0` on `Uneg`. -/
noncomputable def ηpos : closedForms1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl := by
  classical
  refine ⟨fun z => if ‖z.1 1‖ < ‖z.1 0‖ then (z.1 0)⁻¹ • dotCLM 2 ![1, 0] else 0, ?_⟩
  let g : E2 → (E2 →L[ℝ] ℂ) := fun z => (z 0)⁻¹ • dotCLM 2 ![1, 0]
  have hne0 : ∀ z ∈ Upos, z 0 ≠ 0 := by
    intro z hz h0; simp [Upos, h0] at hz; linarith [norm_nonneg (z 1)]
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g Upos := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E2 => z 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℂ).contDiff
    have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : E2 => (z 0)⁻¹) Upos := h0.contDiffOn.inv hne0
    let L : ℂ →L[ℝ] (E2 →L[ℝ] ℂ) :=
      (LinearMap.smulRight (LinearMap.id (R := ℂ)) (dotCLM 2 ![1, 0])).restrictScalars ℝ |>.mkContinuous
        ‖dotCLM 2 ![1, 0]‖ fun c => by simp [norm_smul, mul_comm]
    exact L.contDiff.comp_contDiffOn hinv
  have hEqPos : ∀ z ∈ Upos,
      extendZero (M 2 S0)ᶜ (fun z => if ‖z.1 1‖ < ‖z.1 0‖ then (z.1 0)⁻¹ • dotCLM 2 ![1, 0] else 0)
        =ᶠ[nhds z] g := by
    intro z hz
    refine Filter.eventuallyEq_of_mem (isOpen_Upos.mem_nhds hz) fun x hx => ?_
    have hxm : x ∈ (M 2 S0)ᶜ := by rw [compl_M_S0_eq]; exact Or.inl hx
    have hlt : ‖x 1‖ < ‖x 0‖ := hx
    simp [extendZero, hxm, hlt, g]
  have hEqNeg : ∀ z ∈ Uneg,
      extendZero (M 2 S0)ᶜ (fun z => if ‖z.1 1‖ < ‖z.1 0‖ then (z.1 0)⁻¹ • dotCLM 2 ![1, 0] else 0)
        =ᶠ[nhds z] (0 : E2 → (E2 →L[ℝ] ℂ)) := by
    intro z hz
    refine Filter.eventuallyEq_of_mem (isOpen_Uneg.mem_nhds hz) fun x hx => ?_
    have hxm : x ∈ (M 2 S0)ᶜ := by rw [compl_M_S0_eq]; exact Or.inr hx
    have hnlt : ¬ ‖x 1‖ < ‖x 0‖ := not_lt.mpr (le_of_lt hx)
    simp [extendZero, hxm, hnlt]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [compl_M_S0_eq] at hz
    rcases hz with hz | hz
    · exact ((hgs.contDiffAt (isOpen_Upos.mem_nhds hz)).congr_of_eventuallyEq (hEqPos z hz)).contDiffWithinAt
    · exact ((contDiffAt_const (c := (0 : E2 →L[ℝ] ℂ))).congr_of_eventuallyEq (hEqNeg z hz)).contDiffWithinAt
  · intro z hz u v
    rw [compl_M_S0_eq] at hz
    rcases hz with hz | hz
    · rw [(hEqPos z hz).fderiv_eq]
      have hproj : HasFDerivAt (fun x : E2 => x 0) (dotCLM 2 ![1, 0]) z := by
        have hEq : (fun x : E2 => x 0) = (dotCLM 2 ![1, 0] : E2 → ℂ) := by
          ext x
          simp [dotCLM, Fin.sum_univ_two]
        rw [hEq]; exact (dotCLM 2 ![1, 0]).hasFDerivAt
      have hinv : HasFDerivAt (fun x : E2 => (x 0)⁻¹)
          ((mulCLM (-((z 0) ^ 2)⁻¹)).comp (dotCLM 2 ![1, 0])) z := by
        have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-((z 0) ^ 2)⁻¹) (z 0) :=
          hasDerivAt_inv (hne0 z hz)
        have h2 : HasFDerivAt (fun w : ℂ => w⁻¹) (mulCLM (-((z 0) ^ 2)⁻¹)) (z 0) := by
          have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((z 0) ^ 2)⁻¹)).restrictScalars ℝ =
              mulCLM (-((z 0) ^ 2)⁻¹) := by
            ext w; change w * (-((z 0) ^ 2)⁻¹) = (-((z 0) ^ 2)⁻¹) * w; ring
          rw [← heq]; exact h1.hasFDerivAt.restrictScalars ℝ
        exact h2.comp z hproj
      let L : ℂ →L[ℝ] (E2 →L[ℝ] ℂ) :=
        (LinearMap.smulRight (LinearMap.id (R := ℂ)) (dotCLM 2 ![1, 0])).restrictScalars ℝ |>.mkContinuous
          ‖dotCLM 2 ![1, 0]‖ fun c => by simp [norm_smul, mul_comm]
      have hgderiv : HasFDerivAt g (L.comp ((mulCLM (-((z 0) ^ 2)⁻¹)).comp (dotCLM 2 ![1, 0]))) z :=
        L.hasFDerivAt.comp z hinv
      rw [hgderiv.fderiv]
      change ((-((z 0) ^ 2)⁻¹) * dotCLM 2 ![1, 0] u) * dotCLM 2 ![1, 0] v =
        ((-((z 0) ^ 2)⁻¹) * dotCLM 2 ![1, 0] v) * dotCLM 2 ![1, 0] u
      ring
    · rw [(hEqNeg z hz).fderiv_eq]; simp

lemma not_spanned :
    Submodule.span ℂ
      (Set.range fun a : S0 => logFormClass 2 S0 isClosed_M_S0 a.1 a.2) ≠ ⊤ := by
  intro htop
  let L : DeRhamH1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl →ₗ[ℂ] ℂ := periodPosQ - periodNegQ
  have hLzero : ∀ x ∈ Submodule.span ℂ
      (Set.range fun a : S0 => logFormClass 2 S0 isClosed_M_S0 a.1 a.2), L x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a, ha⟩, rfl⟩
      simp only [L, LinearMap.sub_apply, periodPosQ, periodNegQ, logFormClass,
        Submodule.liftQ_apply, periodPos_logForm a ha, periodNeg_logForm a ha, sub_self]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  have hηmem : (Submodule.Quotient.mk ηpos : DeRhamH1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl) ∈
      Submodule.span ℂ (Set.range fun a : S0 => logFormClass 2 S0 isClosed_M_S0 a.1 a.2) := by
    rw [htop]; trivial
  have hLη : L (Submodule.Quotient.mk ηpos) = 0 := hLzero _ hηmem
  have hPos : periodPos ηpos = (2 * Real.pi : ℂ) * Complex.I := by
    have hfn : (fun t : ℝ => ηpos.1 ⟨γpos t, γpos_mem t⟩ (γpos' t)) = fun _ => Complex.I := by
      ext t
      have hlt : ‖(γpos t) 1‖ < ‖(γpos t) 0‖ := γpos_mem_Upos t
      change (if ‖(γpos t) 1‖ < ‖(γpos t) 0‖ then ((γpos t) 0)⁻¹ • dotCLM 2 ![1, 0] else 0) (γpos' t) = Complex.I
      rw [if_pos hlt]
      change ((γpos t) 0)⁻¹ * dotCLM 2 ![1, 0] (γpos' t) = Complex.I
      rw [dotCLM_apply]
      simp only [γpos, γpos', dot_vec2, Matrix.cons_val_zero]
      have hexp : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hexp]
      ring
    change ∫ t in (0 : ℝ)..(2 * Real.pi), _ = _
    rw [hfn, intervalIntegral.integral_const]
    simp [Complex.real_smul]
  have hNeg : periodNeg ηpos = 0 := by
    have hfn : (fun t : ℝ => ηpos.1 ⟨γneg t, γneg_mem t⟩ (γneg' t)) = fun _ => 0 := by
      ext t
      have hnlt : ¬ ‖(γneg t) 1‖ < ‖(γneg t) 0‖ := not_lt.mpr (le_of_lt (γneg_mem_Uneg t))
      change (if ‖(γneg t) 1‖ < ‖(γneg t) 0‖ then ((γneg t) 0)⁻¹ • dotCLM 2 ![1, 0] else 0) (γneg' t) = 0
      rw [if_neg hnlt]
      simp
    change ∫ t in (0 : ℝ)..(2 * Real.pi), _ = _
    rw [hfn, intervalIntegral.integral_zero]
  simp only [L, LinearMap.sub_apply, periodPosQ, periodNegQ, Submodule.liftQ_apply,
    hPos, hNeg, sub_zero] at hLη
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    · exact Complex.I_ne_zero
  exact hpi hLη

/-! Exactness on `Upos` and finite-dimensionality of `H¹((M 2 S0)ᶜ, ℂ)` -/

noncomputable def H_rad (s : ℝ) : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    | 1 => s • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

lemma H_rad_apply (s : ℝ) (x : E2) : H_rad s x = ![x 0, (s : ℂ) * x 1] := by
  ext i; fin_cases i
  · simp [H_rad]
  · simp [H_rad, Complex.real_smul]

noncomputable def P1_clm : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => 0
    | 1 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

lemma P1_clm_apply (x : E2) : P1_clm x = ![0, x 1] := by
  ext i; fin_cases i <;> simp [P1_clm]

noncomputable def ι0_clm : ℂ →L[ℝ] E2 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.id ℝ ℂ
    | 1 => 0

lemma ι0_clm_apply (w : ℂ) : ι0_clm w = ![w, 0] := by
  ext i; fin_cases i <;> simp [ι0_clm]

lemma H_rad_mem_Upos {x : E2} (hx : x ∈ Upos) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    H_rad s x ∈ Upos := by
  rw [H_rad_apply]
  simp only [Upos, Set.mem_setOf_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
  calc s * ‖x 1‖ ≤ 1 * ‖x 1‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    _ = ‖x 1‖ := one_mul _
    _ < ‖x 0‖ := hx

lemma hasDerivAt_H_rad (x : E2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => H_rad t x) (P1_clm x) s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [H_rad_apply, Matrix.cons_val_zero, P1_clm_apply]
    exact hasDerivAt_const s (x 0)
  · simp only [H_rad_apply, Matrix.cons_val_one, Matrix.head_cons, P1_clm_apply]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    simpa using h1.mul_const (x 1)

/-- Radial homotopy primitive on `Upos`: reduces a closed 1-form on `Upos` to its restriction to `ℂˣ × {0}`. -/
lemma radial_homotopy_Upos {α : E2 → (E2 →L[ℝ] ℂ)}
    (hαs : ContDiffOn ℝ (⊤ : ℕ∞) α Upos)
    (hαc : ∀ z ∈ Upos, ∀ u v : E2, fderiv ℝ α z u v = fderiv ℝ α z v u) :
    ∃ g : E2 → ℂ, ∀ z ∈ Upos,
      HasFDerivAt g (α z - (α (H_rad 0 z)).comp (H_rad 0)) z := by
  let g : E2 → ℂ := fun x => ∫ s in Set.Ioc (0 : ℝ) 1, α (H_rad s x) (P1_clm x)
  refine ⟨g, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_Upos z hz
  have hcb : Metric.closedBall z (r / 2) ⊆ Upos :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let F : E2 → ℝ → ℂ := fun x s => α (H_rad s x) (P1_clm x)
  let F' : E2 → ℝ → (E2 →L[ℝ] ℂ) := fun x s =>
    (α (H_rad s x)).comp P1_clm + ((fderiv ℝ α (H_rad s x)).comp (H_rad s)).flip (P1_clm x)
  have hContH : Continuous (fun p : E2 × ℝ => H_rad p.2 p.1) := by
    apply continuous_pi; intro i; fin_cases i
    · change Continuous (fun p : E2 × ℝ => p.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : E2 × ℝ => (p.2 : ℂ) * p.1 1)
      exact (Complex.continuous_ofReal.comp continuous_snd).mul ((continuous_apply 1).comp continuous_fst)
  have hHsub : ∀ p ∈ Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1, H_rad p.2 p.1 ∈ Upos :=
    fun p hp => H_rad_mem_Upos (hcb hp.1) hp.2.1 hp.2.2
  have hContα : ContinuousOn (fun p : E2 × ℝ => α (H_rad p.2 p.1))
      (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hαs.continuousOn.comp hContH.continuousOn hHsub
  have hContDα : ContinuousOn (fun p : E2 × ℝ => fderiv ℝ α (H_rad p.2 p.1))
      (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hDα : ContinuousOn (fderiv ℝ α) Upos := by
      intro x hx
      exact ((hαs.contDiffAt (isOpen_Upos.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
    exact hDα.comp hContH.continuousOn hHsub
  have hContHclm : Continuous (fun s : ℝ => H_rad s) := by
    have hEq : H_rad = fun s : ℝ => H_rad 0 + s • P1_clm := by
      ext s x i; fin_cases i <;> simp [H_rad, P1_clm]
    rw [hEq]
    fun_prop
  have hContF' : ContinuousOn (fun p : E2 × ℝ => F' p.1 p.2)
      (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : E2 × ℝ => (fderiv ℝ α (H_rad p.2 p.1)).comp (H_rad p.2))
        (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.compL ℝ E2 E2 (E2 →L[ℝ] ℂ)).continuous₂.comp_continuousOn
        (hContDα.prodMk (hContHclm.comp continuous_snd).continuousOn)
    have h2 : ContinuousOn (fun p : E2 × ℝ => ((fderiv ℝ α (H_rad p.2 p.1)).comp (H_rad p.2)).flip (P1_clm p.1))
        (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hflip : Continuous (fun L : E2 →L[ℝ] (E2 →L[ℝ] ℂ) => L.flip) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E2 E2 ℂ).continuous
      exact (hflip.comp_continuousOn h1).clm_apply (P1_clm.continuous.comp continuous_fst).continuousOn
    have h3 : ContinuousOn (fun p : E2 × ℝ => (α (H_rad p.2 p.1)).comp P1_clm)
        (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
      (ContinuousLinearMap.compL ℝ E2 E2 ℂ).continuous₂.comp_continuousOn
        (hContα.prodMk continuousOn_const)
    exact h3.add h2
  have hK : IsCompact (Metric.closedBall z (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hContF'
  have hDiff : ∀ x ∈ Metric.closedBall z (r / 2), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun y => F y s) (F' x s) x := by
    intro x hx s hs
    have hxs : H_rad s x ∈ Upos := H_rad_mem_Upos (hcb hx) hs.1 hs.2
    have hαd : HasFDerivAt α (fderiv ℝ α (H_rad s x)) (H_rad s x) :=
      ((hαs.contDiffAt (isOpen_Upos.mem_nhds hxs)).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y => α (H_rad s y)) ((fderiv ℝ α (H_rad s x)).comp (H_rad s)) x :=
      hαd.comp x (H_rad s).hasFDerivAt
    exact hcomp.clm_apply P1_clm.hasFDerivAt
  have hIntF : MeasureTheory.Integrable (F z) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    have hpair : Continuous (fun s : ℝ => (z, s)) := continuous_const.prodMk continuous_id
    have hc : ContinuousOn (F z) (Set.Icc 0 1) :=
      (hContα.comp hpair.continuousOn
        (fun s hs => ⟨Metric.mem_closedBall_self (by linarith), hs⟩)).clm_apply continuousOn_const
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hIntF' : MeasureTheory.Integrable (F' z) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    have hpair : Continuous (fun s : ℝ => (z, s)) := continuous_const.prodMk continuous_id
    have hc : ContinuousOn (fun s => F' z s) (Set.Icc 0 1) := by
      simpa only [Function.comp_def] using
        hContF'.comp hpair.continuousOn (fun s hs => ⟨Metric.mem_closedBall_self (by linarith), hs⟩)
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hMeas : ∀ᶠ x in nhds z,
      MeasureTheory.AEStronglyMeasurable (F x) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    filter_upwards [Metric.closedBall_mem_nhds z (by linarith : 0 < r / 2)] with x hx
    have hpair : Continuous (fun s : ℝ => (x, s)) := continuous_const.prodMk continuous_id
    have hc : ContinuousOn (F x) (Set.Icc 0 1) :=
      (hContα.comp hpair.continuousOn (fun s hs => ⟨hx, hs⟩)).clm_apply continuousOn_const
    exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
  have hBound : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
      ∀ x ∈ Metric.closedBall z (r / 2), ‖F' x s‖ ≤ C := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs x hx => ?_
    exact hC (x, s) ⟨hx, Set.Ioc_subset_Icc_self hs⟩
  have hDiffAe : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
      ∀ x ∈ Metric.closedBall z (r / 2), HasFDerivAt (fun y => F y s) (F' x s) x := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs x hx => ?_
    exact hDiff x hx s (Set.Ioc_subset_Icc_self hs)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds z (by linarith : 0 < r / 2))
    hMeas hIntF hIntF'.aestronglyMeasurable hBound
    (MeasureTheory.integrable_const C) hDiffAe
  have hEval : (∫ s in Set.Ioc (0 : ℝ) 1, F' z s) = α z - (α (H_rad 0 z)).comp (H_rad 0) := by
    ext v
    have hcomm := (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hIntF'
    simp only [ContinuousLinearMap.apply_apply] at hcomm
    rw [← hcomm]
    change (∫ s in Set.Ioc (0 : ℝ) 1, F' z s v) = α z v - α (H_rad 0 z) (H_rad 0 v)
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hdt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => α (H_rad t z) (H_rad t v)) (F' z s v) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hzs : H_rad s z ∈ Upos := H_rad_mem_Upos hz hs.1 hs.2
      have hαd : HasFDerivAt α (fderiv ℝ α (H_rad s z)) (H_rad s z) :=
        ((hαs.contDiffAt (isOpen_Upos.mem_nhds hzs)).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasDerivAt (fun t => α (H_rad t z)) (fderiv ℝ α (H_rad s z) (P1_clm z)) s :=
        hαd.comp_hasDerivAt s (hasDerivAt_H_rad z s)
      have h2 := h1.clm_apply (hasDerivAt_H_rad v s)
      have hsymm : fderiv ℝ α (H_rad s z) (P1_clm z) (H_rad s v) =
          fderiv ℝ α (H_rad s z) (H_rad s v) (P1_clm z) :=
        hαc (H_rad s z) hzs (P1_clm z) (H_rad s v)
      simpa only [F', ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, hsymm, add_comm] using h2
    have hint_v : IntervalIntegrable (fun s => F' z s v) MeasureTheory.volume 0 1 := by
      have hc : ContinuousOn (fun s => F' z s v) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn
          (hContF'.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun s hs => ⟨Metric.mem_closedBall_self (by linarith), hs⟩))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdt hint_v]
    have hH1 : ∀ x : E2, H_rad 1 x = x := fun x => by
      ext i; fin_cases i <;> simp [H_rad_apply]
    rw [hH1 z, hH1 v]
  rwa [hEval] at hderiv

/-- The exponential map `ℝ × ℝ → ℂˣ`, `(u, θ) ↦ exp(u + θ i)`. -/
noncomputable def exp2 (u θ : ℝ) : ℂ := Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)

lemma exp2_ne_zero (u θ : ℝ) : exp2 u θ ≠ 0 := Complex.exp_ne_zero _

lemma exp2_periodic (u θ : ℝ) : exp2 u (θ + 2 * Real.pi) = exp2 u θ := by
  simp only [exp2, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [add_mul, ← add_assoc, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma hasDerivAt_exp2_u (u θ : ℝ) :
    HasDerivAt (fun s : ℝ => exp2 s θ) (exp2 u θ) u := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) + (θ : ℂ) * Complex.I) 1 u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((θ : ℂ) * Complex.I)
  simpa [exp2] using h1.cexp

lemma hasDerivAt_exp2_θ (u θ : ℝ) :
    HasDerivAt (fun t : ℝ => exp2 u t) (Complex.I * exp2 u θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) (1 * Complex.I) θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (u : ℂ)
  simpa [exp2, mul_comm] using h1.cexp

/-- Linear map `(du, dθ) ↦ du • a + dθ • b` from `ℝ × ℝ` to `ℂ`. -/
noncomputable def lin2 (a b : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

lemma lin2_apply (a b : ℂ) (v : ℝ × ℝ) :
    lin2 a b v = (v.1 : ℂ) * a + (v.2 : ℂ) * b := by
  simp [lin2, Complex.real_smul]

lemma hasFDerivAt_exp2 (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => exp2 q.1 q.2) (lin2 (exp2 p.1 p.2) (Complex.I * exp2 p.1 p.2)) p := by
  have hlin : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      (lin2 1 Complex.I) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ)) p := by
      have : (fun q : ℝ × ℝ => (q.1 : ℂ)) = ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ)) := by
        ext q; simp [Complex.real_smul]
      rw [this]; exact ContinuousLinearMap.hasFDerivAt _
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ) * Complex.I)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I) p := by
      have : (fun q : ℝ × ℝ => (q.2 : ℂ) * Complex.I) =
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I) := by
        ext q; simp [Complex.real_smul]
      rw [this]; exact ContinuousLinearMap.hasFDerivAt _
    exact h1.add h2
  have hexp : HasFDerivAt Complex.exp (mulCLM (exp2 p.1 p.2)) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have h1 := Complex.hasDerivAt_exp ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (exp2 p.1 p.2)).restrictScalars ℝ =
        mulCLM (exp2 p.1 p.2) := by
      ext w; change w * exp2 p.1 p.2 = exp2 p.1 p.2 * w; ring
    rw [← heq]
    exact h1.hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp p hlin
  have hL : (mulCLM (exp2 p.1 p.2)).comp (lin2 1 Complex.I) =
      lin2 (exp2 p.1 p.2) (Complex.I * exp2 p.1 p.2) := by
    apply ContinuousLinearMap.ext
    intro v
    change exp2 p.1 p.2 * ((v.1 : ℂ) * 1 + (v.2 : ℂ) * Complex.I) =
      (v.1 : ℂ) * exp2 p.1 p.2 + (v.2 : ℂ) * (Complex.I * exp2 p.1 p.2)
    ring
  rw [← hL]
  exact hcomp

/-- Exactness of a closed 1-form on `ℂ \ {0}` with vanishing unit-circle period. -/
lemma exact_on_Cstar {β : ℂ → (ℂ →L[ℝ] ℂ)}
    (hβs : ContDiffOn ℝ (⊤ : ℕ∞) β {w : ℂ | w ≠ 0})
    (hβc : ∀ w : ℂ, w ≠ 0 → ∀ u v : ℂ, fderiv ℝ β w u v = fderiv ℝ β w v u)
    (hβp : ∫ t in (0 : ℝ)..(2 * Real.pi),
      β (Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) = 0) :
    ∃ h : ℂ → ℂ, ∀ w : ℂ, w ≠ 0 → HasFDerivAt h (β w) w := by
  let P : ℝ → ℝ → ℂ := fun u θ => β (exp2 u θ) (exp2 u θ)
  let Q : ℝ → ℝ → ℂ := fun u θ => β (exp2 u θ) (Complex.I * exp2 u θ)
  let Pu : ℝ → ℝ → ℂ := fun u θ =>
    β (exp2 u θ) (exp2 u θ) + fderiv ℝ β (exp2 u θ) (exp2 u θ) (exp2 u θ)
  let Pθ : ℝ → ℝ → ℂ := fun u θ =>
    β (exp2 u θ) (Complex.I * exp2 u θ) + fderiv ℝ β (exp2 u θ) (Complex.I * exp2 u θ) (exp2 u θ)
  have hOpenCstar : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
  have hContβ : Continuous (fun p : ℝ × ℝ => β (exp2 p.1 p.2)) :=
    hβs.continuousOn.comp_continuous (by unfold exp2; fun_prop) (fun p => exp2_ne_zero p.1 p.2)
  have hContDβ : Continuous (fun p : ℝ × ℝ => fderiv ℝ β (exp2 p.1 p.2)) := by
    have hDβ : ContinuousOn (fderiv ℝ β) {w : ℂ | w ≠ 0} := fun w hw =>
      ((hβs.contDiffAt (hOpenCstar.mem_nhds hw)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
    exact hDβ.comp_continuous (by unfold exp2; fun_prop) (fun p => exp2_ne_zero p.1 p.2)
  have hContExp2 : Continuous (fun p : ℝ × ℝ => exp2 p.1 p.2) := by unfold exp2; fun_prop
  have hContP : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := hContβ.clm_apply hContExp2
  have hContPu : Continuous (fun p : ℝ × ℝ => Pu p.1 p.2) :=
    hContP.add ((hContDβ.clm_apply hContExp2).clm_apply hContExp2)
  have hContPθ : Continuous (fun p : ℝ × ℝ => Pθ p.1 p.2) :=
    (hContβ.clm_apply (continuous_const.mul hContExp2)).add
      ((hContDβ.clm_apply (continuous_const.mul hContExp2)).clm_apply hContExp2)
  have hContQ : Continuous (fun p : ℝ × ℝ => Q p.1 p.2) :=
    hContβ.clm_apply (continuous_const.mul hContExp2)
  have hDerivP_joint : ∀ p : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => P q.1 q.2) (lin2 (Pu p.1 p.2) (Pθ p.1 p.2)) p := by
    intro p
    have hβd : HasFDerivAt β (fderiv ℝ β (exp2 p.1 p.2)) (exp2 p.1 p.2) :=
      ((hβs.contDiffAt (hOpenCstar.mem_nhds (exp2_ne_zero p.1 p.2))).differentiableAt (by simp)).hasFDerivAt
    have h1 := hβd.comp p (hasFDerivAt_exp2 p)
    have h2 := h1.clm_apply (hasFDerivAt_exp2 p)
    have hL : (β (exp2 p.1 p.2)).comp (lin2 (exp2 p.1 p.2) (Complex.I * exp2 p.1 p.2)) +
        ((fderiv ℝ β (exp2 p.1 p.2)).comp (lin2 (exp2 p.1 p.2) (Complex.I * exp2 p.1 p.2))).flip (exp2 p.1 p.2) =
        lin2 (Pu p.1 p.2) (Pθ p.1 p.2) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, lin2_apply, Pu, Pθ]
      have hvec : (v.1 : ℂ) * exp2 p.1 p.2 + (v.2 : ℂ) * (Complex.I * exp2 p.1 p.2) =
          v.1 • exp2 p.1 p.2 + v.2 • (Complex.I * exp2 p.1 p.2) := by simp [Complex.real_smul]
      rw [hvec, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Complex.real_smul]
      ring
    rw [← hL]
    exact h2
  have hDerivP_u : ∀ u θ : ℝ, HasDerivAt (fun s : ℝ => P s θ) (Pu u θ) u := by
    intro u θ
    have h3 := (hDerivP_joint (u, θ)).comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u θ))
    simpa only [Function.comp_def, id_eq, lin2_apply, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero] using h3
  have hDerivQ_u : ∀ u θ : ℝ, HasDerivAt (fun s : ℝ => Q s θ) (Pθ u θ) u := by
    intro u θ
    have hβd : HasFDerivAt β (fderiv ℝ β (exp2 u θ)) (exp2 u θ) :=
      ((hβs.contDiffAt (hOpenCstar.mem_nhds (exp2_ne_zero u θ))).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => β (exp2 s θ)) (fderiv ℝ β (exp2 u θ) (exp2 u θ)) u :=
      hβd.comp_hasDerivAt u (hasDerivAt_exp2_u u θ)
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * exp2 s θ) (Complex.I * exp2 u θ) u :=
      (hasDerivAt_exp2_u u θ).const_mul Complex.I
    have h3 := h1.clm_apply h2
    have hsymm : fderiv ℝ β (exp2 u θ) (exp2 u θ) (Complex.I * exp2 u θ) =
        fderiv ℝ β (exp2 u θ) (Complex.I * exp2 u θ) (exp2 u θ) :=
      hβc (exp2 u θ) (exp2_ne_zero u θ) (exp2 u θ) (Complex.I * exp2 u θ)
    simpa only [Pθ, hsymm, add_comm] using h3
  let F1 : ℝ → ℂ := fun θ => ∫ t in (0 : ℝ)..θ, Q 0 t
  let F2 : ℝ × ℝ → ℂ := fun p => ∫ t in Set.Ioc (0 : ℝ) 1, (p.1 : ℂ) * P (t * p.1) p.2
  let F : ℝ × ℝ → ℂ := fun p => F1 p.2 + F2 p
  have hF1_deriv : ∀ p : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => F1 q.2) (lin2 0 (Q 0 p.2)) p := by
    intro p
    have hQ0 : Continuous (fun t : ℝ => Q 0 t) :=
      hContQ.comp (continuous_const.prodMk continuous_id)
    have hd : HasDerivAt F1 (Q 0 p.2) p.2 :=
      intervalIntegral.integral_hasDerivAt_right (hQ0.intervalIntegrable 0 p.2)
        hQ0.stronglyMeasurable.stronglyMeasurableAtFilter hQ0.continuousAt
    have hcomp := hd.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hL : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Q 0 p.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ) = lin2 0 (Q 0 p.2) := by
      apply ContinuousLinearMap.ext
      intro v; simp [lin2_apply, Complex.real_smul]
    rw [← hL]
    exact hcomp
  have hF2_deriv : ∀ p : ℝ × ℝ,
      HasFDerivAt F2 (lin2 (P p.1 p.2) (Q p.1 p.2 - Q 0 p.2)) p := by
    intro p
    let G : (ℝ × ℝ) → ℝ → ℂ := fun q t => (q.1 : ℂ) * P (t * q.1) q.2
    let G' : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] ℂ) := fun q t =>
      lin2 (P (t * q.1) q.2 + (q.1 : ℂ) * (t : ℂ) * Pu (t * q.1) q.2)
        ((q.1 : ℂ) * Pθ (t * q.1) q.2)
    have hContG' : Continuous (fun x : (ℝ × ℝ) × ℝ => G' x.1 x.2) := by
      have harg : Continuous (fun x : (ℝ × ℝ) × ℝ => (x.2 * x.1.1, x.1.2)) :=
        (continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)
      have ha : Continuous (fun x : (ℝ × ℝ) × ℝ =>
          P (x.2 * x.1.1) x.1.2 + (x.1.1 : ℂ) * (x.2 : ℂ) * Pu (x.2 * x.1.1) x.1.2) :=
        (hContP.comp harg).add
          (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd)).mul (hContPu.comp harg))
      have hb : Continuous (fun x : (ℝ × ℝ) × ℝ => (x.1.1 : ℂ) * Pθ (x.2 * x.1.1) x.1.2) :=
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul (hContPθ.comp harg)
      have hlin2 : Continuous (fun ab : ℂ × ℂ => lin2 ab.1 ab.2) := by
        unfold lin2
        let M1 : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := fun a => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a
              map_add' := fun a b => by apply ContinuousLinearMap.ext; intro v; simp [smul_add]
              map_smul' := fun r a => by apply ContinuousLinearMap.ext; intro v; simp [Complex.real_smul]; ring }
            1 fun a => by
              rw [one_mul]
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun v => ?_
              change ‖v.1 • a‖ ≤ ‖a‖ * ‖v‖
              rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg a)
        let M2 : ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
          LinearMap.mkContinuous
            { toFun := fun b => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
              map_add' := fun a b => by apply ContinuousLinearMap.ext; intro v; simp [smul_add]
              map_smul' := fun r a => by apply ContinuousLinearMap.ext; intro v; simp [Complex.real_smul]; ring }
            1 fun b => by
              rw [one_mul]
              refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v => ?_
              change ‖v.2 • b‖ ≤ ‖b‖ * ‖v‖
              rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg b)
        exact (M1.continuous.comp continuous_fst).add (M2.continuous.comp continuous_snd)
      exact hlin2.comp (ha.prodMk hb)
    have hK : IsCompact (Metric.closedBall p 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall p 1).prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hContG'.continuousOn
    have hDiffG : ∀ q : ℝ × ℝ, ∀ t : ℝ, HasFDerivAt (fun x => G x t) (G' q t) q := by
      intro q t
      let φ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hPcomp : HasFDerivAt (fun x : ℝ × ℝ => P (t * x.1) x.2)
          ((lin2 (Pu (t * q.1) q.2) (Pθ (t * q.1) q.2)).comp φ) q := by
        have h := (hDerivP_joint (t * q.1, q.2)).comp q φ.hasFDerivAt
        simpa only [Function.comp_def, φ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] using h
      have hfst : HasFDerivAt (fun x : ℝ × ℝ => (x.1 : ℂ)) (lin2 1 0) q := by
        have : (fun x : ℝ × ℝ => (x.1 : ℂ)) = (lin2 1 0 : (ℝ × ℝ) → ℂ) := by
          ext x; simp [lin2_apply]
        rw [this]; exact (lin2 1 0).hasFDerivAt
      have hmul := hfst.mul hPcomp
      have hL : (q.1 : ℂ) • ((lin2 (Pu (t * q.1) q.2) (Pθ (t * q.1) q.2)).comp φ) +
          (P (t * q.1) q.2) • lin2 1 0 = G' q t := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [G', lin2_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul, φ, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.ofReal_mul]
        ring
      rw [← hL]
      exact hmul
    have hIntG : MeasureTheory.Integrable (G p) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
      have hc : Continuous (G p) :=
        continuous_const.mul (hContP.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hIntG' : MeasureTheory.Integrable (G' p) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
      (hContG'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hMeasG : ∀ᶠ q in nhds p,
        MeasureTheory.AEStronglyMeasurable (G q) (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
      filter_upwards with q
      have hc : Continuous (G q) :=
        continuous_const.mul (hContP.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
      exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
    have hBoundG : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
        ∀ q ∈ Metric.closedBall p 1, ‖G' q t‖ ≤ C :=
      (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht q hq =>
        hC (q, t) ⟨hq, Set.Ioc_subset_Icc_self ht⟩
    have hDiffAeG : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 1)),
        ∀ q ∈ Metric.closedBall p 1, HasFDerivAt (fun x => G x t) (G' q t) q :=
      Filter.Eventually.of_forall fun t q _ => hDiffG q t
    have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.closedBall_mem_nhds p zero_lt_one)
      hMeasG hIntG hIntG'.aestronglyMeasurable hBoundG
      (MeasureTheory.integrable_const C) hDiffAeG
    have hEval : (∫ t in Set.Ioc (0 : ℝ) 1, G' p t) = lin2 (P p.1 p.2) (Q p.1 p.2 - Q 0 p.2) := by
      apply ContinuousLinearMap.ext
      intro v
      have hcomm := (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hIntG'
      simp only [ContinuousLinearMap.apply_apply] at hcomm
      rw [← hcomm]
      change (∫ t in Set.Ioc (0 : ℝ) 1, G' p t v) = (v.1 : ℂ) * P p.1 p.2 + (v.2 : ℂ) * (Q p.1 p.2 - Q 0 p.2)
      rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hdt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (v.1 : ℂ) * ((s : ℂ) * P (s * p.1) p.2) + (v.2 : ℂ) * Q (s * p.1) p.2)
            (G' p t v) t := by
        intro t _
        have hmul_p1 : HasDerivAt (fun s : ℝ => s * p.1) p.1 t := by
          simpa using (hasDerivAt_id t).mul_const p.1
        have hP_s : HasDerivAt (fun s : ℝ => P (s * p.1) p.2) (Pu (t * p.1) p.2 * (p.1 : ℂ)) t := by
          have := (hDerivP_u (t * p.1) p.2).scomp t hmul_p1
          simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
        have hs_mul_P : HasDerivAt (fun s : ℝ => (s : ℂ) * P (s * p.1) p.2)
            (1 * P (t * p.1) p.2 + (t : ℂ) * (Pu (t * p.1) p.2 * (p.1 : ℂ))) t :=
          Complex.ofRealCLM.hasDerivAt.mul hP_s
        have hQ_s : HasDerivAt (fun s : ℝ => Q (s * p.1) p.2) (Pθ (t * p.1) p.2 * (p.1 : ℂ)) t := by
          have := (hDerivQ_u (t * p.1) p.2).scomp t hmul_p1
          simpa [Function.comp_def, Complex.real_smul, mul_comm] using this
        have hcomb := (hs_mul_P.const_mul (v.1 : ℂ)).add (hQ_s.const_mul (v.2 : ℂ))
        have hEq : (v.1 : ℂ) * (1 * P (t * p.1) p.2 + (t : ℂ) * (Pu (t * p.1) p.2 * (p.1 : ℂ))) +
            (v.2 : ℂ) * (Pθ (t * p.1) p.2 * (p.1 : ℂ)) = G' p t v := by
          simp only [G', lin2_apply]
          ring
        rwa [hEq] at hcomb
      have hint_v : IntervalIntegrable (fun t => G' p t v) MeasureTheory.volume 0 1 :=
        ((ContinuousLinearMap.apply ℝ ℂ v).continuous.comp
          (hContG'.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdt hint_v]
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul]
      ring
    rwa [hEval] at hderiv
  have hF_deriv : ∀ p : ℝ × ℝ, HasFDerivAt F (lin2 (P p.1 p.2) (Q p.1 p.2)) p := by
    intro p
    have h := (hF1_deriv p).add (hF2_deriv p)
    have hL : lin2 0 (Q 0 p.2) + lin2 (P p.1 p.2) (Q p.1 p.2 - Q 0 p.2) =
        lin2 (P p.1 p.2) (Q p.1 p.2) := by
      apply ContinuousLinearMap.ext
      intro v; simp [lin2_apply]; ring
    rw [← hL]
    exact h
  have hF_per : ∀ u θ : ℝ, F (u, θ + 2 * Real.pi) = F (u, θ) := by
    intro u θ
    have hF2_per : F2 (u, θ + 2 * Real.pi) = F2 (u, θ) := by
      simp only [F2, P, exp2_periodic]
    have hQ0_per : Function.Periodic (fun t => Q 0 t) (2 * Real.pi) := fun t => by
      simp only [Q, exp2_periodic]
    have hQ0_cont : Continuous (fun t => Q 0 t) :=
      hContQ.comp (continuous_const.prodMk continuous_id)
    have hF1_per : F1 (θ + 2 * Real.pi) = F1 θ := by
      change ∫ t in (0 : ℝ)..(θ + 2 * Real.pi), Q 0 t = ∫ t in (0 : ℝ)..θ, Q 0 t
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hQ0_cont.intervalIntegrable 0 θ) (hQ0_cont.intervalIntegrable θ (θ + 2 * Real.pi))]
      have hzero : ∫ t in θ..(θ + 2 * Real.pi), Q 0 t = 0 := by
        rw [hQ0_per.intervalIntegral_add_eq θ 0, zero_add]
        have hEq : (fun t : ℝ => Q 0 t) =
            fun t : ℝ => β (Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) := by
          ext t; simp [Q, exp2]
        rw [hEq, hβp]
      rw [hzero, add_zero]
    simp only [F, hF1_per, hF2_per]
  have hF_per_int : ∀ (u θ : ℝ) (k : ℤ), F (u, θ + k * (2 * Real.pi)) = F (u, θ) := by
    intro u θ k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : θ + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [this, hF_per, ih]
    | pred n ih =>
      have : θ + ((-n : ℤ) : ℝ) * (2 * Real.pi) = (θ + ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [← ih, this, hF_per]
  let h : ℂ → ℂ := fun w => F (Real.log ‖w‖, Complex.arg w)
  have hh_exp2 : ∀ u θ : ℝ, h (exp2 u θ) = F (u, θ) := by
    intro u θ
    have hnorm : ‖exp2 u θ‖ = Real.exp u := by
      simp [exp2, Complex.norm_exp]
    have hlog : Real.log ‖exp2 u θ‖ = u := by rw [hnorm, Real.log_exp]
    have hexp_eq : Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((u : ℂ) + (Complex.arg (exp2 u θ) : ℂ) * Complex.I) := by
      calc Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)
          = exp2 u θ := rfl
        _ = (‖exp2 u θ‖ : ℂ) * Complex.exp ((Complex.arg (exp2 u θ) : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I (exp2 u θ)).symm
        _ = Complex.exp (u : ℂ) * Complex.exp ((Complex.arg (exp2 u θ) : ℂ) * Complex.I) := by
            rw [hnorm, Complex.ofReal_exp]
        _ = Complex.exp ((u : ℂ) + (Complex.arg (exp2 u θ) : ℂ) * Complex.I) :=
            (Complex.exp_add _ _).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hθ : θ = Complex.arg (exp2 u θ) + k * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    simp only [h, hlog]
    conv_rhs => rw [hθ]
    rw [hF_per_int]
  refine ⟨h, fun w₀ hw₀ => ?_⟩
  let u₀ : ℝ := Real.log ‖w₀‖
  let θ₀ : ℝ := Complex.arg w₀
  have hexp0 : exp2 u₀ θ₀ = w₀ := by
    simp only [exp2, u₀, θ₀, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr hw₀)]
    exact Complex.norm_mul_exp_arg_mul_I w₀
  let L : ℂ → ℂ := fun w => Complex.log (w / w₀) + ((u₀ : ℂ) + (θ₀ : ℂ) * Complex.I)
  have hEv : h =ᶠ[nhds w₀] fun w => F ((L w).re, (L w).im) := by
    have hopen : IsOpen {w : ℂ | w / w₀ ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_id.div_const w₀)
    have hmem : w₀ ∈ {w : ℂ | w / w₀ ∈ Complex.slitPlane} := by
      simp [div_self hw₀, Complex.one_mem_slitPlane]
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w hw => ?_
    have hw_div_ne : w / w₀ ≠ 0 := Complex.slitPlane_ne_zero hw
    have hexpL : exp2 (L w).re (L w).im = w := by
      calc exp2 (L w).re (L w).im
          = Complex.exp (L w) := by simp only [exp2, Complex.re_add_im]
        _ = Complex.exp (Complex.log (w / w₀)) * exp2 u₀ θ₀ := Complex.exp_add _ _
        _ = (w / w₀) * w₀ := by rw [Complex.exp_log hw_div_ne, hexp0]
        _ = w := div_mul_cancel₀ _ hw₀
    conv_lhs => rw [← hexpL]
    exact hh_exp2 (L w).re (L w).im
  have hL_deriv : HasFDerivAt L (mulCLM w₀⁻¹) w₀ := by
    let divW0 : ℂ → ℂ := fun w => w / w₀
    have hdiv : HasDerivAt divW0 (1 / w₀) w₀ := (hasDerivAt_id w₀).div_const w₀
    have hlog : HasDerivAt Complex.log (divW0 w₀)⁻¹ (divW0 w₀) :=
      Complex.hasDerivAt_log (by simp [divW0, div_self hw₀, Complex.one_mem_slitPlane])
    have hcomp : HasDerivAt L w₀⁻¹ w₀ := by
      have hlog' : HasDerivAt (fun w : ℂ => Complex.log (divW0 w)) ((divW0 w₀)⁻¹ * (1 / w₀)) w₀ :=
        hlog.comp w₀ hdiv
      have := hlog'.add_const ((u₀ : ℂ) + (θ₀ : ℂ) * Complex.I)
      simpa [L, divW0, div_self hw₀] using this
    have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w₀⁻¹).restrictScalars ℝ = mulCLM w₀⁻¹ := by
      ext v; change v * w₀⁻¹ = w₀⁻¹ * v; ring
    rw [← heq]
    exact hcomp.hasFDerivAt.restrictScalars ℝ
  let pairCLM : ℂ →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  have hL0 : ((L w₀).re, (L w₀).im) = (u₀, θ₀) := by
    have : L w₀ = (u₀ : ℂ) + (θ₀ : ℂ) * Complex.I := by simp [L, div_self hw₀]
    ext <;> simp [this]
  have hpair : HasFDerivAt (fun w => ((L w).re, (L w).im)) (pairCLM.comp (mulCLM w₀⁻¹)) w₀ :=
    pairCLM.hasFDerivAt.comp w₀ hL_deriv
  have hF0 : HasFDerivAt F (lin2 (P u₀ θ₀) (Q u₀ θ₀)) ((L w₀).re, (L w₀).im) := by
    rw [hL0]; exact hF_deriv (u₀, θ₀)
  have hcompF := hF0.comp w₀ hpair
  have hMain := hcompF.congr_of_eventuallyEq hEv
  have hL : (lin2 (P u₀ θ₀) (Q u₀ θ₀)).comp (pairCLM.comp (mulCLM w₀⁻¹)) = β w₀ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, pairCLM, ContinuousLinearMap.prod_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, lin2_apply, P, Q, hexp0]
    change (((w₀⁻¹ * v).re : ℂ) * β w₀ w₀ + ((w₀⁻¹ * v).im : ℂ) * β w₀ (Complex.I * w₀)) = β w₀ v
    have hlin : ((w₀⁻¹ * v).re : ℂ) * β w₀ w₀ + ((w₀⁻¹ * v).im : ℂ) * β w₀ (Complex.I * w₀) =
        β w₀ ((w₀⁻¹ * v).re • w₀ + (w₀⁻¹ * v).im • (Complex.I * w₀)) := by
      rw [map_add, map_smul, map_smul]
      simp [Complex.real_smul]
    rw [hlin]
    congr 1
    have hreim := Complex.re_add_im (w₀⁻¹ * v)
    simp only [Complex.real_smul]
    calc ((w₀⁻¹ * v).re : ℂ) * w₀ + ((w₀⁻¹ * v).im : ℂ) * (Complex.I * w₀)
        = ((w₀⁻¹ * v).re + (w₀⁻¹ * v).im * Complex.I) * w₀ := by ring
      _ = (w₀⁻¹ * v) * w₀ := by rw [hreim]
      _ = v := by field_simp [hw₀]
  rw [← hL]
  exact hMain

/-- Every smooth closed 1-form on `Upos` with zero period on `γpos` is exact on `Upos`. -/
lemma exact_on_Upos {α : E2 → (E2 →L[ℝ] ℂ)}
    (hαs : ContDiffOn ℝ (⊤ : ℕ∞) α Upos)
    (hαc : ∀ z ∈ Upos, ∀ u v : E2, fderiv ℝ α z u v = fderiv ℝ α z v u)
    (hαp : ∫ t in (0 : ℝ)..(2 * Real.pi), α (γpos t) (γpos' t) = 0) :
    ∃ f : E2 → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) f Upos ∧ ∀ z ∈ Upos, α z = fderiv ℝ f z := by
  obtain ⟨g, hg⟩ := radial_homotopy_Upos hαs hαc
  let hpost : (E2 →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ ℂ E2 ℂ).flip ι0_clm
  let β : ℂ → (ℂ →L[ℝ] ℂ) := fun w => hpost (α (ι0_clm w))
  have hι0_mem : ∀ w : ℂ, w ≠ 0 → ι0_clm w ∈ Upos := by
    intro w hw; simp [ι0_clm_apply, Upos, norm_pos_iff.mpr hw]
  have hβs : ContDiffOn ℝ (⊤ : ℕ∞) β {w : ℂ | w ≠ 0} := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => α (ι0_clm w)) {w : ℂ | w ≠ 0} :=
      hαs.comp ι0_clm.contDiff.contDiffOn (fun w hw => hι0_mem w hw)
    exact hpost.contDiff.comp_contDiffOn hcomp
  have hβc : ∀ w : ℂ, w ≠ 0 → ∀ u v : ℂ, fderiv ℝ β w u v = fderiv ℝ β w v u := by
    intro w hw u v
    have hαd : HasFDerivAt α (fderiv ℝ α (ι0_clm w)) (ι0_clm w) :=
      ((hαs.contDiffAt (isOpen_Upos.mem_nhds (hι0_mem w hw))).differentiableAt (by simp)).hasFDerivAt
    have hβd : HasFDerivAt β (hpost.comp ((fderiv ℝ α (ι0_clm w)).comp ι0_clm)) w :=
      hpost.hasFDerivAt.comp w (hαd.comp w ι0_clm.hasFDerivAt)
    rw [hβd.fderiv]
    change ((fderiv ℝ α (ι0_clm w)) (ι0_clm u)) (ι0_clm v) =
      ((fderiv ℝ α (ι0_clm w)) (ι0_clm v)) (ι0_clm u)
    exact hαc (ι0_clm w) (hι0_mem w hw) (ι0_clm u) (ι0_clm v)
  have hβp : ∫ t in (0 : ℝ)..(2 * Real.pi),
      β (Complex.exp ((t : ℂ) * Complex.I)) (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) = 0 := by
    simpa [β, hpost, ι0_clm_apply, γpos, γpos'] using hαp
  obtain ⟨h, hh⟩ := exact_on_Cstar hβs hβc hβp
  let f : E2 → ℂ := fun z => g z + h (z 0)
  have hf_deriv : ∀ z ∈ Upos, HasFDerivAt f (α z) z := by
    intro z hz
    have hz0 : z 0 ≠ 0 := by intro h0; simp [Upos, h0] at hz; linarith [norm_nonneg (z 1)]
    let proj0 : E2 →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
    have hh_comp : HasFDerivAt (fun x : E2 => h (x 0)) ((β (z 0)).comp proj0) z :=
      (hh (z 0) hz0).comp z proj0.hasFDerivAt
    have hsum := (hg z hz).add hh_comp
    have hL : (α z - (α (H_rad 0 z)).comp (H_rad 0)) + (β (z 0)).comp proj0 = α z := by
      ext v
      have hEq : ι0_clm (z 0) = H_rad 0 z := by ext i; fin_cases i <;> simp [ι0_clm_apply, H_rad_apply]
      have hEqv : ι0_clm (v 0) = H_rad 0 v := by ext i; fin_cases i <;> simp [ι0_clm_apply, H_rad_apply]
      change (α z v - α (H_rad 0 z) (H_rad 0 v)) + α (ι0_clm (z 0)) (ι0_clm (v 0)) = α z v
      rw [hEq, hEqv]
      ring
    rw [← hL]
    exact hsum
  refine ⟨f, contDiffOn_of_hasFDerivAt isOpen_Upos hf_deriv hαs, fun z hz => (hf_deriv z hz).fderiv.symm⟩

noncomputable def swapCLM : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    | 1 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)

lemma swapCLM_apply (z : E2) : swapCLM z = ![z 1, z 0] := by
  ext i; fin_cases i <;> simp [swapCLM]

lemma swapCLM_swapCLM (z : E2) : swapCLM (swapCLM z) = z := by
  ext i; fin_cases i <;> simp [swapCLM_apply]

lemma swapCLM_mem_Uneg {z : E2} (hz : z ∈ Upos) : swapCLM z ∈ Uneg := by
  simpa [Upos, Uneg, swapCLM_apply] using hz

lemma swapCLM_mem_Upos {z : E2} (hz : z ∈ Uneg) : swapCLM z ∈ Upos := by
  simpa [Upos, Uneg, swapCLM_apply] using hz

lemma ker_periods_eq_bot :
    LinearMap.ker (periodPosQ.prod periodNegQ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H α =>
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
    simp only [periodPosQ, periodNegQ, Submodule.liftQ_apply] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    let A : E2 → (E2 →L[ℝ] ℂ) := extendZero (M 2 S0)ᶜ α.1
    have hAs : ContDiffOn ℝ (⊤ : ℕ∞) A (M 2 S0)ᶜ := α.2.1
    have hAc : ∀ z ∈ (M 2 S0)ᶜ, ∀ u v : E2, fderiv ℝ A z u v = fderiv ℝ A z v u := α.2.2
    have hUpos_sub : Upos ⊆ (M 2 S0)ᶜ := fun z hz => by rw [compl_M_S0_eq]; exact Or.inl hz
    have hUneg_sub : Uneg ⊆ (M 2 S0)ᶜ := fun z hz => by rw [compl_M_S0_eq]; exact Or.inr hz
    have hAp_pos : ∫ t in (0 : ℝ)..(2 * Real.pi), A (γpos t) (γpos' t) = 0 := by
      convert hx.1 using 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [A, extendZero, γpos_mem t]
    obtain ⟨fpos, hfpos_s, hfpos_d⟩ :=
      exact_on_Upos (hAs.mono hUpos_sub) (fun z hz => hAc z (hUpos_sub hz)) hAp_pos
    let hpost : (E2 →L[ℝ] ℂ) →L[ℝ] (E2 →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ E2 E2 ℂ).flip swapCLM
    let Aswap : E2 → (E2 →L[ℝ] ℂ) := fun z => hpost (A (swapCLM z))
    have hAswap_s : ContDiffOn ℝ (⊤ : ℕ∞) Aswap Upos :=
      hpost.contDiff.comp_contDiffOn
        ((hAs.mono hUneg_sub).comp swapCLM.contDiff.contDiffOn fun z hz => swapCLM_mem_Uneg hz)
    have hAswap_c : ∀ z ∈ Upos, ∀ u v : E2, fderiv ℝ Aswap z u v = fderiv ℝ Aswap z v u := by
      intro z hz u v
      have hAd : HasFDerivAt A (fderiv ℝ A (swapCLM z)) (swapCLM z) :=
        ((hAs.contDiffAt (isClosed_M_S0.isOpen_compl.mem_nhds (hUneg_sub (swapCLM_mem_Uneg hz)))).differentiableAt (by simp)).hasFDerivAt
      have hsd : HasFDerivAt Aswap (hpost.comp ((fderiv ℝ A (swapCLM z)).comp swapCLM)) z :=
        hpost.hasFDerivAt.comp z (hAd.comp z swapCLM.hasFDerivAt)
      rw [hsd.fderiv]
      change ((fderiv ℝ A (swapCLM z)) (swapCLM u)) (swapCLM v) =
        ((fderiv ℝ A (swapCLM z)) (swapCLM v)) (swapCLM u)
      exact hAc (swapCLM z) (hUneg_sub (swapCLM_mem_Uneg hz)) (swapCLM u) (swapCLM v)
    have hAswap_p : ∫ t in (0 : ℝ)..(2 * Real.pi), Aswap (γpos t) (γpos' t) = 0 := by
      convert hx.2 using 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hs1 : swapCLM (γpos t) = γneg t := by ext i; fin_cases i <;> simp [swapCLM_apply, γpos, γneg]
      have hs2 : swapCLM (γpos' t) = γneg' t := by ext i; fin_cases i <;> simp [swapCLM_apply, γpos', γneg']
      simp [Aswap, hpost, A, extendZero, hs1, hs2, γneg_mem t]
    obtain ⟨fswap, hfswap_s, hfswap_d⟩ := exact_on_Upos hAswap_s hAswap_c hAswap_p
    let fneg : E2 → ℂ := fun z => fswap (swapCLM z)
    have hfneg_s : ContDiffOn ℝ (⊤ : ℕ∞) fneg Uneg :=
      hfswap_s.comp swapCLM.contDiff.contDiffOn fun z hz => swapCLM_mem_Upos hz
    have hfneg_d : ∀ z ∈ Uneg, A z = fderiv ℝ fneg z := by
      intro z hz
      have hfd : HasFDerivAt fswap (fderiv ℝ fswap (swapCLM z)) (swapCLM z) :=
        ((hfswap_s.contDiffAt (isOpen_Upos.mem_nhds (swapCLM_mem_Upos hz))).differentiableAt (by simp)).hasFDerivAt
      have hcomp : HasFDerivAt fneg ((fderiv ℝ fswap (swapCLM z)).comp swapCLM) z :=
        hfd.comp z swapCLM.hasFDerivAt
      rw [hcomp.fderiv, ← hfswap_d (swapCLM z) (swapCLM_mem_Upos hz)]
      ext v
      simp [Aswap, hpost, swapCLM_swapCLM]
    classical
    let f : E2 → ℂ := fun z => if ‖z 1‖ < ‖z 0‖ then fpos z else fneg z
    have hf_ev_pos : ∀ z ∈ Upos, f =ᶠ[nhds z] fpos := fun z hz =>
      Filter.eventuallyEq_of_mem (isOpen_Upos.mem_nhds hz) fun x hx => by simp [f, show ‖x 1‖ < ‖x 0‖ from hx]
    have hf_ev_neg : ∀ z ∈ Uneg, f =ᶠ[nhds z] fneg := fun z hz =>
      Filter.eventuallyEq_of_mem (isOpen_Uneg.mem_nhds hz) fun x hx => by
        simp [f, not_lt.mpr (le_of_lt (show ‖x 0‖ < ‖x 1‖ from hx))]
    refine ⟨f, ?_, ?_⟩
    · intro z hz
      rw [compl_M_S0_eq] at hz
      rcases hz with hz | hz
      · exact ((hfpos_s.contDiffAt (isOpen_Upos.mem_nhds hz)).congr_of_eventuallyEq (hf_ev_pos z hz)).contDiffWithinAt
      · exact ((hfneg_s.contDiffAt (isOpen_Uneg.mem_nhds hz)).congr_of_eventuallyEq (hf_ev_neg z hz)).contDiffWithinAt
    · intro z
      have hz : z.1 ∈ Upos ∪ Uneg := compl_M_S0_eq ▸ z.2
      have hAeq : α.1 z = A z.1 := by simp [A, extendZero, z.2]
      rw [hAeq]
      rcases hz with hz | hz
      · rw [(hf_ev_pos z.1 hz).fderiv_eq]; exact hfpos_d z.1 hz
      · rw [(hf_ev_neg z.1 hz).fderiv_eq]; exact hfneg_d z.1 hz

lemma finite_H1 :
    Module.Finite ℂ (DeRhamH1 2 (M 2 S0)ᶜ isClosed_M_S0.isOpen_compl) :=
  Module.Finite.of_injective (periodPosQ.prod periodNegQ)
    (LinearMap.ker_eq_bot.mp ker_periods_eq_bot)

end OMA.P_mo_31560_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_31560_c3.main) := by
  intro hMain
  have hSpan := hMain 2 (by norm_num) OMA.P_mo_31560_c3.S0
    OMA.P_mo_31560_c3.S0_infinite
    OMA.P_mo_31560_c3.S0_ne_zero
    OMA.P_mo_31560_c3.S0_distinct_hyp
    OMA.P_mo_31560_c3.isClosed_M_S0
    OMA.P_mo_31560_c3.compl_M_S0_nonempty
    OMA.P_mo_31560_c3.finite_H1
  exact OMA.P_mo_31560_c3.not_spanned hSpan
