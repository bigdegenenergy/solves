import OMAStatements.S_mo_473403_c3

/-!
The sign-reversal pairing and predictable sign frame for the hyperbolic
Rademacher case adapt mo-473403-c2. The common frame below handles both
hyperbolic and spherical Rademacher geometries, derives the Gaussian kernels
from the flat covariance distance and scaling limits, proves law-level
rigidity for both constant-magnitude and Gaussian laws, and establishes the
L2, almost-sure, variance, MGF, and characteristic-function limits for
square-summable weighted sums.
-/

namespace OMA.P_mo_473403_c3

open OMA.S_mo_473403_c3 Real Filter Finset MeasureTheory
open ProbabilityTheory hiding moment
open scoped Topology NNReal ProbabilityTheory
noncomputable section

variable {N : ℕ}

private theorem hartley (x y : ℝ) :
    (cos x + sin x) * (cos y + sin y) = cos (x - y) + sin (x + y) := by
  rw [cos_sub, sin_add]
  ring

private theorem lawKernel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Ω → Ω) (U V : Ω → ℝ)
    (hr : MeasurePreserving r μ μ) (hU : Measurable U) (hV : Measurable V)
    (hUr : ∀ x, U (r x) = -U x) (hVr : ∀ x, V (r x) = -V x) :
    kernel .hyperbolic μ r U V = mgf (U - V) μ 1 ∧
    kernel .spherical μ r U V = ∫ x, cos (U x - V x) ∂μ := by
  constructor
  · simp [kernel, Model.reflect, feature, mgf, hVr, sub_eq_add_neg, exp_add]
  · have hc : Integrable (fun x => cos (U x - V x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_cos_le_one (U x - V x))
    have hs : Integrable (fun x => sin (U x + V x)) μ :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_sin_le_one (U x + V x))
    have he : (∫ x, sin (U x + V x) ∂μ) = 0 := by
      have hsm : AEStronglyMeasurable (fun x => sin (U x + V x)) (μ.map r) := by fun_prop
      have e := integral_map hr.measurable.aemeasurable hsm
      rw [hr.map_eq] at e
      simp only [hUr, hVr, ← neg_add, sin_neg, integral_neg] at e
      linarith
    simp only [kernel, Model.reflect, id_eq, feature, hartley]
    rw [integral_add hc hs, he, add_zero]

private theorem phase_map {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → ℝ) (hU : AEMeasurable U μ) (t : ℝ) :
    charFun (μ.map U) t = ∫ x, Complex.exp (((t * U x : ℝ) : ℂ) * Complex.I) ∂μ := by
  rw [charFun_apply_real, integral_map hU (by fun_prop)]
  congr 1
  funext x
  push_cast
  ring_nf

private theorem hermitian_kernel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : Ω → ℝ) (hU : Measurable U) (hV : Measurable V) :
    (∫ x, Complex.exp ((U x : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((V x : ℂ) * Complex.I)) ∂μ) =
      charFun (μ.map (U - V)) 1 := by
  rw [phase_map μ _ (by fun_prop)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  simp only [one_mul, Pi.sub_apply, Complex.ofReal_sub]
  ring

private theorem symBernoulli_isProb (c : ℝ) : IsProbabilityMeasure (symBernoulli c) := by
  unfold symBernoulli
  infer_instance

private theorem symBernoulli_mgf (c t : ℝ) : mgf id (symBernoulli c) t = cosh (t * c) := by
  rw [mgf, symBernoulli, integral_bernoulliMeasure, cosh_eq]
  simp
  ring

private theorem symBernoulli_charFun (c t : ℝ) :
    charFun (symBernoulli c) t = Complex.ofReal (cos (t * c)) := by
  rw [charFun_apply_real, symBernoulli, integral_bernoulliMeasure]
  simp only [Complex.ofReal_neg]
  change (1/2 : ℝ) • Complex.exp (((t : ℂ) * (c : ℂ)) * Complex.I) +
    (1 - (1/2 : ℝ)) • Complex.exp (((t : ℂ) * -(c : ℂ)) * Complex.I) = _
  rw [mul_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  simp only [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_mul]
  push_cast
  ring

private theorem symBernoulli_integrableExpSet (c : ℝ) :
    integrableExpSet id (symBernoulli c) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_univ, iff_true, symBernoulli]
  exact integrable_bernoulliMeasure _ _ _ _

private theorem fixedMagnitude_of_eq (m : Model) (c : ℝ) (hc : 0 ≤ c) (x : ℝ) (hx : |x| = c) (t : ℝ) :
    feature m (t * x) = m.c (t * c) + (x / c) * m.s (t * c) := by
  rcases hc.eq_or_lt with hzero | hc
  · have hx0 : x = 0 := abs_eq_zero.mp (hx.trans hzero.symm)
    subst x
    subst c
    cases m <;> simp [feature, Model.c, Model.s]
  rcases abs_cases x with ⟨hx', _⟩ | ⟨hx', _⟩
  · have e : x = c := hx'.symm.trans hx
    subst x
    cases m with
    | hyperbolic => simp [feature, Model.c, Model.s, hc.ne', cosh_eq, sinh_eq]; ring
    | spherical => simp [feature, Model.c, Model.s, hc.ne']
  · have e : x = -c := by linarith
    subst x
    cases m with
    | hyperbolic => simp [feature, Model.c, Model.s, hc.ne', cosh_eq, sinh_eq]; ring
    | spherical => simp [feature, Model.c, Model.s, hc.ne', mul_neg, cos_neg, sin_neg]

private theorem ae_geodesic_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (c : ℝ) (hc : 0 ≤ c) (m : Model) :
    (∀ t : ℝ, ∀ᵐ ω ∂μ, feature m (t * X ω) = m.c (t * c) + (X ω / c) * m.s (t * c)) ↔
      (∀ᵐ ω ∂μ, |X ω| = c) := by
  constructor
  · intro h
    cases m with
    | hyperbolic =>
      filter_upwards [h 1, h (-1)] with ω hp hn
      simp [feature, Model.c, Model.s, cosh_neg, sinh_neg] at hp hn
      apply cosh_injOn (abs_nonneg (X ω)) hc
      rw [cosh_abs, cosh_eq]
      linarith
    | spherical =>
      have hnat : ∀ᵐ ω ∂μ, ∀ n : ℕ,
          feature .spherical ((1 / ((n : ℝ) + 1)) * X ω) =
            Model.spherical.c ((1 / ((n : ℝ) + 1)) * c) +
              (X ω / c) * Model.spherical.s ((1 / ((n : ℝ) + 1)) * c) ∧
          feature .spherical (-(1 / ((n : ℝ) + 1)) * X ω) =
            Model.spherical.c (-(1 / ((n : ℝ) + 1)) * c) +
              (X ω / c) * Model.spherical.s (-(1 / ((n : ℝ) + 1)) * c) := by
        refine ae_all_iff.2 fun n => ?_
        filter_upwards [h (1 / ((n : ℝ) + 1)), h (-(1 / ((n : ℝ) + 1)))] with ω h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [hnat] with ω hω
      obtain ⟨n, hn⟩ := exists_nat_gt ((|X ω| + c + 1) / π)
      let t : ℝ := 1 / ((n : ℝ) + 1)
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ht : 0 < t := by positivity
      have htp : t * (|X ω| + c + 1) < π := by
        have h1 : |X ω| + c + 1 < ((n : ℝ) + 1) * π := by
          have hlt : (|X ω| + c + 1) / π < (n : ℝ) + 1 := by linarith
          exact (div_lt_iff₀ Real.pi_pos).mp hlt
        dsimp [t]
        rw [one_div_mul_eq_div]
        exact (div_lt_iff₀ hden).mpr (by linarith)
      obtain ⟨hp, hn'⟩ := hω n
      simp only [feature, Model.c, Model.s, neg_mul, cos_neg, sin_neg] at hp hn'
      have he : cos (t * |X ω|) = cos (t * c) := by
        have hcos : cos (t * X ω) = cos (t * c) := by linarith
        calc
          cos (t * |X ω|) = cos |t * X ω| := by rw [abs_mul, abs_of_pos ht]
          _ = cos (t * c) := (cos_abs _).trans hcos
      have hx : t * |X ω| ∈ Set.Icc (0 : ℝ) π := by
        constructor
        · positivity
        · nlinarith [mul_nonneg ht.le hc]
      have hy : t * c ∈ Set.Icc (0 : ℝ) π := by
        constructor
        · positivity
        · nlinarith [mul_nonneg ht.le (abs_nonneg (X ω))]
      exact mul_left_cancel₀ ht.ne' (strictAntiOn_cos.injOn hx hy he)
  · intro h t
    filter_upwards [h] with ω hω
    exact fixedMagnitude_of_eq m c hc (X ω) hω t

private theorem cosh_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) (hc : 0 ≤ c) :
    ((∀ t : ℝ, Integrable (fun ω => cosh (t * X ω)) μ) ∧
        (∀ t : ℝ, (∫ ω, cosh (t * X ω) ∂μ) = cosh (t * c))) ↔
      (∀ᵐ ω ∂μ, |X ω| = c) := by
  constructor
  · rintro ⟨hint, heq⟩
    have hle_step : ∀ n : ℕ, μ {ω | c + 1 / ((n : ℝ) + 1) ≤ |X ω|} = 0 := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let A : Set Ω := {ω | c + ε ≤ |X ω|}
      have hAm : MeasurableSet A := measurableSet_le measurable_const hm.abs
      have hbound : ∀ t : ℝ, 0 < t → (μ A).toReal ≤ 2 * exp (-(t * ε)) := by
        intro t ht
        have h1 : (∫ ω in A, (exp (t * (c + ε)) / 2 : ℝ) ∂μ) ≤
            ∫ ω in A, cosh (t * X ω) ∂μ := by
          apply setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
            (hint t).integrableOn hAm
          intro ω hω
          have hω' : c + ε ≤ |X ω| := hω
          have hmul : t * (c + ε) ≤ t * |X ω| := mul_le_mul_of_nonneg_left hω' ht.le
          have hcosh_le : cosh (t * (c + ε)) ≤ cosh (t * |X ω|) := by
            apply cosh_le_cosh.mpr
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact hmul
          have hhalf : exp (t * (c + ε)) / 2 ≤ cosh (t * (c + ε)) := by
            rw [cosh_eq]
            linarith [exp_pos (-(t * (c + ε)))]
          calc
            exp (t * (c + ε)) / 2 ≤ cosh (t * (c + ε)) := hhalf
            _ ≤ cosh (t * |X ω|) := hcosh_le
            _ = cosh (t * X ω) := by
              rw [← cosh_abs (t * X ω), abs_mul, abs_of_pos ht]
        have h2 : (∫ ω in A, cosh (t * X ω) ∂μ) ≤ ∫ ω, cosh (t * X ω) ∂μ :=
          setIntegral_le_integral (hint t) (Eventually.of_forall fun ω => (cosh_pos _).le)
        have h3 : cosh (t * c) ≤ exp (t * c) := by
          rw [cosh_eq]
          have hle : exp (-(t * c)) ≤ exp (t * c) := exp_le_exp.mpr (by nlinarith)
          linarith
        have h4 : (∫ ω in A, (exp (t * (c + ε)) / 2 : ℝ) ∂μ) =
            (μ A).toReal * (exp (t * (c + ε)) / 2) := by
          rw [setIntegral_const, smul_eq_mul]
          rfl
        have h5 : (μ A).toReal * (exp (t * (c + ε)) / 2) ≤ exp (t * c) := by
          linarith [h1, h2, heq t, h3, h4]
        have hpos : 0 < exp (t * (c + ε)) := exp_pos _
        have h6 : (μ A).toReal ≤ 2 * exp (t * c) / exp (t * (c + ε)) := by
          rw [le_div_iff₀ hpos]
          linarith
        calc
          (μ A).toReal ≤ 2 * exp (t * c) / exp (t * (c + ε)) := h6
          _ = 2 * exp (-(t * ε)) := by
            rw [mul_div_assoc, ← exp_sub]
            congr 2
            ring
      have hzero : (μ A).toReal ≤ 0 := by
        have htend : Tendsto (fun t : ℝ => 2 * exp (-(t * ε))) atTop (𝓝 0) := by
          have hmul : Tendsto (fun t : ℝ => -(t * ε)) atTop atBot := by
            have h1 : Tendsto (fun t : ℝ => t * ε) atTop atTop :=
              Tendsto.atTop_mul_const hε tendsto_id
            exact tendsto_neg_atTop_atBot.comp h1
          simpa using (tendsto_exp_atBot.comp hmul).const_mul (2 : ℝ)
        exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun t ht => hbound t (by linarith)⟩)
      have htoReal : (μ A).toReal = 0 := le_antisymm hzero ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right (measure_ne_top μ A)
    have hle_ae : ∀ᵐ ω ∂μ, |X ω| ≤ c := by
      have hsub : {ω | ¬ (|X ω| ≤ c)} ⊆ ⋃ n : ℕ, {ω | c + 1 / ((n : ℝ) + 1) ≤ |X ω|} := by
        intro ω hω
        have hω' : c < |X ω| := not_le.mp hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hω')
        exact Set.mem_iUnion.mpr ⟨n, show c + 1 / ((n : ℝ) + 1) ≤ |X ω| by linarith⟩
      rw [ae_iff]
      exact measure_mono_null hsub (measure_iUnion_null hle_step)
    have hnonneg : 0 ≤ᵐ[μ] fun ω => cosh c - cosh (X ω) := by
      filter_upwards [hle_ae] with ω hω
      have h1 : cosh (X ω) ≤ cosh c := by
        rw [← cosh_abs (X ω)]
        exact cosh_le_cosh.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hc]; exact hω)
      change (0 : ℝ) ≤ cosh c - cosh (X ω)
      linarith
    have hint1 : Integrable (fun ω => cosh (X ω)) μ := by
      simpa [one_mul] using hint 1
    have hzero_int : (∫ ω, (cosh c - cosh (X ω)) ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hint1, integral_const]
      have h1 := heq 1
      simp only [one_mul] at h1
      simp [h1]
    have hzero_ae : (fun ω => cosh c - cosh (X ω)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg ((integrable_const _).sub hint1)).mp hzero_int
    filter_upwards [hzero_ae] with ω hω
    have hce : cosh |X ω| = cosh c := by
      rw [cosh_abs]
      change cosh c - cosh (X ω) = 0 at hω
      linarith
    exact cosh_injOn (abs_nonneg (X ω)) hc hce
  · intro h
    constructor
    · intro t
      refine (integrable_const (cosh (t * c))).congr ?_
      filter_upwards [h] with ω hω
      calc
        cosh (t * c) = cosh (t * |X ω|) := by rw [hω]
        _ = cosh |t * X ω| := by rw [abs_mul, ← cosh_abs (t * |X ω|), abs_mul, abs_abs]
        _ = cosh (t * X ω) := cosh_abs _
    · intro t
      have he : (fun ω => cosh (t * X ω)) =ᵐ[μ] fun _ => cosh (t * c) := by
        filter_upwards [h] with ω hω
        calc
          cosh (t * X ω) = cosh |t * X ω| := (cosh_abs _).symm
          _ = cosh (|t| * |X ω|) := by rw [abs_mul]
          _ = cosh (|t| * c) := by rw [hω]
          _ = cosh |t * c| := by rw [abs_mul, abs_of_nonneg hc]
          _ = cosh (t * c) := cosh_abs _
      rw [integral_congr_ae he, integral_const]
      simp

private theorem cos_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) (hc : 0 ≤ c) :
    (∀ t : ℝ, (∫ ω, cos (t * X ω) ∂μ) = cos (t * c)) ↔
      (∀ᵐ ω ∂μ, |X ω| = c) := by
  constructor
  · intro h
    have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hm.aemeasurable
    have hnegm : Measurable (fun ω => -X ω) := measurable_neg.comp hm
    have : IsProbabilityMeasure (μ.map (fun ω => -X ω)) :=
      Measure.isProbabilityMeasure_map hnegm.aemeasurable
    let ν : Measure ℝ := μ.map X + μ.map (fun ω => -X ω)
    let ρ : Measure ℝ := Measure.dirac c + Measure.dirac (-c)
    have hchar : charFun ν = charFun ρ := by
      funext t
      have hint_exp (f : Ω → ℝ) (hf : Measurable f) :
          Integrable (fun ω => Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I)) μ :=
        Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
          rw [Complex.norm_exp_ofReal_mul_I])
      have hint_m (m : Measure ℝ) [IsFiniteMeasure m] :
          Integrable (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) m :=
        Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
          rw [Complex.norm_exp_ofReal_mul_I])
      have hν : charFun ν t = Complex.ofReal (2 * cos (t * c)) := by
        rw [charFun_apply_real]
        have e1 : (∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂ν) =
            (∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂μ.map X) +
              (∫ x, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂μ.map (fun ω => -X ω)) :=
          integral_add_measure (hint_m (μ.map X)) (hint_m (μ.map (fun ω => -X ω)))
        have e0 : (fun x : ℝ => Complex.exp ((t * x : ℂ) * Complex.I)) =
            (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) := by
          funext x; rw [Complex.ofReal_mul]
        rw [e0, e1, integral_map hm.aemeasurable (by fun_prop),
          integral_map hnegm.aemeasurable (by fun_prop),
          ← integral_add (hint_exp X hm) (hint_exp (fun ω => -X ω) hnegm)]
        have hsum : (fun ω => Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((t * -X ω : ℝ) : ℂ) * Complex.I)) =
            fun ω => Complex.ofReal (2 * cos (t * X ω)) := by
          funext ω
          rw [mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
            Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          push_cast
          ring
        rw [hsum]
        have hcos_int : Integrable (fun ω => 2 * cos (t * X ω)) μ :=
          Integrable.of_bound (by fun_prop) 2 (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            nlinarith [abs_cos_le_one (t * X ω)])
        have hclm := Complex.ofRealCLM.integral_comp_comm hcos_int
        change (∫ ω, Complex.ofReal (2 * cos (t * X ω)) ∂μ) =
          Complex.ofReal (∫ ω, 2 * cos (t * X ω) ∂μ) at hclm
        rw [hclm, integral_const_mul, h t]
      have hρ : charFun ρ t = Complex.ofReal (2 * cos (t * c)) := by
        rw [charFun_apply_real]
        have e0 : (fun x : ℝ => Complex.exp ((t * x : ℂ) * Complex.I)) =
            (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) := by
          funext x; rw [Complex.ofReal_mul]
        rw [e0, integral_add_measure (hint_m (Measure.dirac c)) (hint_m (Measure.dirac (-c))),
          integral_dirac, integral_dirac, mul_neg, Complex.ofReal_neg,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast
        ring
      exact hν.trans hρ.symm
    have heq : ν = ρ := Measure.ext_of_charFun hchar
    let S : Set ℝ := {x : ℝ | |x| ≠ c}
    have hSm : MeasurableSet S := (measurableSet_eq_fun measurable_abs measurable_const).compl
    have hρS : ρ S = 0 := by
      simp [ρ, Measure.add_apply, Measure.dirac_apply' _ hSm, S, abs_of_nonneg hc]
    have hνS : ν S = 0 := heq ▸ hρS
    have hmapS : (μ.map X) S = 0 := by
      have h0 : (μ.map X) S + (μ.map (fun ω => -X ω)) S = 0 := hνS
      exact (add_eq_zero.mp h0).1
    rw [Measure.map_apply hm hSm] at hmapS
    rw [ae_iff]
    exact hmapS
  · intro h t
    have he : (fun ω => cos (t * X ω)) =ᵐ[μ] fun _ => cos (t * c) := by
      filter_upwards [h] with ω hω
      calc
        cos (t * X ω) = cos |t * X ω| := (cos_abs _).symm
        _ = cos (|t| * |X ω|) := by rw [abs_mul]
        _ = cos (|t| * c) := by rw [hω]
        _ = cos |t * c| := by rw [abs_mul, abs_of_nonneg hc]
        _ = cos (t * c) := cos_abs _
    rw [integral_congr_ae he, integral_const]
    simp

private theorem mgf_symBernoulli_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) :
    (∀ t : ℝ, mgf X μ t = cosh (t * c)) ↔ μ.map X = symBernoulli c := by
  have := symBernoulli_isProb c
  constructor
  · intro h
    have hmgf : mgf X μ = mgf id (symBernoulli c) :=
      funext fun t => (h t).trans (symBernoulli_mgf c t).symm
    have hset : integrableExpSet X μ = Set.univ :=
      (integrableExpSet_eq_of_mgf hmgf).trans (symBernoulli_integrableExpSet c)
    have hcmgf : complexMGF X μ = complexMGF id (symBernoulli c) := by
      funext z
      apply eqOn_complexMGF_of_mgf hmgf
      simp [hset]
    simpa [Measure.map_id] using
      Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id hcmgf
  · intro h t
    rw [← mgf_id_map hm.aemeasurable, h, symBernoulli_mgf]

private theorem charFun_symBernoulli_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) :
    (∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (cos (t * c))) ↔
      μ.map X = symBernoulli c := by
  have := symBernoulli_isProb c
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hm.aemeasurable
  constructor
  · intro h
    exact Measure.ext_of_charFun (funext fun t => (h t).trans (symBernoulli_charFun c t).symm)
  · intro h t
    rw [h, symBernoulli_charFun]

private theorem mgf_gaussian_rigidity_aux {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (v : ℝ≥0) :
    (∀ t : ℝ, mgf X μ t = exp ((v : ℝ) * t^2 / 2)) ↔ μ.map X = gaussianReal 0 v := by
  constructor
  · intro h
    have hmgf : mgf X μ = mgf id (gaussianReal 0 v) := by
      funext t
      rw [h t, mgf_id_gaussianReal]
      congr 1
      ring
    have hset : integrableExpSet X μ = Set.univ :=
      (integrableExpSet_eq_of_mgf hmgf).trans integrableExpSet_id_gaussianReal
    have hcmgf : complexMGF X μ = complexMGF id (gaussianReal 0 v) := by
      funext z
      apply eqOn_complexMGF_of_mgf hmgf
      simp [hset]
    simpa [Measure.map_id] using
      Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id hcmgf
  · intro h t
    simp [← mgf_id_map hm.aemeasurable, h, mgf_id_gaussianReal]

private theorem mgf_gaussian_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) :
    (∀ t : ℝ, mgf X μ t = exp ((t * c)^2 / 2)) ↔
      μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩ := by
  have h := mgf_gaussian_rigidity_aux μ X hm ⟨c^2, sq_nonneg c⟩
  refine (forall_congr' fun t => ?_).trans h
  have he : (t * c)^2 / 2 = ((⟨c^2, sq_nonneg c⟩ : ℝ≥0) : ℝ) * t^2 / 2 := by
    change (t * c)^2 / 2 = c^2 * t^2 / 2
    ring
  rw [he]
  rfl

private theorem charFun_gaussian_rigidity_aux {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (v : ℝ≥0) :
    (∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (exp (-((v : ℝ) * t^2) / 2))) ↔
      μ.map X = gaussianReal 0 v := by
  have : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hcf (t : ℝ) : charFun (gaussianReal 0 v) t =
      Complex.ofReal (exp (-((v : ℝ) * t^2) / 2)) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  constructor
  · intro h
    exact Measure.ext_of_charFun (funext fun t => (h t).trans (hcf t).symm)
  · intro h t
    rw [h, hcf]

private theorem charFun_gaussian_rigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) :
    (∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (exp (-(t * c)^2 / 2))) ↔
      μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩ := by
  have h := charFun_gaussian_rigidity_aux μ X hm ⟨c^2, sq_nonneg c⟩
  refine (forall_congr' fun t => ?_).trans h
  have he : -(t * c)^2 / 2 = -(((⟨c^2, sq_nonneg c⟩ : ℝ≥0) : ℝ) * t^2) / 2 := by
    change -(t * c)^2 / 2 = -(c^2 * t^2) / 2
    ring
  rw [he]
  rfl

private theorem lawRigidity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X) (c : ℝ) (hc : 0 ≤ c) :
    (∀ m : Model,
      (∀ t : ℝ, ∀ᵐ ω ∂μ, feature m (t * X ω) = m.c (t * c) + (X ω / c) * m.s (t * c)) ↔
        (∀ᵐ ω ∂μ, |X ω| = c)) ∧
    (((∀ t : ℝ, Integrable (fun ω => cosh (t * X ω)) μ) ∧
        (∀ t : ℝ, (∫ ω, cosh (t * X ω) ∂μ) = cosh (t * c))) ↔
      (∀ᵐ ω ∂μ, |X ω| = c)) ∧
    ((∀ t : ℝ, (∫ ω, cos (t * X ω) ∂μ) = cos (t * c)) ↔
      (∀ᵐ ω ∂μ, |X ω| = c)) ∧
    ((∀ t : ℝ, mgf X μ t = cosh (t * c)) ↔ μ.map X = symBernoulli c) ∧
    ((∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (cos (t * c))) ↔
      μ.map X = symBernoulli c) ∧
    ((∀ t : ℝ, mgf X μ t = exp ((t * c)^2 / 2)) ↔
      μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩) ∧
    ((∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (exp (-(t * c)^2 / 2))) ↔
      μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩) :=
  ⟨ae_geodesic_rigidity μ X c hc, cosh_rigidity μ X hm c hc, cos_rigidity μ X hm c hc,
    mgf_symBernoulli_rigidity μ X hm c, charFun_symBernoulli_rigidity μ X hm c,
    mgf_gaussian_rigidity μ X hm c, charFun_gaussian_rigidity μ X hm c⟩

private theorem avg_const (c : ℝ) : mean (N := N) (fun _ => c) = c := by
  simp [mean]

private theorem avg_add (f g : Cube N → ℝ) :
    mean (fun s => f s + g s) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private theorem avg_scale (c : ℝ) (f : Cube N → ℝ) :
    mean (fun s => c * f s) = c * mean f := by
  rw [mean, ← mul_sum, mean, mul_div_assoc]

private theorem avg_odd (r : Cube N → Cube N) (hr : Function.Involutive r)
    (f : Cube N → ℝ) (hf : ∀ s, f (r s) = -f s) : mean f = 0 := by
  have e := Equiv.sum_comp hr.toPerm f
  change ∑ s, f (r s) = ∑ s, f s at e
  simp_rw [hf, sum_neg_distrib] at e
  rw [mean, show ∑ s, f s = 0 by linarith, zero_div]

private theorem rev_invol : Function.Involutive (@revSigns N) := by
  intro s
  funext j
  simp [revSigns]

private theorem rev_sign (i : ℕ) (s : Cube N) : signAt i (revSigns s) = -signAt i s := by
  by_cases h : i < N
  · cases hs : s ⟨i, h⟩ <;> simp [signAt, h, revSigns, hs]
  · simp [signAt, h]

private theorem rev_sum (a : ℕ → ℝ) (n : ℕ) (s : Cube N) :
    signedSum a n (revSigns s) = -signedSum a n s := by
  simp [signedSum, rev_sign]

private theorem past (a : ℕ → ℝ) {n i : ℕ} (hn : n ≤ i) (s t : Cube N)
    (h : ∀ j : Fin N, j.val < i → s j = t j) : signedSum a n s = signedSum a n t := by
  apply sum_congr rfl
  intro j hj
  have hj' := lt_of_lt_of_le (mem_range.mp hj) hn
  by_cases k : j < N
  · simp [signAt, k, h ⟨j,k⟩ hj']
  · simp [signAt, k]

private theorem reflect_invol (m : Model) : Function.Involutive (m.reflect (@revSigns N)) := by
  cases m
  · exact rev_invol
  · exact fun _ => rfl

private theorem orth (m : Model) (a : ℕ → ℝ) {i : ℕ} (hi : i < N)
    (f : Cube N → ℝ)
    (hf : ∀ s t, (∀ j : Fin N, j.val < i → s j = t j) → f s = f t) :
    pairing m f (axis m a i) = 0 := by
  let flip : Cube N → Cube N := fun s j => if j.val = i then !(s j) else s j
  have inv : Function.Involutive flip := by
    intro s
    funext j
    by_cases hj : j.val = i <;> simp [flip, hj]
  apply avg_odd flip inv
  intro s
  have e (j : Fin N) (hj : j.val < i) : flip s j = s j := by simp [flip, hj.ne]
  have p := past a (le_refl i) (flip s) s e
  have q : signAt i (flip s) = -signAt i s := by
    cases hs : s ⟨i,hi⟩ <;> simp [signAt, hi, flip, hs]
  cases m <;> simp [Model.reflect, axis, hf _ _ e, p, q, rev_sum, rev_sign]

private theorem symPair (m : Model) (f g : Cube N → ℝ) :
    pairing m f g = pairing m g f := by
  unfold pairing mean
  congr 1
  have inv := reflect_invol (N := N) m
  have e := Equiv.sum_comp inv.toPerm (fun s => g s * f (m.reflect revSigns s))
  change (∑ s, g (m.reflect revSigns s) * f (m.reflect revSigns (m.reflect revSigns s))) = _ at e
  simpa only [inv _, mul_comm] using e

private theorem gram (m : Model) (a : ℕ → ℝ) (i j : Fin N) :
    pairing (N := N) m (axis m a i) (axis m a j) = if i = j then m.sign else 0 := by
  have aux (k l : Fin N) (h : k < l) : pairing (N := N) m (axis m a k) (axis m a l) = 0 := by
    apply orth m a l.isLt
    intro s t he
    unfold axis
    rw [past a (show k.val ≤ l.val from h.le) s t he]
    simp [signAt, k.isLt, he k h]
  split
  · subst j
    cases m with
    | hyperbolic =>
      have eq (s : Cube N) :
          axis .hyperbolic a i s * axis .hyperbolic a i (revSigns s) = -1 := by
        simp only [axis, rev_sum, rev_sign, velocity]
        rw [mul_mul_mul_comm, ← exp_add]
        cases h : s i <;> simp [signAt, i.isLt, h]
      simp only [pairing, Model.reflect, eq, Model.sign]
      exact avg_const _
    | spherical =>
      have eq (s : Cube N) : axis .spherical a i s * axis .spherical a i s =
          1 + -sin (signedSum a i s + signedSum a i s) := by
        rw [axis, ← pow_two, mul_pow, velocity, sin_add]
        have ht := sin_sq_add_cos_sq (signedSum a i s)
        cases h : s i <;> simp [signAt, i.isLt, h] <;> nlinarith
      simp only [pairing, Model.reflect, id_eq, eq, Model.sign]
      rw [avg_add, avg_const, avg_odd revSigns rev_invol (fun s => -sin (signedSum a i s + signedSum a i s))
        (by intro s; rw [rev_sum, ← neg_add, sin_neg]), add_zero]
  · rename_i h
    rcases lt_or_gt_of_ne h with hh | hh
    · exact aux i j hh
    · rw [symPair]
      exact aux j i hh

private theorem expandPair (m : Model) (a : ℕ → ℝ) (t : ℝ) (x : Fin N → ℝ) (f : Cube N → ℝ) :
    pairing m (frame m a t x) f = t * pairing m (fun _ => 1) f +
      ∑ i : Fin N, x i * pairing m (axis m a i) f := by
  unfold pairing mean frame
  simp only [add_mul, sum_mul, sum_add_distrib, one_mul, mul_assoc,
    ← mul_div_assoc, mul_sum, ← sum_div, ← add_div]
  rw [sum_comm (s := univ) (t := univ) (f := fun (s : Cube N) (i : Fin N) =>
    x i * (axis m a i s * f (m.reflect revSigns s)))]

private theorem framePair (m : Model) (a : ℕ → ℝ) (t u : ℝ) (x y : Fin N → ℝ) :
    pairing m (frame m a t x) (frame m a u y) = t*u + m.sign * ∑ i, x i * y i := by
  have hz (i : Fin N) : pairing m (fun _ => 1) (axis m a i) = 0 :=
    orth m a i.isLt _ (fun _ _ _ => rfl)
  have h1 : pairing (N := N) m (fun _ => 1) (fun _ => 1) = 1 := by
    simpa only [pairing, mul_one] using (avg_const (N := N) 1)
  have ht : pairing m (fun _ => 1) (frame m a u y) = u := by
    rw [symPair, expandPair]
    simp [h1, fun i : Fin N => (symPair m (axis m a i) (fun _ => 1)).trans (hz i)]
  have hx (i : Fin N) : pairing m (axis m a i) (frame m a u y) = y i * m.sign := by
    rw [symPair, expandPair]
    simp [hz, gram, mul_ite]
  rw [expandPair, ht]
  simp_rw [hx, ← mul_assoc, mul_comm (_ * _) m.sign, ← mul_sum]

private theorem tilt (m : Model) (a : ℕ → ℝ) {i : ℕ} (hi : i < N) (u : ℝ) (s : Cube N) :
    arc m a i u s = m.c u * point m a i s + m.s u * axis m a i s := by
  cases m with
  | hyperbolic =>
    have e : exp (u * signAt i s) = cosh u + sinh u * signAt i s := by
      cases h : s ⟨i,hi⟩ <;> simp [signAt, hi, h, cosh_eq, sinh_eq] <;> ring
    simp only [arc, point, axis, feature, velocity, Model.c, Model.s, exp_add, e]
    ring
  | spherical =>
    cases h : s ⟨i, hi⟩ <;>
      simp [arc, point, axis, feature, velocity, Model.c, Model.s, signAt, hi, h,
        cos_add, sin_add] <;> ring

private theorem nextPt (m : Model) (a : ℕ → ℝ) (i : ℕ) (s : Cube N) :
    point m a (i + 1) s = arc m a i (a i) s := by
  simp [point, arc, signedSum, sum_range_succ]

private theorem finiteKernel (m : Model) (U V : Cube N → ℝ)
    (hU : ∀ s, U (revSigns s) = -U s) (hV : ∀ s, V (revSigns s) = -V s) :
    pairing m (fun s => feature m (U s)) (fun s => feature m (V s)) =
      mean (fun s => match m with
        | .hyperbolic => exp (U s - V s)
        | .spherical => cos (U s - V s)) := by
  cases m with
  | hyperbolic =>
    simp [pairing, Model.reflect, feature, hV, sub_eq_add_neg, exp_add]
  | spherical =>
    simp only [pairing, Model.reflect, id_eq, feature, hartley]
    rw [avg_add, avg_odd revSigns rev_invol (fun s => sin (U s + V s))
      (by intro s; rw [hU, hV, ← neg_add, sin_neg]), add_zero]

private theorem unitPt (m : Model) (a : ℕ → ℝ) (n : ℕ) :
    pairing (N := N) m (point m a n) (point m a n) = 1 := by
  unfold point
  rw [finiteKernel m _ _ (rev_sum a n) (rev_sum a n)]
  cases m <;> simpa using (avg_const (N := N) 1)

private theorem geod (m : Model) (a : ℕ → ℝ) {i : ℕ} (hi : i < N) (u v : ℝ) :
    pairing (N := N) m (arc m a i u) (arc m a i v) = m.c (u - v) := by
  unfold arc
  rw [finiteKernel m _ _ (by intro s; rw [rev_sum, rev_sign, mul_neg, neg_add])
    (by intro s; rw [rev_sum, rev_sign, mul_neg, neg_add])]
  simp only [add_sub_add_left_eq_sub, ← sub_mul]
  cases m with
  | hyperbolic =>
    simp only [Model.c]
    have h (s : Cube N) : exp ((u - v) * signAt i s) =
        cosh (u - v) + sinh (u - v) * signAt i s := by
      cases he : s ⟨i, hi⟩ <;> simp [signAt, hi, he, cosh_eq, sinh_eq] <;> ring
    simp_rw [h]
    rw [avg_add, avg_const, avg_odd revSigns rev_invol (fun s => sinh (u - v) * signAt i s) (by simp [rev_sign]), add_zero]
  | spherical =>
    simp only [Model.c]
    have h (s : Cube N) : cos ((u - v) * signAt i s) = cos (u - v) := by
      cases he : s ⟨i, hi⟩ <;> simp [signAt, hi, he]
      rw [← neg_sub, cos_neg]
    simp_rw [h]
    exact avg_const _

private theorem projection (m : Model) (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ N) :
    pairing (N := N) m (point m a n) (fun _ => 1) = ∏ i ∈ range n, m.c (a i) := by
  induction n with
  | zero =>
    have h : point (N := N) m a 0 = fun _ => 1 := by
      cases m <;> funext s <;> simp [point, signedSum, feature]
    rw [h]
    simpa only [pairing, mul_one, range_zero, prod_empty] using (avg_const (N := N) 1)
  | succ i ih =>
    have hi : i < N := hn
    have hz := (symPair (N := N) m (axis m a i) (fun _ => 1)).trans
      (orth m a hi _ (fun _ _ _ => rfl))
    rw [prod_range_succ, ← ih hi.le, mul_comm]
    simp only [pairing, mul_one] at hz ⊢
    simp_rw [nextPt, tilt m a hi]
    rw [avg_add, avg_scale, avg_scale, hz, mul_zero, add_zero]

private theorem mgfProjection (m : Model) (a : ℕ → ℝ) (n : ℕ) :
    moment m a n = ∏ i ∈ range n, m.c (a i) := by
  simpa only [moment, pairing, mul_one] using projection (N := n) m a n le_rfl

private theorem inFrame (m : Model) (a : ℕ → ℝ) (n : ℕ) (hn : n ≤ N) :
    ∃ (t : ℝ) (x : Fin N → ℝ), (∀ j : Fin N, n ≤ j.val → x j = 0) ∧
      point m a n = frame m a t x := by
  classical
  induction n with
  | zero =>
    refine ⟨1, fun _ => 0, by simp, ?_⟩
    cases m <;> funext s <;> simp [point, signedSum, feature, frame]
  | succ i ih =>
    have hi : i < N := hn
    let k : Fin N := ⟨i, hi⟩
    obtain ⟨t, x, hx, he⟩ := ih hi.le
    refine ⟨m.c (a i) * t, fun j => m.c (a i) * x j + if j = k then m.s (a i) else 0, ?_, ?_⟩
    · intro j hj
      have hjk : j ≠ k := by intro h; subst j; exact (Nat.not_succ_le_self i) hj
      simp [hx j (by omega), hjk]
    · funext s
      rw [nextPt, tilt m a hi, he]
      simp only [frame, add_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, zero_mul]
      rw [sum_ite_eq', if_pos (mem_univ k)]
      change _ + _ = _ + (_ + m.s (a i) * axis m a i s)
      ring

private theorem hyperbolic_lower (a : ℕ → ℝ) (n : ℕ) : 1 ≤ moment .hyperbolic a n := by
  rw [mgfProjection]
  exact one_le_prod (fun i _ => one_le_cosh (a i))

private theorem hyperbolic_limit (a : ℕ → ℝ) (ha : Summable (fun i => (a i)^2)) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (moment .hyperbolic a) atTop (𝓝 (cosh r)) := by
  have mono : Monotone (moment .hyperbolic a) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [mgfProjection, mgfProjection, prod_range_succ]
    exact le_mul_of_one_le_right (prod_nonneg fun i _ => (cosh_pos _).le) (one_le_cosh _)
  have bound : BddAbove (Set.range (moment .hyperbolic a)) := by
    refine ⟨exp ((∑' i, (a i)^2) / 2), ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [mgfProjection]
    calc
      _ ≤ ∏ i ∈ range n, exp ((a i)^2 / 2) :=
        prod_le_prod (fun i _ => (cosh_pos _).le) (fun i _ => cosh_le_exp_half_sq _)
      _ ≤ _ := by
        rw [← exp_sum, ← sum_div]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_right
          (ha.sum_le_tsum _ (fun i _ => sq_nonneg _)) (by norm_num))
  have h : 1 ≤ ⨆ n, moment .hyperbolic a n := (hyperbolic_lower a 0).trans (le_ciSup bound 0)
  refine ⟨arcosh _, arcosh_nonneg h, ?_⟩
  rw [cosh_arcosh h]
  exact tendsto_atTop_ciSup mono bound

private theorem spherical_limit (a : ℕ → ℝ) (ha : Summable (fun i => (a i)^2)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ π ∧ Tendsto (moment .spherical a) atTop (𝓝 (cos r)) := by
  have hs : Summable (fun i => cos (a i) - 1) := by
    apply (ha.div_const 2).of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x := a i)]
  have hp := Real.multipliable_one_add_of_summable hs
  have h : Multipliable (fun i => cos (a i)) := by
    simpa only [add_sub_cancel] using hp
  let q := ∏' i, cos (a i)
  have ht : Tendsto (moment .spherical a) atTop (𝓝 q) := by
    convert h.tendsto_prod_tprod_nat using 1
    funext n
    exact mgfProjection .spherical a n
  have hb (n : ℕ) : |moment .spherical a n| ≤ 1 := by
    rw [mgfProjection, abs_prod]
    exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => abs_cos_le_one _)
  have hq : |q| ≤ 1 := le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp ht) hb
  refine ⟨arccos q, arccos_nonneg _, arccos_le_pi _, ?_⟩
  rwa [cos_arccos (abs_le.mp hq).1 (abs_le.mp hq).2]

private theorem complex_projection (a : ℕ → ℝ) (n : ℕ) :
    complexMoment a n = (moment .spherical a n : ℂ) := by
  have hs := avg_odd (N := n) revSigns rev_invol
    (fun s => sin (signedSum a n s)) (by simp [rev_sum])
  have s0 : (∑ s : Cube n, sin (signedSum a n s)) = 0 := by
    exact (div_eq_zero_iff.mp hs).resolve_right (by positivity)
  unfold complexMoment moment point feature mean
  push_cast
  simp_rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, s0, Complex.ofReal_zero,
    zero_mul, add_zero]

private theorem tailPair (m : Model) (a : ℕ → ℝ) (n j : ℕ) (hnj : n ≤ j) (hj : j ≤ N) :
    pairing (N := N) m (point m a n) (point m a j) = ∏ i ∈ Ico n j, m.c (a i) := by
  let b (i : ℕ) := if n ≤ i then a i else 0
  have hI : (range j).filter (fun i => n ≤ i) = Ico n j := by
    ext i
    simp [and_comm]
  have hd (s : Cube N) : signedSum a j s - signedSum a n s = signedSum b j s := by
    unfold signedSum
    rw [← sum_range_add_sum_Ico (fun i => a i * signAt i s) hnj, add_sub_cancel_left,
      ← hI, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : n ≤ i <;> simp [b, h]
  have hz : point (N := N) m b 0 = fun _ => 1 := by
    cases m <;> funext s <;> simp [point, signedSum, feature]
  calc
    pairing m (point m a n) (point m a j) =
        pairing m (point m b j) (point m b 0) := by
      rw [symPair m (point m a n)]
      change pairing m (fun s : Cube N => feature m (signedSum a j s))
        (fun s => feature m (signedSum a n s)) =
          pairing m (fun s => feature m (signedSum b j s))
            (fun s => feature m (signedSum b 0 s))
      rw [finiteKernel (N := N) m _ _ (rev_sum a j) (rev_sum a n),
        finiteKernel (N := N) m _ _ (rev_sum b j) (rev_sum b 0)]
      have h0 (s : Cube N) : signedSum b 0 s = 0 := by simp [signedSum]
      simp only [hd, h0, sub_zero]
    _ = ∏ i ∈ range j, m.c (b i) := by rw [hz, projection m b j hj]
    _ = ∏ i ∈ Ico n j, m.c (a i) := by
      rw [← hI, prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases h : n ≤ i <;> cases m <;> simp [b, h, Model.c]

private theorem cos_prod_error (a : ℕ → ℝ) (s : Finset ℕ) :
    |(∏ i ∈ s, cos (a i)) - 1| ≤ (∑ i ∈ s, (a i)^2) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    set q := ∏ j ∈ s, cos (a j)
    have e : cos (a i) * q - 1 = cos (a i) * (q - 1) + (cos (a i) - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    have h := mul_le_of_le_one_left (abs_nonneg (q - 1)) (abs_cos_le_one (a i))
    linarith [one_sub_sq_div_two_le_cos (x := a i)]

private theorem tailError (m : Model) (a : ℕ → ℝ) (n j : ℕ) (hnj : n ≤ j) (hj : j ≤ N) :
    |pairing (N := N) m (point m a n) (point m a j) - 1| ≤
      exp ((∑ i ∈ Ico n j, (a i)^2) / 2) - 1 := by
  rw [tailPair m a n j hnj hj]
  cases m with
  | hyperbolic =>
    have h (i : ℕ) : Model.hyperbolic.c (a i) = cosh (a i) := rfl
    simp_rw [h]
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_prod (fun i _ => one_le_cosh _)))]
    apply sub_le_sub_right _ 1
    calc
      _ ≤ ∏ i ∈ Ico n j, exp ((a i)^2 / 2) :=
        prod_le_prod (fun i _ => (cosh_pos _).le) (fun i _ => cosh_le_exp_half_sq _)
      _ = _ := by rw [← exp_sum, ← sum_div]
  | spherical =>
    have e := add_one_le_exp ((∑ i ∈ Ico n j, (a i)^2) / 2)
    exact (cos_prod_error a (Ico n j)).trans (by linarith)

private theorem tailCauchy (m : Model) (a : ℕ → ℝ)
    (ha : Summable (fun i => (a i)^2)) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ (N n j : ℕ), K ≤ n → n ≤ j → j ≤ N →
      |pairing (N := N) m (point m a n) (point m a j) - 1| < ε := by
  let δ := log (1 + ε)
  have hδ : 0 < δ := log_pos (by linarith)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ha.hasSum.tendsto_sum_nat (δ / 2) (by positivity)
  refine ⟨K, fun N n j hKn hnj hj => (tailError (N := N) m a n j hnj hj).trans_lt ?_⟩
  have hn := hK n hKn
  have hj' := hK j (hKn.trans hnj)
  rw [Real.dist_eq] at hn hj'
  have hE : (∑ i ∈ Ico n j, (a i)^2) < δ := by
    have hu := (abs_lt.mp hj').2
    have hl := (abs_lt.mp hn).1
    linarith [sum_range_add_sum_Ico (fun i => (a i)^2) hnj]
  have hExp : exp ((∑ i ∈ Ico n j, (a i)^2) / 2) < exp δ :=
    exp_lt_exp.mpr (by linarith)
  rw [exp_log (by linarith : 0 < 1 + ε)] at hExp
  linarith

private theorem covarianceFrame {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ)
    (hi : iIndepFun X μ) (hL : ∀ i, MemLp (X i) 2 μ) :
    cov[weighted X s a, weighted X s b; μ] = ∑ i ∈ s, a i * b i * Var[X i; μ] := by
  classical
  unfold weighted
  rw [covariance_fun_sum_fun_sum' (fun i _ => (hL i).const_mul (a i))
      (fun j _ => (hL j).const_mul (b j))]
  apply sum_congr rfl
  intro i his
  rw [sum_eq_single i]
  · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (hL i).aemeasurable]
    ring
  · intro j _ hji
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hi.indepFun hji.symm).covariance_eq_zero (hL i) (hL j), mul_zero, mul_zero]
  · exact fun h => (h his).elim

private theorem tangent_at_zero (m : Model) (x : ℝ) :
    deriv (fun t => feature m (t*x)) 0 = x := by
  have h := (hasDerivAt_id (0 : ℝ)).mul_const x
  have hf : HasDerivAt (feature m) 1 (0 : ℝ) := by
    cases m with
    | hyperbolic => simpa [feature] using (Real.hasDerivAt_exp 0)
    | spherical =>
      have hs : HasDerivAt (cos + sin) 1 (0 : ℝ) := by
        simpa using (Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)
      exact hs
  have e := hf.comp_of_eq 0 h (by simp)
  simpa [Function.comp_def] using e.deriv

private theorem tangent_covariance {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ)
    (hi : iIndepFun X μ) (hL : ∀ i, MemLp (X i) 2 μ) (m : Model) :
    cov[fun x => deriv (fun t => feature m (t * weighted X s a x)) 0,
        fun x => deriv (fun t => feature m (t * weighted X s b x)) 0; μ] =
      ∑ i ∈ s, a i * b i * Var[X i; μ] := by
  simp_rw [tangent_at_zero]
  exact covarianceFrame μ X s a b hi hL

private theorem normalKernel {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hn : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    cov[weighted X s a, weighted X s b; μ] = ∑ i ∈ s, a i * b i ∧
    Var[weighted X s a - weighted X s b; μ] = ∑ i ∈ s, (a i - b i)^2 ∧
    mgf (weighted X s a - weighted X s b) μ 1 =
      exp (Var[weighted X s a - weighted X s b; μ] / 2) ∧
    (∫ ω, cos (weighted X s a ω - weighted X s b ω) ∂μ) =
      exp (-Var[weighted X s a - weighted X s b; μ] / 2) ∧
    (∫ ω, Complex.exp ((weighted X s a ω : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((weighted X s b ω : ℂ) * Complex.I)) ∂μ) =
      Complex.ofReal (exp (-Var[weighted X s a - weighted X s b; μ] / 2)) ∧
    (∀ r : Ω → Ω, MeasurePreserving r μ μ →
      (∀ i ∈ s, ∀ ω, X i (r ω) = -X i ω) →
      kernel .hyperbolic μ r (weighted X s a) (weighted X s b) =
        exp (Var[weighted X s a - weighted X s b; μ] / 2) ∧
      kernel .spherical μ r (weighted X s a) (weighted X s b) =
        exp (-Var[weighted X s a - weighted X s b; μ] / 2)) := by
  have hL (i : ι) : MemLp (X i) 2 μ := by
    change MemLp (id ∘ X i) 2 μ
    rw [← memLp_map_measure_iff (g := id) (by fun_prop) (hm i).aemeasurable, hn i]
    exact memLp_id_gaussianReal 2
  have hv (i : ι) : Var[X i; μ] = 1 := by
    change Var[id ∘ X i; μ] = 1
    rw [← variance_map (Y := X i) (X := id) (by fun_prop) (hm i).aemeasurable, hn i]
    simp [variance_id_gaussianReal]
  have hcov : cov[weighted X s a, weighted X s b; μ] = ∑ i ∈ s, a i * b i := by
    rw [covarianceFrame μ X s a b hi hL]
    simp [hv]
  let d : ι → ℝ := fun i => a i - b i
  have hdiff : weighted X s a - weighted X s b = weighted X s d := by
    funext ω
    simp [weighted, d, sub_mul, sum_sub_distrib]
  have hmU : Measurable (weighted X s a) := by unfold weighted; fun_prop
  have hmV : Measurable (weighted X s b) := by unfold weighted; fun_prop
  have hmD : Measurable (weighted X s d) := by unfold weighted; fun_prop
  have hvar : Var[weighted X s a - weighted X s b; μ] = ∑ i ∈ s, (a i - b i)^2 := by
    rw [hdiff, ← covariance_self hmD.aemeasurable, covarianceFrame μ X s d d hi hL]
    simp [hv, d, pow_two]
  have hWeighted : iIndepFun (fun i ω => d i * X i ω) μ :=
    hi.comp (fun i x => d i * x) (by fun_prop)
  have hmgf : mgf (weighted X s a - weighted X s b) μ 1 =
      exp (Var[weighted X s a - weighted X s b; μ] / 2) := by
    rw [hvar, hdiff]
    have e := hWeighted.mgf_sum (t := 1) (by fun_prop) s
    rw [show weighted X s d = ∑ i ∈ s, fun ω => d i * X i ω by
      funext ω; simp [weighted]]
    rw [e, sum_div, exp_sum]
    apply prod_congr rfl
    intro i _
    rw [mgf_const_mul, mgf_gaussianReal (hn i)]
    congr 1
    push_cast
    ring
  have hcf : charFun (μ.map (weighted X s a - weighted X s b)) 1 =
      Complex.ofReal (exp (-Var[weighted X s a - weighted X s b; μ] / 2)) := by
    rw [hvar, hdiff]
    have e := congrFun ((hWeighted.restrict s).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (measurable_const.mul (hm i)).aemeasurable)) 1
    simp only [Pi.mul_apply, Finset.prod_apply] at e
    change charFun (μ.map (fun ω => ∑ i ∈ s, d i * X i ω)) 1 = _
    rw [e, Complex.ofReal_exp, ← Finset.sum_neg_distrib, Complex.ofReal_div,
      Complex.ofReal_sum, sum_div, Complex.exp_sum]
    apply prod_congr rfl
    intro i _
    change charFun (μ.map (fun ω => d i * X i ω)) 1 = _
    rw [charFun_map_mul_comp (hm i).aemeasurable (d i) 1, hn i, charFun_gaussianReal]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hherm : (∫ ω, Complex.exp ((weighted X s a ω : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((weighted X s b ω : ℂ) * Complex.I)) ∂μ) =
      Complex.ofReal (exp (-Var[weighted X s a - weighted X s b; μ] / 2)) :=
    (hermitian_kernel μ _ _ hmU hmV).trans hcf
  have hcos : (∫ ω, cos (weighted X s a ω - weighted X s b ω) ∂μ) =
      exp (-Var[weighted X s a - weighted X s b; μ] / 2) := by
    have hre : (charFun (μ.map (weighted X s a - weighted X s b)) 1).re =
        ∫ ω, cos (weighted X s a ω - weighted X s b ω) ∂μ := by
      rw [phase_map μ _ (hmU.sub hmV).aemeasurable]
      have hint : Integrable (fun ω => Complex.exp
          (((1 * (weighted X s a - weighted X s b) ω : ℝ) : ℂ) * Complex.I)) μ :=
        Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
          rw [Complex.norm_exp_ofReal_mul_I])
      have e := integral_re (𝕜 := ℂ) hint
      simp only [RCLike.re_to_complex] at e
      rw [← e]
      congr 1
      funext ω
      simp only [one_mul, Pi.sub_apply, Complex.exp_mul_I,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← hre, hcf, Complex.ofReal_re]
  refine ⟨hcov, hvar, hmgf, hcos, hherm, ?_⟩
  intro r hr hXr
  have hUr : ∀ ω, weighted X s a (r ω) = -weighted X s a ω := by
    intro ω
    simp only [weighted, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi'
    rw [hXr i hi' ω, mul_neg]
  have hVr : ∀ ω, weighted X s b (r ω) = -weighted X s b ω := by
    intro ω
    simp only [weighted, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi'
    rw [hXr i hi' ω, mul_neg]
  obtain ⟨hkH, hkS⟩ := lawKernel μ r (weighted X s a) (weighted X s b) hr hmU hmV hUr hVr
  exact ⟨hkH.trans hmgf, hkS.trans hcos⟩

private theorem one_add_half_sq_le_cosh (x : ℝ) : 1 + x^2 / 2 ≤ cosh x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 + y^2 / 2 ≤ cosh y := by
    intro y hy
    have h1 : MonotoneOn (fun t : ℝ => sinh t - t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_sinh.sub continuous_id).continuousOn
      · exact ((differentiable_sinh.sub differentiable_id).differentiableOn)
      · intro t _
        have hd : HasDerivAt (fun t : ℝ => sinh t - t) (cosh t - 1) t :=
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [one_le_cosh t]
    have h2 : MonotoneOn (fun t : ℝ => cosh t - (1 + t^2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_cosh.sub (by fun_prop)).continuousOn
      · exact ((differentiable_cosh.sub (by fun_prop)).differentiableOn)
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hd : HasDerivAt (fun t : ℝ => cosh t - (1 + t^2 / 2)) (sinh t - t) t := by
          have hsq : HasDerivAt (fun t : ℝ => 1 + t^2 / 2) t t := by
            have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
            rwa [show (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by norm_num; try ring] at h
          exact (Real.hasDerivAt_cosh t).sub hsq
        rw [hd.deriv]
        have := h1 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht0 ht0
        simp only [sinh_zero, sub_zero] at this
        exact this
    have := h2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    simp only [cosh_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, sub_self] at this
    linarith
  have := hnonneg |x| (abs_nonneg x)
  rwa [sq_abs, cosh_abs] at this

private theorem cos_le_one_sub_half_sq_add_quart (x : ℝ) :
    cos x ≤ 1 - x^2 / 2 + x^4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → cos y ≤ 1 - y^2 / 2 + y^4 / 24 := by
    intro y hy
    have h1 : MonotoneOn (fun t : ℝ => sin t - t + t^3 / 6) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous fun t : ℝ => sin t - t + t^3 / 6).continuousOn
      · exact (by fun_prop : Differentiable ℝ fun t : ℝ => sin t - t + t^3 / 6).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun t : ℝ => sin t - t + t^3 / 6) (cos t - 1 + t^2 / 2) t := by
          have hc : HasDerivAt (fun t : ℝ => t^3 / 6) (t^2 / 2) t := by
            have h := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
            rwa [show ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t^2 / 2 by norm_num; try ring] at h
          exact ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add hc
        rw [hd.deriv]
        linarith [one_sub_sq_div_two_le_cos (x := t)]
    have h2 : MonotoneOn (fun t : ℝ => 1 - t^2 / 2 + t^4 / 24 - cos t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (by fun_prop : Continuous fun t : ℝ => 1 - t^2 / 2 + t^4 / 24 - cos t).continuousOn
      · exact (by fun_prop : Differentiable ℝ fun t : ℝ => 1 - t^2 / 2 + t^4 / 24 - cos t).differentiableOn
      · intro t ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hd : HasDerivAt (fun t : ℝ => 1 - t^2 / 2 + t^4 / 24 - cos t)
            (sin t - t + t^3 / 6) t := by
          have hp2 : HasDerivAt (fun t : ℝ => 1 - t^2 / 2) (-t) t := by
            have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
            rwa [show (0 : ℝ) - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = -t by norm_num; try ring] at h
          have hp4 : HasDerivAt (fun t : ℝ => t^4 / 24) (t^3 / 6) t := by
            have h := (hasDerivAt_pow 4 t).div_const (24 : ℝ)
            rwa [show ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 = t^3 / 6 by norm_num; try ring] at h
          have h := (hp2.add hp4).sub (Real.hasDerivAt_cos t)
          rwa [show -t + t^3 / 6 - -sin t = sin t - t + t^3 / 6 by ring] at h
        rw [hd.deriv]
        have := h1 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht0 ht0
        simp only [sin_zero, sub_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero] at this
        exact this
    have := h2 (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hy hy
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, cos_zero, sub_self] at this
    linarith
  have := hnonneg |x| (abs_nonneg x)
  have h4 : |x|^4 = x^4 := by
    calc |x|^4 = (|x|^2)^2 := by ring
    _ = (x^2)^2 := by rw [sq_abs]
    _ = x^4 := by ring
  rwa [sq_abs, h4, cos_abs] at this

private theorem scaling_single (m : Model) (u : ℝ) :
    Tendsto (fun k : ℕ => moment m (fun _ => u / Real.sqrt k) k)
      atTop (𝓝 (exp (-m.sign * u^2 / 2))) := by
  have hmom (k : ℕ) : moment m (fun _ => u / Real.sqrt k) k = (m.c (u / Real.sqrt k)) ^ k := by
    rw [mgfProjection, prod_const, card_range]
  simp_rw [hmom]
  cases m with
  | hyperbolic =>
    simp only [Model.c, Model.sign, neg_neg, one_mul]
    have hlog : Tendsto (fun k : ℕ => (k : ℝ) * log (cosh (u / Real.sqrt k))) atTop (𝓝 (u^2 / 2)) := by
      have hlo : Tendsto (fun k : ℕ => (u^2 / 2) / (1 + u^2 / (2 * (k : ℝ)))) atTop (𝓝 (u^2 / 2)) := by
        have hz : Tendsto (fun k : ℕ => u^2 / (2 * (k : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
        have hadd : Tendsto (fun k : ℕ => 1 + u^2 / (2 * (k : ℝ))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
        have hdiv : Tendsto (fun k : ℕ => (u^2 / 2) / (1 + u^2 / (2 * (k : ℝ))))
            atTop (𝓝 ((u^2 / 2) / 1)) :=
          (tendsto_const_nhds (x := u^2 / 2)).div hadd one_ne_zero
        rwa [div_one] at hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hsq : (u / Real.sqrt k)^2 = u^2 / (k : ℝ) := by
          rw [div_pow, sq_sqrt hkpos.le]
        have h1 : 1 + (u / Real.sqrt k)^2 / 2 ≤ cosh (u / Real.sqrt k) :=
          one_add_half_sq_le_cosh _
        have hpos : 0 < 1 + (u / Real.sqrt k)^2 / 2 := by positivity
        have hlog1 : 1 - (1 + (u / Real.sqrt k)^2 / 2)⁻¹ ≤ log (1 + (u / Real.sqrt k)^2 / 2) :=
          one_sub_inv_le_log_of_pos hpos
        have hlog2 : log (1 + (u / Real.sqrt k)^2 / 2) ≤ log (cosh (u / Real.sqrt k)) :=
          log_le_log hpos h1
        have halg : (u^2 / 2) / (1 + u^2 / (2 * (k : ℝ))) =
            (k : ℝ) * (1 - (1 + (u / Real.sqrt k)^2 / 2)⁻¹) := by
          rw [hsq]
          have hd : 1 + u^2 / (k : ℝ) / 2 ≠ 0 := by positivity
          field_simp [hkpos.ne', hd]
          ring
        rw [halg]
        exact mul_le_mul_of_nonneg_left (hlog1.trans hlog2) hkpos.le
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hsq : (u / Real.sqrt k)^2 = u^2 / (k : ℝ) := by
          rw [div_pow, sq_sqrt hkpos.le]
        have hle : log (cosh (u / Real.sqrt k)) ≤ (u / Real.sqrt k)^2 / 2 := by
          rw [← log_exp ((u / Real.sqrt k)^2 / 2)]
          exact log_le_log (cosh_pos _) (cosh_le_exp_half_sq _)
        have hm := mul_le_mul_of_nonneg_left hle hkpos.le
        rw [hsq] at hm
        calc
          (k : ℝ) * log (cosh (u / Real.sqrt k)) ≤ (k : ℝ) * (u^2 / (k : ℝ) / 2) := hm
          _ = u^2 / 2 := by field_simp [hkpos.ne']
    have hexp := continuous_exp.continuousAt.tendsto.comp hlog
    refine hexp.congr' ?_
    filter_upwards with k
    dsimp [Function.comp_def]
    rw [exp_nat_mul, exp_log (cosh_pos _)]
  | spherical =>
    simp only [Model.c, Model.sign, neg_one_mul]
    obtain ⟨K, hK⟩ := exists_nat_gt (u^2 + 1)
    have hlog : Tendsto (fun k : ℕ => (k : ℝ) * log (cos (u / Real.sqrt k))) atTop (𝓝 (-u^2 / 2)) := by
      have hlo : Tendsto (fun k : ℕ => -(u^2 / 2) / (1 - u^2 / (2 * (k : ℝ)))) atTop (𝓝 (-u^2 / 2)) := by
        have hz : Tendsto (fun k : ℕ => u^2 / (2 * (k : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
        have hsub : Tendsto (fun k : ℕ => 1 - u^2 / (2 * (k : ℝ))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
        have hdiv : Tendsto (fun k : ℕ => -(u^2 / 2) / (1 - u^2 / (2 * (k : ℝ))))
            atTop (𝓝 (-(u^2 / 2) / 1)) :=
          (tendsto_const_nhds (x := -(u^2 / 2))).div hsub one_ne_zero
        convert hdiv using 1
        rw [div_one, ← neg_div]
      have hhi : Tendsto (fun k : ℕ => -u^2 / 2 + u^4 / (24 * (k : ℝ))) atTop (𝓝 (-u^2 / 2)) := by
        have hz : Tendsto (fun k : ℕ => u^4 / (24 * (k : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 24) tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.add hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (max K 1)] with k hk
        have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
        have hkpos : (0 : ℝ) < (k : ℝ) := by
          have : (1 : ℕ) ≤ k := le_trans (le_max_right _ _) hk
          positivity
        have hsq : (u / Real.sqrt k)^2 = u^2 / (k : ℝ) := by
          rw [div_pow, sq_sqrt hkpos.le]
        have hsmall : u^2 / (k : ℝ) < 1 := (div_lt_one hkpos).mpr (by linarith)
        have hpos : 0 < 1 - (u / Real.sqrt k)^2 / 2 := by rw [hsq]; linarith
        have h1 : 1 - (u / Real.sqrt k)^2 / 2 ≤ cos (u / Real.sqrt k) :=
          one_sub_sq_div_two_le_cos
        have hlog1 : 1 - (1 - (u / Real.sqrt k)^2 / 2)⁻¹ ≤ log (1 - (u / Real.sqrt k)^2 / 2) :=
          one_sub_inv_le_log_of_pos hpos
        have hlog2 : log (1 - (u / Real.sqrt k)^2 / 2) ≤ log (cos (u / Real.sqrt k)) :=
          log_le_log hpos h1
        have halg : -(u^2 / 2) / (1 - u^2 / (2 * (k : ℝ))) =
            (k : ℝ) * (1 - (1 - (u / Real.sqrt k)^2 / 2)⁻¹) := by
          rw [hsq]
          have hden : 2 * (k : ℝ) - u^2 ≠ 0 := by nlinarith
          have h1' : 1 - u^2 / (2 * (k : ℝ)) = (2 * (k : ℝ) - u^2) / (2 * (k : ℝ)) := by
            field_simp [hkpos.ne']
          have h2' : 1 - u^2 / (k : ℝ) / 2 = (2 * (k : ℝ) - u^2) / (2 * (k : ℝ)) := by
            field_simp [hkpos.ne']
          rw [h1', h2']
          field_simp [hkpos.ne', hden]
          ring
        rw [halg]
        exact mul_le_mul_of_nonneg_left (hlog1.trans hlog2) hkpos.le
      · filter_upwards [eventually_ge_atTop (max K 1)] with k hk
        have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
        have hkpos : (0 : ℝ) < (k : ℝ) := by
          have : (1 : ℕ) ≤ k := le_trans (le_max_right _ _) hk
          positivity
        have hsq : (u / Real.sqrt k)^2 = u^2 / (k : ℝ) := by
          rw [div_pow, sq_sqrt hkpos.le]
        have hq4 : (u / Real.sqrt k)^4 = u^4 / (k : ℝ)^2 := by
          calc (u / Real.sqrt k)^4 = ((u / Real.sqrt k)^2)^2 := by ring
          _ = (u^2 / (k : ℝ))^2 := by rw [hsq]
          _ = u^4 / (k : ℝ)^2 := by ring
        have hsmall : u^2 / (k : ℝ) < 1 := (div_lt_one hkpos).mpr (by linarith)
        have hcospos : 0 < cos (u / Real.sqrt k) := by
          have h1 := one_sub_sq_div_two_le_cos (x := u / Real.sqrt k)
          rw [hsq] at h1
          linarith
        have hlog1 : log (cos (u / Real.sqrt k)) ≤ cos (u / Real.sqrt k) - 1 :=
          log_le_sub_one_of_pos hcospos
        have hcos2 : cos (u / Real.sqrt k) - 1 ≤
            -(u / Real.sqrt k)^2 / 2 + (u / Real.sqrt k)^4 / 24 := by
          linarith [cos_le_one_sub_half_sq_add_quart (u / Real.sqrt k)]
        have hm := mul_le_mul_of_nonneg_left (hlog1.trans hcos2) hkpos.le
        rw [hsq, hq4] at hm
        calc
          (k : ℝ) * log (cos (u / Real.sqrt k)) ≤
              (k : ℝ) * (-(u^2 / (k : ℝ)) / 2 + u^4 / (k : ℝ)^2 / 24) := hm
          _ = -u^2 / 2 + u^4 / (24 * (k : ℝ)) := by
            field_simp [hkpos.ne']
    have hexp := continuous_exp.continuousAt.tendsto.comp hlog
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hk)
    have hkpos : (0 : ℝ) < (k : ℝ) := by
      have : (1 : ℕ) ≤ k := le_trans (le_max_right _ _) hk
      positivity
    have hsq : (u / Real.sqrt k)^2 = u^2 / (k : ℝ) := by
      rw [div_pow, sq_sqrt hkpos.le]
    have hsmall : u^2 / (k : ℝ) < 1 := (div_lt_one hkpos).mpr (by linarith)
    have hcospos : 0 < cos (u / Real.sqrt k) := by
      have h1 := one_sub_sq_div_two_le_cos (x := u / Real.sqrt k)
      rw [hsq] at h1
      linarith
    dsimp [Function.comp_def]
    rw [exp_nat_mul, exp_log hcospos]

private theorem scalingLimit (m : Model) {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    Tendsto (fun k : ℕ => ∏ i ∈ s, moment m (fun _ => (a i - b i) / Real.sqrt k) k)
      atTop (𝓝 (exp (-m.sign * (∑ i ∈ s, (a i - b i)^2) / 2))) := by
  have hprod := tendsto_finsetProd s fun i _ => scaling_single m (a i - b i)
  convert hprod using 1
  rw [← exp_sum, mul_sum, sum_div]

private theorem ae_series {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (S : Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (hY : ∀ i, MemLp (Y i) 2 μ) (h0 : ∀ i, (∫ x, Y i x ∂μ) = 0)
    (hS : MemLp S 2 μ)
    (hL : Tendsto (fun n => eLpNorm ((fun x => ∑ i ∈ range n, Y i x) - S) 2 μ)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∑ i ∈ range n, Y i x) atTop (𝓝 (S x)) := by
  let Z (n : ℕ) (x : Ω) := ∑ i ∈ range n, Y i x
  let F := Filtration.natural Y (fun i => (hm i).stronglyMeasurable)
  have hZ (n : ℕ) : Integrable (Z n) μ :=
    integrable_finsetSum (range n) (fun i _ => (hY i).integrable (by norm_num))
  have hma : StronglyAdapted F (fun n => Z (n+1)) := by
    intro n
    apply Measurable.stronglyMeasurable
    apply Finset.measurable_fun_sum
    intro i hi
    apply (comap_measurable (Y i)).mono _ le_rfl
    change MeasurableSpace.comap (Y i) _ ≤ ⨆ j ≤ n, MeasurableSpace.comap (Y j) _
    exact le_iSup_of_le i (le_iSup_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) le_rfl)
  have hmart : Martingale (fun n => Z (n+1)) F μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hma (fun _ => hZ _) fun i => ?_
    have e : Z (i+1+1) - Z (i+1) = Y (i+1) := by
      funext x
      simp [Z, sum_range_succ]
    rw [e]
    exact (iIndepFun.condExp_natural_ae_eq_of_lt (fun j => (hm j).stronglyMeasurable) hi
      (Nat.lt_succ_self i)).trans (Eventually.of_forall fun x => h0 (i+1))
  have hLZ (n : ℕ) : MemLp (Z n) 2 μ := memLp_finsetSum (range n) (fun i _ => hY i)
  obtain ⟨C, hC⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp hL).bddAbove_range
  have hzb (n : ℕ) : eLpNorm (Z (n+1)) 1 μ ≤
      ↑(C + (eLpNorm S 2 μ).toNNReal) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
      (hZ (n+1)).1).trans ?_
    have hA := (hLZ (n+1)).sub hS
    have hB := eLpNorm_add_le hA.1 hS.1 (by norm_num : (1 : ENNReal) ≤ 2)
    rw [sub_add_cancel] at hB
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hS.2.ne]
    refine hB.trans (add_le_add_left ?_ _)
    have he : (eLpNorm (Z (n+1) - S) 2 μ).toNNReal ≤ C := hC (Set.mem_range_self (n+1))
    exact (ENNReal.coe_toNNReal hA.2.ne) ▸ ENNReal.coe_le_coe.mpr he
  have hAe := hmart.submartingale.ae_tendsto_limitProcess hzb
  have hAe' : ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 (F.limitProcess (fun n => Z (n+1)) μ x)) := by
    filter_upwards [hAe] with x hx
    exact (tendsto_add_atTop_iff_nat 1).mp hx
  have hP : TendstoInMeasure μ Z atTop S :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (fun n => (hZ n).1) hS.1 hL
  have hEq := tendstoInMeasure_ae_unique hP
    (tendstoInMeasure_of_tendsto_ae (fun n => (hZ n).1) hAe')
  filter_upwards [hAe', hEq] with x hx he
  rwa [← he] at hx

private theorem sign_mgf (t : ℝ) : mgf id fairSign t = cosh t := by
  simpa [fairSign, mul_one] using symBernoulli_mgf 1 t

private theorem sign_phase (t : ℝ) : charFun fairSign t = (cos t : ℂ) := by
  simpa [fairSign, mul_one] using symBernoulli_charFun 1 t

private theorem law_moments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (hm : Measurable U)
    (hl : μ.map U = fairSign ∨ μ.map U = gaussianReal 0 1) :
    HasSubgaussianMGF U 1 μ ∧ (∫ x, U x ∂μ) = 0 ∧ Var[U; μ] = 1 := by
  have hi {F : ℝ → ℝ} (hF : Measurable F) :
      Integrable (fun x => F (U x)) μ ↔ Integrable F (μ.map U) :=
    (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).symm
  have hm1 : HasSubgaussianMGF U 1 μ := by
    constructor
    · intro t
      apply (hi (F := fun x => exp (t * x)) (by fun_prop)).mpr
      rcases hl with hl | hl
      · rw [hl, fairSign, symBernoulli]
        exact integrable_bernoulliMeasure _ _ _ _
      · rw [hl]
        exact integrable_exp_mul_gaussianReal t
    · intro t
      rw [← mgf_id_map hm.aemeasurable]
      rcases hl with hl | hl
      · simpa [hl, sign_mgf] using cosh_le_exp_half_sq t
      · simp [hl, mgf_id_gaussianReal]
  refine ⟨hm1, ?_, ?_⟩
  · have e := integral_map (μ := μ) hm.aemeasurable (f := id) (by fun_prop)
    change (∫ x, x ∂μ.map U) = (∫ x, U x ∂μ) at e
    rw [← e]
    rcases hl with hl | hl
    · simp [hl, fairSign, symBernoulli, integral_bernoulliMeasure, smul_eq_mul]
      norm_num
    · simp [hl]
  · change Var[id ∘ U; μ] = 1
    rw [← variance_map (X := id) (by fun_prop) hm.aemeasurable]
    rcases hl with hl | hl
    · have : IsProbabilityMeasure fairSign := symBernoulli_isProb 1
      have hL : MemLp id 2 (μ.map U) :=
        (memLp_map_measure_iff (g := id) (by fun_prop) hm.aemeasurable).mpr (hm1.memLp 2)
      rw [hl] at hL ⊢
      rw [variance_eq_sub hL]
      norm_num [fairSign, symBernoulli, integral_bernoulliMeasure, smul_eq_mul]
    · simp [hl, variance_id_gaussianReal]

private theorem l2_series {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : Summable (fun i => (a i)^2)) (hi : iIndepFun X μ)
    (hL : ∀ i, MemLp (X i) 2 μ) (h0 : ∀ i, (∫ x, X i x ∂μ) = 0)
    (h1 : ∀ i, Var[X i; μ] = 1) :
    ∃ S : Ω → ℝ, MemLp S 2 μ ∧
      Tendsto (fun n => eLpNorm (weighted X (range n) a - S) 2 μ) atTop (𝓝 0) ∧
      Var[S; μ] = ∑' i, (a i)^2 := by
  let V (i : ℕ) : Lp ℝ 2 μ := (hL i).toLp (X i)
  have hinner (i j : ℕ) : inner ℝ (V i) (V j) = cov[X i, X j; μ] := by
    rw [MeasureTheory.L2.inner_def, covariance_eq_sub (hL i) (hL j), h0 i, zero_mul, sub_zero]
    apply integral_congr_ae
    filter_upwards [(hL i).coeFn_toLp, (hL j).coeFn_toLp] with x hxi hxj
    change inner ℝ (V i x) (V j x) = X i x * X j x
    rw [hxi, hxj]
    change X j x * X i x = _
    exact mul_comm _ _
  have ho : Orthonormal ℝ V := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    split_ifs with h
    · subst j
      rw [covariance_self (hL i).aemeasurable, h1]
    · exact (hi.indepFun h).covariance_eq_zero (hL i) (hL j)
  have hs := (ho.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
    (by simpa [Real.norm_eq_abs, sq_abs] using ha)
  have ht := hs.hasSum.tendsto_sum_nat
  let L : Lp ℝ 2 μ := ∑' i, a i • V i
  change Tendsto (fun n => ∑ i ∈ range n, a i • V i) atTop (𝓝 L) at ht
  have hSL : Tendsto (fun n => eLpNorm (weighted X (range n) a - (L : Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ht
    convert ht' using 2 with n
    apply eLpNorm_congr_ae
    have hc : ∀ᵐ x ∂μ, ∀ i, (a i • V i : Lp ℝ 2 μ) x = a i * X i x := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [Lp.coeFn_smul (a i) (V i), (hL i).coeFn_toLp] with x h₁ h₂
      change V i x = X i x at h₂
      rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]
    filter_upwards [Lp.coeFn_finsetSum (range n) (fun i => a i • V i), hc] with x hx hf
    change weighted X (range n) a x - L x = (∑ i ∈ range n, a i • V i : Lp ℝ 2 μ) x - L x
    rw [hx]
    simp [weighted, hf]
  have hmeanL : (∫ x, (L : Ω → ℝ) x ∂μ) = 0 := by
    have hZ0 (n : ℕ) : (∫ x, weighted X (range n) a x ∂μ) = 0 := by
      unfold weighted
      rw [integral_finsetSum (range n) (fun i _ => ((hL i).const_mul (a i)).integrable (by norm_num))]
      simp [integral_const_mul, h0]
    have hL1 : Tendsto (fun n => eLpNorm (weighted X (range n) a - (L : Ω → ℝ)) 1 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSL (fun _ => zero_le) ?_
      intro n
      have hZm : AEStronglyMeasurable (weighted X (range n) a) μ :=
        (memLp_finsetSum (range n) (fun i _ => (hL i).const_mul (a i))).1
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2)
        (hZm.sub (Lp.memLp L).1)
    have hintZ (n : ℕ) : Integrable (weighted X (range n) a) μ :=
      (memLp_finsetSum (range n) (fun i _ => (hL i).const_mul (a i))).integrable (by norm_num)
    have hintL : Integrable (L : Ω → ℝ) μ := (Lp.memLp L).integrable (by norm_num)
    have htint := tendsto_integral_of_L1' (L : Ω → ℝ) hintL.1 (Eventually.of_forall hintZ) hL1
    simp_rw [hZ0] at htint
    exact tendsto_nhds_unique htint tendsto_const_nhds
  have hvarL : Var[(L : Ω → ℝ); μ] = ∑' i, (a i)^2 := by
    rw [variance_eq_sub (Lp.memLp L), hmeanL, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    have hnorm : (∫ x, ((L : Ω → ℝ) x)^2 ∂μ) = ‖L‖^2 := by
      rw [← real_inner_self_eq_norm_sq L, MeasureTheory.L2.inner_def]
      congr 1
      funext x
      change (L x)^2 = (L x) * (L x)
      ring
    simp only [Pi.pow_apply]
    rw [hnorm]
    have hpart (n : ℕ) : ‖∑ i ∈ range n, a i • V i‖^2 = ∑ i ∈ range n, (a i)^2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      apply sum_congr rfl
      intro i hi'
      rw [inner_sum, sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp ho) i i]
        simp [pow_two]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp ho) i j, if_neg hji.symm]
        simp
      · exact fun h => (h hi').elim
    have hlim1 : Tendsto (fun n => ‖∑ i ∈ range n, a i • V i‖^2) atTop (𝓝 (‖L‖^2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp ht
    simp_rw [hpart] at hlim1
    exact tendsto_nhds_unique hlim1 ha.hasSum.tendsto_sum_nat
  exact ⟨L, Lp.memLp L, hSL, hvarL⟩

private theorem exp_l2_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) (c : ℝ≥0) (hZ : HasSubgaussianMGF Z c μ) (t : ℝ) :
    eLpNorm (fun x => exp (t * Z x)) 2 μ ≤ ENNReal.ofReal (exp ((c : ℝ) * t^2)) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ)
    (f := fun x => exp (t * Z x)) (p := (2 : ℝ≥0)) (by norm_num)
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  have e : (∫⁻ x, ‖exp (t * Z x)‖ₑ ^ (2 : ℝ) ∂μ) =
      ENNReal.ofReal (mgf Z μ (2*t)) := by
    rw [mgf, ofReal_integral_eq_lintegral_ofReal (hZ.integrable_exp_mul _) (Eventually.of_forall fun x => exp_nonneg _)]
    congr 1
    funext x
    rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      ← ENNReal.ofReal_pow (exp_nonneg _) , ← exp_nat_mul]
    congr 2
    ring
  apply (ENNReal.rpow_le_rpow_iff two_pos).mp
  calc
    _ = _ := h.trans e
    _ ≤ ENNReal.ofReal (exp ((c : ℝ) * (2*t)^2 / 2)) :=
      ENNReal.ofReal_le_ofReal (hZ.mgf_le (2*t))
    _ = _ := by
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul]
      congr 2
      push_cast
      ring

private theorem expectation_limit {Ω E : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → Ω → E) (g : Ω → E) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (C : ℝ) (hC : 0 < C) (hb : ∀ n, eLpNorm (f n) 2 μ ≤ ENNReal.ofReal C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hs (n : ℕ) (s : Set Ω) (hm : MeasurableSet s) :
      eLpNorm (s.indicator (f n)) 1 μ ≤ ENNReal.ofReal C * μ s ^ (1/2 : ℝ) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      (hf n).restrict).trans ?_
    norm_num [Measure.restrict_apply MeasurableSet.univ]
    gcongr
    exact (eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans (hb n)
  have hui : UnifIntegrable f 1 μ := by
    intro ε he
    refine ⟨(ε / C)^2, by positivity, fun n s hsm hμ => (hs n s hsm).trans ?_⟩
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((ε / C)^2) ^ (1/2 : ℝ) := by gcongr
      _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_pow (by positivity : 0 ≤ ε / C), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
        rw [← ENNReal.ofReal_mul hC.le, mul_comm C, div_mul_cancel₀ _ hC.ne']
  have hu : UniformIntegrable f 1 μ := by
    refine ⟨hf, hui, ⟨⟨C, hC.le⟩, fun n => ?_⟩⟩
    have heq : ENNReal.ofReal C = ENNReal.ofNNReal ⟨C, hC.le⟩ :=
      ENNReal.ofReal_eq_coe_nnreal hC.le
    rw [← heq]
    simpa using hs n Set.univ MeasurableSet.univ
  have hg := hu.integrable_of_ae_tendsto ht
  have hfi (n : ℕ) : Integrable (f n) μ :=
    (show MemLp (f n) 2 μ from ⟨hf n, (hb n).trans_lt ENNReal.ofReal_lt_top⟩).integrable (by norm_num)
  refine ⟨hg, tendsto_integral_of_L1' _ hg.1 (Eventually.of_forall hfi) ?_⟩
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hf
    (memLp_one_iff_integrable.mpr hg) hui ht

private theorem multipliable_c (m : Model) (a : ℕ → ℝ)
    (ha : Summable (fun i => (a i)^2)) : Multipliable (fun i => m.c (a i)) := by
  cases m with
  | hyperbolic =>
    apply Real.multipliable_of_summable_log (fun i => cosh_pos (a i))
    apply (ha.div_const 2).of_nonneg_of_le
    · exact fun i => log_nonneg (one_le_cosh (a i))
    · intro i
      rw [← log_exp ((a i)^2 / 2)]
      exact log_le_log (cosh_pos _) (cosh_le_exp_half_sq _)
  | spherical =>
    have hs : Summable (fun i => cos (a i) - 1) := by
      apply (ha.div_const 2).of_norm_bounded
      intro i
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
      linarith [one_sub_sq_div_two_le_cos (x := a i)]
    simpa only [add_sub_cancel, Model.c] using Real.multipliable_one_add_of_summable hs

private theorem actual_series {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : Summable (fun i => (a i)^2)) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hl : (∀ i, μ.map (X i) = fairSign) ∨ (∀ i, μ.map (X i) = gaussianReal 0 1)) :
    ∃ S : Ω → ℝ, MemLp S 2 μ ∧
      Tendsto (fun n => eLpNorm (weighted X (range n) a - S) 2 μ) atTop (𝓝 0) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => weighted X (range n) a x) atTop (𝓝 (S x))) ∧
      Var[S; μ] = ∑' i, (a i)^2 ∧
      (∀ t, Integrable (fun x => exp (t * S x)) μ) ∧
      ((∀ i, μ.map (X i) = fairSign) → ∀ t,
        mgf S μ t = ∏' i, cosh (t * a i) ∧
        charFun (μ.map S) t = (Complex.ofReal (∏' i, cos (t * a i)))) ∧
      ((∀ i, μ.map (X i) = gaussianReal 0 1) → ∀ t,
        mgf S μ t = exp (t^2 * Var[S; μ] / 2) ∧
        charFun (μ.map S) t = Complex.ofReal (exp (-(t^2 * Var[S; μ]) / 2))) := by
  have hmom i := law_moments μ (X i) (hm i) (hl.imp (fun h => h i) (fun h => h i))
  obtain ⟨S, hS, hSL, hvarS⟩ := l2_series μ X a ha hi (fun i => (hmom i).1.memLp 2)
    (fun i => (hmom i).2.1) (fun i => (hmom i).2.2)
  let Z n := weighted X (range n) a
  have hmZ (n : ℕ) : Measurable (Z n) := by unfold Z weighted; fun_prop
  let c (i : ℕ) : ℝ≥0 := ⟨(a i)^2, sq_nonneg _⟩
  have hWeighted : iIndepFun (fun i ω => a i * X i ω) μ :=
    hi.comp (fun i x => a i * x) (by fun_prop)
  have has : ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 (S x)) :=
    ae_series μ (fun i x => a i * X i x) S (by fun_prop) hWeighted
      (fun i => ((hmom i).1.memLp 2).const_mul (a i)) (fun i => by
        rw [integral_const_mul, (hmom i).2.1, mul_zero]) hS hSL
  have hSub n : HasSubgaussianMGF (Z n) (∑ i ∈ range n, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hWeighted (fun i _ => by
      have e := (hmom i).1.const_mul (a i)
      change HasSubgaussianMGF _ (c i * (1 : ℝ≥0)) μ at e
      rw [mul_one] at e
      exact e)
  have hExp t : Integrable (fun x => exp (t * S x)) μ ∧
      Tendsto (fun n => mgf (Z n) μ t) atTop (𝓝 (mgf S μ t)) := by
    let C := exp ((∑' i, (a i)^2) * t^2)
    apply expectation_limit μ (fun n x => exp (t * Z n x)) _ (by fun_prop)
      C (exp_pos _) _ _
    · intro n
      refine (exp_l2_bound μ _ _ (hSub n) t).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      push_cast
      exact mul_le_mul_of_nonneg_right (ha.sum_le_tsum _ (fun i _ => sq_nonneg _)) (sq_nonneg _)
    · filter_upwards [has] with x hx
      exact continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hx)
  have hPhase t : Tendsto (fun n => charFun (μ.map (Z n)) t) atTop
      (𝓝 (charFun (μ.map S) t)) := by
    simp_rw [phase_map μ _ (hmZ _).aemeasurable, phase_map μ S hS.aemeasurable]
    refine (expectation_limit μ (fun n x => Complex.exp (((t * Z n x : ℝ) : ℂ) * Complex.I))
      _ (by fun_prop) 1 one_pos ?_ ?_).2
    · intro n
      apply (eLpNorm_le_of_ae_bound (C := (1 : ℝ≥0))
        (Eventually.of_forall fun x => by
          change ‖Complex.exp ((↑(t * Z n x) : ℂ) * Complex.I)‖ ≤ (1 : ℝ)
          rw [Complex.norm_exp_ofReal_mul_I])).trans
      simp
    · filter_upwards [has] with x hx
      have he : Continuous (fun y : ℝ => Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact he.continuousAt.tendsto.comp hx
  have hMgfProd (n : ℕ) (t : ℝ) : mgf (Z n) μ t = ∏ i ∈ range n, mgf (X i) μ (a i * t) := by
    have e := hWeighted.mgf_sum (t := t) (by fun_prop) (range n)
    have eZ : Z n = ∑ i ∈ range n, fun ω => a i * X i ω := by
      funext ω
      simp [Z, weighted]
    simpa only [eZ, mgf_const_mul] using e
  have hCfProd (n : ℕ) (t : ℝ) : charFun (μ.map (Z n)) t =
      ∏ i ∈ range n, charFun (μ.map (X i)) (a i * t) := by
    unfold Z weighted
    have e := congrFun ((hWeighted.restrict (range n)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ => (measurable_const.mul (hm i)).aemeasurable)) t
    simp only [Pi.mul_apply, Finset.prod_apply] at e
    rw [e]
    exact prod_congr rfl fun i _ => charFun_map_mul_comp (hm i).aemeasurable _ _
  refine ⟨S, hS, hSL, has, hvarS, fun t => (hExp t).1, ?_, ?_⟩
  · intro hf t
    have hp : Summable (fun i => (t * a i)^2) := by
      simpa only [mul_pow] using ha.mul_left (t^2)
    have hH : Tendsto (fun n => ∏ i ∈ range n, cosh (t * a i)) atTop
        (𝓝 (∏' i, cosh (t * a i))) :=
      (multipliable_c .hyperbolic _ hp).tendsto_prod_tprod_nat
    have hP : Tendsto (fun n => (Complex.ofReal (∏ i ∈ range n, cos (t * a i)))) atTop
        (𝓝 (Complex.ofReal (∏' i, cos (t * a i)))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((multipliable_c .spherical _ hp).tendsto_prod_tprod_nat)
    constructor
    · apply tendsto_nhds_unique (f := fun n => mgf (Z n) μ t) (hExp t).2
      convert hH using 1
      funext n
      rw [hMgfProd]
      simp [← mgf_id_map (Measurable.aemeasurable (hm _)), hf, sign_mgf, mul_comm]
    · apply tendsto_nhds_unique (f := fun n => charFun (μ.map (Z n)) t) (hPhase t)
      convert hP using 1
      funext n
      rw [hCfProd]
      simp [hf, sign_phase, Complex.ofReal_prod, mul_comm]
  · intro hn t
    have hp : Summable (fun i => (t * a i)^2) := by
      simpa only [mul_pow] using ha.mul_left (t^2)
    have htsum : (∑' i, (t * a i)^2) = t^2 * Var[S; μ] := by
      rw [hvarS, ← tsum_mul_left]
      congr 1
      funext i
      ring
    constructor
    · have hG := continuous_exp.continuousAt.tendsto.comp (hp.hasSum.tendsto_sum_nat.div_const 2)
      rw [htsum] at hG
      apply tendsto_nhds_unique (f := fun n => mgf (Z n) μ t) (hExp t).2
      convert hG using 1
      funext n
      simp only [Function.comp_apply]
      rw [hMgfProd, sum_div, exp_sum]
      apply prod_congr rfl
      intro i _
      rw [mgf_gaussianReal (hn i)]
      push_cast
      congr 1
      ring
    · have hGc : Tendsto (fun n => Complex.ofReal (exp (-(∑ i ∈ range n, (t * a i)^2) / 2)))
          atTop (𝓝 (Complex.ofReal (exp (-(t^2 * Var[S; μ]) / 2)))) := by
        rw [← htsum]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          (continuous_exp.continuousAt.tendsto.comp (hp.hasSum.tendsto_sum_nat.neg.div_const 2))
      apply tendsto_nhds_unique (f := fun n => charFun (μ.map (Z n)) t) (hPhase t)
      convert hGc using 1
      funext n
      rw [hCfProd, Complex.ofReal_exp, ← Finset.sum_neg_distrib, Complex.ofReal_div,
        Complex.ofReal_sum, sum_div, Complex.exp_sum]
      apply prod_congr rfl
      intro i _
      rw [hn i, charFun_gaussianReal]
      congr 1
      push_cast
      ring

end
end OMA.P_mo_473403_c3

open OMA.S_mo_473403_c3 OMA.P_mo_473403_c3 Real Filter Finset MeasureTheory
open ProbabilityTheory hiding moment
open scoped Topology NNReal ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_473403_c3.main := by
  refine ⟨lawKernel, hermitian_kernel, lawRigidity, ?_, ?_, ?_,
    tangent_covariance, normalKernel, scalingLimit, actual_series⟩
  · intro m a
    refine ⟨fun N => ⟨framePair m a, ?_, ?_⟩, ?_⟩
    · intro n hn
      refine ⟨inFrame m a n hn, unitPt m a n, ?_, mgfProjection m a n⟩
      rw [projection m a n hn, mgfProjection]
    · intro i hi
      exact ⟨orth m a hi, geod m a hi, tilt m a hi, nextPt m a i⟩
    · intro ha
      cases m with
      | hyperbolic =>
        obtain ⟨r, hr, ht⟩ := hyperbolic_limit a ha
        exact ⟨r, hr, by simp, ht⟩
      | spherical =>
        obtain ⟨r, hr, hπ, ht⟩ := spherical_limit a ha
        exact ⟨r, hr, fun _ => hπ, ht⟩
  · intro m a
    exact ⟨fun _ n j hnj hj => tailPair m a n j hnj hj, tailCauchy m a⟩
  · intro a n
    exact ⟨complex_projection a n, hyperbolic_lower a n⟩
