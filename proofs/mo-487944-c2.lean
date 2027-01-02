import OMAStatements.S_mo_487944_c2
import Mathlib

-- Proves the formula. Duhamel: FTC on exp((1-s)X) exp(sY) gives exp Y - exp X as an integral;
-- exp is analytic, so its Frechet derivative is the limit of slopes, a continuous parametric integral.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_487944_c2

open OMA.S_mo_487944_c2
open NormedSpace intervalIntegral Filter Topology

variable {Alg : Type*} [NormedRing Alg] [NormedAlgebra ℝ Alg] [CompleteSpace Alg]

lemma exp_cont : Continuous (exp : Alg → Alg) :=
  continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt

lemma hasDerivAt_exp_one_sub (X : Alg) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp ((1 - u) • X)) (-(exp ((1 - s) • X) * X)) s := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (1 - s)
  have h3 := h2.scomp s h1
  simpa [Function.comp_def] using h3

/-- Duhamel: `exp Y - exp X` is the integral of `exp ((1 - s) X) (Y - X) exp (s Y)`. -/
lemma duhamel (X Y : Alg) :
    exp Y - exp X = ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * (Y - X) * exp (s • Y) := by
  have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => exp ((1 - u) • X) * exp (u • Y))
        (exp ((1 - s) • X) * (Y - X) * exp (s • Y)) s := by
    intro s _
    have h := (hasDerivAt_exp_one_sub X s).fun_mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y s)
    convert h using 1
    noncomm_ring
  have hc : Continuous (exp : Alg → Alg) := exp_cont
  have hcont : Continuous (fun s : ℝ => exp ((1 - s) • X) * (Y - X) * exp (s • Y)) := by
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp

/-- The Frechet derivative of `exp` at `X` in the direction `V`. -/
lemma fderiv_exp_apply (X V : Alg) :
    fderiv ℝ exp X V = ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * V * exp (s • X) := by
  have hd : DifferentiableAt ℝ (exp : Alg → Alg) X := (exp_analytic (𝕂 := ℝ) X).differentiableAt
  have hl : HasDerivAt (fun h : ℝ => X + h • V) V 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const V).const_add X
  have hline : HasDerivAt (fun h : ℝ => exp (X + h • V)) (fderiv ℝ exp X V) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  set Phi : ℝ → Alg := fun h => ∫ s in (0:ℝ)..1, exp ((1 - s) • X) * V * exp (s • (X + h • V))
    with hPhi
  have hc : Continuous (exp : Alg → Alg) := exp_cont
  have hPhic : Continuous Phi := by
    apply continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hslope : ∀ h : ℝ, h ≠ 0 → slope (fun h : ℝ => exp (X + h • V)) 0 h = Phi h := by
    intro h hh
    rw [slope_def_module]
    simp only [zero_smul, add_zero, sub_zero]
    rw [duhamel X (X + h • V)]
    have : ∀ s : ℝ, exp ((1 - s) • X) * (X + h • V - X) * exp (s • (X + h • V)) =
        h • (exp ((1 - s) • X) * V * exp (s • (X + h • V))) := by
      intro s
      rw [add_sub_cancel_left, mul_smul_comm, smul_mul_assoc]
    simp_rw [this, intervalIntegral.integral_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rfl
  have t1 := hasDerivAt_iff_tendsto_slope.mp hline
  have t2 : Tendsto Phi (𝓝[≠] (0:ℝ)) (𝓝 (Phi 0)) :=
    (hPhic.tendsto 0).mono_left nhdsWithin_le_nhds
  have t3 : Tendsto (slope (fun h : ℝ => exp (X + h • V)) 0) (𝓝[≠] (0:ℝ)) (𝓝 (Phi 0)) := by
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hslope h hh).symm
  rw [tendsto_nhds_unique t1 t3, hPhi]
  simp

theorem solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → (E →L[ℝ] E)), Differentiable ℝ A → ∀ t : ℝ,
      HasDerivAt (fun u => NormedSpace.exp (A u))
        (∫ s in (0:ℝ)..1,
          NormedSpace.exp ((1 - s) • A t) * deriv A t * NormedSpace.exp (s • A t)) t := by
  intro E _ _ _ A hA t
  have hd : DifferentiableAt ℝ (exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (A t) :=
    (exp_analytic (𝕂 := ℝ) (A t)).differentiableAt
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hA t).hasDerivAt
  rw [fderiv_exp_apply] at h
  exact h


open ContinuousLinearMap MeasureTheory


lemma exp_left (X V : Alg) : exp (ContinuousLinearMap.mul ℝ Alg X) V = exp X * V := by
  have hp (n : ℕ) : ((ContinuousLinearMap.mul ℝ Alg X)^n) V = X^n * V := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change X * ((ContinuousLinearMap.mul ℝ Alg X)^n) V = _
      rw [ih, mul_assoc]
  have h₁ := (exp_series_hasSum_exp' (𝕂 := ℝ) (ContinuousLinearMap.mul ℝ Alg X)).mapL
    (ContinuousLinearMap.apply ℝ Alg V)
  have h₂ := (exp_series_hasSum_exp' (𝕂 := ℝ) X).mapL ((ContinuousLinearMap.mul ℝ Alg).flip V)
  exact (show HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (X^n * V))
      (exp (ContinuousLinearMap.mul ℝ Alg X) V) by simpa [hp] using h₁).unique
    (by simpa [smul_mul_assoc] using h₂)

lemma exp_right (X V : Alg) : exp ((ContinuousLinearMap.mul ℝ Alg).flip X) V = V * exp X := by
  have hp (n : ℕ) : (((ContinuousLinearMap.mul ℝ Alg).flip X)^n) V = V * X^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ]
      change (((ContinuousLinearMap.mul ℝ Alg).flip X)^n) V * X = _
      rw [ih, mul_assoc]
  have h₁ := (exp_series_hasSum_exp' (𝕂 := ℝ) ((ContinuousLinearMap.mul ℝ Alg).flip X)).mapL
    (ContinuousLinearMap.apply ℝ Alg V)
  have h₂ := (exp_series_hasSum_exp' (𝕂 := ℝ) X).mapL (ContinuousLinearMap.mul ℝ Alg V)
  exact (show HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (V * X^n))
      (exp ((ContinuousLinearMap.mul ℝ Alg).flip X) V) by simpa [hp] using h₁).unique
    (by simpa [mul_smul_comm] using h₂)

noncomputable def commutator (X : Alg) : Alg →L[ℝ] Alg :=
  ContinuousLinearMap.mul ℝ Alg X - (ContinuousLinearMap.mul ℝ Alg).flip X

lemma exp_add_real {X Y : Alg} (h : Commute X Y) : exp (X + Y) = exp X * exp Y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((expSeries_radius_eq_top ℝ Alg).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ Alg).symm ▸ edist_lt_top _ _)

lemma exp_commutator (X V : Alg) (s : ℝ) :
    exp (s • commutator X) V = exp (s • X) * V * exp (-s • X) := by
  have hc : Commute (ContinuousLinearMap.mul ℝ Alg (s • X))
      ((ContinuousLinearMap.mul ℝ Alg).flip (-s • X)) := by
    change _ * _ = _ * _
    ext v
    change (s • X) * (v * (-s • X)) = ((s • X) * v) * (-s • X)
    rw [mul_assoc]
  rw [show s • commutator X = ContinuousLinearMap.mul ℝ Alg (s • X) +
      (ContinuousLinearMap.mul ℝ Alg).flip (-s • X) by simp [commutator, smul_sub, sub_eq_add_neg],
    exp_add_real hc]
  change exp (ContinuousLinearMap.mul ℝ Alg (s • X))
    (exp ((ContinuousLinearMap.mul ℝ Alg).flip (-s • X)) V) = _
  rw [exp_left, exp_right, mul_assoc]

lemma integrated_series (B : Alg →L[ℝ] Alg) (V : Alg) :
    (∫ s in (0:ℝ)..1, exp (s • B) V) =
      ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • (B^n) V := by
  let F (n : ℕ) (s : ℝ) := s^n • ((n.factorial : ℝ)⁻¹ • (B^n) V)
  let bound (n : ℕ) := ‖(n.factorial : ℝ)⁻¹ • ‖B‖^n‖ * ‖V‖
  have hcont (n : ℕ) : Continuous (F n) := by dsimp [F]; fun_prop
  have hsum (s : ℝ) : HasSum (fun n => F n s) (exp (s • B) V) := by
    have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (s • B)).mapL (ContinuousLinearMap.apply ℝ Alg V)
    have hp (n : ℕ) : ((s • B)^n) V = s^n • (B^n) V := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' (s • B), pow_succ' B, pow_succ' s]
        change s • B (((s • B)^n) V) = (s * s^n) • B ((B^n) V)
        rw [ih, map_smul, mul_smul]
    have heq : (fun n : ℕ => ContinuousLinearMap.apply ℝ Alg V
        ((n.factorial : ℝ)⁻¹ • (s • B)^n)) = (fun n => F n s) := by
      funext n
      simp only [F, ContinuousLinearMap.apply_apply, map_smul, smul_apply, hp]
      exact smul_comm (n.factorial : ℝ)⁻¹ (s^n) ((B^n) V)
    rw [heq] at h
    exact h
  have hb : Summable bound := (norm_expSeries_summable' (𝕂 := ℝ) ‖B‖).mul_right _
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (hasSum_integral_of_dominated_convergence
    (fun n (_ : ℝ) => bound n) (fun n => (hcont n).aestronglyMeasurable) ?_
    (Filter.Eventually.of_forall fun _ => hb) (integrable_const _) (Filter.Eventually.of_forall hsum)).tsum_eq.symm.trans ?_
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) 1))] with s hs
    have hs' : ‖s‖ ≤ 1 := by rw [Real.norm_of_nonneg hs.1.le]; exact hs.2
    simp only [F, bound, norm_smul, Real.norm_eq_abs, abs_pow, abs_norm]
    have hn := (B^n).le_opNorm V
    have hpow : ‖(B^n) V‖ ≤ ‖B‖^n * ‖V‖ :=
      hn.trans (mul_le_mul_of_nonneg_right (by
        rcases n with _ | n
        · simp only [pow_zero]
          exact (norm_id_le (𝕜 := ℝ) (E := Alg))
        · exact norm_pow_le' B (Nat.succ_pos n)) (norm_nonneg _))
    have hsp : |s|^n ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg s) hs' n
    calc
      _ ≤ 1 * (|(↑n.factorial : ℝ)⁻¹| * (‖B‖^n * ‖V‖)) := by gcongr
      _ = _ := by rw [one_mul, ← mul_assoc]
  · congr 1
    funext n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    change (∫ s in (0:ℝ)..1, s^n • ((n.factorial : ℝ)⁻¹ • (B^n) V)) = _
    rw [intervalIntegral.integral_smul_const, integral_pow, smul_smul]
    simp [Nat.factorial_succ, one_div, mul_comm]

lemma integral_commutator (X V : Alg) :
    (∫ s in (0:ℝ)..1, exp ((1 - s) • X) * V * exp (s • X)) =
      (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • ((fun Y => X * Y - Y * X)^[n] V)) * exp X := by
  have h (s : ℝ) : exp (s • X) = exp (-(1 - s) • X) * exp X := by
    have hc : Commute (-(1 - s) • X) X := (Commute.refl X).smul_left _
    rw [← exp_add_real hc, show -(1 - s) • X + X = s • X by
      conv_lhs => arg 2; rw [← one_smul ℝ X]
      rw [← add_smul, show -(1 - s) + 1 = s by ring]]
  have hpoint (s : ℝ) : exp ((1 - s) • X) * V * exp (s • X) =
      exp ((1 - s) • commutator X) V * exp X := by
    rw [exp_commutator, h s]
    simp only [mul_assoc]
  simp_rw [hpoint]
  let R := (ContinuousLinearMap.mul ℝ Alg).flip (exp X)
  change (∫ s in (0:ℝ)..1, R (exp ((1 - s) • commutator X) V)) = _
  rw [R.intervalIntegral_comp_comm (by have hc : Continuous (exp : (Alg →L[ℝ] Alg) → _) := exp_cont
                                       exact (by fun_prop : Continuous (fun s : ℝ =>
                                         exp ((1 - s) • commutator X) V)).intervalIntegrable _ _),
    integral_comp_sub_left (fun s : ℝ => exp (s • commutator X) V) 1]
  norm_num only [sub_self, sub_zero]
  rw [integrated_series]
  change (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • ((commutator X)^n) V) * exp X = _
  simp only [FunLike.coe_pow_eq_iterate]
  rfl

end OMA.P_mo_487944_c2

theorem OMA.solution : type_of% @OMA.S_mo_487944_c2.main := by
  refine ⟨OMA.P_mo_487944_c2.solution, ?_⟩
  intro E _ _ _ A hA t
  rw [← OMA.P_mo_487944_c2.integral_commutator]
  exact OMA.P_mo_487944_c2.solution E A hA t
