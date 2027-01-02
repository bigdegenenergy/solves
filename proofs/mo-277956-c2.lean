import OMAStatements.S_mo_277956_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_277956_c2

namespace OMA.P_mo_277956_c2

open MeasureTheory Set Filter Topology Polynomial

/-! ### Laguerre polynomial pair via two-line recurrence -/

noncomputable def polyMR : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := polyMR k
    let m' := C ((k + 1 : ℕ) : ℝ) * p.1 - X * p.2
    let r' := m' + C ((k + 1 : ℕ) : ℝ) * p.2
    (m', r')

noncomputable def polyM (k : ℕ) : Polynomial ℝ := (polyMR k).1
noncomputable def polyR (k : ℕ) : Polynomial ℝ := (polyMR k).2

lemma polyM_zero : polyM 0 = 1 := rfl
lemma polyR_zero : polyR 0 = 1 := rfl

lemma polyM_succ (k : ℕ) :
    polyM (k + 1) = C ((k + 1 : ℕ) : ℝ) * polyM k - X * polyR k := rfl

lemma polyR_succ (k : ℕ) :
    polyR (k + 1) = polyM (k + 1) + C ((k + 1 : ℕ) : ℝ) * polyR k := rfl

lemma poly_natDegree_le (k : ℕ) :
    (polyM k).natDegree ≤ k ∧ (polyR k).natDegree ≤ k := by
  induction k with
  | zero =>
    simp [polyM_zero, polyR_zero]
  | succ k ih =>
    have hm : (polyM (k + 1)).natDegree ≤ k + 1 := by
      rw [polyM_succ]
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_le _ _) (le_trans ih.1 (Nat.le_succ k))
      · refine le_trans (natDegree_mul_le) ?_
        have hx : (X : Polynomial ℝ).natDegree ≤ 1 := natDegree_X_le
        omega
    have hr : (polyR (k + 1)).natDegree ≤ k + 1 := by
      rw [polyR_succ]
      refine le_trans (natDegree_add_le _ _) (max_le hm ?_)
      exact le_trans (natDegree_C_mul_le _ _) (le_trans ih.2 (Nat.le_succ k))
    exact ⟨hm, hr⟩

lemma poly_eval_neg_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < (polyM k).eval (-x) ∧ 0 < (polyR k).eval (-x) := by
  induction k with
  | zero => simp [polyM_zero, polyR_zero]
  | succ k ih =>
    have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hm : 0 < (polyM (k + 1)).eval (-x) := by
      rw [polyM_succ]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      nlinarith [ih.1, ih.2]
    have hr : 0 < (polyR (k + 1)).eval (-x) := by
      rw [polyR_succ]
      simp only [eval_add, eval_mul, eval_C]
      nlinarith [hm, ih.2]
    exact ⟨hm, hr⟩

lemma poly_deriv (k : ℕ) :
    (polyM k).derivative = polyM k - polyR k ∧
    (X * polyR k).derivative = C ((k + 1 : ℕ) : ℝ) * polyM k := by
  induction k with
  | zero =>
    simp [polyM_zero, polyR_zero]
  | succ k ih =>
    have hm : (polyM (k + 1)).derivative = polyM (k + 1) - polyR (k + 1) := by
      rw [polyM_succ, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
        ih.1, ih.2, polyR_succ, polyM_succ]
      ring
    have hm' : (polyM (k + 1)).derivative = -C ((k + 1 : ℕ) : ℝ) * polyR k := by
      rw [hm, polyR_succ]
      ring
    have hr : (X * polyR (k + 1)).derivative = C ((k + 2 : ℕ) : ℝ) * polyM (k + 1) := by
      have hrew : X * polyR (k + 1) = X * polyM (k + 1) + C ((k + 1 : ℕ) : ℝ) * (X * polyR k) := by
        rw [polyR_succ]
        ring
      rw [hrew, derivative_add, derivative_mul, derivative_X, one_mul,
        derivative_mul, derivative_C, zero_mul, zero_add, hm', ih.2, polyM_succ]
      have h1 : (C ((k + 1 : ℕ) : ℝ) : Polynomial ℝ) = C (k : ℝ) + 1 := by simp
      have h2 : (C ((k + 2 : ℕ) : ℝ) : Polynomial ℝ) = C (k : ℝ) + 2 := by
        simp
        rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
        norm_num
      rw [h1, h2]
      ring
    exact ⟨hm, hr⟩

/-! ### Exponential moment integrability and decay -/

lemma integrableOn_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp only [Real.rpow_natCast, add_sub_cancel_right]
  ring

lemma integrableOn_poly_mul_exp_neg (p : Polynomial ℝ) :
    IntegrableOn (fun t : ℝ => p.eval t * Real.exp (-t)) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t _
    simp only [eval_add, Pi.add_apply]
    ring
  | monomial n a =>
    have h := (integrableOn_pow_mul_exp_neg n).const_mul a
    refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro t _
    simp only [eval_monomial, mul_assoc]

lemma tendsto_pow_mul_exp_neg (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ n * Real.exp (-t)) atTop (nhds 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) 1 one_pos
  refine h.congr ?_
  intro t
  simp [Real.rpow_natCast]

lemma tendsto_poly_mul_exp_neg (p : Polynomial ℝ) :
    Tendsto (fun t : ℝ => p.eval t * Real.exp (-t)) atTop (nhds 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [eval_add, add_mul] using hp.add hq
  | monomial n a =>
    have h := (tendsto_pow_mul_exp_neg n).const_mul a
    rw [mul_zero] at h
    refine h.congr ?_
    intro t
    simp only [eval_monomial]
    ring

lemma integral_poly_deriv_sub_exp (p : Polynomial ℝ) :
    ∫ t in Ioi (0 : ℝ), (p.derivative.eval t - p.eval t) * Real.exp (-t) = -p.eval 0 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s => p.eval s * Real.exp (-s))
        ((p.derivative.eval t - p.eval t) * Real.exp (-t)) t := by
    intro t _
    have hp : HasDerivAt (fun s => p.eval s) (p.derivative.eval t) t := p.hasDerivAt t
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      change HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t at hcomp
      simpa only [mul_neg, mul_one] using hcomp
    have hprod : HasDerivAt (fun s => p.eval s * Real.exp (-s))
        (p.derivative.eval t * Real.exp (-t) + p.eval t * (-Real.exp (-t))) t :=
      hp.mul he
    rw [show p.derivative.eval t * Real.exp (-t) + p.eval t * (-Real.exp (-t)) =
      (p.derivative.eval t - p.eval t) * Real.exp (-t) by ring] at hprod
    exact hprod
  have hint : IntegrableOn (fun t : ℝ => (p.derivative.eval t - p.eval t) * Real.exp (-t))
      (Ioi 0) := by
    have h := integrableOn_poly_mul_exp_neg (p.derivative - p)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t _
    simp [eval_sub]
  have htend : Tendsto (fun s => p.eval s * Real.exp (-s)) atTop (nhds 0) :=
    tendsto_poly_mul_exp_neg p
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

/-! ### Orthogonality of polyM and polyR -/

lemma poly_ortho' (k : ℕ) :
    (∀ j < k, ∫ t in Ioi (0 : ℝ), t ^ j * (polyM k).eval t * Real.exp (-t) = 0) ∧
    (∀ j < k, ∫ t in Ioi (0 : ℝ), t ^ j * (t * (polyR k).eval t) * Real.exp (-t) = 0) := by
  induction k with
  | zero =>
    exact ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have hM : ∀ j < k + 1,
        ∫ t in Ioi (0 : ℝ), t ^ j * (polyM (k + 1)).eval t * Real.exp (-t) = 0 := by
      intro j hj
      let p : Polynomial ℝ := X ^ j * (X * polyR k)
      have hibp := integral_poly_deriv_sub_exp p
      have h0 : p.eval 0 = 0 := by
        simp [p, eval_mul, eval_pow, eval_X]
      rw [h0, neg_zero] at hibp
      have hdp : p.derivative - p =
          C ((j : ℕ) : ℝ) * (X ^ (j - 1) * (X * polyR k)) + X ^ j * polyM (k + 1) := by
        cases j with
        | zero =>
          simp only [p, pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add]
          rw [(poly_deriv k).2, polyM_succ]
        | succ m =>
          show (X ^ (m + 1) * (X * polyR k)).derivative - X ^ (m + 1) * (X * polyR k) = _
          rw [derivative_mul, derivative_X_pow, (poly_deriv k).2, Nat.add_sub_cancel]
          rw [polyM_succ]
          ring
      have h1 : IntegrableOn (fun t : ℝ => ((j : ℕ) : ℝ) * (t ^ (j - 1) * (t * (polyR k).eval t) * Real.exp (-t))) (Ioi 0) := by
        refine IntegrableOn.congr_fun
          ((integrableOn_poly_mul_exp_neg (X ^ (j - 1) * (X * polyR k))).const_mul ((j : ℕ) : ℝ))
          ?_ measurableSet_Ioi
        intro t _; simp [eval_mul, eval_pow, eval_X, mul_assoc]
      have h2 : IntegrableOn (fun t : ℝ => t ^ j * (polyM (k + 1)).eval t * Real.exp (-t)) (Ioi 0) := by
        refine IntegrableOn.congr_fun (integrableOn_poly_mul_exp_neg (X ^ j * polyM (k + 1)))
          ?_ measurableSet_Ioi
        intro t _; simp [eval_mul, eval_pow, eval_X]
      have heq :
          ∫ t in Ioi (0 : ℝ), (p.derivative.eval t - p.eval t) * Real.exp (-t) =
            ((j : ℕ) : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ (j - 1) * (t * (polyR k).eval t) * Real.exp (-t)) +
            (∫ t in Ioi (0 : ℝ), t ^ j * (polyM (k + 1)).eval t * Real.exp (-t)) := by
        rw [← integral_const_mul, ← integral_add h1 h2]
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro t _
        have := congrArg (eval t) hdp
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
        calc (p.derivative.eval t - p.eval t) * Real.exp (-t)
            = (((j : ℕ) : ℝ) * (t ^ (j - 1) * (t * (polyR k).eval t)) +
                t ^ j * (polyM (k + 1)).eval t) * Real.exp (-t) := by rw [this]
          _ = _ := by ring
      rw [heq] at hibp
      cases j with
      | zero =>
        simpa using hibp
      | succ m =>
        have hprev := ih.2 m (by omega)
        simp only [Nat.add_sub_cancel] at hibp
        rw [hprev, mul_zero, zero_add] at hibp
        exact hibp
    have hR : ∀ j < k + 1,
        ∫ t in Ioi (0 : ℝ), t ^ j * (t * (polyR (k + 1)).eval t) * Real.exp (-t) = 0 := by
      intro j hj
      let p : Polynomial ℝ := X ^ (j + 1) * polyM (k + 1)
      have hibp := integral_poly_deriv_sub_exp p
      have h0 : p.eval 0 = 0 := by
        simp [p, eval_mul, eval_pow, eval_X]
      rw [h0, neg_zero] at hibp
      have hdp : p.derivative - p =
          C ((j + 1 : ℕ) : ℝ) * (X ^ j * polyM (k + 1)) - X ^ j * (X * polyR (k + 1)) := by
        show (X ^ (j + 1) * polyM (k + 1)).derivative - X ^ (j + 1) * polyM (k + 1) = _
        rw [derivative_mul, derivative_X_pow, (poly_deriv (k + 1)).1, Nat.add_sub_cancel]
        ring
      have h1 : IntegrableOn (fun t : ℝ => ((j + 1 : ℕ) : ℝ) * (t ^ j * (polyM (k + 1)).eval t * Real.exp (-t))) (Ioi 0) := by
        refine IntegrableOn.congr_fun
          ((integrableOn_poly_mul_exp_neg (X ^ j * polyM (k + 1))).const_mul ((j + 1 : ℕ) : ℝ))
          ?_ measurableSet_Ioi
        intro t _; simp [eval_mul, eval_pow, eval_X, mul_assoc]
      have h2 : IntegrableOn (fun t : ℝ => t ^ j * (t * (polyR (k + 1)).eval t) * Real.exp (-t)) (Ioi 0) := by
        refine IntegrableOn.congr_fun (integrableOn_poly_mul_exp_neg (X ^ j * (X * polyR (k + 1))))
          ?_ measurableSet_Ioi
        intro t _; simp [eval_mul, eval_pow, eval_X]
      have heq :
          ∫ t in Ioi (0 : ℝ), (p.derivative.eval t - p.eval t) * Real.exp (-t) =
            ((j + 1 : ℕ) : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ j * (polyM (k + 1)).eval t * Real.exp (-t)) -
            (∫ t in Ioi (0 : ℝ), t ^ j * (t * (polyR (k + 1)).eval t) * Real.exp (-t)) := by
        rw [← integral_const_mul, ← integral_sub h1 h2]
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro t _
        have := congrArg (eval t) hdp
        simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at this
        calc (p.derivative.eval t - p.eval t) * Real.exp (-t)
            = (((j + 1 : ℕ) : ℝ) * (t ^ j * (polyM (k + 1)).eval t) -
                t ^ j * (t * (polyR (k + 1)).eval t)) * Real.exp (-t) := by rw [this]
          _ = _ := by ring
      rw [heq, hM j hj, mul_zero, zero_sub, neg_eq_zero] at hibp
      exact hibp
    exact ⟨hM, hR⟩

lemma integral_poly_ortho {w : Polynomial ℝ} {k : ℕ}
    (hw : ∀ j < k, ∫ t in Ioi (0 : ℝ), t ^ j * w.eval t * Real.exp (-t) = 0)
    {q : Polynomial ℝ} (hq : q = 0 ∨ q.natDegree < k) :
    ∫ t in Ioi (0 : ℝ), q.eval t * w.eval t * Real.exp (-t) = 0 := by
  rcases hq with rfl | hdeg
  · simp
  · have hqsum : q = ∑ j ∈ Finset.range k, C (q.coeff j) * X ^ j := by
      ext i
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hi : i < k
      · simp [Finset.mem_range.mpr hi]
      · simp only [Finset.mem_range, hi, if_false]
        exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (Nat.le_of_not_lt hi)))
    have hfun : ∀ t : ℝ, q.eval t * w.eval t * Real.exp (-t) =
        ∑ j ∈ Finset.range k, q.coeff j * (t ^ j * w.eval t * Real.exp (-t)) := by
      intro t
      conv_lhs => rw [hqsum]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hfun]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [integral_const_mul, hw j (Finset.mem_range.mp hj), mul_zero]
    · intro j _
      refine IntegrableOn.congr_fun
        ((integrableOn_poly_mul_exp_neg (X ^ j * w)).const_mul (q.coeff j))
        ?_ measurableSet_Ioi
      intro t _; simp [eval_mul, eval_pow, eval_X, mul_assoc]

/-! ### Integrability of rational-exponential integrands -/

lemma integrableOn_poly_exp_div {x : ℝ} (hx : 0 < x) (p : Polynomial ℝ) :
    IntegrableOn (fun t : ℝ => p.eval t * Real.exp (-t) / (x + t)) (Ioi 0) := by
  have hdom := (integrableOn_poly_mul_exp_neg p).norm.const_mul (1 / x)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => p.eval t * Real.exp (-t) / (x + t)) (Ioi 0) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (p.continuous.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      · exact (continuous_const.add continuous_id).continuousOn
      · intro t ht; linarith [mem_Ioi.mp ht]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x ≤ x + t := by linarith [mem_Ioi.mp ht]
    have hxt_pos : 0 < x + t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxt_pos, Real.norm_eq_abs]
    rw [div_eq_mul_inv, one_div, mul_comm (x⁻¹)]
    gcongr

lemma integral_poly_sq_exp_div_pos {x : ℝ} (hx : 0 < x) (p : Polynomial ℝ)
    (hp : p ≠ 0) (wt : ℝ → ℝ) (hwt_cont : ContinuousOn wt (Ioi 0))
    (hwt_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < wt t)
    (hint : IntegrableOn (fun t : ℝ => wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0)) :
    0 < ∫ t in Ioi (0 : ℝ), wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t) := by
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t) := by
    intro t ht
    have h1 := (hwt_pos t ht).le
    have h2 : 0 ≤ (p.eval t) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have h4 : 0 < x + t := by linarith [mem_Ioi.mp ht]
    positivity
  -- Find t0 > 0 with p.eval t0 ≠ 0
  have hex : ∃ t0 ∈ Ioi (0 : ℝ), p.eval t0 ≠ 0 := by
    by_contra h
    push Not at h
    have hinf : (Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have hfin : (p.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨t0, ht0_mem, ht0_not⟩ := (hinf.sdiff hfin).nonempty
    have hev : p.eval t0 = 0 := h t0 ht0_mem
    have hroot : t0 ∈ p.roots := (Polynomial.mem_roots hp).mpr hev
    exact ht0_not (Multiset.mem_toFinset.mpr hroot)
  obtain ⟨t0, ht0, hpt0⟩ := hex
  have hval_pos : 0 < wt t0 * (p.eval t0) ^ 2 * Real.exp (-t0) / (x + t0) := by
    have h1 := hwt_pos t0 ht0
    have h2 : 0 < (p.eval t0) ^ 2 := sq_pos_of_ne_zero hpt0
    have h3 : 0 < Real.exp (-t0) := Real.exp_pos _
    have h4 : 0 < x + t0 := by linarith [mem_Ioi.mp ht0]
    positivity
  have hcont : ContinuousOn (fun t : ℝ => wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((hwt_cont.mul ((p.continuous.pow 2).continuousOn)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
    · exact (continuous_const.add continuous_id).continuousOn
    · intro t ht; linarith [mem_Ioi.mp ht]
  exact setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hnn t ht) hint
    |>.mpr (by
      have hsub : IsOpen (Ioi (0 : ℝ) ∩ {t | 0 < wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t)}) :=
        hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
      have hne : (Ioi (0 : ℝ) ∩ {t | 0 < wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t)}).Nonempty :=
        ⟨t0, ht0, hval_pos⟩
      have hmeas_pos : 0 < volume (Ioi (0 : ℝ) ∩ {t | 0 < wt t * (p.eval t) ^ 2 * Real.exp (-t) / (x + t)}) :=
        hsub.measure_pos volume hne
      refine lt_of_lt_of_le hmeas_pos (measure_mono ?_)
      intro t ⟨ht1, ht2⟩
      exact ⟨ne_of_gt ht2, ht1⟩)

/-! ### Polynomial division trick for positivity of J and K -/

lemma exists_div_add_C {p : Polynomial ℝ} {x : ℝ} {k : ℕ} (hdeg : p.natDegree ≤ k) :
    ∃ q : Polynomial ℝ, p - C (p.eval (-x)) = (X + C x) * q ∧ (q = 0 ∨ q.natDegree < k) := by
  have hdvd : (X - C (-x)) ∣ (p - C (p.eval (-x))) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  have hdvd' : (X + C x) ∣ (p - C (p.eval (-x))) := by
    simpa [sub_neg_eq_add] using hdvd
  rcases hdvd' with ⟨q, hq⟩
  refine ⟨q, hq, ?_⟩
  by_cases hqz : q = 0
  · exact Or.inl hqz
  · right
    have hxc : (X + C x : Polynomial ℝ) ≠ 0 := by
      have := monic_X_add_C x
      exact this.ne_zero
    have h1 : (p - C (p.eval (-x))).natDegree = (X + C x).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hxc hqz]
    have h2 : (X + C x : Polynomial ℝ).natDegree = 1 := natDegree_X_add_C x
    have h3 : (p - C (p.eval (-x))).natDegree ≤ k :=
      le_trans (natDegree_sub_le _ _) (max_le hdeg (by simp))
    omega

noncomputable def Jfun (x : ℝ) (k : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (polyM k).eval t * Real.exp (-t) / (x + t)

noncomputable def Kfun (x : ℝ) (k : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t * (polyR k).eval t * Real.exp (-t) / (x + t)

lemma Jfun_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < Jfun x k := by
  have hpe : 0 < (polyM k).eval (-x) := (poly_eval_neg_pos hx k).1
  have hne : polyM k ≠ 0 := fun h => by simp [h] at hpe
  obtain ⟨q, hq_eq, hq_deg⟩ := exists_div_add_C (p := polyM k) (x := x) (poly_natDegree_le k).1
  have hmul : (polyM k).eval (-x) * Jfun x k =
      ∫ t in Ioi (0 : ℝ), (1 : ℝ) * ((polyM k).eval t) ^ 2 * Real.exp (-t) / (x + t) := by
    have hortho := integral_poly_ortho (poly_ortho' k).1 hq_deg
    have hsub_eq :
        (∫ t in Ioi (0 : ℝ), (1 : ℝ) * ((polyM k).eval t) ^ 2 * Real.exp (-t) / (x + t)) -
        (∫ t in Ioi (0 : ℝ), q.eval t * (polyM k).eval t * Real.exp (-t)) =
        (polyM k).eval (-x) * Jfun x k := by
      have hi1 := integrableOn_poly_exp_div hx ((polyM k) ^ 2)
      have hi1' : IntegrableOn (fun t : ℝ => (1 : ℝ) * ((polyM k).eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) :=
        hi1.congr_fun (fun t _ => by simp [eval_pow]) measurableSet_Ioi
      have hi2 : IntegrableOn (fun t : ℝ => q.eval t * (polyM k).eval t * Real.exp (-t)) (Ioi 0) :=
        (integrableOn_poly_mul_exp_neg (q * polyM k)).congr_fun
          (fun t _ => by simp [eval_mul]) measurableSet_Ioi
      rw [← integral_sub hi1' hi2, Jfun, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have hxt : x + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hqt : (polyM k).eval t - (polyM k).eval (-x) = (t + x) * q.eval t := by
        have := congrArg (eval t) hq_eq
        simpa [eval_sub, eval_C, eval_mul, eval_add, eval_X] using this
      field_simp [hxt]
      have hqt' : (polyM k).eval t - (x + t) * q.eval t = (polyM k).eval (-x) := by linarith [hqt]
      have hnum : (polyM k).eval t * ((polyM k).eval t - (x + t) * q.eval t) =
          (polyM k).eval (-x) * (polyM k).eval t := by rw [hqt']; ring
      linarith [hnum]
    rw [hortho, sub_zero] at hsub_eq
    exact hsub_eq.symm
  have hint_sq : IntegrableOn (fun t : ℝ => (1 : ℝ) * ((polyM k).eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) :=
    (integrableOn_poly_exp_div hx ((polyM k) ^ 2)).congr_fun
      (fun t _ => by simp [eval_pow]) measurableSet_Ioi
  have hpos := integral_poly_sq_exp_div_pos hx (polyM k) hne (fun _ => 1)
    continuousOn_const (fun _ _ => one_pos) hint_sq
  nlinarith [hmul, hpos, hpe]

lemma Kfun_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < Kfun x k := by
  have hpe : 0 < (polyR k).eval (-x) := (poly_eval_neg_pos hx k).2
  have hne : polyR k ≠ 0 := fun h => by simp [h] at hpe
  obtain ⟨q, hq_eq, hq_deg⟩ := exists_div_add_C (p := polyR k) (x := x) (poly_natDegree_le k).2
  have hmul : (polyR k).eval (-x) * Kfun x k =
      ∫ t in Ioi (0 : ℝ), t * ((polyR k).eval t) ^ 2 * Real.exp (-t) / (x + t) := by
    have hR_ortho : ∀ j < k, ∫ t in Ioi (0 : ℝ), t ^ j * (X * polyR k).eval t * Real.exp (-t) = 0 := by
      intro j hj
      simpa [eval_mul, eval_X] using (poly_ortho' k).2 j hj
    have hortho : ∫ t in Ioi (0 : ℝ), q.eval t * (t * (polyR k).eval t) * Real.exp (-t) = 0 := by
      simpa [eval_mul, eval_X] using integral_poly_ortho hR_ortho hq_deg
    have hsub_eq :
        (∫ t in Ioi (0 : ℝ), t * ((polyR k).eval t) ^ 2 * Real.exp (-t) / (x + t)) -
        (∫ t in Ioi (0 : ℝ), q.eval t * (t * (polyR k).eval t) * Real.exp (-t)) =
        (polyR k).eval (-x) * Kfun x k := by
      have hi1 : IntegrableOn (fun t : ℝ => t * ((polyR k).eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) :=
        (integrableOn_poly_exp_div hx (X * (polyR k) ^ 2)).congr_fun
          (fun t _ => by simp [eval_mul, eval_X, eval_pow]) measurableSet_Ioi
      have hi2 : IntegrableOn (fun t : ℝ => q.eval t * (t * (polyR k).eval t) * Real.exp (-t)) (Ioi 0) :=
        (integrableOn_poly_mul_exp_neg (q * (X * polyR k))).congr_fun
          (fun t _ => by simp [eval_mul, eval_X]) measurableSet_Ioi
      rw [← integral_sub hi1 hi2, Kfun, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have hxt : x + t ≠ 0 := by linarith [mem_Ioi.mp ht]
      have hqt : (polyR k).eval t - (polyR k).eval (-x) = (t + x) * q.eval t := by
        have := congrArg (eval t) hq_eq
        simpa [eval_sub, eval_C, eval_mul, eval_add, eval_X] using this
      field_simp [hxt]
      have hqt' : (polyR k).eval t - (x + t) * q.eval t = (polyR k).eval (-x) := by linarith [hqt]
      have hnum : t * (polyR k).eval t * ((polyR k).eval t - (x + t) * q.eval t) =
          (polyR k).eval (-x) * (t * (polyR k).eval t) := by rw [hqt']; ring
      linarith [hnum]
    rw [hortho, sub_zero] at hsub_eq
    exact hsub_eq.symm
  have hint_sq : IntegrableOn (fun t : ℝ => t * ((polyR k).eval t) ^ 2 * Real.exp (-t) / (x + t)) (Ioi 0) :=
    (integrableOn_poly_exp_div hx (X * (polyR k) ^ 2)).congr_fun
      (fun t _ => by simp [eval_mul, eval_X, eval_pow]) measurableSet_Ioi
  have hpos := integral_poly_sq_exp_div_pos hx (polyR k) hne (fun t => t)
    continuousOn_id (fun t ht => mem_Ioi.mp ht) hint_sq
  nlinarith [hmul, hpos, hpe]

/-! ### Exact recurrences for Jfun and Kfun -/

lemma integral_exp_neg_Ioi : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := integral_poly_deriv_sub_exp 1
  simp only [derivative_one, eval_zero, eval_one, zero_sub, neg_mul, one_mul,
    integral_neg, neg_inj] at h
  exact h

lemma Jfun_zero (x : ℝ) : Jfun x 0 = amplification x := by
  simp [Jfun, polyM_zero, amplification]

lemma Kfun_zero {x : ℝ} (hx : 0 < x) : Kfun x 0 = 1 - x * amplification x := by
  have hi1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) :=
    (integrableOn_poly_mul_exp_neg 1).congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hi2 : IntegrableOn (fun t : ℝ => x * (Real.exp (-t) / (x + t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_poly_exp_div hx 1).const_mul x)
      (fun t _ => by simp) measurableSet_Ioi
  have hsub : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) -
      (∫ t in Ioi (0 : ℝ), x * (Real.exp (-t) / (x + t))) = Kfun x 0 := by
    rw [← integral_sub hi1 hi2, Kfun]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have hxt : x + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    simp only [polyR_zero, eval_one, mul_one]
    field_simp [hxt]
    ring
  rw [integral_exp_neg_Ioi, integral_const_mul] at hsub
  exact hsub.symm

lemma Jfun_succ {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Jfun x (k + 1) = ((k + 1 : ℕ) : ℝ) * Jfun x k - Kfun x k := by
  have hi1 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * ((polyM k).eval t * Real.exp (-t) / (x + t))) (Ioi 0) :=
    (integrableOn_poly_exp_div hx (polyM k)).const_mul ((k + 1 : ℕ) : ℝ)
  have hi2 : IntegrableOn (fun t : ℝ => t * (polyR k).eval t * Real.exp (-t) / (x + t)) (Ioi 0) :=
    (integrableOn_poly_exp_div hx (X * polyR k)).congr_fun
      (fun t _ => by simp [eval_mul, eval_X]) measurableSet_Ioi
  rw [Jfun, Jfun, Kfun, ← integral_const_mul, ← integral_sub hi1 hi2]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  rw [polyM_succ]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

lemma Kfun_succ {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Kfun x (k + 1) = ((k + 1 : ℕ) : ℝ) * Kfun x k - x * Jfun x (k + 1) := by
  have hM0 : ∫ t in Ioi (0 : ℝ), (polyM (k + 1)).eval t * Real.exp (-t) = 0 := by
    have := (poly_ortho' (k + 1)).1 0 (Nat.zero_lt_succ k)
    simpa using this
  have hi0 : IntegrableOn (fun t : ℝ => (polyM (k + 1)).eval t * Real.exp (-t)) (Ioi 0) :=
    integrableOn_poly_mul_exp_neg (polyM (k + 1))
  have hi1 : IntegrableOn (fun t : ℝ => x * ((polyM (k + 1)).eval t * Real.exp (-t) / (x + t))) (Ioi 0) :=
    (integrableOn_poly_exp_div hx (polyM (k + 1))).const_mul x
  have hi2 : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * (t * (polyR k).eval t * Real.exp (-t) / (x + t))) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_poly_exp_div hx (X * polyR k)).const_mul ((k + 1 : ℕ) : ℝ))
      (fun t _ => by simp [eval_mul, eval_X]) measurableSet_Ioi
  have hstep :
      Kfun x (k + 1) =
        (∫ t in Ioi (0 : ℝ), (polyM (k + 1)).eval t * Real.exp (-t)) -
        x * Jfun x (k + 1) + ((k + 1 : ℕ) : ℝ) * Kfun x k := by
    have hi01 : IntegrableOn
        (fun t : ℝ => (polyM (k + 1)).eval t * Real.exp (-t) -
          x * ((polyM (k + 1)).eval t * Real.exp (-t) / (x + t))) (Ioi 0) :=
      hi0.sub hi1
    rw [Kfun, Jfun, Kfun, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi0 hi1, ← integral_add hi01 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have hxt : x + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    rw [polyR_succ]
    simp only [eval_add, eval_mul, eval_C]
    field_simp [hxt]
    ring
  rw [hM0, zero_sub] at hstep
  linarith

/-! ### Exact Nat continued fraction recurrence -/

def cfPair (p q : ℕ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (q, p))
  | k + 1 =>
    let s := cfPair p q k
    let u0 := s.1.1; let v0 := s.1.2
    let u1 := s.2.1; let v1 := s.2.2
    let u2 := u1 + (k + 1) * q * u0
    let v2 := v1 + (k + 1) * q * v0
    let u3 := p * u2 + (k + 1) * q * u1
    let v3 := p * v2 + (k + 1) * q * v1
    ((u2, v2), (u3, v3))

lemma cfPair_rel {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (k : ℕ) :
    let s := cfPair p q k
    let x : ℝ := (p : ℝ) / q
    (s.1.2 : ℝ) * amplification x - (s.1.1 : ℝ) = (q : ℝ) ^ k * Jfun x k ∧
    (s.2.1 : ℝ) - (s.2.2 : ℝ) * amplification x = (q : ℝ) ^ (k + 1) * Kfun x k := by
  have hx : 0 < (p : ℝ) / q := by positivity
  induction k with
  | zero =>
    constructor
    · simp [cfPair, Jfun_zero]
    · simp only [cfPair, Nat.zero_add, pow_one, Kfun_zero hx]
      have hqr : (q : ℝ) ≠ 0 := by positivity
      field_simp [hqr]
  | succ k ih =>
    simp only [cfPair]
    obtain ⟨ih1, ih2⟩ := ih
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hJ : (((cfPair p q k).2.2 + (k + 1) * q * (cfPair p q k).1.2 : ℕ) : ℝ) *
        amplification ((p : ℝ) / q) -
        (((cfPair p q k).2.1 + (k + 1) * q * (cfPair p q k).1.1 : ℕ) : ℝ) =
        (q : ℝ) ^ (k + 1) * Jfun ((p : ℝ) / q) (k + 1) := by
      rw [Jfun_succ hx k]
      push_cast
      have hpow : (q : ℝ) ^ (k + 1) = (q : ℝ) * (q : ℝ) ^ k := by ring
      calc (((cfPair p q k).2.2 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.2 : ℝ)) *
              amplification ((p : ℝ) / q) -
              (((cfPair p q k).2.1 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.1 : ℝ))
          = ((k : ℝ) + 1) * (q : ℝ) *
              (((cfPair p q k).1.2 : ℝ) * amplification ((p : ℝ) / q) - ((cfPair p q k).1.1 : ℝ)) -
            (((cfPair p q k).2.1 : ℝ) - ((cfPair p q k).2.2 : ℝ) * amplification ((p : ℝ) / q)) := by ring
        _ = ((k : ℝ) + 1) * (q : ℝ) * ((q : ℝ) ^ k * Jfun ((p : ℝ) / q) k) -
            (q : ℝ) ^ (k + 1) * Kfun ((p : ℝ) / q) k := by rw [ih1, ih2]
        _ = (q : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * Jfun ((p : ℝ) / q) k - Kfun ((p : ℝ) / q) k) := by
            rw [hpow]; ring
    have hK :
        ((p * ((cfPair p q k).2.1 + (k + 1) * q * (cfPair p q k).1.1) +
            (k + 1) * q * (cfPair p q k).2.1 : ℕ) : ℝ) -
        ((p * ((cfPair p q k).2.2 + (k + 1) * q * (cfPair p q k).1.2) +
            (k + 1) * q * (cfPair p q k).2.2 : ℕ) : ℝ) * amplification ((p : ℝ) / q) =
        (q : ℝ) ^ (k + 2) * Kfun ((p : ℝ) / q) (k + 1) := by
      rw [Kfun_succ hx k]
      push_cast
      have hpx : (p : ℝ) = (q : ℝ) * ((p : ℝ) / q) := by field_simp [hq_ne]
      have hpow : (q : ℝ) ^ (k + 2) = (q : ℝ) * (q : ℝ) ^ (k + 1) := by ring
      have hJ' : (((cfPair p q k).2.2 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.2 : ℝ)) *
          amplification ((p : ℝ) / q) -
          (((cfPair p q k).2.1 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.1 : ℝ)) =
          (q : ℝ) ^ (k + 1) * Jfun ((p : ℝ) / q) (k + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hJ
      calc (p : ℝ) * (((cfPair p q k).2.1 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.1 : ℝ)) +
              ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).2.1 : ℝ) -
            ((p : ℝ) * (((cfPair p q k).2.2 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.2 : ℝ)) +
              ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).2.2 : ℝ)) * amplification ((p : ℝ) / q)
          = ((k : ℝ) + 1) * (q : ℝ) *
              (((cfPair p q k).2.1 : ℝ) - ((cfPair p q k).2.2 : ℝ) * amplification ((p : ℝ) / q)) -
            (p : ℝ) *
              ((((cfPair p q k).2.2 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.2 : ℝ)) *
                amplification ((p : ℝ) / q) -
                (((cfPair p q k).2.1 : ℝ) + ((k : ℝ) + 1) * (q : ℝ) * ((cfPair p q k).1.1 : ℝ))) := by ring
        _ = ((k : ℝ) + 1) * (q : ℝ) * ((q : ℝ) ^ (k + 1) * Kfun ((p : ℝ) / q) k) -
            (p : ℝ) * ((q : ℝ) ^ (k + 1) * Jfun ((p : ℝ) / q) (k + 1)) := by rw [ih2, hJ']
        _ = (q : ℝ) ^ (k + 2) *
              (((k : ℝ) + 1) * Kfun ((p : ℝ) / q) k - (p : ℝ) / q * Jfun ((p : ℝ) / q) (k + 1)) := by
            rw [hpow, mul_sub]
            have h1 : ((k : ℝ) + 1) * (q : ℝ) * ((q : ℝ) ^ (k + 1) * Kfun ((p : ℝ) / q) k) =
                (q : ℝ) * (q : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * Kfun ((p : ℝ) / q) k) := by ring
            have h2 : (p : ℝ) * ((q : ℝ) ^ (k + 1) * Jfun ((p : ℝ) / q) (k + 1)) =
                (q : ℝ) * (q : ℝ) ^ (k + 1) * ((p : ℝ) / q * Jfun ((p : ℝ) / q) (k + 1)) := by
              field_simp [hq_ne]
            rw [h1, h2]
    exact ⟨hJ, hK⟩

lemma cfPair_v_pos {p q : ℕ} (hp : 0 < p) (_hq : 0 < q) (k : ℕ) :
    0 < (cfPair p q k).1.2 ∧ 0 < (cfPair p q k).2.2 := by
  induction k with
  | zero => exact ⟨Nat.one_pos, hp⟩
  | succ k ih =>
    simp only [cfPair]
    have hv2 : 0 < (cfPair p q k).2.2 + (k + 1) * q * (cfPair p q k).1.2 :=
      Nat.add_pos_left ih.2 _
    have hv3 : 0 < p * ((cfPair p q k).2.2 + (k + 1) * q * (cfPair p q k).1.2) +
        (k + 1) * q * (cfPair p q k).2.2 :=
      Nat.add_pos_left (Nat.mul_pos hp hv2) _
    exact ⟨hv2, hv3⟩

lemma amp_gt_one_of_cf {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (cfPair p q k).1.2 < (cfPair p q k).1.1) : 1 < amplification ((p : ℝ) / q) := by
  have hx : 0 < (p : ℝ) / q := by positivity
  have hrel := (cfPair_rel hp hq k).1
  have hpos : 0 < (q : ℝ) ^ k * Jfun ((p : ℝ) / q) k := by
    have := Jfun_pos hx k; positivity
  have hlt : ((cfPair p q k).1.2 : ℝ) < ((cfPair p q k).1.1 : ℝ) := Nat.cast_lt.mpr h
  have hv_pos : (0 : ℝ) < ((cfPair p q k).1.2 : ℝ) := Nat.cast_pos.mpr (cfPair_v_pos hp hq k).1
  nlinarith [hrel, hpos, hlt, hv_pos]

lemma amp_lt_one_of_cf {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (cfPair p q k).2.1 < (cfPair p q k).2.2) : amplification ((p : ℝ) / q) < 1 := by
  have hx : 0 < (p : ℝ) / q := by positivity
  have hrel := (cfPair_rel hp hq k).2
  have hpos : 0 < (q : ℝ) ^ (k + 1) * Kfun ((p : ℝ) / q) k := by
    have := Kfun_pos hx k; positivity
  have hlt : ((cfPair p q k).2.1 : ℝ) < ((cfPair p q k).2.2 : ℝ) := Nat.cast_lt.mpr h
  have hv_pos : (0 : ℝ) < ((cfPair p q k).2.2 : ℝ) := by
    linarith [hlt, Nat.cast_nonneg (α := ℝ) (cfPair p q k).2.1]
  nlinarith [hrel, hpos, hlt, hv_pos]

/-! ### Certified numerical bounds via kernel evaluation -/

lemma cf_check_lo :
    (cfPair 108704551 250000000 80).1.2 < (cfPair 108704551 250000000 80).1.1 := by
  decide +kernel

lemma cf_check_hi :
    (cfPair 869636409 2000000000 89).2.1 < (cfPair 869636409 2000000000 89).2.2 := by
  decide +kernel

lemma amp_lo_gt_one : 1 < amplification (0.434818204 : ℝ) := by
  have h := amp_gt_one_of_cf (p := 108704551) (q := 250000000) (k := 80)
    (by norm_num) (by norm_num) cf_check_lo
  convert h using 2
  norm_num

lemma amp_hi_lt_one : amplification (0.4348182045 : ℝ) < 1 := by
  have h := amp_lt_one_of_cf (p := 869636409) (q := 2000000000) (k := 89)
    (by norm_num) (by norm_num) cf_check_hi
  convert h using 2
  norm_num

/-! ### Analytic properties of E1 and amplification -/

lemma amplification_eq_exp_mul_E1 (x : ℝ) : amplification x = Real.exp x * E1 x := by
  rw [E1, amplification]
  have hshift : ∫ t in Ioi x, Real.exp (-t) / t = ∫ t in Ioi (0 : ℝ), Real.exp (-(t + x)) / (t + x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have h := integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => (Ioi x).indicator (fun s => Real.exp (-s) / s) t) x
    rw [← h]
    congr 1; ext t
    by_cases ht : 0 < t
    · have ht' : x < t + x := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr ht), Set.indicator_of_mem (mem_Ioi.mpr ht')]
    · have ht' : ¬ (x < t + x) := by linarith
      simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show t + x ∉ Ioi x from ht')]
  rw [hshift, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  have hexp : Real.exp x * Real.exp (-(t + x)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc Real.exp (-t) / (x + t)
      = Real.exp x * Real.exp (-(t + x)) / (t + x) := by rw [hexp, add_comm]
    _ = Real.exp x * (Real.exp (-(t + x)) / (t + x)) := by ring

lemma integrableOn_amp {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / (x + t)) (Ioi 0) := by
  have h := integrableOn_poly_exp_div hx 1
  exact h.congr_fun (fun t _ => by simp) measurableSet_Ioi

lemma strictAntiOn_amplification : StrictAntiOn amplification (Ioi 0) := by
  intro x hx y hy hxy
  have hdiff_pos : 0 < amplification x - amplification y := by
    rw [amplification, amplification, ← integral_sub (integrableOn_amp hx) (integrableOn_amp hy)]
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / (x + t) - Real.exp (-t) / (y + t)) (Ioi 0) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (Real.continuous_exp.comp continuous_neg).continuousOn.div
          (continuous_const.add continuous_id).continuousOn (fun t ht => by linarith [mem_Ioi.mp hx, mem_Ioi.mp ht])
      · exact (Real.continuous_exp.comp continuous_neg).continuousOn.div
          (continuous_const.add continuous_id).continuousOn (fun t ht => by linarith [mem_Ioi.mp hy, mem_Ioi.mp ht])
    have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < Real.exp (-t) / (x + t) - Real.exp (-t) / (y + t) := by
      intro t ht
      have he : 0 < Real.exp (-t) := Real.exp_pos _
      have hxt : 0 < x + t := by linarith [mem_Ioi.mp hx, mem_Ioi.mp ht]
      have hxy' : x + t < y + t := by linarith
      have : Real.exp (-t) / (y + t) < Real.exp (-t) / (x + t) :=
        div_lt_div_of_pos_left he hxt hxy'
      linarith
    exact setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hpos t ht).le)
      ((integrableOn_amp hx).sub (integrableOn_amp hy))
      |>.mpr (by
        have hopen : IsOpen (Ioi (0 : ℝ) ∩ {t | 0 < Real.exp (-t) / (x + t) - Real.exp (-t) / (y + t)}) :=
          hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
        have hne : (Ioi (0 : ℝ) ∩ {t | 0 < Real.exp (-t) / (x + t) - Real.exp (-t) / (y + t)}).Nonempty :=
          ⟨1, by norm_num, hpos 1 (by norm_num)⟩
        refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono ?_)
        intro t ⟨ht1, ht2⟩
        exact ⟨ne_of_gt ht2, ht1⟩)
  linarith

lemma continuousOn_amplification_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn amplification (Icc a b) := by
  refine continuousOn_of_dominated (bound := fun t => Real.exp (-t) / a) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : 0 < x := lt_of_lt_of_le ha hx.1
    exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div
      (continuous_const.add continuous_id).continuousOn
      (fun t ht => by dsimp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : a ≤ x + t := by linarith [hx.1, mem_Ioi.mp ht]
    have hxt_pos : 0 < x + t := lt_of_lt_of_le ha hxt
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hxt_pos)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha hxt
  · exact IntegrableOn.congr_fun ((integrableOn_poly_mul_exp_neg 1).div_const a)
      (fun t _ => by simp) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
    intro x hx
    linarith [hx.1, mem_Ioi.mp ht]

lemma integrableOn_E1 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
  have hshift := integrableOn_amp hx
  rw [show (fun t : ℝ => Real.exp (-t) / (x + t)) =
    (fun t : ℝ => Real.exp x * (Real.exp (-(t + x)) / (t + x))) from funext fun t => by
      have : Real.exp x * Real.exp (-(t + x)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← mul_div_assoc, this, add_comm]] at hshift
  have h : IntegrableOn (fun t : ℝ => Real.exp (-x) * (Real.exp x * (Real.exp (-(t + x)) / (t + x)))) (Ioi 0) :=
    hshift.const_mul (Real.exp (-x))
  have h' : IntegrableOn (fun t : ℝ => Real.exp (-(t + x)) / (t + x)) (Ioi 0) :=
    IntegrableOn.congr_fun h (fun t _ => by
      have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      rw [← mul_assoc, ← mul_div_assoc, hexp, one_mul]) measurableSet_Ioi
  rw [← integrable_indicator_iff measurableSet_Ioi] at h' ⊢
  have hcomp : Integrable (fun t : ℝ => (Ioi x).indicator (fun s => Real.exp (-s) / s) (t + x)) volume := by
    refine h'.congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · have ht' : x < t + x := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr ht), Set.indicator_of_mem (mem_Ioi.mpr ht')]
    · have ht' : ¬ (x < t + x) := by linarith
      simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show t + x ∉ Ioi x from ht')]
  exact ((measurePreserving_add_right volume x).integrable_comp_emb
    (MeasurableEquiv.addRight x).measurableEmbedding).mp hcomp

lemma hasDerivAt_E1 {x : ℝ} (hx : 0 < x) : HasDerivAt E1 (-Real.exp (-x) / x) x := by
  let g : ℝ → ℝ := fun t => Real.exp (-t) / t
  let c : ℝ := x + 1
  have hcont : ContinuousOn g (Ioi 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht => ne_of_gt (mem_Ioi.mp ht))
  have heq : ∀ y ∈ Ioo (x / 2) c, E1 y = E1 c - ∫ t in c..y, g t := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hsplit : ∫ t in Ioi y, g t = (∫ t in y..c, g t) + ∫ t in Ioi c, g t := by
      have hint_yc : IntervalIntegrable g volume y c :=
        (hcont.mono (by
          intro t ht
          have := Set.uIcc_of_le hy.2.le ▸ ht
          exact lt_of_lt_of_le hy_pos this.1)).intervalIntegrable
      have hint_c : IntegrableOn g (Ioi c) := integrableOn_E1 (by linarith)
      rw [intervalIntegral.integral_of_le hy.2.le, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hint_yc.1) hint_c, Ioc_union_Ioi_eq_Ioi hy.2.le]
    rw [E1, E1, hsplit, intervalIntegral.integral_symm c y]
    ring
  have hderiv_int : HasDerivAt (fun y => ∫ t in c..y, g t) (g x) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hcont.mono (by
        intro t ht
        rw [Set.uIcc_of_ge (show x ≤ c by linarith)] at ht
        exact lt_of_lt_of_le hx ht.1)).intervalIntegrable
    · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx
    · exact hcont.continuousAt (isOpen_Ioi.mem_nhds hx)
  have hderiv_rhs : HasDerivAt (fun y => E1 c - ∫ t in c..y, g t) (-g x) x := by
    have hsub : HasDerivAt (fun y => E1 c - ∫ t in c..y, g t) (0 - g x) x :=
      (hasDerivAt_const x (E1 c)).sub hderiv_int
    simpa only [zero_sub] using hsub
  have hfeq : E1 =ᶠ[𝓝 x] (fun y => E1 c - ∫ t in c..y, g t) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) heq
  simpa [g, neg_div] using hderiv_rhs.congr_of_eventuallyEq hfeq

lemma hasDerivAt_mul_E1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * E1 t) (E1 x - Real.exp (-x)) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_E1 hx)
  have hx' : x ≠ 0 := ne_of_gt hx
  have heq : 1 * E1 x + id x * (-Real.exp (-x) / x) = E1 x - Real.exp (-x) := by
    dsimp [id]
    rw [one_mul, mul_div_cancel₀ _ hx']
    ring
  rw [heq] at h
  exact h

end OMA.P_mo_277956_c2

theorem OMA.solution : type_of% @OMA.S_mo_277956_c2.main := by
  open OMA.P_mo_277956_c2 in
  have ha_pos : (0 : ℝ) < 0.434818204 := by norm_num
  have hab : (0.434818204 : ℝ) ≤ 0.4348182045 := by norm_num
  have hcont : ContinuousOn amplification (Set.Icc (0.434818204 : ℝ) 0.4348182045) :=
    continuousOn_amplification_Icc ha_pos
  have hmem : (1 : ℝ) ∈ Set.Icc (amplification 0.4348182045) (amplification 0.434818204) :=
    ⟨amp_hi_lt_one.le, amp_lo_gt_one.le⟩
  obtain ⟨x₀, hx₀_icc, hx₀_amp⟩ := intermediate_value_Icc' hab hcont hmem
  have hx₀_gt : (0.434818204 : ℝ) < x₀ := by
    refine lt_of_le_of_ne hx₀_icc.1 ?_
    intro heq
    rw [← heq] at hx₀_amp
    linarith [amp_lo_gt_one]
  have hx₀_lt : x₀ < (0.4348182045 : ℝ) := by
    refine lt_of_le_of_ne hx₀_icc.2 ?_
    intro heq
    rw [heq] at hx₀_amp
    linarith [amp_hi_lt_one]
  have hx₀_pos : 0 < x₀ := lt_trans ha_pos hx₀_gt
  have hx₀_E1 : E1 x₀ = Real.exp (-x₀) := by
    have h := amplification_eq_exp_mul_E1 x₀
    rw [hx₀_amp] at h
    have hexp := Real.exp_pos x₀
    have hinv : Real.exp (-x₀) * Real.exp x₀ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [h, hinv]
  have hgt_iff : ∀ x : ℝ, 0 < x → (1 < amplification x ↔ x < x₀) := by
    intro x hx
    rw [← hx₀_amp]
    exact strictAntiOn_amplification.lt_iff_gt hx₀_pos hx
  have hlt_iff : ∀ x : ℝ, 0 < x → (amplification x < 1 ↔ x₀ < x) := by
    intro x hx
    rw [← hx₀_amp]
    exact strictAntiOn_amplification.lt_iff_gt hx hx₀_pos
  have heq_iff : ∀ x : ℝ, 0 < x → (E1 x = Real.exp (-x) ↔ x = x₀) := by
    intro x hx
    constructor
    · intro hE
      have hamp : amplification x = 1 := by
        rw [amplification_eq_exp_mul_E1, hE, ← Real.exp_add]; simp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [(hgt_iff x hx).mpr hlt]
      · linarith [(hlt_iff x hx).mpr hgt]
    · rintro rfl; exact hx₀_E1
  have hmono : MonotoneOn (fun t => t * E1 t) (Set.Ioc 0 x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀) ?_ ?_ ?_
    · exact fun x hx => (hasDerivAt_mul_E1 hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => by
        rw [interior_Ioc] at hx
        exact (hasDerivAt_mul_E1 hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_mul_E1 hx.1).deriv]
      have hamp : 1 < amplification x := (hgt_iff x hx.1).mpr hx.2
      rw [amplification_eq_exp_mul_E1] at hamp
      have hinv : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have hexp := Real.exp_pos (-x)
      nlinarith [hamp, hinv, hexp]
  have hanti : AntitoneOn (fun t => t * E1 t) (Set.Ici x₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x₀) ?_ ?_ ?_
    · exact fun x hx => (hasDerivAt_mul_E1 (lt_of_lt_of_le hx₀_pos hx)).continuousAt.continuousWithinAt
    · exact fun x hx => by
        rw [interior_Ici] at hx
        exact (hasDerivAt_mul_E1 (lt_trans hx₀_pos hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxp : 0 < x := lt_trans hx₀_pos hx
      rw [(hasDerivAt_mul_E1 hxp).deriv]
      have hamp : amplification x < 1 := (hlt_iff x hxp).mpr hx
      rw [amplification_eq_exp_mul_E1] at hamp
      have hinv : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have hexp := Real.exp_pos (-x)
      nlinarith [hamp, hinv, hexp]
  refine ⟨x₀, hx₀_pos, hx₀_gt, hx₀_lt, hx₀_E1, hx₀_amp, ?_⟩
  intro x hx
  refine ⟨heq_iff x hx, amplification_eq_exp_mul_E1 x, hgt_iff x hx, hlt_iff x hx, ?_⟩
  rcases le_total x x₀ with hle | hge
  · exact hmono ⟨hx, hle⟩ ⟨hx₀_pos, le_rfl⟩ hle
  · exact hanti (Set.mem_Ici.mpr le_rfl) hge hge
