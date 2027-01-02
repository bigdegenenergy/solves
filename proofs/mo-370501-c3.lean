import OMAStatements.S_mo_370501_c3

/-!
Proof for `mo-370501-c3`.
Reuses `analytic_regular` and the recurrence-table argument `table_correct`
from `mo-370501-c2`, extending them with real strict antitonicity and
bijectivity of `riemannZeta` on `(1, ∞)`, reality of the Stieltjes constants,
variable bounds and the closed Lagrange-inversion formula for `f n`, and
analytic convergence of the reverted series to the actual real inverse of
`riemannZeta` for sufficiently large `a`.
-/

namespace OMA.P_mo_370501_c3

open PowerSeries Filter Topology OMA.S_mo_370501_c3
open scoped PowerSeries

-- Part 1: Real Riemann zeta on (1, ∞)

private lemma summable_one_div_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 s).mpr hs
  refine h.congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos]

private lemma riemannZeta_ofReal_eq_tsum {s : ℝ} (hs : 1 < s) :
    riemannZeta (s : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  rw [Complex.ofReal_tsum]
  congr 1
  ext n
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hpos]
  push_cast
  rfl

private lemma riemannZeta_ofReal_im (s : ℝ) (hs : 1 < s) :
    (riemannZeta (s : ℂ)).im = 0 := by
  rw [riemannZeta_ofReal_eq_tsum hs, Complex.ofReal_im]

private lemma zetaReal_eq_tsum {s : ℝ} (hs : 1 < s) :
    zetaReal s = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
  rw [zetaReal, riemannZeta_ofReal_eq_tsum hs, Complex.ofReal_re]

private lemma strictAntiOn_zetaReal : StrictAntiOn zetaReal (Set.Ioi 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [zetaReal_eq_tsum hs₁, zetaReal_eq_tsum hs₂]
  have hsum₁ := summable_one_div_nat_add_one_rpow hs₁
  have hsum₂ := summable_one_div_nat_add_one_rpow hs₂
  refine hsum₂.tsum_lt_tsum (i := 1) ?_ ?_ hsum₁
  · intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ s₁ := by positivity
    exact one_div_le_one_div_of_le hpos (Real.rpow_le_rpow_of_exponent_le h1 hlt.le)
  · have hpos : (0 : ℝ) < ((1 : ℕ) + 1 : ℝ) ^ s₁ := by positivity
    have hgt : (1 : ℝ) < ((1 : ℕ) + 1 : ℝ) := by norm_num
    exact one_div_lt_one_div_of_lt hpos (Real.rpow_lt_rpow_of_exponent_lt hgt hlt)

private lemma one_lt_zetaReal {s : ℝ} (hs : 1 < s) : 1 < zetaReal s := by
  rw [zetaReal_eq_tsum hs]
  have hsum := summable_one_div_nat_add_one_rpow hs
  rw [hsum.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ s = 1 := by simp
  rw [h0]
  have hsum' : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ s) :=
    (summable_nat_add_iff 1).mpr hsum
  have hpos : 0 < ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ s := by
    have hterm : (0 : ℝ) < 1 / (((0 + 1 : ℕ) : ℝ) + 1) ^ s := by positivity
    exact lt_of_lt_of_le hterm (hsum'.le_tsum 0 fun n _ => by positivity)
  linarith

private lemma continuousOn_zetaReal : ContinuousOn zetaReal (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun s : ℝ => riemannZeta (s : ℂ)) (Set.Ioi 1) := by
    intro s hs
    have hne : (s : ℂ) ≠ 1 := by
      intro h
      exact (Set.mem_Ioi.mp hs).ne' (Complex.ofReal_injective h)
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact Complex.continuous_re.comp_continuousOn hcont

private lemma tendsto_zetaReal_nhdsWithin_one :
    Tendsto zetaReal (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  have h1 : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ) - 1 / ((s : ℂ) - 1)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds Real.eulerMascheroniConstant) := by
    have hc : Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      exact (Set.mem_Ioi.mp hs).ne' (Complex.ofReal_injective h)
    have h2 := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_riemannZeta_sub_one_div.comp hc)
    rw [Complex.ofReal_re] at h2
    exact h2.congr fun s => by simp only [Function.comp_apply, one_div]
  have hinv : Tendsto (fun s : ℝ => (s - 1)⁻¹) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
    have hsub : Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s - 1) (nhds 1) (nhds (1 - 1)) :=
          (continuous_id.sub continuous_const).continuousAt
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr (Set.mem_Ioi.mp hs)
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have hsum := h1.add_atTop hinv
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [zetaReal, Complex.sub_re, one_div]
  have : (((s : ℂ) - 1)⁻¹).re = (s - 1)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [this]
  ring

private lemma tendsto_zetaReal_atTop : Tendsto zetaReal atTop (nhds 1) := by
  have hsum2 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr (summable_one_div_nat_add_one_rpow (by norm_num : (1 : ℝ) < 2))
  set C : ℝ := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ)
  have hupper : Tendsto (fun s : ℝ => 1 + Real.exp ((2 - s) * Real.log 2) * C) atTop (nhds 1) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlin : Tendsto (fun s : ℝ => (2 - s) * Real.log 2) atTop atBot := by
      have hsub : Tendsto (fun s : ℝ => 2 - s) atTop atBot :=
        Filter.tendsto_atBot.mpr fun b => by
          filter_upwards [eventually_ge_atTop (2 - b)] with s hs
          linarith
      exact hsub.atBot_mul_const hlog
    have hexp : Tendsto (fun s : ℝ => Real.exp ((2 - s) * Real.log 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using tendsto_const_nhds.add (hexp.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact (one_lt_zetaReal hs).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    have hs1 : 1 < s := by linarith
    rw [zetaReal_eq_tsum hs1]
    have hsum := summable_one_div_nat_add_one_rpow hs1
    rw [hsum.tsum_eq_zero_add]
    have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ s = 1 := by simp
    rw [h0]
    have hsum' : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ s) :=
      (summable_nat_add_iff 1).mpr hsum
    have hle : ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ s ≤
        Real.exp ((2 - s) * Real.log 2) * C := by
      rw [← tsum_mul_left]
      refine hsum'.tsum_le_tsum (fun n => ?_) (hsum2.mul_left _)
      have hn2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by linarith
      have hexp_eq : Real.exp ((2 - s) * Real.log 2) = (2 : ℝ) ^ (2 - s) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hexp_eq, show (2 : ℝ) ^ (2 - s) = 1 / (2 : ℝ) ^ (s - 2) by
        rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf]
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hpow : (2 : ℝ) ^ (s - 2) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (s - 2) :=
        Real.rpow_le_rpow (by norm_num) hn2 (sub_nonneg.mpr hs)
      calc (2 : ℝ) ^ (s - 2) * (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ)
          ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (s - 2) * (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (((n + 1 : ℕ) : ℝ) + 1) ^ ((s - 2) + 2) := (Real.rpow_add hn0 _ _).symm
        _ = (((n + 1 : ℕ) : ℝ) + 1) ^ s := by ring_nf
    linarith

private lemma bijOn_zetaReal : Set.BijOn zetaReal (Set.Ioi 1) (Set.Ioi 1) := by
  refine ⟨fun s hs => one_lt_zetaReal hs, strictAntiOn_zetaReal.injOn, ?_⟩
  intro a ha
  have h1 : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), a < zetaReal s :=
    tendsto_zetaReal_nhdsWithin_one.eventually (eventually_gt_atTop a)
  obtain ⟨s₁, hs₁_gt, ha_lt⟩ : ∃ s₁ : ℝ, 1 < s₁ ∧ a < zetaReal s₁ := by
    rcases (h1.and self_mem_nhdsWithin).exists with ⟨s₁, hlt, hmem⟩
    exact ⟨s₁, hmem, hlt⟩
  have h2 : ∀ᶠ s in atTop, zetaReal s < a :=
    tendsto_zetaReal_atTop.eventually (eventually_lt_nhds ha)
  obtain ⟨s₂, hs₂_ge, hlt_a⟩ : ∃ s₂ : ℝ, s₁ ≤ s₂ ∧ zetaReal s₂ < a := by
    rcases (h2.and (eventually_ge_atTop s₁)).exists with ⟨s₂, hlt, hge⟩
    exact ⟨s₂, hge, hlt⟩
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Ioi 1 := fun x hx => lt_of_lt_of_le hs₁_gt hx.1
  have hivt := intermediate_value_Icc' hs₂_ge (continuousOn_zetaReal.mono hsub)
  have hmem : a ∈ Set.Icc (zetaReal s₂) (zetaReal s₁) := ⟨hlt_a.le, ha_lt.le⟩
  rcases hivt hmem with ⟨s, hs_icc, hs_eq⟩
  exact ⟨s, hsub hs_icc, hs_eq⟩

-- Part 2: Analyticity of regular at 1 and reality of Stieltjes constants
-- (analytic_regular adapted from mo-370501-c2)

private lemma analytic_regular : AnalyticAt ℂ regular 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have h : s ≠ 1 := hs
    have hd : DifferentiableAt ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) s :=
      (differentiableAt_riemannZeta h).sub
        ((differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr h))
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    exact if_neg hz
  · rw [continuousAt_iff_punctured_nhds,
      show regular 1 = (Real.eulerMascheroniConstant : ℂ) by simp [regular]]
    apply tendsto_riemannZeta_sub_one_div.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (if_neg (show z ≠ 1 from hz)).symm

private lemma analytic_iteratedDeriv_regular (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n regular) 1 := by
  rw [iteratedDeriv_eq_iterate]
  exact analytic_regular.iterated_deriv n

private lemma stieltjes_zero : stieltjes 0 = Real.eulerMascheroniConstant := by
  simp [stieltjes, regular]

private lemma iteratedDeriv_regular_im_zero_nhds :
    ∀ n : ℕ, ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), (iteratedDeriv n regular (x : ℂ)).im = 0 := by
  intro n
  induction n with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : (x : ℂ) ≠ 1 := fun h => (Set.mem_Ioi.mp hx).ne' (Complex.ofReal_injective h)
    simp only [iteratedDeriv_zero, regular, if_neg hne, Complex.sub_im]
    rw [riemannZeta_ofReal_im x hx, zero_sub, neg_eq_zero]
    rw [show (1 : ℂ) / ((x : ℂ) - 1) = ((1 / (x - 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  | succ n ih =>
    have han_n : AnalyticAt ℂ (iteratedDeriv n regular) 1 := analytic_iteratedDeriv_regular n
    have hdiff_ev : ∀ᶠ z : ℂ in nhds 1, DifferentiableAt ℂ (iteratedDeriv n regular) z :=
      han_n.eventually_analyticAt.mono fun z hz => hz.differentiableAt
    have hdiff_real : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
        DifferentiableAt ℂ (iteratedDeriv n regular) (x : ℂ) := by
      have hc : Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      exact hc.eventually hdiff_ev
    obtain ⟨ε, hε, hmem⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, x ∈ Set.Ioo (1 : ℝ) (1 + ε) →
        (iteratedDeriv n regular (x : ℂ)).im = 0 ∧
        DifferentiableAt ℂ (iteratedDeriv n regular) (x : ℂ) := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ih hdiff_real
      rcases ih with ⟨ε₁, hε₁, h1⟩
      rcases hdiff_real with ⟨ε₂, hε₂, h2⟩
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx => ?_⟩
      have hdist : dist x 1 < min ε₁ ε₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [hx.2]
      exact ⟨h1 (lt_of_lt_of_le hdist (min_le_left _ _)) hx.1,
        h2 (lt_of_lt_of_le hdist (min_le_right _ _)) hx.1⟩
    have hIoo_mem : Set.Ioo (1 : ℝ) (1 + ε) ∈ nhdsWithin 1 (Set.Ioi 1) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hIoo_mem] with x hx
    have hd_c : HasDerivAt (iteratedDeriv n regular)
        (iteratedDeriv (n + 1) regular (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hmem x hx).2.hasDerivAt
    have hd_r : HasDerivAt (fun t : ℝ => iteratedDeriv n regular (t : ℂ))
        (iteratedDeriv (n + 1) regular (x : ℂ)) x := by
      simpa using hd_c.comp_ofReal
    have hd_im := (Complex.imCLM.hasFDerivAt.comp x hd_r.hasFDerivAt).hasDerivAt
    have hd_zero : HasDerivAt (fun t : ℝ => (iteratedDeriv n regular (t : ℂ)).im) 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (hmem t ht).1
    simpa using hd_im.unique hd_zero

private lemma iteratedDeriv_regular_one_im (n : ℕ) :
    (iteratedDeriv n regular 1).im = 0 := by
  have h1 : ContinuousAt (iteratedDeriv n regular) ((1 : ℝ) : ℂ) := by
    simpa using (analytic_iteratedDeriv_regular n).continuousAt
  have hcont : ContinuousAt (fun x : ℝ => (iteratedDeriv n regular (x : ℂ)).im) 1 :=
    Complex.continuous_im.continuousAt.comp
      (h1.comp Complex.continuous_ofReal.continuousAt)
  have htend : Tendsto (fun x : ℝ => (iteratedDeriv n regular (x : ℂ)).im)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (iteratedDeriv n regular 1).im) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto (fun x : ℝ => (iteratedDeriv n regular (x : ℂ)).im)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
    tendsto_const_nhds.congr' ((iteratedDeriv_regular_im_zero_nhds n).mono fun _ h => h.symm)
  exact tendsto_nhds_unique htend htend0

private lemma ofReal_stieltjes (n : ℕ) :
    (stieltjes n : ℂ) = (-1 : ℂ) ^ n * iteratedDeriv n regular 1 := by
  apply Complex.ext
  · simp [stieltjes]
  · simp only [Complex.ofReal_im, Complex.mul_im]
    have hpow : ((-1 : ℂ) ^ n).im = 0 := by
      rw [show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    rw [hpow, iteratedDeriv_regular_one_im n, mul_zero, zero_mul, add_zero]

private lemma sign_sq_complex (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma sign_sq_real (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma hasFPowerSeriesAt_regular :
    HasFPowerSeriesAt regular
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => (-1 : ℂ) ^ n * (stieltjes n : ℂ) / n.factorial)) 1 := by
  have h := analytic_regular.hasFPowerSeriesAt
  have heq : (fun n : ℕ => (-1 : ℂ) ^ n * (stieltjes n : ℂ) / n.factorial) =
      fun n : ℕ => iteratedDeriv n regular 1 / n.factorial := by
    ext n
    rw [ofReal_stieltjes n, ← mul_assoc, sign_sq_complex, one_mul]
  rwa [heq]

-- Part 3: Polynomial variable bounds for row and f

private lemma row_eq_zero_of_lt : ∀ n k : ℕ, n < k → row n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp [row, Nat.ne_of_gt hk]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [row]
      apply Finset.sum_eq_zero
      intro j _
      rw [ih (j + k) (by omega), mul_zero]

private lemma vars_weight (j i : ℕ) (hi : i ∈ (weight j).vars) :
    1 ≤ i ∧ i + 1 = j := by
  match j with
  | 0 => simp [weight] at hi
  | 1 => simp [weight] at hi
  | n + 2 =>
    simp only [weight] at hi
    have h1 := MvPolynomial.vars_mul _ _ hi
    simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or,
      MvPolynomial.vars_X, Finset.mem_singleton] at h1
    omega

private lemma vars_row : ∀ n k i : ℕ, i ∈ (row n k).vars → 1 ≤ i ∧ i + k ≤ n := by
  intro n
  induction n with
  | zero =>
    intro k i hi
    by_cases hk : k = 0 <;> simp [row, hk] at hi
  | succ n ih =>
    intro k i hi
    cases k with
    | zero => simp [row] at hi
    | succ k =>
      simp only [row] at hi
      have hsum := MvPolynomial.vars_sum_subset _ _ hi
      rw [Finset.mem_biUnion] at hsum
      rcases hsum with ⟨j, _, hj⟩
      by_cases hjk : n < j + k
      · rw [row_eq_zero_of_lt n (j + k) hjk, mul_zero] at hj
        simp at hj
      · have hmul := MvPolynomial.vars_mul _ _ hj
        rw [Finset.mem_union] at hmul
        rcases hmul with h1 | h2
        · have ⟨ha, hb⟩ := vars_weight j i h1
          omega
        · have ⟨ha, hb⟩ := ih (j + k) i h2
          omega

private lemma vars_f (n i : ℕ) (hi : i ∈ (f n).vars) : 1 ≤ i ∧ i ≤ n := by
  simp only [f] at hi
  have hmul := MvPolynomial.vars_mul _ _ hi
  simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or] at hmul
  have ⟨ha, hb⟩ := vars_row (n + 1) 1 i hmul
  omega

-- Part 4: Generic Lagrange inversion and closed formula for f n

private lemma table_correct_poly (Q : (MvPolynomial ℕ ℚ)⟦X⟧)
    (h0 : constantCoeff Q = 0) (hq : X * Dpoly.subst Q = Q) (n k : ℕ) :
    coeff n (Q ^ k) = row n k := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n generalizing k with
  | zero =>
    cases k <;> simp [row, coeff_zero_eq_constantCoeff, h0]
  | succ n ih =>
    cases k with
    | zero => simp [row, coeff_one]
    | succ k =>
      have hp : Q ^ (k + 1) = X * (Dpoly * X ^ k).subst Q := by
        rw [subst_mul hs, subst_pow hs, subst_X hs, ← mul_assoc, hq, pow_succ']
      rw [hp, coeff_succ_X_mul, coeff_subst' hs, row]
      rw [finsum_eq_sum_of_support_subset _ (s :=
          (Finset.range (n + 1)).image (fun j => j + k))]
      · rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_mul_X_pow, ih, Dpoly, coeff_mk, smul_eq_mul]
      · intro d hd'
        change coeff d (Dpoly * X ^ k) • coeff n (Q ^ d) ≠ 0 at hd'
        have hk : k ≤ d := by
          by_contra h
          simp [coeff_mul_X_pow', h] at hd'
        have hn : d ≤ n := by
          by_contra! h
          have hz : coeff n (Q ^ d) = 0 := coeff_of_lt_order n
            (lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero d h0))
          simp [hz] at hd'
        exact Finset.mem_image.mpr ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩

private lemma split_powerSeries {R : Type*} [CommRing R] (P : R⟦X⟧) (m : ℕ) :
    ∃ S : R⟦X⟧, P = (∑ k ∈ Finset.range m, C (coeff k P) * X ^ k) + X ^ m * S := by
  refine ⟨PowerSeries.mk fun i => coeff (i + m) P, ?_⟩
  ext n
  rw [map_add, map_sum]
  by_cases h : n < m
  · have h1 : coeff n (X ^ m * PowerSeries.mk fun i => coeff (i + m) P) = 0 := by
      rw [mul_comm, coeff_mul_X_pow', if_neg (not_le.mpr h)]
    rw [h1, add_zero]
    rw [Finset.sum_eq_single n]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hkn
      rw [coeff_C_mul_X_pow, if_neg hkn.symm]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr h))
  · have hm : m ≤ n := not_lt.mp h
    have hsum : ∑ k ∈ Finset.range m, coeff n (C (coeff k P) * X ^ k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.mp hk; omega)]
    rw [hsum, zero_add, mul_comm, coeff_mul_X_pow', if_pos hm, coeff_mk, Nat.sub_add_cancel hm]

private lemma lagrange_inversion_ring {R : Type*} [CommRing R] [NoZeroSMulDivisors ℕ R]
    (D_R Dinv F Q : R⟦X⟧)
    (hDDinv : D_R * Dinv = 1) (hFdef : F = X * Dinv)
    (hQF : Q.subst F = X) (n : ℕ) :
    ((n + 1 : ℕ) : R) * coeff (n + 1) Q = coeff n (D_R ^ (n + 1)) := by
  have hF0 : constantCoeff F = 0 := by simp [hFdef]
  have hsF := HasSubst.of_constantCoeff_zero' hF0
  have hDF : D_R * F = X := by rw [hFdef, mul_left_comm, hDDinv, mul_one]
  have hFD : F * D_R = X := by rw [mul_comm, hDF]
  have hdQF : (d⁄dX R Q).subst F * d⁄dX R F = 1 := by
    have h := congr_arg (d⁄dX R) hQF
    rw [derivative_subst hsF, derivative_X] at h
    exact h
  have hdFD : D_R * d⁄dX R F = 1 - F * d⁄dX R D_R := by
    have h := congr_arg (d⁄dX R) hFD
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at h
    exact eq_sub_of_add_eq' h
  set m : ℕ := n + 1
  have hvanish : ∀ k : ℕ, k < n →
      coeff n (X ^ k * D_R ^ (m - k) * d⁄dX R F) = 0 := by
    intro k hk
    set j : ℕ := n - k
    have hj_pos : 1 ≤ j := by omega
    have hmk : m - k = j + 1 := by omega
    have h1 : D_R ^ (j + 1) * d⁄dX R F =
        D_R ^ j - X * D_R ^ (j - 1) * d⁄dX R D_R := by
      rw [pow_succ, mul_assoc, hdFD, mul_sub, mul_one]
      congr 1
      have hj1 : j = (j - 1) + 1 := by omega
      calc D_R ^ j * (F * d⁄dX R D_R)
          = D_R ^ ((j - 1) + 1) * (F * d⁄dX R D_R) := by rw [← hj1]
        _ = D_R ^ (j - 1) * (D_R * F) * d⁄dX R D_R := by rw [pow_succ]; ring
        _ = X * D_R ^ (j - 1) * d⁄dX R D_R := by rw [hDF]; ring
    have hprod : j • (X ^ k * D_R ^ (j + 1) * d⁄dX R F) =
        j • (X ^ k * D_R ^ j) - X ^ (k + 1) * d⁄dX R (D_R ^ j) := by
      rw [mul_assoc (X ^ k), h1, derivative_pow, nsmul_eq_mul, nsmul_eq_mul, pow_succ']
      ring
    have hcoeff := congr_arg (coeff n) hprod
    rw [map_nsmul, map_sub, map_nsmul] at hcoeff
    have hleft : coeff n (X ^ k * D_R ^ j) = coeff j (D_R ^ j) := by
      rw [mul_comm, coeff_mul_X_pow', if_pos (by omega), show n - k = j from rfl]
    have hright : coeff n (X ^ (k + 1) * d⁄dX R (D_R ^ j)) = j • coeff j (D_R ^ j) := by
      rw [mul_comm, coeff_mul_X_pow', if_pos (by omega), coeff_derivative]
      have hsub1 : n - (k + 1) + 1 = j := by omega
      rw [hsub1, nsmul_eq_mul, mul_comm]
      have hcast : ((n - (k + 1) : ℕ) : R) + 1 = (j : R) := by
        rw [← hsub1]
        push_cast
        rfl
      rw [hcast]
    rw [hleft, hright, sub_self] at hcoeff
    rw [hmk]
    exact (smul_eq_zero.mp hcoeff).resolve_left (by omega)
  have htop : coeff n (X ^ n * D_R * d⁄dX R F) = 1 := by
    have h1 : X ^ n * D_R * d⁄dX R F = X ^ n - X ^ (n + 1) * (Dinv * d⁄dX R D_R) := by
      rw [mul_assoc (X ^ n), hdFD, mul_sub, mul_one, hFdef, pow_succ]
      ring
    rw [h1, map_sub, coeff_X_pow, if_pos rfl]
    have h0 : coeff n (X ^ (n + 1) * (Dinv * d⁄dX R D_R)) = 0 := by
      rw [mul_comm, coeff_mul_X_pow', if_neg (by omega)]
    rw [h0, sub_zero]
  rcases split_powerSeries (d⁄dX R Q) m with ⟨S, hS⟩
  have hsubst_sum : ∀ (s : Finset ℕ) (G : ℕ → R⟦X⟧),
      (∑ k ∈ s, G k).subst F = ∑ k ∈ s, (G k).subst F := by
    intro s G
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      conv_lhs => rw [← map_zero C]
      rw [subst_C, map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, subst_add hsF, ih]
  have hsubst : D_R ^ m =
      (∑ k ∈ Finset.range m, C (coeff k (d⁄dX R Q)) * (X ^ k * D_R ^ (m - k) * d⁄dX R F)) +
      X ^ m * (S.subst F * d⁄dX R F) := by
    have h1 : D_R ^ m * ((d⁄dX R Q).subst F * d⁄dX R F) = D_R ^ m := by
      rw [hdQF, mul_one]
    rw [← h1]
    conv_lhs => rw [hS]
    rw [subst_add hsF, hsubst_sum, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := (Finset.mem_range.mp hk).le
      rw [subst_mul hsF, subst_C, subst_pow hsF, subst_X hsF]
      have hDFk : D_R ^ m * F ^ k = X ^ k * D_R ^ (m - k) := by
        calc D_R ^ m * F ^ k
            = D_R ^ (m - k + k) * F ^ k := by rw [Nat.sub_add_cancel hkm]
          _ = D_R ^ (m - k) * (D_R * F) ^ k := by rw [pow_add, mul_pow]; ring
          _ = X ^ k * D_R ^ (m - k) := by rw [hDF]; ring
      calc D_R ^ m * (C (coeff k (d⁄dX R Q)) * F ^ k * d⁄dX R F)
          = C (coeff k (d⁄dX R Q)) * ((D_R ^ m * F ^ k) * d⁄dX R F) := by ring
        _ = C (coeff k (d⁄dX R Q)) * (X ^ k * D_R ^ (m - k) * d⁄dX R F) := by rw [hDFk]
    · rw [subst_mul hsF, subst_pow hsF, subst_X hsF]
      have hDFm : D_R ^ m * F ^ m = X ^ m := by rw [← mul_pow, hDF]
      calc D_R ^ m * (F ^ m * S.subst F * d⁄dX R F)
          = (D_R ^ m * F ^ m) * (S.subst F * d⁄dX R F) := by ring
        _ = X ^ m * (S.subst F * d⁄dX R F) := by rw [hDFm]
  have hres := congr_arg (coeff n) hsubst
  rw [map_add, map_sum] at hres
  have htail : coeff n (X ^ m * (S.subst F * d⁄dX R F)) = 0 := by
    rw [mul_comm, coeff_mul_X_pow', if_neg (by omega)]
  rw [htail, add_zero] at hres
  rw [Finset.sum_eq_single n] at hres
  · rw [coeff_C_mul, show m - n = 1 by omega, pow_one, htop, mul_one, coeff_derivative] at hres
    rw [hres, mul_comm]
    simp [m]
  · intro k hk hkn
    have hlt : k < n := by have := Finset.mem_range.mp hk; omega
    rw [coeff_C_mul, hvanish k hlt, mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

private lemma lagrange_inversion_poly (n : ℕ) :
    ((n + 1 : ℕ) : MvPolynomial ℕ ℚ) * row (n + 1) 1 = coeff n (Dpoly ^ (n + 1)) := by
  have hD0 : constantCoeff Dpoly = 1 := by
    rw [← coeff_zero_eq_constantCoeff, Dpoly, coeff_mk]; simp [weight]
  have hDunit : IsUnit Dpoly :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD0]; exact isUnit_one)
  let Dinv : (MvPolynomial ℕ ℚ)⟦X⟧ := ↑(hDunit.unit⁻¹)
  have hDDinv : Dpoly * Dinv = 1 := by
    change (hDunit.unit : (MvPolynomial ℕ ℚ)⟦X⟧) * ↑(hDunit.unit⁻¹) = 1
    exact Units.mul_inv hDunit.unit
  have hDinv0 : constantCoeff Dinv = 1 := by
    have h := congr_arg constantCoeff hDDinv
    rw [map_mul, map_one, hD0, one_mul] at h
    exact h
  let F : (MvPolynomial ℕ ℚ)⟦X⟧ := X * Dinv
  have hF0 : constantCoeff F = 0 := by simp [F]
  have hF1 : coeff 1 F = 1 := by
    rw [show F = X * Dinv from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hDinv0]
  have hF1_unit : IsUnit (coeff 1 F) := by rw [hF1]; exact isUnit_one
  let Q : (MvPolynomial ℕ ℚ)⟦X⟧ := F.substInvOfIsUnit hF1_unit
  have hQ0 : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit F hF1_unit
  have hFQ : F.subst Q = X := subst_substInvOfIsUnit_right F hF0 hF1_unit
  have hQF : Q.subst F = X := subst_substInvOfIsUnit_left F hF0 hF1_unit
  have hsQ := HasSubst.of_constantCoeff_zero' hQ0
  have hDF : Dpoly * F = X := by rw [show F = X * Dinv from rfl, mul_left_comm, hDDinv, mul_one]
  have hq : X * Dpoly.subst Q = Q := by
    rw [mul_comm, ← hFQ, ← subst_mul hsQ, hDF, subst_X hsQ]
  have hrow : row (n + 1) 1 = coeff (n + 1) Q := by
    simpa [pow_one] using (table_correct_poly Q hQ0 hq (n + 1) 1).symm
  rw [hrow]
  exact lagrange_inversion_ring Dpoly Dinv F Q hDDinv rfl hQF n

private lemma f_eq_lagrange (n : ℕ) :
    f n = MvPolynomial.C ((-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ)) *
      PowerSeries.coeff n (Dpoly ^ (n + 1)) := by
  have h := lagrange_inversion_poly n
  have hne : ((n + 1 : ℚ)) ≠ 0 := by positivity
  have hC : MvPolynomial.C ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : MvPolynomial ℕ ℚ) = 1 := by
    rw [← map_natCast MvPolynomial.C, ← map_mul]
    simp [hne]
  have hrow : row (n + 1) 1 = MvPolynomial.C ((n + 1 : ℚ)⁻¹) * coeff n (Dpoly ^ (n + 1)) := by
    calc row (n + 1) 1 = 1 * row (n + 1) 1 := (one_mul _).symm
      _ = (MvPolynomial.C ((n + 1 : ℚ)⁻¹) * ((n + 1 : ℕ) : MvPolynomial ℕ ℚ)) * row (n + 1) 1 := by
          rw [hC]
      _ = MvPolynomial.C ((n + 1 : ℚ)⁻¹) * (((n + 1 : ℕ) : MvPolynomial ℕ ℚ) * row (n + 1) 1) := by
          ring
      _ = MvPolynomial.C ((n + 1 : ℚ)⁻¹) * coeff n (Dpoly ^ (n + 1)) := by rw [h]
  rw [f, hrow, ← mul_assoc, ← map_mul, div_eq_mul_inv]

-- Part 5: Formal series reversion over ℝ⟦X⟧ (adapted from mo-370501-c2)

private lemma table_correct_real (Q : ℝ⟦X⟧) (h0 : constantCoeff Q = 0)
    (hq : X * D.subst Q = Q) (n k : ℕ) :
    coeff n (Q ^ k) = MvPolynomial.aeval stieltjes (row n k) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n generalizing k with
  | zero =>
    cases k <;> simp [row, coeff_zero_eq_constantCoeff, h0]
  | succ n ih =>
    cases k with
    | zero => simp [row, coeff_one]
    | succ k =>
      have hp : Q ^ (k + 1) = X * (D * X ^ k).subst Q := by
        rw [subst_mul hs, subst_pow hs, subst_X hs, ← mul_assoc, hq, pow_succ']
      rw [hp, coeff_succ_X_mul, coeff_subst' hs, row, map_sum]
      rw [finsum_eq_sum_of_support_subset _ (s :=
          (Finset.range (n + 1)).image (fun j => j + k))]
      · rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_mul_X_pow, ih, map_mul, D, coeff_mk, smul_eq_mul]
      · intro d hd'
        change coeff d (D * X ^ k) • coeff n (Q ^ d) ≠ 0 at hd'
        have hk : k ≤ d := by
          by_contra h
          simp [coeff_mul_X_pow', h] at hd'
        have hn : d ≤ n := by
          by_contra! h
          have hz : coeff n (Q ^ d) = 0 := coeff_of_lt_order n
            (lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero d h0))
          simp [hz] at hd'
        exact Finset.mem_image.mpr ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩

private lemma formal_reversion_real :
    ∃ Q : ℝ⟦X⟧,
      reciprocal.subst Q = X ∧
      Q.subst reciprocal = X ∧
      coeff 0 Q = 0 ∧
      (∀ n k : ℕ, coeff n (Q ^ k) = MvPolynomial.aeval stieltjes (row n k)) ∧
      (∀ n : ℕ, coeff (n + 1) Q =
        (-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial) := by
  have hd : constantCoeff D = 1 := by
    rw [← coeff_zero_eq_constantCoeff, D, coeff_mk]; simp [weight]
  have h0 : constantCoeff reciprocal = 0 := by simp [reciprocal]
  have h1 : IsUnit (coeff 1 reciprocal) := by
    rw [reciprocal, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv, hd]
    simp
  let Q := reciprocal.substInvOfIsUnit h1
  have hz : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit reciprocal h1
  have hi := subst_substInvOfIsUnit_right reciprocal h0 h1
  have hs := HasSubst.of_constantCoeff_zero' hz
  have he : D * reciprocal = X := by
    rw [reciprocal, mul_left_comm, PowerSeries.mul_inv_cancel D (by simp [hd]), mul_one]
  have hq : X * D.subst Q = Q := by
    rw [mul_comm, ← hi, ← subst_mul hs, he, subst_X hs]
  have ht := table_correct_real Q hz hq
  refine ⟨Q, hi, subst_substInvOfIsUnit_left reciprocal h0 h1, ?_, ht, ?_⟩
  · rw [coeff_zero_eq_constantCoeff, hz]
  · intro n
    rw [f, map_mul, MvPolynomial.aeval_C, ← ht, pow_one]
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast]
    rw [← mul_assoc, ← mul_assoc, sign_sq_real, one_mul, mul_comm, mul_div_cancel_right₀]
    exact_mod_cast n.factorial_ne_zero

-- Part 6: Analytic convergence to the actual real inverse of riemannZeta

private noncomputable def taylorSeries (h : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n h 0 / n.factorial

private lemma taylorSeries_congr {h₁ h₂ : ℂ → ℂ} (h : h₁ =ᶠ[nhds 0] h₂) :
    taylorSeries h₁ = taylorSeries h₂ := by
  ext n
  simp only [taylorSeries, coeff_mk]
  rw [h.iteratedDeriv_eq n]

private lemma iteratedDeriv_const_succ_fun (n : ℕ) (c : ℂ) :
    iteratedDeriv (n + 1) (fun _ : ℂ => c) = fun _ => 0 := by
  induction n with
  | zero => ext z; simp [iteratedDeriv_succ]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    exact deriv_const z 0

private lemma iteratedDeriv_const_succ (n : ℕ) (c : ℂ) :
    iteratedDeriv (n + 1) (fun _ : ℂ => c) 0 = 0 :=
  congr_fun (iteratedDeriv_const_succ_fun n c) 0

private lemma taylorSeries_const (c : ℂ) :
    taylorSeries (fun _ => c) = C c := by
  ext n
  cases n with
  | zero => simp [taylorSeries]
  | succ n => simp [taylorSeries, iteratedDeriv_const_succ]

private lemma taylorSeries_id :
    taylorSeries (fun z => z) = X := by
  ext n
  match n with
  | 0 => simp [taylorSeries]
  | 1 => simp [taylorSeries, iteratedDeriv_succ]
  | n + 2 =>
    simp only [taylorSeries, coeff_mk, coeff_X, show n + 2 ≠ 1 by omega, ↓reduceIte]
    have h1 : iteratedDeriv (n + 2) (fun z : ℂ => z) 0 = 0 := by
      rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const_succ]
    rw [h1, zero_div]

private lemma taylorSeries_add {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
    (hh₂ : AnalyticAt ℂ h₂ 0) :
    taylorSeries (fun z => h₁ z + h₂ z) = taylorSeries h₁ + taylorSeries h₂ := by
  ext n
  simp only [taylorSeries, coeff_mk, map_add]
  have h1 : ContDiffAt ℂ n h₁ 0 := hh₁.contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ n h₂ 0 := hh₂.contDiffAt.of_le le_top
  rw [show (fun z => h₁ z + h₂ z) = h₁ + h₂ from rfl, iteratedDeriv_add h1 h2, add_div]

private lemma taylorSeries_const_mul {h : ℂ → ℂ} (c : ℂ) :
    taylorSeries (fun z => c * h z) = C c * taylorSeries h := by
  ext n
  simp only [taylorSeries, coeff_mk, coeff_C_mul]
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorSeries_mul {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticAt ℂ h₁ 0)
    (hh₂ : AnalyticAt ℂ h₂ 0) :
    taylorSeries (fun z => h₁ z * h₂ z) = taylorSeries h₁ * taylorSeries h₂ := by
  ext n
  simp only [taylorSeries, coeff_mk, coeff_mul]
  have h1 : ContDiffAt ℂ n h₁ 0 := hh₁.contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ n h₂ 0 := hh₂.contDiffAt.of_le le_top
  rw [show (fun z => h₁ z * h₂ z) = h₁ * h₂ from rfl, iteratedDeriv_mul h1 h2]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (iteratedDeriv i h₁ 0 / i.factorial) * (iteratedDeriv j h₂ 0 / j.factorial))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hf1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hf2 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hf3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hf1, hf2, hf3]
  rw [← hch]
  ring

private lemma taylorSeries_pow {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (k : ℕ) :
    taylorSeries (fun z => h z ^ k) = (taylorSeries h) ^ k := by
  induction k with
  | zero => simpa using taylorSeries_const (1 : ℂ)
  | succ k ih =>
    have hpow : AnalyticAt ℂ (fun z => h z ^ k) 0 := hh.pow k
    have hmul := taylorSeries_mul hpow hh
    simpa [pow_succ, ih] using hmul

private lemma taylorSeries_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) :
    taylorSeries (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, taylorSeries (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorSeries_const (0 : ℂ)
  | insert a s ha ih =>
    have ha_an : AnalyticAt ℂ (F a) 0 := hF a (Finset.mem_insert_self a s)
    have hs_an : AnalyticAt ℂ (fun z => ∑ i ∈ s, F i z) 0 :=
      Finset.analyticAt_fun_sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun z => ∑ i ∈ insert a s, F i z) =
        fun z => F a z + ∑ i ∈ s, F i z := by
      ext z; exact Finset.sum_insert ha
    rw [hsum_eq, taylorSeries_add ha_an hs_an, Finset.sum_insert ha,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

private lemma analyticAt_div_self {r : ℂ → ℂ} (hr : AnalyticAt ℂ r 0) :
    AnalyticAt ℂ (fun z => if z = 0 then deriv r 0 else (r z - r 0) / z) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hr.eventually_analyticAt] with z hz hrz
    have hd : DifferentiableAt ℂ (fun w : ℂ => (r w - r 0) / w) z :=
      (hrz.differentiableAt.sub (differentiableAt_const _)).div differentiableAt_id hz
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact if_neg hw
  · rw [continuousAt_iff_punctured_nhds]
    simp only [↓reduceIte]
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hr.differentiableAt.hasDerivAt
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ 0 := hz
    simp only [if_neg hne, zero_add, smul_eq_mul, div_eq_inv_mul]

private lemma analyticAt_fun_id : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id

private lemma analyticAt_fun_pow (k : ℕ) : AnalyticAt ℂ (fun z : ℂ => z ^ k) 0 :=
  analyticAt_fun_id.pow k

private lemma exists_analytic_remainder (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (N : ℕ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      ∀ᶠ z in nhds 0,
        h z = (∑ j ∈ Finset.range N, (iteratedDeriv j h 0 / j.factorial) * z ^ j) + z ^ N * r z := by
  induction N with
  | zero =>
    exact ⟨h, hh, Eventually.of_forall fun z => by simp⟩
  | succ N ih =>
    rcases ih with ⟨r, hr, heq⟩
    have hr0 : r 0 = iteratedDeriv N h 0 / N.factorial := by
      have ht := taylorSeries_congr heq
      have hterm_an : ∀ j ∈ Finset.range N,
          AnalyticAt ℂ (fun z : ℂ => (iteratedDeriv j h 0 / j.factorial) * z ^ j) 0 :=
        fun j _ => analyticAt_const.mul (analyticAt_fun_pow j)
      have hsum_an : AnalyticAt ℂ (fun z : ℂ => ∑ j ∈ Finset.range N,
          (iteratedDeriv j h 0 / j.factorial) * z ^ j) 0 :=
        Finset.analyticAt_fun_sum _ hterm_an
      have hpow_an : AnalyticAt ℂ (fun z : ℂ => z ^ N * r z) 0 :=
        (analyticAt_fun_pow N).mul hr
      rw [taylorSeries_add hsum_an hpow_an,
        taylorSeries_finset_sum (Finset.range N)
          (fun j z => (iteratedDeriv j h 0 / j.factorial) * z ^ j) hterm_an,
        taylorSeries_mul (analyticAt_fun_pow N) hr,
        taylorSeries_pow analyticAt_fun_id N, taylorSeries_id] at ht
      have hc := congr_arg (coeff N) ht
      rw [map_add, map_sum] at hc
      have hzero : ∑ j ∈ Finset.range N,
          coeff N (taylorSeries (fun z =>
            (iteratedDeriv j h 0 / j.factorial) * z ^ j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hlt : j < N := Finset.mem_range.mp hj
        rw [taylorSeries_const_mul, taylorSeries_pow analyticAt_fun_id j, taylorSeries_id,
          coeff_C_mul_X_pow, if_neg (by omega)]
      rw [hzero, zero_add] at hc
      have hmul : coeff N (X ^ N * taylorSeries r) = r 0 := by
        rw [mul_comm, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, taylorSeries, coeff_mk]
        simp
      rw [hmul, taylorSeries, coeff_mk] at hc
      exact hc.symm
    let r' : ℂ → ℂ := fun z => if z = 0 then deriv r 0 else (r z - r 0) / z
    refine ⟨r', analyticAt_div_self hr, ?_⟩
    filter_upwards [heq] with z hz
    have hrr' : r z = r 0 + z * r' z := by
      by_cases h0 : z = 0
      · simp [r', h0]
      · simp only [r', if_neg h0]
        field_simp [h0]
        ring
    rw [hz, hrr', hr0, Finset.sum_range_succ, pow_succ]
    ring

private lemma taylorSeries_comp {d φ : ℂ → ℂ} (hd : AnalyticAt ℂ d 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0) :
    taylorSeries (fun t => d (φ t)) = (taylorSeries d).subst (taylorSeries φ) := by
  have hP0 : constantCoeff (taylorSeries φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, taylorSeries, coeff_mk]
    simpa using hφ0
  have hs := HasSubst.of_constantCoeff_zero' hP0
  let ψ : ℂ → ℂ := fun t => if t = 0 then deriv φ 0 else (φ t - φ 0) / t
  have hψ : AnalyticAt ℂ ψ 0 := analyticAt_div_self hφ
  have hφ_eq : ∀ t, φ t = t * ψ t := by
    intro t
    by_cases ht : t = 0
    · simp [ht, hφ0]
    · simp only [ψ, if_neg ht, hφ0, sub_zero]
      field_simp [ht]
  ext N
  rcases exists_analytic_remainder d hd (N + 1) with ⟨r, hr, hrem⟩
  have hcomp_rem : ∀ᶠ t in nhds 0,
      d (φ t) = (∑ j ∈ Finset.range (N + 1), (iteratedDeriv j d 0 / j.factorial) * φ t ^ j) +
        t ^ (N + 1) * (ψ t ^ (N + 1) * r (φ t)) := by
    have hφ_tend : Tendsto φ (nhds 0) (nhds 0) := by
      simpa [hφ0] using hφ.continuousAt.tendsto
    filter_upwards [hφ_tend.eventually hrem] with t ht
    rw [ht]
    congr 1
    rw [hφ_eq t, mul_pow, mul_assoc]
  have hrφ : AnalyticAt ℂ (fun t => r (φ t)) 0 := by
    have : AnalyticAt ℂ r (φ 0) := by simpa [hφ0] using hr
    exact this.comp hφ
  have htail_an : AnalyticAt ℂ (fun t => ψ t ^ (N + 1) * r (φ t)) 0 :=
    (hψ.pow (N + 1)).mul hrφ
  have hterm_an : ∀ j ∈ Finset.range (N + 1),
      AnalyticAt ℂ (fun t : ℂ => (iteratedDeriv j d 0 / j.factorial) * φ t ^ j) 0 :=
    fun j _ => analyticAt_const.mul (hφ.pow j)
  have hsum_an : AnalyticAt ℂ (fun t => ∑ j ∈ Finset.range (N + 1),
      (iteratedDeriv j d 0 / j.factorial) * φ t ^ j) 0 :=
    Finset.analyticAt_fun_sum _ hterm_an
  have hrem_an : AnalyticAt ℂ (fun t : ℂ => t ^ (N + 1) * (ψ t ^ (N + 1) * r (φ t))) 0 :=
    (analyticAt_fun_pow (N + 1)).mul htail_an
  have ht_eq := taylorSeries_congr hcomp_rem
  rw [taylorSeries_add hsum_an hrem_an,
    taylorSeries_finset_sum (Finset.range (N + 1))
      (fun j t => (iteratedDeriv j d 0 / j.factorial) * φ t ^ j) hterm_an,
    taylorSeries_mul (analyticAt_fun_pow (N + 1)) htail_an,
    taylorSeries_pow analyticAt_fun_id (N + 1), taylorSeries_id] at ht_eq
  have hc := congr_arg (coeff N) ht_eq
  rw [map_add, map_sum] at hc
  have htail_zero : coeff N (X ^ (N + 1) * taylorSeries (fun t => ψ t ^ (N + 1) * r (φ t))) = 0 := by
    rw [mul_comm, coeff_mul_X_pow', if_neg (by omega)]
  rw [htail_zero, add_zero] at hc
  rw [hc, coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [taylorSeries_const_mul, taylorSeries_pow hφ j, coeff_C_mul, smul_eq_mul]
    congr 1
    rw [taylorSeries, coeff_mk]
  · intro j hj
    change coeff j (taylorSeries d) • coeff N ((taylorSeries φ) ^ j) ≠ 0 at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hle
    have hz : coeff N ((taylorSeries φ) ^ j) = 0 := coeff_of_lt_order N
      (lt_of_lt_of_le (by exact_mod_cast hle) (le_order_pow_of_constantCoeff_eq_zero j hP0))
    simp [hz] at hj

private lemma table_correct_complex (D_c Q_c : ℂ⟦X⟧)
    (hD_c : ∀ j, coeff j D_c = ((coeff j D : ℝ) : ℂ))
    (h0 : constantCoeff Q_c = 0) (hq : X * D_c.subst Q_c = Q_c) (n k : ℕ) :
    coeff n (Q_c ^ k) = (MvPolynomial.aeval stieltjes (row n k) : ℂ) := by
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n generalizing k with
  | zero =>
    cases k <;> simp [row, coeff_zero_eq_constantCoeff, h0]
  | succ n ih =>
    cases k with
    | zero => simp [row, coeff_one]
    | succ k =>
      have hp : Q_c ^ (k + 1) = X * (D_c * X ^ k).subst Q_c := by
        rw [subst_mul hs, subst_pow hs, subst_X hs, ← mul_assoc, hq, pow_succ']
      rw [hp, coeff_succ_X_mul, coeff_subst' hs, row, map_sum, Complex.ofReal_sum]
      rw [finsum_eq_sum_of_support_subset _ (s :=
          (Finset.range (n + 1)).image (fun j => j + k))]
      · rw [Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
        apply Finset.sum_congr rfl
        intro j _
        rw [coeff_mul_X_pow, ih, map_mul, Complex.ofReal_mul, hD_c, smul_eq_mul]
        congr 1
        rw [D, coeff_mk]
      · intro d hd'
        change coeff d (D_c * X ^ k) • coeff n (Q_c ^ d) ≠ 0 at hd'
        have hk : k ≤ d := by
          by_contra h
          simp [coeff_mul_X_pow', h] at hd'
        have hn : d ≤ n := by
          by_contra! h
          have hz : coeff n (Q_c ^ d) = 0 := coeff_of_lt_order n
            (lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero d h0))
          simp [hz] at hd'
        exact Finset.mem_image.mpr ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩

private lemma exists_convergent_inverse :
    ∃ A : ℝ, max 1 (stieltjes 0) < A ∧
      ∀ a : ℝ, A < a → ∀ s : ℝ, 1 < s → riemannZeta (s : ℂ) = (a : ℂ) →
        HasSum
          (fun n : ℕ =>
            (-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) /
              ((n.factorial : ℝ) * (a - stieltjes 0) ^ (n + 1)))
          (s - 1) := by
  let d : ℂ → ℂ := fun x => 1 + x * (regular (1 + x) - (stieltjes 0 : ℂ))
  let g : ℂ → ℂ := fun x => x / d x
  have hreg_shift : AnalyticAt ℂ (fun x => regular (1 + x)) 0 := by
    have : AnalyticAt ℂ regular (1 + 0) := by simpa using analytic_regular
    exact this.comp (analyticAt_const.add analyticAt_fun_id)
  have hd_an : AnalyticAt ℂ d 0 :=
    analyticAt_const.add (analyticAt_fun_id.mul (hreg_shift.sub analyticAt_const))
  have hd0 : d 0 = 1 := by simp [d]
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_fun_id.div hd_an (by rw [hd0]; exact one_ne_zero)
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : HasDerivAt g 1 0 := by
    have hdiv : HasDerivAt (fun x : ℂ => x / d x) ((1 * d 0 - 0 * deriv d 0) / d 0 ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div hd_an.differentiableAt.hasDerivAt
        (by rw [hd0]; exact one_ne_zero)
    have hval : (1 * d 0 - 0 * deriv d 0) / d 0 ^ 2 = 1 := by simp [hd0]
    rw [hval] at hdiv
    exact hdiv
  have hg'_eq : deriv g 0 = 1 := hdg0.deriv
  have hg'_ne : deriv g 0 ≠ 0 := by rw [hg'_eq]; exact one_ne_zero
  let φ : ℂ → ℂ := hg_an.hasStrictDerivAt.localInverse g (deriv g 0) 0 hg'_ne
  have hφ_an : AnalyticAt ℂ φ 0 := by
    simpa [φ, hg0] using hg_an.analyticAt_localInverse hg'_ne
  have hφ0 : φ 0 = 0 := by
    simpa [φ, hg0] using (hg_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hg'_ne).localInverse_apply_image
  have hgφ : ∀ᶠ t in nhds 0, g (φ t) = t := by
    simpa [φ, hg0] using (hg_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hg'_ne).eventually_right_inverse
  have hφg : ∀ᶠ x in nhds 0, φ (g x) = x := by
    simpa [φ] using (hg_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hg'_ne).eventually_left_inverse
  have htd : ∀ j : ℕ, coeff j (taylorSeries d) = ((coeff j D : ℝ) : ℂ) := by
    have ht_d : taylorSeries d =
        1 + X * (taylorSeries (fun x => regular (1 + x)) - C (stieltjes 0 : ℂ)) := by
      have hsub_an : AnalyticAt ℂ (fun x : ℂ => regular (1 + x) - (stieltjes 0 : ℂ)) 0 :=
        hreg_shift.sub analyticAt_const
      have h1 : taylorSeries (fun x => regular (1 + x) - (stieltjes 0 : ℂ)) =
          taylorSeries (fun x => regular (1 + x)) - C (stieltjes 0 : ℂ) := by
        have := taylorSeries_add hreg_shift (analyticAt_const (v := -(stieltjes 0 : ℂ)))
        simpa [sub_eq_add_neg, taylorSeries_const] using this
      calc taylorSeries d
          = taylorSeries (fun _ => (1 : ℂ)) +
              taylorSeries (fun x => x * (regular (1 + x) - (stieltjes 0 : ℂ))) :=
            taylorSeries_add analyticAt_const (analyticAt_fun_id.mul hsub_an)
        _ = 1 + X * (taylorSeries (fun x => regular (1 + x)) - C (stieltjes 0 : ℂ)) := by
            rw [taylorSeries_const, map_one, taylorSeries_mul analyticAt_fun_id hsub_an,
              taylorSeries_id, h1]
    intro j
    rw [ht_d]
    have hD_j : coeff j D = MvPolynomial.aeval stieltjes (weight j) := by rw [D, coeff_mk]
    rw [hD_j]
    match j with
    | 0 => simp [weight]
    | 1 =>
      simp only [weight, map_zero, Complex.ofReal_zero, map_add, coeff_one,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_add, coeff_succ_X_mul, map_sub,
        taylorSeries, coeff_mk, coeff_C, Nat.factorial_zero, Nat.cast_one, div_one,
        iteratedDeriv_zero, add_zero, regular, stieltjes_zero]
      simp
    | n + 2 =>
      simp only [weight, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_natCast,
        map_add, coeff_one, show n + 2 ≠ 0 by omega, ↓reduceIte, zero_add,
        coeff_succ_X_mul, map_sub, coeff_C, show n + 1 ≠ 0 by omega, sub_zero,
        taylorSeries, coeff_mk]
      rw [ofReal_stieltjes (n + 1), div_mul_eq_mul_div, ← mul_assoc, sign_sq_complex, one_mul]
      have hshift : iteratedDeriv (n + 1) (fun x : ℂ => regular (1 + x)) 0 =
          iteratedDeriv (n + 1) regular 1 := by
        have hcomp := congr_fun (iteratedDeriv_comp_add_const (n := n + 1) (f := regular) (s := 1)) 0
        have heq : (fun x : ℂ => regular (1 + x)) = fun x => regular (x + 1) := by
          ext x; rw [add_comm]
        simpa [heq] using hcomp
      rw [hshift]
  have hfeq : ∀ᶠ t in nhds 0, φ t = t * d (φ t) := by
    have hdφ_ne : ∀ᶠ t in nhds 0, d (φ t) ≠ 0 := by
      have hd_cont : ContinuousAt d (φ 0) := by simpa [hφ0] using hd_an.continuousAt
      have hcont : ContinuousAt (fun t => d (φ t)) 0 := hd_cont.comp hφ_an.continuousAt
      exact hcont.eventually_ne (by simp [hφ0, hd0])
    filter_upwards [hgφ, hdφ_ne] with t hgt hdt
    have h1 : φ t / d (φ t) = t := hgt
    exact (div_eq_iff hdt).mp h1
  have hPφ_eq : X * (taylorSeries d).subst (taylorSeries φ) = taylorSeries φ := by
    have h1 := taylorSeries_congr hfeq
    have hd_at : AnalyticAt ℂ d (φ 0) := by simpa [hφ0] using hd_an
    have hdφ_an : AnalyticAt ℂ (fun t => d (φ t)) 0 := hd_at.comp hφ_an
    rw [taylorSeries_mul analyticAt_fun_id hdφ_an, taylorSeries_id,
      taylorSeries_comp hd_an hφ_an hφ0] at h1
    exact h1.symm
  have hPφ0 : constantCoeff (taylorSeries φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, taylorSeries, coeff_mk]
    simpa using hφ0
  have hcoeff_φ : ∀ n : ℕ,
      iteratedDeriv (n + 1) φ 0 / (n + 1).factorial =
        (((-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial : ℝ) : ℂ) := by
    intro n
    have ht := table_correct_complex (taylorSeries d) (taylorSeries φ) htd hPφ0 hPφ_eq (n + 1) 1
    rw [pow_one, taylorSeries, coeff_mk] at ht
    rw [ht]
    congr 1
    rw [f, map_mul, MvPolynomial.aeval_C]
    simp only [eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast]
    rw [← mul_assoc, ← mul_assoc, sign_sq_real, one_mul, mul_comm, mul_div_cancel_right₀]
    exact_mod_cast n.factorial_ne_zero
  rcases hφ_an.hasFPowerSeriesAt with ⟨r, hr⟩
  have hr_pos : 0 < r := hr.r_pos
  have hsum_ball : ∀ t : ℂ, t ∈ Metric.eball 0 r →
      HasSum (fun n : ℕ =>
        (((-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial : ℝ) : ℂ) * t ^ (n + 1))
        (φ t) := by
    intro t ht
    have hs := hr.hasSum_sub ht
    simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hs
    rw [← hasSum_nat_add_iff' 1] at hs
    simp only [Finset.sum_range_one, iteratedDeriv_zero, hφ0, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one, sub_zero] at hs
    refine hs.congr_fun fun n => ?_
    rw [hcoeff_φ n]
  have hg_ball : ∀ᶠ x : ℂ in nhds 0, g x ∈ Metric.eball 0 r := by
    have hopen : Metric.eball (0 : ℂ) r ∈ nhds (0 : ℂ) := Metric.eball_mem_nhds 0 hr_pos
    exact (by simpa [hg0] using hg_an.continuousAt.tendsto : Tendsto g (nhds 0) (nhds 0)).eventually hopen
  have hev_x : ∀ᶠ x : ℂ in nhds 0, φ (g x) = x ∧ g x ∈ Metric.eball 0 r :=
    hφg.and hg_ball
  rw [Metric.eventually_nhds_iff] at hev_x
  rcases hev_x with ⟨δ₁, hδ₁, hδ₁_prop⟩
  have hgt_ev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), max 1 (stieltjes 0) < zetaReal s :=
    tendsto_zetaReal_nhdsWithin_one.eventually (eventually_gt_atTop (max 1 (stieltjes 0)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt_ev
  rcases hgt_ev with ⟨δ₂, hδ₂, hδ₂_prop⟩
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set A : ℝ := zetaReal (1 + δ / 2)
  have hA_gt : max 1 (stieltjes 0) < A := by
    apply hδ₂_prop
    · rw [Real.dist_eq]
      have : 1 + δ / 2 - 1 = δ / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      exact lt_of_lt_of_le (show δ / 2 < δ by linarith) (min_le_right δ₁ δ₂)
    · simp only [Set.mem_Ioi]; linarith
  refine ⟨A, hA_gt, ?_⟩
  intro a ha s hs hzeta
  have hzeta_re : zetaReal s = a := by
    rw [zetaReal, hzeta, Complex.ofReal_re]
  have hs_lt : s < 1 + δ / 2 := by
    by_contra! hge
    have hle : zetaReal s ≤ zetaReal (1 + δ / 2) := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact le_rfl
      · exact (strictAntiOn_zetaReal (by simp only [Set.mem_Ioi]; linarith) hs hgt).le
    linarith
  set x : ℝ := s - 1
  have hx_pos : 0 < x := sub_pos.mpr hs
  have hx_lt : x < δ₁ := lt_of_lt_of_le (by linarith) (min_le_left δ₁ δ₂)
  have hx_dist : dist (x : ℂ) 0 < δ₁ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    exact hx_lt
  have ⟨hφgx, hgx_ball⟩ := hδ₁_prop hx_dist
  have ha_sub_pos : 0 < a - stieltjes 0 := by
    have : stieltjes 0 < A := lt_of_le_of_lt (le_max_right _ _) hA_gt
    linarith
  have hgx_eq : g (x : ℂ) = ((1 / (a - stieltjes 0) : ℝ) : ℂ) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have h1x : (1 : ℂ) + (x : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]; simp [x]
    have hs_ne : (s : ℂ) ≠ 1 := by
      intro h; exact hs.ne' (Complex.ofReal_injective h)
    have hreg_val : regular (1 + (x : ℂ)) = (a : ℂ) - 1 / (x : ℂ) := by
      rw [h1x, regular, if_neg hs_ne, hzeta]
      congr 2
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    have hd_val : d (x : ℂ) = (x : ℂ) * ((a - stieltjes 0 : ℝ) : ℂ) := by
      simp only [d, hreg_val, Complex.ofReal_sub]
      field_simp [hx_ne]
      ring
    simp only [g, hd_val, Complex.ofReal_div, Complex.ofReal_one]
    have hne_sub : ((a - stieltjes 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_sub_pos.ne'
    field_simp [hx_ne, hne_sub]
  have hsum_c := hsum_ball (g (x : ℂ)) hgx_ball
  rw [hφgx, hgx_eq] at hsum_c
  have hsum_r : HasSum (fun n : ℕ =>
      ((-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial) *
        (1 / (a - stieltjes 0)) ^ (n + 1)) x := by
    have hre := Complex.reCLM.hasSum hsum_c
    have hsum_eq : (fun n : ℕ =>
        Complex.reCLM
          ((((-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial : ℝ) : ℂ) *
            ((1 / (a - stieltjes 0) : ℝ) : ℂ) ^ (n + 1))) =
        fun n : ℕ =>
          ((-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial) *
            (1 / (a - stieltjes 0)) ^ (n + 1) := by
      ext n
      simp only [Complex.reCLM_apply]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hsum_eq, Complex.reCLM_apply, Complex.ofReal_re] at hre
    exact hre
  refine hsum_r.congr_fun fun n => ?_
  rw [one_div_pow]
  field_simp

theorem main_proof : type_of% @OMA.S_mo_370501_c3.main :=
  ⟨riemannZeta_ofReal_im, strictAntiOn_zetaReal, bijOn_zetaReal, analytic_regular,
    stieltjes_zero, ofReal_stieltjes, hasFPowerSeriesAt_regular, vars_f, f_eq_lagrange,
    formal_reversion_real, exists_convergent_inverse⟩

end OMA.P_mo_370501_c3

theorem OMA.solution : type_of% @OMA.S_mo_370501_c3.main :=
  OMA.P_mo_370501_c3.main_proof
