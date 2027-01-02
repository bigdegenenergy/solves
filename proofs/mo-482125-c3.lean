import OMAStatements.S_mo_482125_c3

open Filter MeasureTheory Set Topology

namespace OMA.P_mo_482125_c3

open OMA.S_mo_482125_c3

private lemma coeff_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < kummerCoeff a n := by
  induction n with
  | zero => simp [kummerCoeff]
  | succ n ih =>
    rw [kummerCoeff]
    positivity

private lemma coeff_step (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * kummerCoeff a (n + 1) =
      (a + n) / ((n : ℝ) + 1) * kummerCoeff a n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [kummerCoeff]
  field_simp

private lemma coeff_step_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((n : ℝ) + 1) * kummerCoeff a (n + 1) ≤ (a + 1) * kummerCoeff a n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [coeff_step]
  apply mul_le_mul_of_nonneg_right _ (coeff_pos ha n).le
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg ha.le hn]

private lemma series_summable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (fun n : ℕ => kummerCoeff a n * x ^ n) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (a + 1) * |x|)
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlarge : 2 * (a + 1) * |x| ≤ (n : ℝ) + 1 := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnext : kummerCoeff a (n + 1) * |x| ≤ (1 / 2) * kummerCoeff a n := by
    apply (le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity))
    calc
      ((n : ℝ) + 1) * (kummerCoeff a (n + 1) * |x|)
          = (((n : ℝ) + 1) * kummerCoeff a (n + 1)) * |x| := by ring
      _ ≤ ((a + 1) * kummerCoeff a n) * |x| :=
        mul_le_mul_of_nonneg_right (coeff_step_bound ha n) (abs_nonneg _)
      _ = (2 * (a + 1) * |x|) * (kummerCoeff a n / 2) := by ring
      _ ≤ ((n : ℝ) + 1) * (kummerCoeff a n / 2) :=
        mul_le_mul_of_nonneg_right hlarge (by positivity [coeff_pos ha n])
      _ = ((n : ℝ) + 1) * ((1 / 2) * kummerCoeff a n) := by ring
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (coeff_pos ha _)]
  rw [pow_succ]
  calc
    kummerCoeff a (n + 1) * (|x| ^ n * |x|)
        = (kummerCoeff a (n + 1) * |x|) * |x| ^ n := by ring
    _ ≤ ((1 / 2) * kummerCoeff a n) * |x| ^ n :=
      mul_le_mul_of_nonneg_right hnext (by positivity)
    _ = _ := by ring

private noncomputable def diffTerm (a x : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * kummerCoeff a (n + 1) * x ^ n

private noncomputable def kummerDiff (a x : ℝ) : ℝ := ∑' n, diffTerm a x n

private lemma diffTerm_bound {a : ℝ} (ha : 0 < a) {R x : ℝ}
    (hx : |x| ≤ R) (n : ℕ) :
    ‖diffTerm a x n‖ ≤ ((a + 1) * kummerCoeff a n) * R ^ n := by
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hn : 0 ≤ ((n : ℝ) + 1) * kummerCoeff a (n + 1) :=
    mul_nonneg (by positivity) (coeff_pos ha _).le
  simp only [diffTerm, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), abs_of_pos (coeff_pos ha _)]
  exact mul_le_mul (coeff_step_bound ha n)
    (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity [coeff_pos ha n])

private lemma diff_summable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable (diffTerm a x) := by
  refine Summable.of_norm_bounded
    (g := fun n => ((a + 1) * kummerCoeff a n) * |x| ^ n) ?_
    (diffTerm_bound ha le_rfl)
  simpa only [mul_assoc] using (series_summable ha |x|).mul_left (a + 1)

private lemma kummer_hasDeriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (kummer a) (kummerDiff a x) x := by
  let R := |x| + 1
  let s := Ioo (-R) R
  have hx : x ∈ s := by
    change -(|x| + 1) < x ∧ x < |x| + 1
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  let g : ℕ → ℝ → ℝ := fun n y => kummerCoeff a (n + 1) * y ^ (n + 1)
  have hsum : Summable (fun n => ((a + 1) * kummerCoeff a n) * R ^ n) := by
    simpa only [mul_assoc] using (series_summable ha R).mul_left (a + 1)
  have hg (n : ℕ) (y : ℝ) : HasDerivAt (g n) (diffTerm a y n) y := by
    have h := (hasDerivAt_pow (n + 1) y).const_mul (kummerCoeff a (n + 1))
    simpa [g, diffTerm, Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm] using h
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g)
    (u := fun n => ((a + 1) * kummerCoeff a n) * R ^ n)
    (g' := fun n y => diffTerm a y n) (y₀ := x) hsum isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n y _ => hg n y)
    (fun n y hy => diffTerm_bound ha (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) n)
    hx ((summable_nat_add_iff 1).2 (series_summable ha x)) hx
  have he : kummer a = fun y => 1 + ∑' n, g n y := by
    funext y
    rw [kummer, (series_summable ha y).tsum_eq_zero_add]
    simp only [kummerCoeff.eq_1, pow_zero, mul_one, g]
  rw [he]
  exact hd.const_add 1

private lemma kummer_zero {a : ℝ} (ha : 0 < a) : kummer a 0 = 1 := by
  rw [kummer, (series_summable ha 0).tsum_eq_zero_add]
  simp [kummerCoeff, pow_succ]

private lemma kummer_one_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    1 ≤ kummer a t := by
  rw [kummer, (series_summable ha t).tsum_eq_zero_add]
  simp only [kummerCoeff.eq_1, pow_zero, mul_one, le_add_iff_nonneg_right]
  exact tsum_nonneg fun n => mul_nonneg (coeff_pos ha _).le (pow_nonneg ht _)

private lemma coeff_shift (a : ℝ) (n : ℕ) :
    a * kummerCoeff (1 + a) n = (a + n) * kummerCoeff a n := by
  induction n with
  | zero => simp [kummerCoeff]
  | succ n ih =>
    simp only [Nat.cast_succ, kummerCoeff]
    calc
      a * ((1 + a + ↑n) * kummerCoeff (1 + a) n / (↑n + 1) ^ 2)
          = (1 + a + ↑n) * (a * kummerCoeff (1 + a) n) / (↑n + 1) ^ 2 := by ring
      _ = _ := by rw [ih]; ring

private lemma coeff_diff {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((n : ℝ) + 1) * (kummerCoeff (1 + a) (n + 1) - kummerCoeff a (n + 1)) =
      kummerCoeff (1 + a) n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ ha.ne'
  calc
    a * (((n : ℝ) + 1) * (kummerCoeff (1 + a) (n + 1) - kummerCoeff a (n + 1)))
        = ((n : ℝ) + 1) ^ 2 * kummerCoeff a (n + 1) := by
      rw [mul_left_comm, mul_sub, coeff_shift, Nat.cast_succ]
      ring
    _ = (a + n) * kummerCoeff a n := by
      rw [kummerCoeff]
      field_simp
    _ = _ := (coeff_shift a n).symm

private lemma diff_identity {a : ℝ} (ha : 0 < a) (t : ℝ) :
    kummerDiff (1 + a) t - kummerDiff a t = kummer (1 + a) t := by
  rw [kummerDiff, kummerDiff, ← (diff_summable (by positivity : 0 < 1 + a) t).tsum_sub
    (diff_summable ha t), kummer]
  apply tsum_congr
  intro n
  change diffTerm (1 + a) t n - diffTerm a t n = _
  unfold diffTerm
  linear_combination t ^ n * coeff_diff ha n

private lemma diff_scaled {a : ℝ} (ha : 0 < a) (t : ℝ) :
    t * kummerDiff a t = a * (kummer (1 + a) t - kummer a t) := by
  have hA := series_summable ha t
  have hB := series_summable (by positivity : 0 < 1 + a) t
  unfold kummerDiff kummer
  rw [← (diff_summable ha t).tsum_mul_left, ← hB.tsum_sub hA,
    (hB.sub hA).tsum_eq_zero_add]
  simp only [kummerCoeff.eq_1, sub_self, zero_add]
  have ht := (summable_nat_add_iff 1).2 (hB.sub hA)
  rw [← ht.tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [diffTerm, pow_succ]
  have hshift := coeff_shift a (n + 1)
  rw [Nat.cast_succ] at hshift
  linear_combination -(t ^ n * t) * hshift


/-!
The differentiation under the integral uses first-moment domination from
`mo-482125-c2`. The transform formula follows from the series identities
and uniqueness on the nonnegative half-line.
-/

private lemma laplace_exp_le {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Real.exp (-x * t) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht)

private lemma laplace_integrable {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => Real.exp (-x * t) * f t) (Ioi 0) := by
  have he : Continuous (fun t : ℝ => Real.exp (-x * t)) := by fun_prop
  refine hf.norm.mono' (he.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (laplace_exp_le (le_of_lt ht) hx)

private lemma laplace_differentiable {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hm : IntegrableOn (fun t => t * f t) (Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun y : ℝ => ∫ t in Ioi 0, Real.exp (-y * t) * f t) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F := fun y t : ℝ => Real.exp (-y * t) * f t
  let D := fun y t : ℝ => -(Real.exp (-y * t) * (t * f t))
  have he (y : ℝ) : AEStronglyMeasurable (fun t : ℝ => Real.exp (-y * t)) μ :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * t))).aestronglyMeasurable
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y => (he y).mul hf.aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D x) μ :=
    ((he x).mul hm.aestronglyMeasurable).neg
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ Ioi 0, ‖D y t‖ ≤ ‖t * f t‖ := by
    filter_upwards [hpos] with t ht y hy
    simp only [D, norm_neg, norm_mul (Real.exp _) _, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (laplace_exp_le ht.le (le_of_lt hy))
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Ioi 0, HasDerivAt (fun z => F z t) (D y t) y := by
    refine Eventually.of_forall fun t y _ => ?_
    convert (((hasDerivAt_id' y).neg.mul_const t).exp.mul_const (f t)) using 1 <;>
      first | rfl | (dsimp [F, D]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hx)
    hmeas (laplace_integrable hf hx.le) hDmeas hbound hm.norm hdiff).2.differentiableAt

private lemma laplace_le_one {f : ℝ → ℝ}
    (hn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ f t)
    (hf : IntegrableOn f (Ioi 0)) (hmass : (∫ t in Ioi 0, f t) = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioi 0, Real.exp (-x * t) * f t) ≤ 1 := by
  rw [← hmass]
  refine integral_mono_ae (laplace_integrable hf hx) hf ?_
  filter_upwards [hn, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
    with t hft ht
  exact mul_le_of_le_one_left hft (laplace_exp_le (le_of_lt ht) hx)

private noncomputable def ratio (a t : ℝ) : ℝ := kummer a t / kummer (1 + a) t

private lemma ratio_denom_pos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    0 < kummer (1 + a) t :=
  zero_lt_one.trans_le (kummer_one_le (by positivity) ht)

private lemma ratio_le_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ratio a t ≤ 1 := by
  unfold ratio
  apply (div_le_one (ratio_denom_pos ha ht)).2
  suffices h : 0 ≤ kummer (1 + a) t - kummer a t by linarith
  unfold kummer
  rw [← (series_summable (by positivity : 0 < 1 + a) t).tsum_sub (series_summable ha t)]
  apply tsum_nonneg
  intro n
  change 0 ≤ kummerCoeff (1 + a) n * t ^ n - kummerCoeff a n * t ^ n
  rw [← sub_mul]
  apply mul_nonneg _ (pow_nonneg ht _)
  have hs := coeff_shift a n
  apply nonneg_of_mul_nonneg_right _ ha
  have hn : 0 ≤ (n : ℝ) * kummerCoeff a n := mul_nonneg (Nat.cast_nonneg _) (coeff_pos ha n).le
  nlinarith

private lemma ratio_hasDeriv {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (ratio a)
      ((kummerDiff a t * kummer (1 + a) t - kummer a t * kummerDiff (1 + a) t) /
        kummer (1 + a) t ^ 2) t :=
  (kummer_hasDeriv ha t).div (kummer_hasDeriv (by positivity) t) (ratio_denom_pos ha ht).ne'

private lemma ratio_ode {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ratio (1 / c) t ^ 2 - (2 + t * c) * ratio (1 / c) t -
      c * t * deriv (ratio (1 / c)) t + 1 = 0 := by
  let a := 1 / c
  have ha : 0 < a := by dsimp [a]; positivity
  change ratio a t ^ 2 - (2 + t * c) * ratio a t - c * t * deriv (ratio a) t + 1 = 0
  rw [(ratio_hasDeriv ha ht.le).deriv]
  unfold ratio
  have hB := (ratio_denom_pos ha ht.le).ne'
  have hD := diff_identity ha t
  have hscale : c * t * kummerDiff a t = kummer (1 + a) t - kummer a t := by
    rw [mul_assoc, diff_scaled ha t, ← mul_assoc]
    have hca : c * a = 1 := by dsimp [a]; field_simp
    rw [hca, one_mul]
  rw [sub_eq_iff_eq_add] at hD
  rw [hD]
  field_simp
  ring_nf at hscale ⊢
  nlinarith [congrArg (fun z : ℝ => z * kummer (1 + a) t) hscale,
    congrArg (fun z : ℝ => z * kummer a t) hscale]

private lemma ode_unique {c : ℝ} (hc : 0 < c) {L R : ℝ → ℝ}
    (hL₀ : ContinuousOn L (Ici 0)) (hR₀ : ContinuousOn R (Ici 0))
    (hzero : L 0 = R 0)
    (hL : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ L x)
    (hR : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ R x)
    (hLb : ∀ x : ℝ, 0 < x → L x ≤ 1)
    (hRb : ∀ x : ℝ, 0 < x → R x ≤ 1)
    (hLode : ∀ x : ℝ, 0 < x → L x ^ 2 - (2 + x * c) * L x -
      c * x * deriv L x + 1 = 0)
    (hRode : ∀ x : ℝ, 0 < x → R x ^ 2 - (2 + x * c) * R x -
      c * x * deriv R x + 1 = 0)
    {x : ℝ} (hx : 0 ≤ x) : L x = R x := by
  let g : ℝ → ℝ := (L - R) ^ 2
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt g (2 * (L y - R y) * (deriv L y - deriv R y)) y := by
    simpa [g] using (((hL y hy).hasDerivAt.sub (hR y hy).hasDerivAt).pow 2)
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) ((hL₀.sub hR₀).pow 2)
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 < y := hy
      rw [(hd y hy').deriv]
      have hs : c * y * (deriv L y - deriv R y) =
          (L y - R y) * (L y + R y - 2 - c * y) := by
        linear_combination hRode y hy' - hLode y hy'
      have hc' : 0 < c * y := mul_pos hc hy'
      apply nonpos_of_mul_nonpos_right _ hc'
      calc
        c * y * (2 * (L y - R y) * (deriv L y - deriv R y))
            = 2 * (L y - R y) * (c * y * (deriv L y - deriv R y)) := by ring
        _ = (2 * (L y - R y) ^ 2) * (L y + R y - 2 - c * y) := by rw [hs]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hLb y hy', hRb y hy'])
  have hb := hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show x ∈ Ici 0 from hx) hx
  change (L x - R x) ^ 2 ≤ (L 0 - R 0) ^ 2 at hb
  rw [hzero] at hb
  nlinarith [sq_nonneg (L x - R x)]

end OMA.P_mo_482125_c3

open OMA.P_mo_482125_c3 OMA.S_mo_482125_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_482125_c3.main := by
  intro c hc f hn hf hmass hm _ L hzero hd hode x hx
  have ha : 0 < 1 / c := by positivity
  refine ⟨ratio_denom_pos ha hx, ?_⟩
  change L x = ratio (1 / c) x
  have hL (y : ℝ) (hy : 0 < y) : DifferentiableAt ℝ L y :=
    laplace_differentiable hf hm hy
  have hCL : ContinuousOn L (Ici 0) := by
    intro y hy
    rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | h
    · exact hd.continuousWithinAt
    · exact (hL _ h).continuousAt.continuousWithinAt
  have hCR : ContinuousOn (ratio (1 / c)) (Ici 0) := by
    intro y hy
    exact (ratio_hasDeriv ha hy).continuousAt.continuousWithinAt
  refine ode_unique hc hCL hCR ?_ hL
    (fun y hy => (ratio_hasDeriv ha hy.le).differentiableAt)
    (fun _ hy => laplace_le_one hn hf hmass hy.le)
    (fun _ hy => ratio_le_one ha hy.le) hode (fun _ => ratio_ode hc) hx
  rw [hzero, ratio, kummer_zero ha, kummer_zero (by positivity : 0 < 1 + 1 / c), div_one]
