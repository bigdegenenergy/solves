import OMAStatements.S_mo_248139_c2

open OMA.S_mo_248139_c2
open Set MeasureTheory
open scoped Real

private theorem radius (x : ℝ) (hx : 0 < x) :
    0 < Real.exp (-x) ∧ Real.exp (-x) < 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩

private theorem phaseNorm (x t : ℝ) :
    ‖(Real.exp (-x) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖ =
      Real.exp (-x) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_exp]
  simp [Complex.mul_re]

private theorem point (x t : ℝ) (hx : 0 < x) : (-x, -depth x t) ∈ amoeba := by
  let a : ℂ := (Real.exp (-x) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have ha : ‖a‖ = Real.exp (-x) := phaseNorm x t
  have hn : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith [(radius x hx).1]
  have hw : a - 1 ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    rw [h', norm_one] at ha
    linarith [(radius x hx).2]
  refine ⟨-a, a - 1, neg_ne_zero.mpr hn, hw, by ring, ?_, ?_⟩
  · rw [norm_neg, ha, Real.log_exp]
  · change Real.log ‖a - 1‖ = -depth x t
    rw [depth, neg_neg, ← norm_neg (a - 1), neg_sub]

private theorem depthZero (x : ℝ) (hx : 0 < x) :
    depth x 0 = -Real.log (1 - Real.exp (-x)) := by
  unfold depth
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (radius x hx).2)]

private theorem sliceEq (x : ℝ) (hx : 0 < x) : slice x = Icc 0 (depth x 0) := by
  ext y
  change (0 ≤ y ∧ (-x, -y) ∈ amoeba) ↔ (0 ≤ y ∧ y ≤ depth x 0)
  rw [depthZero x hx]
  have hr := (radius x hx).2
  have hrp := (radius x hx).1
  constructor
  · rintro ⟨hy, z, w, hz, hw, hzw, hzx, hwy⟩
    change Real.log ‖z‖ = -x at hzx
    change Real.log ‖w‖ = -y at hwy
    have hz' := Real.exp_log (norm_pos_iff.mpr hz)
    have hw' := Real.exp_log (norm_pos_iff.mpr hw)
    rw [hzx] at hz'
    rw [hwy] at hw'
    have hs : z + w = -1 := by linear_combination hzw
    have hb := norm_add_le z w
    rw [hs, norm_neg, norm_one, ← hz', ← hw'] at hb
    have hlog := Real.strictMonoOn_log.monotoneOn
      (show 1 - Real.exp (-x) ∈ Ioi (0 : ℝ) from sub_pos.mpr hr)
      (show Real.exp (-y) ∈ Ioi (0 : ℝ) from Real.exp_pos _)
      (show 1 - Real.exp (-x) ≤ Real.exp (-y) by linarith)
    rw [Real.log_exp] at hlog
    exact ⟨hy, by linarith⟩
  · rintro ⟨hy, hb⟩
    refine ⟨hy, ?_⟩
    have hlow : 1 - Real.exp (-x) ≤ Real.exp (-y) := by
      rw [← Real.exp_log (sub_pos.mpr hr)]
      apply Real.exp_le_exp.mpr
      linarith
    have hhigh : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    let r := Real.exp (-x)
    let s := Real.exp (-y)
    let c := (s ^ 2 - 1 - r ^ 2) / 2
    have ha : 0 ≤ r ^ 2 - c ^ 2 := by
      have h₁ : (1 - r) ^ 2 ≤ s ^ 2 := by
        exact pow_le_pow_left₀ (show 0 ≤ 1 - r from sub_nonneg.mpr hr.le) hlow _
      have h₂ : s ^ 2 ≤ (1 + r) ^ 2 := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le _ _
        dsimp [r, s]
        linarith
      have hc₁ : -r ≤ c := by dsimp [c]; nlinarith
      have hc₂ : c ≤ r := by dsimp [c]; nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc₂) (neg_le_iff_add_nonneg.mp hc₁)]
    let z : ℂ := ⟨c, Real.sqrt (r ^ 2 - c ^ 2)⟩
    let w : ℂ := -1 - z
    have hz : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt (c * c + Real.sqrt (r ^ 2 - c ^ 2) * Real.sqrt (r ^ 2 - c ^ 2)) = r
      rw [← pow_two (Real.sqrt _), Real.sq_sqrt ha, show c * c + (r ^ 2 - c ^ 2) = r ^ 2 by ring]
      exact Real.sqrt_sq hrp.le
    have hw : ‖w‖ = s := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [w, Complex.sub_re, Complex.neg_re, Complex.one_re,
        Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub]
      change Real.sqrt ((-1 - c) * (-1 - c) + (-Real.sqrt (r ^ 2 - c ^ 2)) *
        (-Real.sqrt (r ^ 2 - c ^ 2))) = s
      rw [neg_mul_neg, ← pow_two (Real.sqrt _), Real.sq_sqrt ha,
        show (-1 - c) * (-1 - c) + (r ^ 2 - c ^ 2) = s ^ 2 by dsimp [c]; ring]
      exact Real.sqrt_sq (Real.exp_pos _).le
    refine ⟨z, w, norm_pos_iff.mp (hz ▸ hrp), norm_pos_iff.mp (hw ▸ Real.exp_pos _),
      ?_, ?_, ?_⟩
    · dsimp [w]; ring
    · rw [hz]; exact Real.log_exp _
    · rw [hw]; exact Real.log_exp _

private noncomputable def coefficient (t : ℝ) (k : ℕ) : ℝ :=
  Real.cos (2 * π * k * t) / k

private theorem depthSeries (x t : ℝ) (hx : 0 < x) :
    HasSum (fun k : ℕ => Real.exp (-(k : ℝ) * x) * coefficient t k) (depth x t) := by
  let a : ℂ := (Real.exp (-x) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have ha : ‖a‖ < 1 := (phaseNorm x t).trans_lt (radius x hx).2
  have h := ((Complex.hasSum_iff _ _).mp (Complex.hasSum_taylorSeries_neg_log ha)).1
  convert h using 1
  · ext k
    have he : Complex.exp ((2 * π * t : ℝ) * Complex.I) ^ k =
        Complex.exp ((2 * π * k * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [a, mul_pow, he, ← Complex.ofReal_pow, Complex.div_natCast_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, add_zero,
      mul_zero, Real.exp_zero, one_mul, ← Real.exp_nat_mul, coefficient]
    rw [show (k : ℝ) * -x = -(k : ℝ) * x by ring]
    ring
  · simp [a, depth, Complex.log_re]

private noncomputable def kernel (m k : ℕ) (x : ℝ) : ℝ :=
  x ^ m * Real.exp (-(k : ℝ) * x)

private theorem kernelIntegral (m k : ℕ) (hk : 0 < k) :
    (∫ x in Ioi (0 : ℝ), kernel m k x) = (m.factorial : ℝ) / (k : ℝ) ^ (m + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (m : ℝ))
    (b := (k : ℝ)) one_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) (by exact_mod_cast hk)
  simp only [Real.rpow_one, Real.rpow_natCast, div_one, one_div_one, mul_one,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg (Nat.cast_nonneg k)] at h
  rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast] at h
  simpa [kernel, neg_mul, div_eq_mul_inv, mul_comm] using h

private theorem kernelIntegrable (m k : ℕ) (hk : 0 < k) :
    IntegrableOn (kernel m k) (Ioi (0 : ℝ)) := by
  change IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-(k : ℝ) * x)) (Ioi 0)
  simpa only [Real.rpow_one, Real.rpow_natCast, ← neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := (k : ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m)) one_pos (by exact_mod_cast hk))

private theorem momentSeries (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasSum (fun k : ℕ => 1 / (k : ℝ) ^ (2 * n) * Real.cos (2 * π * k * t))
      (moment n (fun x => depth x t)) := by
  let m := 2 * n - 2
  have hm : m + 1 + 1 = 2 * n := by dsimp [m]; omega
  let F := fun k x => kernel m k x * coefficient t k
  have hi (k : ℕ) : IntegrableOn (F k) (Ioi (0 : ℝ)) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [F, coefficient]
    · exact (kernelIntegrable m k hk).mul_const _
  have hf (k : ℕ) : (∫ x in Ioi (0 : ℝ), F k x) =
      (m.factorial : ℝ) * (1 / (k : ℝ) ^ (2 * n) * Real.cos (2 * π * k * t)) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [F, coefficient, zero_pow (by omega : 2 * n ≠ 0)]
    · rw [show F k = fun x => kernel m k x * coefficient t k from rfl,
        integral_mul_const, kernelIntegral m k hk, coefficient, ← hm, pow_succ]
      ring
  have hz := (hasSum_zeta_nat (Nat.ne_of_gt hn)).summable.mul_left (m.factorial : ℝ)
  have hb (k : ℕ) : (∫ x in Ioi (0 : ℝ), ‖F k x‖) ≤
      (m.factorial : ℝ) * (1 / (k : ℝ) ^ (2 * n)) := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [F, coefficient, zero_pow (by omega : 2 * n ≠ 0)]
    · calc
        _ ≤ ∫ x in Ioi (0 : ℝ), kernel m k x * (1 / (k : ℝ)) := by
          apply setIntegral_mono_on (hi k).norm ((kernelIntegrable m k hk).mul_const _)
            measurableSet_Ioi
          intro x hx
          have hpos : 0 ≤ kernel m k x := mul_nonneg (pow_nonneg hx.out.le _) (Real.exp_pos _).le
          rw [show F k x = kernel m k x * coefficient t k from rfl, norm_mul,
            Real.norm_of_nonneg hpos, coefficient, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg k)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Nat.cast_nonneg k)) hpos
        _ = _ := by rw [integral_mul_const, kernelIntegral m k hk, ← hm, pow_succ]; ring
  have hs := hasSum_integral_of_summable_integral_norm hi
    (hz.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb)
  have he : (∫ x in Ioi (0 : ℝ), ∑' k, F k x) =
      ∫ x in Ioi (0 : ℝ), x ^ m * depth x t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simpa only [F, kernel, mul_assoc] using ((depthSeries x t hx).mul_left (x ^ m)).tsum_eq
  rw [he] at hs
  simp only [hf] at hs
  have h := hs.div_const (m.factorial : ℝ)
  have hne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  unfold moment
  change HasSum _ ((∫ x in Ioi (0 : ℝ), x ^ m * depth x t) / (m.factorial : ℝ))
  simpa only [mul_div_cancel_left₀ _ hne] using h

theorem OMA.solution : type_of% @OMA.S_mo_248139_c2.main := by
  refine ⟨fun x hx => ⟨fun t => point x t hx, sliceEq x hx, depthZero x hx⟩, ?_⟩
  intro n hn
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (momentSeries n hn t).unique
    (hasSum_one_div_nat_pow_mul_cos (Nat.ne_of_gt hn) ht)
  have ha : areaMoment n = moment n (fun x => depth x 0) := by
    unfold areaMoment moment
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hh : 0 ≤ depth x 0 := by
      rw [depthZero x hx, neg_nonneg]
      exact Real.log_nonpos (sub_pos.mpr (radius x hx).2).le (by linarith [(radius x hx).1])
    change x ^ (2 * n - 2) * (∫ _y in slice x, (1 : ℝ)) = _
    rw [sliceEq x hx, integral_const, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh, smul_eq_mul,
      mul_one]
  refine ⟨ht, ?_, ?_⟩
  · rw [ha]
    simpa using momentSeries n hn 0
  · rw [ha, ht 0 (left_mem_Icc.mpr zero_le_one)]
    exact congrArg _ (bernoulliFun_eval_zero _)
