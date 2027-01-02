import OMAStatements.S_mo_407264_c3

/-!
Proof of the exact closed-form global maximum for mo-407264-c3.

The auxiliary lemmas `rad_ge`, `cont`, `compare_rad`, `at_pole`, and `outside` are adapted
from `mo-407264-c2`. The main proof uses the inverse Joukowsky map on `ℂ \ [0, 4]` and
the maximum modulus principle to reduce the global maximum over `ℂ` to the preimage of
`[0, 4]` under `z ↦ z^2 - i l z`, where an elementary algebraic bound shows that the
maximum is attained at `z = i l` or `z = (sqrt (16 - l^2) + i l) / 2`.
-/

namespace OMA.P_mo_407264_c3

open OMA.S_mo_407264_c3

private noncomputable def G (w : ℂ) : ℝ := Real.arcosh (radius w)

private def inSlit (w : ℂ) : Prop := w.im = 0 ∧ 0 ≤ w.re ∧ w.re ≤ 4

private noncomputable def M_rad (l : ℝ) : ℝ :=
  max (1 + l ^ 2) (|l| + Real.sqrt (1 + l ^ 2 / 2))

private lemma one_le_M_rad (l : ℝ) : 1 ≤ M_rad l :=
  le_trans (by nlinarith [sq_nonneg l]) (le_max_left _ _)

private theorem rad_ge (w : ℂ) : 1 ≤ radius w := by
  have h := norm_sub_le w (w - 4)
  rw [sub_sub_cancel] at h
  norm_num at h
  unfold radius
  linarith

private theorem G_nonneg (w : ℂ) : 0 ≤ G w :=
  Real.arcosh_nonneg (rad_ge w)

private theorem cont_G : Continuous G :=
  Real.continuousOn_arcosh.comp_continuous (by unfold radius; fun_prop) rad_ge

private theorem cont (l : ℝ) : Continuous (objective l) := by
  exact (cont_G.comp (show Continuous (fun z : ℂ => z ^ 2 + Complex.I * l * z) by fun_prop)).sub
    (cont_G.comp (show Continuous (fun z : ℂ => z ^ 2 - Complex.I * l * z) by fun_prop))

private theorem compare_rad (u v : ℂ) (c : ℝ) (hc : 1 ≤ c)
    (h : radius u ≤ c * radius v) :
    Real.arcosh (radius u) - Real.arcosh (radius v) ≤ Real.arcosh c := by
  have hv := rad_ge v
  apply sub_le_iff_le_add.mpr
  have hp := add_nonneg (Real.arcosh_nonneg hc) (Real.arcosh_nonneg hv)
  rw [← Real.arcosh_cosh hp]
  apply (Real.arcosh_le_arcosh (by linarith [rad_ge u]) (Real.cosh_pos _)).2
  rw [Real.cosh_add, Real.cosh_arcosh hc, Real.cosh_arcosh hv,
    Real.sinh_arcosh hc, Real.sinh_arcosh hv]
  exact h.trans (le_add_of_nonneg_right (by positivity))

private theorem at_pole (l : ℝ) :
    objective l (Complex.I * l) = Real.arcosh (1 + l ^ 2) := by
  have e : (Complex.I * l) ^ 2 = ((-(l ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have e₁ : (Complex.I * l) ^ 2 + Complex.I * l * (Complex.I * l) =
      ((-(2 * l ^ 2) : ℝ) : ℂ) := by
    rw [← sq (Complex.I * l), e]; push_cast; ring
  have e₂ : (Complex.I * l) ^ 2 - Complex.I * l * (Complex.I * l) = 0 := by ring
  have e₃ : ((-(2 * l ^ 2) : ℝ) : ℂ) - 4 = ((-(2 * l ^ 2 + 4) : ℝ) : ℂ) := by push_cast; ring
  have r : radius 0 = 1 := by norm_num [radius]
  unfold objective
  rw [e₁, e₂, r, Real.arcosh_zero, sub_zero]
  congr 1
  unfold radius
  rw [e₃, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_neg, abs_of_nonneg (show 0 ≤ 2 * l ^ 2 by positivity),
    abs_of_nonneg (show 0 ≤ 2 * l ^ 2 + 4 by positivity)]
  ring

private theorem outside (l : ℝ) (hl : 0 < |l|) (z : ℂ)
    (hz : |l| + 4 / |l| ≤ ‖z‖) :
    objective l z ≤ objective l (Complex.I * l) := by
  rw [at_pole, ← sq_abs l]
  apply compare_rad _ _ _ (by nlinarith [sq_nonneg |l|])
  let t := Complex.I * l * z
  have ht : ‖t‖ = |l| * ‖z‖ := by simp [t]
  have low : 4 * ‖z‖ ≤ ‖z ^ 2 - t‖ * |l| := by
    have a := (div_le_iff₀ hl).mp (show 4 / |l| ≤ ‖z‖ - |l| by linarith)
    have b := norm_sub_norm_le (z ^ 2) t
    rw [norm_pow, ht] at b
    linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg z),
      mul_le_mul_of_nonneg_right b hl.le]
  have step (w : ℂ) : ‖w + t‖ ≤ ‖w - t‖ + 2 * (|l| * ‖z‖) := by
    calc
      _ = ‖w - t + (t + t)‖ := by congr 1; ring
      _ ≤ _ := by linarith [norm_add_le (w - t) (t + t), norm_add_le t t]
  have h := step (z ^ 2 - 4)
  rw [show z ^ 2 - 4 + t = z ^ 2 + t - 4 by ring,
      show z ^ 2 - 4 - t = z ^ 2 - t - 4 by ring] at h
  change radius (z ^ 2 + t) ≤ (1 + |l| ^ 2) * radius (z ^ 2 - t)
  unfold radius
  linarith only [h, step (z ^ 2), mul_le_mul_of_nonneg_right low hl.le,
    mul_nonneg (sq_nonneg |l|) (norm_nonneg (z ^ 2 - t - 4))]

private lemma G_eq_zero_of_inSlit {w : ℂ} (hw : inSlit w) : G w = 0 := by
  rcases hw with ⟨him, h0, h4⟩
  set x := w.re
  have hw_eq : w = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  have hw4_eq : w - 4 = ((x - 4 : ℝ) : ℂ) := by
    rw [hw_eq]; push_cast; ring
  have hr : radius w = 1 := by
    unfold radius
    rw [hw4_eq, hw_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0, abs_of_nonpos (by linarith)]
    ring
  unfold G
  rw [hr, Real.arcosh_zero]

private lemma inSlit_of_G_eq_zero {w : ℂ} (h : G w = 0) : inSlit w := by
  have hr : radius w = 1 := (Real.arcosh_eq_zero_iff (rad_ge w)).mp h
  have hsum : ‖w‖ + ‖w - 4‖ = 4 := by unfold radius at hr; linarith
  have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : |w.re - 4| ≤ ‖w - 4‖ := by
    have := Complex.abs_re_le_norm (w - 4)
    simpa using this
  have h3 : 4 ≤ |w.re| + |w.re - 4| := by
    linarith [le_abs_self w.re, neg_le_abs (w.re - 4)]
  have hnw : ‖w‖ = |w.re| := by linarith
  have habs : |w.re| + |w.re - 4| = 4 := by linarith
  have him : w.im = 0 := by
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 := by rw [hnw, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  have h0 : 0 ≤ w.re := by
    by_contra hlt
    push Not at hlt
    rw [abs_of_neg hlt, abs_of_neg (by linarith)] at habs
    linarith
  have h4 : w.re ≤ 4 := by
    by_contra hgt
    push Not at hgt
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at habs
    linarith
  exact ⟨him, h0, h4⟩

private lemma sub_four_ne_zero {w : ℂ} (hw : ¬ inSlit w) : w - 4 ≠ 0 := by
  intro h
  apply hw
  have hw4 : w = 4 := sub_eq_zero.mp h
  subst hw4
  exact ⟨by simp, by norm_num, by norm_num⟩

private lemma ne_zero_of_not_inSlit {w : ℂ} (hw : ¬ inSlit w) : w ≠ 0 := by
  intro h
  apply hw
  subst h
  exact ⟨by simp, by norm_num, by norm_num⟩

private lemma div_mem_slitPlane {w : ℂ} (hw : ¬ inSlit w) :
    w / (w - 4) ∈ Complex.slitPlane := by
  have h4 : w - 4 ≠ 0 := sub_four_ne_zero hw
  have hns : 0 < Complex.normSq (w - 4) := Complex.normSq_pos.mpr h4
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im,
      show (4 : ℂ).re = 4 by norm_num, show (4 : ℂ).im = 0 by norm_num, him, sub_zero,
      mul_zero, zero_div, add_zero]
    have hprod : 0 < w.re * (w.re - 4) := by
      by_contra hle
      push Not at hle
      apply hw
      refine ⟨him, ?_, ?_⟩ <;> nlinarith
    exact div_pos hprod hns
  · right
    rw [Complex.div_im, ← sub_div]
    have hnum : w.im * (w - 4).re - w.re * (w - 4).im = -4 * w.im := by
      simp only [Complex.sub_re, Complex.sub_im, show (4 : ℂ).re = 4 by norm_num,
        show (4 : ℂ).im = 0 by norm_num]
      ring
    rw [hnum]
    exact div_ne_zero (mul_ne_zero (by norm_num) him) hns.ne'

private noncomputable def sqMap (w : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (w / (w - 4)))

private noncomputable def jouk (w : ℂ) : ℂ :=
  (sqMap w + 1) / (sqMap w - 1)

private lemma sqMap_sq {w : ℂ} (hw : ¬ inSlit w) : (sqMap w) ^ 2 = w / (w - 4) := by
  unfold sqMap
  rw [sq, ← Complex.exp_add]
  have hsum : (1 / 2 : ℂ) * Complex.log (w / (w - 4)) +
      (1 / 2 : ℂ) * Complex.log (w / (w - 4)) = Complex.log (w / (w - 4)) := by ring
  rw [hsum]
  exact Complex.exp_log (div_ne_zero (ne_zero_of_not_inSlit hw) (sub_four_ne_zero hw))

private lemma sqMap_re_pos {w : ℂ} (hw : ¬ inSlit w) : 0 < (sqMap w).re := by
  have hs : w / (w - 4) ∈ Complex.slitPlane := div_mem_slitPlane hw
  have harg_ne : (w / (w - 4)).arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.mp hs).1
  have harg_mem := Complex.arg_mem_Ioc (w / (w - 4))
  have harg_lt : (w / (w - 4)).arg < Real.pi := lt_of_le_of_ne harg_mem.2 harg_ne
  have harg_gt : -Real.pi < (w / (w - 4)).arg := harg_mem.1
  unfold sqMap
  rw [Complex.exp_re]
  have him : ((1 / 2 : ℂ) * Complex.log (w / (w - 4))).im = (1 / 2 : ℝ) * (w / (w - 4)).arg := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.log_im]
  rw [him]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith, by linarith⟩

private lemma sqMap_ne_one {w : ℂ} (hw : ¬ inSlit w) : sqMap w ≠ 1 := by
  intro h
  have hsq := sqMap_sq hw
  rw [h, one_pow] at hsq
  have h4 := sub_four_ne_zero hw
  have heq := (eq_div_iff h4).mp hsq
  simp at heq

private lemma jouk_differentiableAt {w : ℂ} (hw : ¬ inSlit w) :
    DifferentiableAt ℂ jouk w := by
  have h4 : w - 4 ≠ 0 := sub_four_ne_zero hw
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / (z - 4)) w :=
    differentiableAt_id.div (differentiableAt_id.sub (differentiableAt_const 4)) h4
  have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z / (z - 4))) w :=
    DifferentiableAt.comp (g := Complex.log) w
      (Complex.differentiableAt_log (div_mem_slitPlane hw)) hdiv
  have hsq : DifferentiableAt ℂ sqMap w :=
    Complex.differentiableAt_exp.comp w (hlog.const_mul (1 / 2 : ℂ))
  exact (hsq.add (differentiableAt_const 1)).div (hsq.sub (differentiableAt_const 1))
    (sub_ne_zero.mpr (sqMap_ne_one hw))

private lemma one_lt_norm_jouk {w : ℂ} (hw : ¬ inSlit w) : 1 < ‖jouk w‖ := by
  set u := sqMap w
  have hu_re : 0 < u.re := sqMap_re_pos hw
  have hu_ne : u - 1 ≠ 0 := sub_ne_zero.mpr (sqMap_ne_one hw)
  have hden : 0 < ‖u - 1‖ := norm_pos_iff.mpr hu_ne
  have hsq_diff : ‖u + 1‖ ^ 2 - ‖u - 1‖ ^ 2 = 4 * u.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, add_zero, sub_zero]
    ring
  have hlt : ‖u - 1‖ < ‖u + 1‖ := by
    nlinarith [norm_nonneg (u + 1), norm_nonneg (u - 1)]
  unfold jouk
  rw [norm_div]
  exact (one_lt_div hden).mpr hlt

private lemma jouk_ne_zero {w : ℂ} (hw : ¬ inSlit w) : jouk w ≠ 0 :=
  norm_pos_iff.mp (lt_trans zero_lt_one (one_lt_norm_jouk hw))

private lemma G_eq_log_norm_jouk {w : ℂ} (hw : ¬ inSlit w) :
    G w = Real.log ‖jouk w‖ := by
  set u := sqMap w
  set ζ := jouk w
  have h4 : w - 4 ≠ 0 := sub_four_ne_zero hw
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (sqMap_ne_one hw)
  have hu_add : u + 1 ≠ 0 := by
    intro h
    have hre : (u + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith [sqMap_re_pos hw]
  have hζ : ζ ≠ 0 := jouk_ne_zero hw
  have hζ_norm_gt : 1 < ‖ζ‖ := one_lt_norm_jouk hw
  have hζ_norm_pos : 0 < ‖ζ‖ := lt_trans zero_lt_one hζ_norm_gt
  have hu_sq : u ^ 2 * (w - 4) = w := ((div_eq_iff h4).mp (sqMap_sq hw).symm).symm
  have hu_sq_sub : (u ^ 2 - 1) * (w - 4) = 4 := by linear_combination hu_sq
  have hζ_def : ζ = (u + 1) / (u - 1) := rfl
  have hζ_add : ζ + 1 = 2 * u / (u - 1) := by
    rw [hζ_def]
    field_simp [hu1]
    ring
  have hζ_sub : ζ - 1 = 2 / (u - 1) := by
    rw [hζ_def]
    field_simp [hu1]
    ring
  have hw_eq : w = (ζ + 1) ^ 2 / ζ := by
    apply (eq_div_iff hζ).mpr
    rw [hζ_add, hζ_def]
    field_simp [hu1]
    linear_combination hu_sq
  have hw4_eq : w - 4 = (ζ - 1) ^ 2 / ζ := by
    apply (eq_div_iff hζ).mpr
    rw [hζ_sub, hζ_def]
    field_simp [hu1]
    linear_combination hu_sq_sub
  have hpara : ‖ζ + 1‖ ^ 2 + ‖ζ - 1‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + 1) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, add_zero, sub_zero]
    ring
  have hrad : radius w = Real.cosh (Real.log ‖ζ‖) := by
    unfold radius
    rw [hw4_eq, hw_eq, norm_div, norm_div, norm_pow, norm_pow]
    rw [← add_div, hpara, Real.cosh_eq, Real.exp_log hζ_norm_pos, Real.exp_neg,
      Real.exp_log hζ_norm_pos]
    field_simp [hζ_norm_pos.ne']
    ring
  unfold G
  rw [hrad, Real.arcosh_cosh (Real.log_nonneg hζ_norm_gt.le)]

private lemma radius_le_on_slit (l : ℝ) (z : ℂ)
    (hz : inSlit (z ^ 2 - Complex.I * l * z)) :
    radius (z ^ 2 + Complex.I * l * z) ≤ M_rad l := by
  set a := z.re
  set b := z.im
  have hz_re : (z ^ 2 - Complex.I * l * z).re = a ^ 2 - b ^ 2 + l * b := by
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, a, b]
    ring
  have hz_im : (z ^ 2 - Complex.I * l * z).im = a * (2 * b - l) := by
    simp only [sq, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, a, b]
    ring
  have hw_re : (z ^ 2 + Complex.I * l * z).re = a ^ 2 - b ^ 2 - l * b := by
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, a, b]
    ring
  have hw_im : (z ^ 2 + Complex.I * l * z).im = a * (2 * b + l) := by
    simp only [sq, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, a, b]
    ring
  rcases hz with ⟨him0, hre0, hre4⟩
  rw [hz_im] at him0
  rw [hz_re] at hre0 hre4
  rcases mul_eq_zero.mp him0 with ha | hbl
  · have hbl_le : b ^ 2 ≤ l * b := by nlinarith
    have habs_le : |b| ≤ |l| := by
      have h1 : |b| ^ 2 ≤ |l| * |b| := by
        rw [sq_abs, ← abs_mul]
        exact hbl_le.trans (le_abs_self _)
      by_cases hb0 : |b| = 0
      · rw [hb0]; exact abs_nonneg l
      · have hbp : 0 < |b| := lt_of_le_of_ne (abs_nonneg b) (Ne.symm hb0)
        nlinarith
    have hb2 : b ^ 2 ≤ l ^ 2 := by
      rw [← sq_abs b, ← sq_abs l]
      nlinarith [abs_nonneg b, abs_nonneg l]
    have hlb : l * b ≤ l ^ 2 := by
      calc l * b ≤ |l * b| := le_abs_self _
        _ = |l| * |b| := abs_mul l b
        _ ≤ |l| * |l| := mul_le_mul_of_nonneg_left habs_le (abs_nonneg l)
        _ = l ^ 2 := by rw [← sq, sq_abs]
    have hw_im0 : (z ^ 2 + Complex.I * l * z).im = 0 := by rw [hw_im, ha, zero_mul]
    have hw_re_eq : (z ^ 2 + Complex.I * l * z).re = -(b ^ 2 + l * b) := by
      rw [hw_re, ha]; ring
    have hw_nonpos : (z ^ 2 + Complex.I * l * z).re ≤ 0 := by
      rw [hw_re_eq]; nlinarith
    set r : ℝ := -(b ^ 2 + l * b)
    have hr_nonpos : r ≤ 0 := by nlinarith
    set w := z ^ 2 + Complex.I * l * z
    have hw_real : w = (r : ℂ) :=
      Complex.ext (by rw [hw_re_eq, Complex.ofReal_re]) (by rw [hw_im0, Complex.ofReal_im])
    have hw4_real : w - 4 = ((r - 4 : ℝ) : ℂ) := by
      rw [hw_real]; push_cast; ring
    have hrad : radius w = 1 + (b ^ 2 + l * b) / 2 := by
      unfold radius
      rw [hw4_real, hw_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos hr_nonpos, abs_of_nonpos (by linarith)]
      simp only [r]
      ring
    rw [hrad]
    exact le_trans (by linarith) (le_max_left _ _)
  · have hb : b = l / 2 := by linarith
    set t := a ^ 2 + l ^ 2 / 4
    have ht0 : 0 ≤ t := by positivity
    have ht4 : t ≤ 4 := by
      have : a ^ 2 - b ^ 2 + l * b = t := by rw [hb]; ring
      linarith
    set w := z ^ 2 + Complex.I * l * z
    set u := ‖w‖
    set v := ‖w - 4‖
    set u4 := Real.sqrt (16 + 8 * l ^ 2)
    have hu_sq : u ^ 2 = t ^ 2 + 2 * l ^ 2 * t := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, hb]
      simp only [t]
      ring
    have hv_sq : v ^ 2 = (t - 4) ^ 2 + 2 * l ^ 2 * (t + 4) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, show (4 : ℂ).re = 4 by norm_num,
        show (4 : ℂ).im = 0 by norm_num, sub_zero, hw_re, hw_im, hb]
      simp only [t]
      ring
    have hu4_sq : u4 ^ 2 = 16 + 8 * l ^ 2 := Real.sq_sqrt (by positivity)
    have hu_le : u ≤ t + l ^ 2 := by
      nlinarith [norm_nonneg w, sq_nonneg (l ^ 2)]
    have hu4_le : u4 ≤ 4 + l ^ 2 := by
      nlinarith [Real.sqrt_nonneg (16 + 8 * l ^ 2), sq_nonneg (l ^ 2)]
    have hu4_pos : 0 < u4 := Real.sqrt_pos.mpr (by positivity)
    have hu_step : u + (4 - t) ≤ u4 := by
      have hprod : (u4 + u) * (4 - t) ≤ (u4 + u) * (u4 - u) := by
        calc (u4 + u) * (4 - t)
            ≤ (4 + t + 2 * l ^ 2) * (4 - t) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = u4 ^ 2 - u ^ 2 := by rw [hu4_sq, hu_sq]; ring
          _ = (u4 + u) * (u4 - u) := by ring
      have hpos : 0 < u4 + u := by linarith [norm_nonneg w]
      nlinarith
    have hv_step : v ≤ 4 * |l| + (4 - t) := by
      have hdiff : (4 * |l| + (4 - t)) ^ 2 - v ^ 2 = (2 * l ^ 2 + 8 * |l|) * (4 - t) := by
        rw [hv_sq]
        have hsq : |l| ^ 2 = l ^ 2 := sq_abs l
        nlinarith
      have hge : 0 ≤ (2 * l ^ 2 + 8 * |l|) * (4 - t) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith [norm_nonneg (w - 4), abs_nonneg l]
    have hu4_eq : u4 = 4 * Real.sqrt (1 + l ^ 2 / 2) := by
      have h1 : 16 + 8 * l ^ 2 = 4 ^ 2 * (1 + l ^ 2 / 2) := by ring
      rw [show u4 = Real.sqrt (16 + 8 * l ^ 2) from rfl, h1,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hrad : radius w ≤ |l| + Real.sqrt (1 + l ^ 2 / 2) := by
      unfold radius
      change (u + v) / 4 ≤ |l| + Real.sqrt (1 + l ^ 2 / 2)
      linarith
    exact le_trans hrad (le_max_right _ _)

private theorem objective_le_answer (l : ℝ) (z0 : ℂ) :
    objective l z0 ≤ answer l := by
  by_cases hl0 : l = 0
  · subst hl0
    have h0 : objective 0 z0 = 0 := by simp [objective]
    have ha : answer 0 = 0 := by
      unfold answer
      norm_num [Real.arcosh_zero]
    rw [h0, ha]
  have hl : 0 < |l| := abs_pos.mpr hl0
  by_contra hgt
  push Not at hgt
  set M := answer l
  set δ := objective l z0 - M with hδ_def
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hM_nonneg : 0 ≤ M := Real.arcosh_nonneg (one_le_M_rad l)
  have h_pole_le : objective l (Complex.I * l) ≤ M := by
    rw [at_pole]
    exact (Real.arcosh_le_arcosh (by positivity) (lt_of_lt_of_le zero_lt_one (one_le_M_rad l))).mpr
      (le_max_left _ _)
  set R := max (‖z0‖ + 1) (|l| + 4 / |l|)
  have hz0_lt_R : ‖z0‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_out : |l| + 4 / |l| ≤ R := le_max_right _ _
  let gPlus : ℂ → ℝ := fun z => G (z ^ 2 + Complex.I * l * z)
  let gMinus : ℂ → ℝ := fun z => G (z ^ 2 - Complex.I * l * z)
  have hgPlus_cont : Continuous gPlus := cont_G.comp (by fun_prop)
  have hgMinus_cont : Continuous gMinus := cont_G.comp (by fun_prop)
  let S : Set ℂ := Metric.closedBall 0 R ∩ {z | M + δ / 2 ≤ objective l z}
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const (cont l))
  have hz0_S : z0 ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      exact hz0_lt_R.le
    · show M + δ / 2 ≤ objective l z0
      linarith [hδ_def]
  obtain ⟨zm, hzm_S, hzm_min⟩ := hS_compact.exists_isMinOn ⟨z0, hz0_S⟩ hgMinus_cont.continuousOn
  set η := gMinus zm
  have hη_pos : 0 < η := by
    have hη_nonneg : 0 ≤ η := G_nonneg _
    by_contra hle
    have hη_zero : η = 0 := le_antisymm (not_lt.mp hle) hη_nonneg
    have h_slit : inSlit (zm ^ 2 - Complex.I * l * zm) := inSlit_of_G_eq_zero hη_zero
    have h_rad : radius (zm ^ 2 + Complex.I * l * zm) ≤ M_rad l := radius_le_on_slit l zm h_slit
    have h_obj_le : objective l zm ≤ M := by
      change gPlus zm - gMinus zm ≤ M
      rw [show gMinus zm = 0 from hη_zero, sub_zero]
      exact (Real.arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one (rad_ge _))
        (lt_of_lt_of_le zero_lt_one (one_le_M_rad l))).mpr h_rad
    have h_obj_ge : M + δ / 2 ≤ objective l zm := hzm_S.2
    linarith
  have hgMinus_z0_pos : 0 < gMinus z0 := lt_of_lt_of_le hη_pos (hzm_min hz0_S)
  have hgPlus_z0_pos : 0 < gPlus z0 := by
    have : objective l z0 = gPlus z0 - gMinus z0 := rfl
    linarith
  set m := min (min η (gPlus z0)) (min (gMinus z0) (M + δ / 2))
  set ε := m / 2 with hε_def
  have hm_pos : 0 < m :=
    lt_min (lt_min hη_pos hgPlus_z0_pos) (lt_min hgMinus_z0_pos (by linarith))
  have hε_pos : 0 < ε := by linarith [hε_def]
  have hε_lt_η : ε < η := by
    have h1 : m ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hε_def]
  have hε_lt_gPlus : ε < gPlus z0 := by
    have h1 : m ≤ gPlus z0 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hε_def]
  have hε_lt_gMinus : ε < gMinus z0 := by
    have h1 : m ≤ gMinus z0 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hε_def]
  have hε_lt_M : ε < M + δ / 2 := by
    have h1 : m ≤ M + δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hε_def]
  let U : Set ℂ := {z | ‖z‖ < R} ∩ ({z | ε < gPlus z} ∩ {z | ε < gMinus z})
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const hgPlus_cont).inter (isOpen_lt continuous_const hgMinus_cont))
  have hU_bdd : Bornology.IsBounded U := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hz.1.le
  let K : Set ℂ := {z | ‖z‖ ≤ R} ∩ ({z | ε ≤ gPlus z} ∩ {z | ε ≤ gMinus z})
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const hgPlus_cont).inter (isClosed_le continuous_const hgMinus_cont))
  have hU_sub_K : U ⊆ K := by
    intro z hz
    simp only [U, K, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hcl_sub_K : closure U ⊆ K := closure_minimal hU_sub_K hK_closed
  have hz0_U : z0 ∈ U := ⟨hz0_lt_R, hε_lt_gPlus, hε_lt_gMinus⟩
  let F : ℂ → ℂ := fun z => jouk (z ^ 2 + Complex.I * l * z) / jouk (z ^ 2 - Complex.I * l * z)
  have hnot_slit_plus : ∀ z ∈ K, ¬ inSlit (z ^ 2 + Complex.I * l * z) := by
    intro z hz hslit
    have h0 : gPlus z = 0 := G_eq_zero_of_inSlit hslit
    have hge : ε ≤ gPlus z := hz.2.1
    linarith
  have hnot_slit_minus : ∀ z ∈ K, ¬ inSlit (z ^ 2 - Complex.I * l * z) := by
    intro z hz hslit
    have h0 : gMinus z = 0 := G_eq_zero_of_inSlit hslit
    have hge : ε ≤ gMinus z := hz.2.2
    linarith
  have hF_diff : DiffContOnCl ℂ F U := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hzK : z ∈ K := hcl_sub_K hz
    have hp1 : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 + Complex.I * l * w) z := by
      exact (differentiableAt_id.pow 2).add (differentiableAt_id.const_mul (Complex.I * l))
    have hp2 : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 - Complex.I * l * w) z := by
      exact (differentiableAt_id.pow 2).sub (differentiableAt_id.const_mul (Complex.I * l))
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => jouk (w ^ 2 + Complex.I * l * w)) z :=
      DifferentiableAt.comp (g := jouk) z (jouk_differentiableAt (hnot_slit_plus z hzK)) hp1
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => jouk (w ^ 2 - Complex.I * l * w)) z :=
      DifferentiableAt.comp (g := jouk) z (jouk_differentiableAt (hnot_slit_minus z hzK)) hp2
    exact (hd1.div hd2 (jouk_ne_zero (hnot_slit_minus z hzK))).differentiableWithinAt
  have hF_norm : ∀ z ∈ K, ‖F z‖ = Real.exp (objective l z) := by
    intro z hzK
    have hp := hnot_slit_plus z hzK
    have hm := hnot_slit_minus z hzK
    have h1 : 0 < ‖jouk (z ^ 2 + Complex.I * l * z)‖ :=
      lt_trans zero_lt_one (one_lt_norm_jouk hp)
    have h2 : 0 < ‖jouk (z ^ 2 - Complex.I * l * z)‖ :=
      lt_trans zero_lt_one (one_lt_norm_jouk hm)
    change ‖jouk (z ^ 2 + Complex.I * l * z) / jouk (z ^ 2 - Complex.I * l * z)‖ =
      Real.exp (G (z ^ 2 + Complex.I * l * z) - G (z ^ 2 - Complex.I * l * z))
    rw [norm_div, Real.exp_sub, G_eq_log_norm_jouk hp, G_eq_log_norm_jouk hm,
      Real.exp_log h1, Real.exp_log h2]
  have h_frontier : ∀ z ∈ frontier U, ‖F z‖ ≤ Real.exp (M + δ / 2) := by
    intro z hz
    have hz_cl : z ∈ closure U := hz.1
    have hz_not_U : z ∉ U := by
      intro hmem
      exact hz.2 (hU_open.interior_eq.symm ▸ hmem)
    have hzK : z ∈ K := hcl_sub_K hz_cl
    rw [hF_norm z hzK]
    apply Real.exp_le_exp.mpr
    by_cases h1 : R ≤ ‖z‖
    · exact ((outside l hl z (hR_out.trans h1)).trans h_pole_le).trans (by linarith)
    · push Not at h1
      by_cases h2 : gPlus z ≤ ε
      · have : objective l z = gPlus z - gMinus z := rfl
        linarith [G_nonneg (z ^ 2 - Complex.I * l * z)]
      · push Not at h2
        have h3 : gMinus z ≤ ε := by
          by_contra hgt3
          push Not at hgt3
          exact hz_not_U ⟨h1, h2, hgt3⟩
        by_contra hge
        push Not at hge
        have hzS : z ∈ S := by
          refine ⟨?_, hge.le⟩
          simp only [Metric.mem_closedBall, dist_zero_right]
          exact hzK.1
        have hη_le : η ≤ gMinus z := hzm_min hzS
        linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hF_diff h_frontier
    (subset_closure hz0_U)
  rw [hF_norm z0 (hU_sub_K hz0_U)] at hmax
  have hle := Real.exp_le_exp.mp hmax
  linarith [hδ_def]

private theorem answer_mem_range (l : ℝ) : answer l ∈ Set.range (objective l) := by
  unfold answer
  rcases le_total (|l| + Real.sqrt (1 + l ^ 2 / 2)) (1 + l ^ 2) with h | h
  · rw [max_eq_left h]
    exact ⟨Complex.I * l, at_pole l⟩
  · rw [max_eq_right h]
    have hsqrt_le : Real.sqrt (1 + l ^ 2 / 2) ≤ 1 + l ^ 2 / 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_nonneg (l ^ 2)]⟩
    have hl_le : l ^ 2 ≤ 16 := by
      have h1 : 3 * |l| ^ 2 ≤ 4 * |l| := by
        rw [sq_abs]; linarith
      have h2 : |l| ≤ 4 := by nlinarith [abs_nonneg l]
      rw [← sq_abs l]
      nlinarith [abs_nonneg l]
    set s := Real.sqrt (16 - l ^ 2)
    have hs_sq : s ^ 2 = 16 - l ^ 2 := Real.sq_sqrt (by linarith)
    let z : ℂ := ((s / 2 : ℝ) : ℂ) + ((l / 2 : ℝ) : ℂ) * Complex.I
    refine ⟨z, ?_⟩
    have hzm : z ^ 2 - Complex.I * l * z = 4 := by
      apply Complex.ext
      · simp only [z, sq, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          show (4 : ℂ).re = 4 by norm_num]
        nlinarith
      · simp only [z, sq, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          show (4 : ℂ).im = 0 by norm_num]
        ring
    have hzp_re : (z ^ 2 + Complex.I * l * z).re = 4 - l ^ 2 := by
      simp only [z, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    have hzp_im : (z ^ 2 + Complex.I * l * z).im = l * s := by
      simp only [z, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hnorm1 : ‖z ^ 2 + Complex.I * l * z‖ = 4 * Real.sqrt (1 + l ^ 2 / 2) := by
      have hsq : ‖z ^ 2 + Complex.I * l * z‖ ^ 2 = (4 * Real.sqrt (1 + l ^ 2 / 2)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hzp_re, hzp_im, mul_pow,
          Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [norm_nonneg (z ^ 2 + Complex.I * l * z), Real.sqrt_nonneg (1 + l ^ 2 / 2)]
    have hnorm2 : ‖z ^ 2 + Complex.I * l * z - 4‖ = 4 * |l| := by
      have hsq : ‖z ^ 2 + Complex.I * l * z - 4‖ ^ 2 = (4 * |l|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, show (4 : ℂ).re = 4 by norm_num,
          show (4 : ℂ).im = 0 by norm_num, sub_zero, hzp_re, hzp_im]
        rw [mul_pow, sq_abs]
        nlinarith
      nlinarith [norm_nonneg (z ^ 2 + Complex.I * l * z - 4), abs_nonneg l]
    have hr4 : radius 4 = 1 := by norm_num [radius]
    unfold objective
    rw [hzm, hr4, Real.arcosh_zero, sub_zero]
    congr 1
    unfold radius
    rw [hnorm1, hnorm2]
    ring

theorem formula (l : ℝ) : IsGreatest (Set.range (objective l)) (answer l) := by
  refine ⟨answer_mem_range l, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact objective_le_answer l z

end OMA.P_mo_407264_c3

theorem OMA.solution : type_of% @OMA.S_mo_407264_c3.main :=
  OMA.P_mo_407264_c3.formula
