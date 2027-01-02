import OMAStatements.S_mo_312770_c3

/-!
Proof of the asymptotic behavior and decay constant c(m) for mo-312770-c3.

This proof reuses the forward-difference weight sum identity weight_total from
mo-312770-c2 and adapts the Mellin-transform zeta integral evaluation
zetaInt_eq_re_riemannZeta from mo-312770.

Outline of the proof for integers m >= 1 and k >= 2:
1. Existence, uniqueness, and bounds for the saddle point (x_m, y_m) with
   x_m > 2, pi / 4 < y_m < pi / 2, and exp x_m < 2 * pi * m + exp 1.
2. Exact reduction of remainder m k N via N-fold integration by parts against
   kernelP m N t = exp (-m * t) * (1 - exp (-m * t))^N, splitting
   t^(k-1) / (exp t - 1) into the two simple poles at 2 * pi * i and -2 * pi * i
   plus a remainder hHol k holomorphic on |im z| < 4 * pi.
3. Cauchy derivative estimates on spheres of radius (7 / 2) * pi show the hHol k
   contribution is O(((7 / 2) * pi * m)^(-N)) = o(N^(-1/2) * exp (-N * x_m)).
4. Cauchy's theorem on a rectangle shifts the pole integral J m N to three
   segments passing horizontally through z_m = x_m - i * y_m; concavity bounds
   the vertical segment, elementary bounds control the tails, and dominated
   convergence evaluates the local Gaussian integral.
5. Combining the conjugate poles gives the full oscillatory leading asymptotic,
   from which limsup |remainder m k N|^(1 / N) = (exp x_m)^(-1) follows.
-/

open Filter Topology MeasureTheory Finset Complex
open OMA.S_mo_312770_c3

namespace OMA.P_mo_312770_c3

noncomputable section

-- =========================================================================
-- Section 1: Saddle point existence, uniqueness, and bounds
-- =========================================================================

def saddleG (m : ℕ) (y : ℝ) : ℝ :=
  (2 * Real.pi * m + y) * Real.cos y / Real.sin y - 1 -
    Real.log ((2 * Real.pi * m + y) / Real.sin y)

lemma saddleG_hasDerivAt {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : 0 < y) (hy1 : y < Real.pi / 2) :
    HasDerivAt (saddleG m)
      ((Real.sin (2 * y) - (2 * Real.pi * m + y)) / (Real.sin y) ^ 2 -
        1 / (2 * Real.pi * m + y)) y := by
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin y ≠ 0 := hsin.ne'
  have hA : 0 < 2 * Real.pi * m + y := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hA_ne : 2 * Real.pi * m + y ≠ 0 := hA.ne'
  have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * m + t) * Real.cos t / Real.sin t)
      (((1 * Real.cos y + (2 * Real.pi * m + y) * (-Real.sin y)) * Real.sin y -
        (2 * Real.pi * m + y) * Real.cos y * Real.cos y) / (Real.sin y) ^ 2) y := by
    have ha : HasDerivAt (fun t : ℝ => 2 * Real.pi * m + t) 1 y :=
      (hasDerivAt_id y).const_add (2 * Real.pi * (m : ℝ))
    exact (ha.mul (Real.hasDerivAt_cos y)).div (Real.hasDerivAt_sin y) hsin_ne
  have h2 : HasDerivAt (fun t : ℝ => Real.log ((2 * Real.pi * m + t) / Real.sin t))
      (((1 * Real.sin y - (2 * Real.pi * m + y) * Real.cos y) / (Real.sin y) ^ 2) /
        ((2 * Real.pi * m + y) / Real.sin y)) y := by
    have ha : HasDerivAt (fun t : ℝ => 2 * Real.pi * m + t) 1 y :=
      (hasDerivAt_id y).const_add (2 * Real.pi * (m : ℝ))
    have hq := ha.div (Real.hasDerivAt_sin y) hsin_ne
    have hpos : (2 * Real.pi * m + y) / Real.sin y ≠ 0 := div_ne_zero hA_ne hsin_ne
    simpa [div_eq_mul_inv] using hq.log hpos
  have h3 : HasDerivAt (saddleG m)
      ((((1 * Real.cos y + (2 * Real.pi * m + y) * (-Real.sin y)) * Real.sin y -
        (2 * Real.pi * m + y) * Real.cos y * Real.cos y) / (Real.sin y) ^ 2) -
        (((1 * Real.sin y - (2 * Real.pi * m + y) * Real.cos y) / (Real.sin y) ^ 2) /
          ((2 * Real.pi * m + y) / Real.sin y))) y :=
    (h1.sub_const 1).sub h2
  convert h3 using 1
  have hsc : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have hs2 : Real.sin (2 * y) = 2 * Real.sin y * Real.cos y := Real.sin_two_mul y
  field_simp [hsin_ne, hA_ne]
  rw [hs2, show Real.cos y ^ 2 = 1 - Real.sin y ^ 2 by linarith [hsc]]
  ring

lemma saddleG_strictAntiOn {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (saddleG m) (Set.Ioo 0 (Real.pi / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
  · intro y hy
    exact (saddleG_hasDerivAt hm hy.1 hy.2).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioo] at hy
    rw [(saddleG_hasDerivAt hm hy.1 hy.2).deriv]
    have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, Real.pi_pos])
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hA : 2 < 2 * Real.pi * m + y := by nlinarith [hy.1, Real.pi_gt_three]
    have hs1 : Real.sin (2 * y) ≤ 1 := Real.sin_le_one (2 * y)
    have ht1 : (Real.sin (2 * y) - (2 * Real.pi * m + y)) / (Real.sin y) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hsin)
    have ht2 : 0 < 1 / (2 * Real.pi * m + y) := by positivity
    linarith

lemma saddleG_pi_div_four_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < saddleG m (Real.pi / 4) := by
  unfold saddleG
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, mul_div_cancel_right₀ _ (by positivity)]
  set u : ℝ := 2 * Real.pi * m + Real.pi / 4
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 6 < u := by
    change 6 < 2 * Real.pi * m + Real.pi / 4
    nlinarith [Real.pi_gt_three]
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hdiv : u / (Real.sqrt 2 / 2) = Real.sqrt 2 * u := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2]
    linarith
  rw [hdiv]
  have hlog : Real.log (Real.sqrt 2 * u) < u - 1 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hexp : Real.exp (u - 1) ≥ 1 + (u - 1) + (u - 1) ^ 2 / 2 := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ u - 1 by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    nlinarith
  linarith

lemma saddleG_pi_div_two_neg {m : ℕ} (hm : 1 ≤ m) :
    saddleG m (Real.pi / 2) < 0 := by
  unfold saddleG
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, zero_sub, div_one]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 < 2 * Real.pi * m + Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hlog : 0 < Real.log (2 * Real.pi * m + Real.pi / 2) := Real.log_pos h1
  linarith

lemma isSaddle_iff_saddleG {m : ℕ} (hm : 1 ≤ m) (p : ℝ × ℝ) :
    IsSaddle m p ↔
      0 < p.2 ∧ p.2 < Real.pi / 2 ∧
      p.1 = Real.log ((2 * Real.pi * m + p.2) / Real.sin p.2) ∧
      saddleG m p.2 = 0 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · rintro ⟨hx, hy0, hy1, hcos, hsin⟩
    have hspos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
    have hexp : Real.exp p.1 = (2 * Real.pi * m + p.2) / Real.sin p.2 := by
      rw [eq_div_iff hspos.ne']; exact hsin
    have hx_eq : p.1 = Real.log ((2 * Real.pi * m + p.2) / Real.sin p.2) := by
      rw [← hexp, Real.log_exp]
    refine ⟨hy0, hy1, hx_eq, ?_⟩
    unfold saddleG
    rw [← hx_eq]
    have : (2 * Real.pi * m + p.2) * Real.cos p.2 / Real.sin p.2 = 1 + p.1 := by
      rw [← hsin, mul_right_comm, mul_div_cancel_right₀ _ hspos.ne', hcos]
    linarith
  · rintro ⟨hy0, hy1, hx_eq, hG⟩
    have hspos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
    have hApos : 0 < 2 * Real.pi * m + p.2 := by nlinarith [Real.pi_pos]
    have hq_gt : 1 < (2 * Real.pi * m + p.2) / Real.sin p.2 := by
      rw [one_lt_div hspos]
      have : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
      nlinarith [Real.pi_gt_three]
    have hx : 0 < p.1 := by rw [hx_eq]; exact Real.log_pos hq_gt
    have hexp : Real.exp p.1 = (2 * Real.pi * m + p.2) / Real.sin p.2 := by
      rw [hx_eq, Real.exp_log (by positivity)]
    have hsin : Real.exp p.1 * Real.sin p.2 = 2 * Real.pi * m + p.2 := by
      rw [hexp, div_mul_cancel₀ _ hspos.ne']
    have hcos : Real.exp p.1 * Real.cos p.2 = 1 + p.1 := by
      unfold saddleG at hG
      rw [← hx_eq] at hG
      rw [hexp, div_mul_eq_mul_div]
      linarith
    exact ⟨hx, hy0, hy1, hcos, hsin⟩

lemma saddle_exists_unique {m : ℕ} (hm : 1 ≤ m) : ∃! p : ℝ × ℝ, IsSaddle m p := by
  have hcont : ContinuousOn (saddleG m) (Set.Icc (Real.pi / 4) (Real.pi / 2)) := by
    intro y hy
    have hsin : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1, Real.pi_pos]) (by linarith [hy.2, Real.pi_pos])
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hA : 0 < 2 * Real.pi * m + y := by nlinarith [hy.1, Real.pi_pos]
    have hc1 : ContinuousAt (fun t => (2 * Real.pi * m + t) * Real.cos t / Real.sin t) y :=
      (((continuousAt_const.add continuousAt_id).mul Real.continuous_cos.continuousAt).div
        Real.continuous_sin.continuousAt hsin.ne')
    have hc2 : ContinuousAt (fun t => Real.log ((2 * Real.pi * m + t) / Real.sin t)) y :=
      (((continuousAt_const.add continuousAt_id).div
        Real.continuous_sin.continuousAt hsin.ne').log (div_ne_zero hA.ne' hsin.ne'))
    exact ((hc1.sub continuousAt_const).sub hc2).continuousWithinAt
  have hzero : (0 : ℝ) ∈ Set.Icc (saddleG m (Real.pi / 2)) (saddleG m (Real.pi / 4)) :=
    ⟨(saddleG_pi_div_two_neg hm).le, (saddleG_pi_div_four_pos hm).le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont hzero
  have hy_gt : Real.pi / 4 < y := by
    rcases eq_or_lt_of_le hy_mem.1 with rfl | hlt
    · linarith [saddleG_pi_div_four_pos hm]
    · exact hlt
  have hy_lt : y < Real.pi / 2 := by
    rcases eq_or_lt_of_le hy_mem.2 with rfl | hlt
    · linarith [saddleG_pi_div_two_neg hm]
    · exact hlt
  set x : ℝ := Real.log ((2 * Real.pi * m + y) / Real.sin y)
  refine ⟨(x, y), (isSaddle_iff_saddleG hm (x, y)).mpr
    ⟨by linarith [Real.pi_pos], hy_lt, rfl, hy_eq⟩, ?_⟩
  intro q hq
  rw [isSaddle_iff_saddleG hm] at hq
  have hq2 : q.2 = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (saddleG_strictAntiOn hm) ⟨hq.1, hq.2.1⟩ ⟨by linarith [Real.pi_pos], hy_lt⟩ hlt
      linarith [hq.2.2.2, hy_eq]
    · have := (saddleG_strictAntiOn hm) ⟨by linarith [Real.pi_pos], hy_lt⟩ ⟨hq.1, hq.2.1⟩ hgt
      linarith [hq.2.2.2, hy_eq]
  ext
  · rw [hq.2.2.1, hq2]
  · exact hq2

lemma saddle_y_gt_pi_div_four {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Real.pi / 4 < p.2 := by
  have h := (isSaddle_iff_saddleG hm p).mp hp
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hEq | hlt
  · rw [hEq] at h
    linarith [saddleG_pi_div_four_pos hm]
  · have := (saddleG_strictAntiOn hm) ⟨h.1, h.2.1⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
    linarith [saddleG_pi_div_four_pos hm, h.2.2.2]

lemma saddle_exp_sq {m : ℕ} {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Real.exp (2 * p.1) = (1 + p.1) ^ 2 + (2 * Real.pi * m + p.2) ^ 2 := by
  rcases hp with ⟨_, _, _, hcos, hsin⟩
  calc Real.exp (2 * p.1) = (Real.exp p.1) ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by
        rw [Real.cos_sq_add_sin_sq, mul_one, sq, ← Real.exp_add, ← two_mul]
    _ = (Real.exp p.1 * Real.cos p.2) ^ 2 + (Real.exp p.1 * Real.sin p.2) ^ 2 := by ring
    _ = (1 + p.1) ^ 2 + (2 * Real.pi * m + p.2) ^ 2 := by rw [hcos, hsin]

lemma saddle_x_gt_two {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    2 < p.1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy4 : Real.pi / 4 < p.2 := saddle_y_gt_pi_div_four hm hp
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hexp_ge : 2 * Real.pi * m + p.2 ≤ Real.exp p.1 := by
    have h1 : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
    have h2 : 0 < Real.exp p.1 := Real.exp_pos p.1
    nlinarith [hp.2.2.2.2]
  have hx1 : (3 / 2 : ℝ) < p.1 := by
    rw [← Real.exp_lt_exp]
    have he32 : Real.exp (3 / 2 : ℝ) < 5 := by
      have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      have he2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
      have he3 : Real.exp 1 ^ 3 < 25 := by nlinarith
      have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    nlinarith
  have hsq := saddle_exp_sq hp
  have h4 : Real.exp (4 : ℝ) < Real.exp (2 * p.1) := by
    have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have he4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have he4_lt : Real.exp (4 : ℝ) < 55 := by
      rw [he4]
      have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have h2 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith
      nlinarith
    have hA : (7 : ℝ) < 2 * Real.pi * m + p.2 := by nlinarith
    nlinarith
  have h2lt : (4 : ℝ) < 2 * p.1 := Real.exp_lt_exp.mp h4
  linarith

lemma saddle_exp_lt {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Real.exp p.1 < 2 * Real.pi * m + Real.exp 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy4 : Real.pi / 4 < p.2 := saddle_y_gt_pi_div_four hm hp
  have hy2 : p.2 < Real.pi / 2 := hp.2.2.1
  have hsin_gt : Real.sqrt 2 / 2 < Real.sin p.2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hy2.le hy4
  have hsin_gt7 : (7 / 10 : ℝ) < Real.sin p.2 := by
    have : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hexp_lt12 : Real.exp p.1 < 12 * (m : ℝ) := by
    have hA : 2 * Real.pi * m + p.2 < 2 * 3.15 * m + 3.15 / 2 := by
      have := Real.pi_lt_d2
      nlinarith
    have h1 : Real.exp p.1 * (7 / 10) < Real.exp p.1 * Real.sin p.2 :=
      mul_lt_mul_of_pos_left hsin_gt7 (Real.exp_pos p.1)
    rw [hp.2.2.2.2] at h1
    nlinarith
  have hx_bound : 1 + p.1 < 3.6 * Real.sqrt (m : ℝ) := by
    set s : ℝ := Real.sqrt (m : ℝ)
    have hs1 : 1 ≤ s := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hms : s ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    rw [← Real.exp_lt_exp]
    have h1 : Real.exp (1 + p.1) = Real.exp 1 * Real.exp p.1 := Real.exp_add 1 p.1
    rw [h1]
    have he1_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have he1_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he36_gt : (36 : ℝ) < Real.exp (3.6 : ℝ) := by
      have hsplit : Real.exp (3.6 : ℝ) = Real.exp 1 ^ 3 * Real.exp (0.6 : ℝ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      have h3 : (20.07 : ℝ) < Real.exp 1 ^ 3 := by
        have h2 : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
        nlinarith
      have h06 : (1.81 : ℝ) ≤ Real.exp (0.6 : ℝ) := by
        have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.6 by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      nlinarith
    have htail : 1 + 3.6 * (s - 1) + (3.6 * (s - 1)) ^ 2 / 2 ≤ Real.exp (3.6 * (s - 1)) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ 3.6 * (s - 1) by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have he36s : Real.exp (3.6 * s) = Real.exp (3.6 : ℝ) * Real.exp (3.6 * (s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoly : 33 * s ^ 2 < 36 * (1 + 3.6 * (s - 1) + (3.6 * (s - 1)) ^ 2 / 2) := by
      have hu : 0 ≤ s - 1 := by linarith
      nlinarith [sq_nonneg (s - 1)]
    have hmul : 36 * (1 + 3.6 * (s - 1) + (3.6 * (s - 1)) ^ 2 / 2) ≤ Real.exp (3.6 * s) := by
      rw [he36s]
      have hpos : 0 < 1 + 3.6 * (s - 1) + (3.6 * (s - 1)) ^ 2 / 2 := by nlinarith
      nlinarith
    nlinarith [Real.exp_pos 1]
  have hsq := saddle_exp_sq hp
  have hsq_lt : (1 + p.1) ^ 2 < 13 * (m : ℝ) := by
    have hpos : 0 < 1 + p.1 := by linarith [hp.1]
    have h := mul_lt_mul'' hx_bound hx_bound hpos.le hpos.le
    rw [show 3.6 * Real.sqrt (m : ℝ) * (3.6 * Real.sqrt (m : ℝ)) = 12.96 * Real.sqrt (m : ℝ) ^ 2 by ring,
      Real.sq_sqrt (by positivity)] at h
    nlinarith
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he1_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hrhs : (1 + p.1) ^ 2 + (2 * Real.pi * m + p.2) ^ 2 < (2 * Real.pi * m + Real.exp 1) ^ 2 := by
    have hA : (2 * Real.pi * m + p.2) ^ 2 < (2 * Real.pi * m + Real.pi / 2) ^ 2 := by
      have hpos : 0 < 2 * Real.pi * m + p.2 := by nlinarith
      nlinarith
    have hdiff : 13 * (m : ℝ) < (2 * Real.pi * m + Real.exp 1) ^ 2 - (2 * Real.pi * m + Real.pi / 2) ^ 2 := by
      have hfac : (2 * Real.pi * m + Real.exp 1) ^ 2 - (2 * Real.pi * m + Real.pi / 2) ^ 2 =
          (Real.exp 1 - Real.pi / 2) * (4 * Real.pi * m + Real.exp 1 + Real.pi / 2) := by ring
      rw [hfac]
      have h1 : (1.14 : ℝ) < Real.exp 1 - Real.pi / 2 := by linarith
      have h2 : 12.56 * (m : ℝ) < 4 * Real.pi * m + Real.exp 1 + Real.pi / 2 := by nlinarith
      nlinarith
    linarith
  rw [← hsq] at hrhs
  have hexp_sq : Real.exp (2 * p.1) = (Real.exp p.1) ^ 2 := by
    rw [sq, ← Real.exp_add, ← two_mul]
  rw [hexp_sq] at hrhs
  have hpos1 : 0 < Real.exp p.1 := Real.exp_pos p.1
  have hpos2 : 0 < 2 * Real.pi * m + Real.exp 1 := by positivity
  nlinarith

lemma saddle_exp_lt_seven_half_pi {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Real.exp p.1 < (7 / 2 : ℝ) * Real.pi * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := saddle_exp_lt hm hp
  have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  nlinarith

lemma saddle_cexp {m : ℕ} {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Complex.exp ((p.1 : ℂ) - (p.2 : ℂ) * I) =
      ((1 + p.1 : ℝ) : ℂ) - ((2 * Real.pi * m + p.2 : ℝ) : ℂ) * I := by
  rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp]
  rw [show -((p.2 : ℂ) * I) = ((-p.2 : ℝ) : ℂ) * I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, Real.cos_neg]
    exact hp.2.2.2.1
  · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero, Real.sin_neg,
      mul_neg]
    linarith [hp.2.2.2.2]

lemma saddle_denom_ne_zero {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) (t : ℝ) :
    Complex.exp ((p.1 : ℂ) - (p.2 : ℂ) * I) - 1 + (t : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [saddle_cexp hp] at him
  simp at him
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [Real.pi_pos, hp.2.1]

-- =========================================================================
-- Section 2: zetaInt, remainder, kernel derivatives, and IBP
-- =========================================================================

def w (N j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (N - j) * N.choose j * ((j : ℝ) + 1) ^ N / N.factorial

lemma weight_total (N : ℕ) : ∑ j ∈ range (N + 1), w N j = 1 := by
  unfold w
  rw [← Finset.sum_div, div_eq_iff (by positivity : (N.factorial : ℝ) ≠ 0), one_mul]
  have h := congrFun (fwdDiff_iter_eq_factorial (R := ℝ) (n := N)) 1
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul, add_comm] using h

lemma zetaInt_eq_re_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    zetaInt k = (riemannZeta (k : ℂ)).re := by
  have hk_re : (1 : ℝ) < (k : ℂ).re := by simp; omega
  have hs0 : (0 : ℝ) < (k : ℂ).re := by linarith
  have hgeom : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun i : ℕ => (1 : ℂ) * ((Real.exp (-((i : ℝ) + 1) * t) : ℝ) : ℂ))
        ((1 / (Real.exp t - 1) : ℝ) : ℂ) := by
    intro t ht
    simp only [one_mul]
    rw [Complex.hasSum_ofReal]
    have ht' : (0 : ℝ) < t := ht
    have h1 : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (Real.exp (-t))
    have hf : (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) =
        fun i : ℕ => Real.exp (-t) * Real.exp (-t) ^ i := by
      funext i
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hv : 1 / (Real.exp t - 1) = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
      rw [Real.exp_neg, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hpos, one_div]
    rw [hf, hv]
    exact hg
  have hsum : Summable fun i : ℕ => ‖(1 : ℂ)‖ / ((i : ℝ) + 1) ^ (k : ℂ).re := by
    simp only [norm_one, Complex.natCast_re]
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hk1)
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hm := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ)) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) (s := (k : ℂ))
    (fun i => Or.inr (by positivity)) hs0 hgeom hsum
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hk_re
  have hm2 : mellin (fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) (k : ℂ) =
      Complex.Gamma (k : ℂ) * riemannZeta (k : ℂ) := by
    rw [← hm.tsum_eq, hz, ← tsum_mul_left]
    congr 1; ext i
    push_cast; ring
  have hgam : Complex.Gamma (k : ℂ) = ((k - 1).factorial : ℂ) := by
    have hk1 : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this.symm
    rw [hk1, Complex.Gamma_nat_eq_factorial]
  have hint_c : (((∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1)) : ℝ) : ℂ) =
      mellin (fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) (k : ℂ) := by
    rw [← integral_complex_ofReal (f := fun t : ℝ => t ^ (k - 1) / (Real.exp t - 1)), mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hpow : ((t : ℂ) ^ ((k : ℂ) - 1)) = ((t ^ (k - 1) : ℝ) : ℂ) := by
      have hk1 : (k : ℂ) - 1 = ((k - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hk1, Complex.cpow_natCast, Complex.ofReal_pow]
    rw [smul_eq_mul, hpow]
    push_cast; ring
  have heq : ((zetaInt k : ℝ) : ℂ) = riemannZeta (k : ℂ) := by
    unfold zetaInt
    push_cast
    rw [hint_c, hm2, hgam]
    have hne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne]
  exact congrArg Complex.re heq

lemma integrable_zeta_kernel {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun t : ℝ => t ^ (k - 1) / (Real.exp t - 1)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (k - 1) / (Real.exp t - 1)) (Set.Ioc 0 1) := by
    refine IntegrableOn.mono_set (t := Set.Icc 0 1) ?_ Set.Ioc_subset_Icc_self
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t ^ (k - 1) / (Real.exp t - 1)‖ ≤ 1 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [show k - 1 ≠ 0 by omega]
      · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hexp : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
        have hden : 0 < Real.exp t - 1 := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [div_le_one hden]
        have hpow : t ^ (k - 1) ≤ t := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - 1 by omega)
          rw [hd, pow_add, pow_one]
          have : t ^ d ≤ 1 := pow_le_one₀ hpos.le ht.2
          nlinarith
        linarith
    refine MeasureTheory.Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) ?_ ?_
    · exact ((measurable_id.pow_const _).div (Real.measurable_exp.sub measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hbd t ht
  have h2 : IntegrableOn (fun t : ℝ => t ^ (k - 1) / (Real.exp t - 1)) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * (t ^ (k - 1) * Real.exp (-t))) (Set.Ioi 1) := by
      have hg : IntegrableOn (fun t : ℝ => t ^ ((k : ℝ) - 1) * Real.exp (-((1 : ℝ) * t))) (Set.Ioi 0) := by
        by_contra hn
        have heval := Real.integral_rpow_mul_exp_neg_mul_Ioi
          (show (0 : ℝ) < k by positivity) (show (0 : ℝ) < 1 by norm_num)
        rw [integral_undef hn] at heval
        have hpos : 0 < (1 / (1 : ℝ)) ^ (k : ℝ) * Real.Gamma k := by
          have := Real.Gamma_pos_of_pos (show (0 : ℝ) < k by positivity)
          positivity
        linarith
      have hg' : IntegrableOn (fun t : ℝ => t ^ (k - 1) * Real.exp (-t)) (Set.Ioi 1) := by
        refine (hg.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).congr_fun ?_ measurableSet_Ioi
        intro t _
        have hk1 : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        dsimp only
        rw [hk1, Real.rpow_natCast, one_mul]
      exact hg'.const_mul 2
    refine hdom.mono' ?_ ?_
    · exact ((measurable_id.pow_const _).div (Real.measurable_exp.sub measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have hexp1 : 2 < Real.exp t := by
        have := Real.exp_one_gt_d9
        have hle : Real.exp 1 ≤ Real.exp t := Real.exp_le_exp.mpr ht1.le
        linarith
      have hpos : 0 < Real.exp t - 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hpos]
      have : 2 * (t ^ (k - 1) * Real.exp (-t)) * (Real.exp t - 1) =
          t ^ (k - 1) * (2 * (1 - Real.exp (-t))) := by
        rw [mul_sub, mul_one, mul_assoc (2 : ℝ), mul_assoc (t ^ (k - 1)),
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        ring
      have he_neg : Real.exp (-t) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos t) (by norm_num)]
        linarith
      have hfac : 1 ≤ 2 * (1 - Real.exp (-t)) := by linarith
      have htpow : 0 ≤ t ^ (k - 1) := by positivity
      nlinarith
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hunion]
  exact h1.union h2

lemma remainder_eq_sum_integral {m k N : ℕ} (hk : 2 ≤ k) :
    remainder m k N =
      (1 / ((k - 1).factorial : ℝ)) *
        ∫ t in Set.Ioi (0 : ℝ), (t ^ (k - 1) / (Real.exp t - 1)) *
          ∑ j ∈ range (N + 1), w N j * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) := by
  have hint := integrable_zeta_kernel hk
  have hint_exp : ∀ j : ℕ, IntegrableOn
      (fun t : ℝ => (t ^ (k - 1) / (Real.exp t - 1)) * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)))
      (Set.Ioi 0) := by
    intro j
    refine hint.mono' ?_ ?_
    · exact (((measurable_id.pow_const _).div (Real.measurable_exp.sub measurable_const)).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < t := ht
      have hden : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      have hle : Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ((m * (j + 1) : ℕ) : ℝ) * t := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hle
  have hsub : ∀ j : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
        (1 - Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)))) =
      (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1)) -
      (∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
        Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))) := by
    intro j
    rw [← integral_sub hint (hint_exp j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  unfold remainder zetaInt expression
  have hexpr : (1 / ((k - 1).factorial * (N.factorial : ℝ))) *
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ (N - j) * N.choose j * ((j : ℝ) + 1) ^ N *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
          (1 - Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))) =
      (1 / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ range (N + 1), w N j *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
            (1 - Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold w
    have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : (N.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac1, hfac2]
  rw [hexpr]
  simp_rw [hsub, mul_sub, sum_sub_distrib, ← Finset.sum_mul, weight_total, one_mul]
  rw [← mul_sub, sub_sub_cancel]
  congr 1
  calc ∑ j ∈ range (N + 1), w N j *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
            Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))
      = ∑ j ∈ range (N + 1), ∫ t in Set.Ioi (0 : ℝ), w N j *
          (t ^ (k - 1) / (Real.exp t - 1) * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))) := by
        refine sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    _ = ∫ t in Set.Ioi (0 : ℝ), ∑ j ∈ range (N + 1), w N j *
          (t ^ (k - 1) / (Real.exp t - 1) * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))) := by
        rw [integral_finsetSum _ (fun j _ => (hint_exp j).const_mul _)]
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j _ => by ring

def kernelP (m N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(m : ℝ) * t) * (1 - Real.exp (-(m : ℝ) * t)) ^ N

lemma iteratedDeriv_exp_neg_mul (c : ℝ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => Real.exp (-(c * s))) t = (-c) ^ r * Real.exp (-(c * t)) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun s : ℝ => Real.exp (-(c * s))) =
        fun s : ℝ => (-c) ^ r * Real.exp (-(c * s)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => (-c) ^ r * Real.exp (-(c * s)))
        ((-c) ^ r * (Real.exp (-(c * t)) * (-c))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) t := by
        have h := (hasDerivAt_id t).const_mul (-c)
        simp only [mul_one, neg_mul] at h
        exact h
      exact (Real.hasDerivAt_exp (-(c * t))).comp t h1 |>.const_mul _
    rw [hd.deriv, pow_succ]
    ring

lemma kernelP_eq_sum (m N : ℕ) (t : ℝ) :
    kernelP m N t =
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * N.choose j * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) := by
  unfold kernelP
  have hbin : (1 - Real.exp (-(m : ℝ) * t)) ^ N =
      ∑ j ∈ range (N + 1), (-Real.exp (-(m : ℝ) * t)) ^ j * (1 : ℝ) ^ (N - j) * N.choose j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [hbin, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hnegpow : (-Real.exp (-(m : ℝ) * t)) ^ j = (-1 : ℝ) ^ j * Real.exp (-(m : ℝ) * t) ^ j := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [one_pow, mul_one, hnegpow, ← Real.exp_nat_mul]
  push_cast
  have hexp : Real.exp (-(m : ℝ) * t) * Real.exp ((j : ℝ) * (-(m : ℝ) * t)) =
      Real.exp (-((m : ℝ) * ((j : ℝ) + 1) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(m : ℝ) * t) * ((-1 : ℝ) ^ j * Real.exp ((j : ℝ) * (-(m : ℝ) * t)) * N.choose j)
      = (-1 : ℝ) ^ j * N.choose j * (Real.exp (-(m : ℝ) * t) * Real.exp ((j : ℝ) * (-(m : ℝ) * t))) := by ring
    _ = _ := by rw [hexp]

lemma iteratedDeriv_kernelP_eq_sum (m N r : ℕ) (t : ℝ) :
    iteratedDeriv r (kernelP m N) t =
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j * N.choose j *
        (-((m * (j + 1) : ℕ) : ℝ)) ^ r * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) := by
  have hfun : kernelP m N =
      fun s => ∑ j ∈ range (N + 1), ((-1 : ℝ) ^ j * N.choose j) *
        Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * s)) := by
    ext s; exact kernelP_eq_sum m N s
  rw [hfun]
  have hsm : ∀ j ∈ range (N + 1), ContDiffAt ℝ r (fun s : ℝ =>
      ((-1 : ℝ) ^ j * N.choose j) * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * s))) t := by
    intro j _
    exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)).contDiffAt
  rw [iteratedDeriv_fun_sum hsm]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_neg_mul]
  ring

lemma iteratedDeriv_N_kernelP {m : ℕ} (hm : 1 ≤ m) (N : ℕ) (t : ℝ) :
    iteratedDeriv N (kernelP m N) t / (N.factorial * (m : ℝ) ^ N) =
      ∑ j ∈ range (N + 1), w N j * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) := by
  rw [iteratedDeriv_kernelP_eq_sum, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ N = (-1 : ℝ) ^ (N - j) := by
    rw [← pow_add]
    have h2 : j + N = (N - j) + 2 * j := by omega
    rw [h2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := by positivity
  unfold w
  have hpow : (-((m * (j + 1) : ℕ) : ℝ)) ^ N = (-1 : ℝ) ^ N * (m : ℝ) ^ N * ((j : ℝ) + 1) ^ N := by
    push_cast
    rw [show -((m : ℝ) * ((j : ℝ) + 1)) = (-1 : ℝ) * (m : ℝ) * ((j : ℝ) + 1) by ring]
    rw [mul_pow, mul_pow]
  rw [hpow]
  have hmul : (-1 : ℝ) ^ j * (N.choose j : ℝ) * ((-1 : ℝ) ^ N * (m : ℝ) ^ N * ((j : ℝ) + 1) ^ N) =
      (-1 : ℝ) ^ (N - j) * (N.choose j : ℝ) * ((j : ℝ) + 1) ^ N * (m : ℝ) ^ N := by
    calc (-1 : ℝ) ^ j * (N.choose j : ℝ) * ((-1 : ℝ) ^ N * (m : ℝ) ^ N * ((j : ℝ) + 1) ^ N)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ N) * (N.choose j : ℝ) * ((j : ℝ) + 1) ^ N * (m : ℝ) ^ N := by ring
      _ = _ := by rw [hsign]
  rw [hmul]
  field_simp [hm_ne, hfac_ne]

lemma iteratedDeriv_kernelP_zero_of_lt (m N r : ℕ) (hr : r < N) :
    iteratedDeriv r (kernelP m N) 0 = 0 := by
  have haux : ∀ (n r : ℕ), r < n →
      iteratedDeriv r (fun s : ℝ => (1 - Real.exp (-(m : ℝ) * s)) ^ n) 0 = 0 := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      rw [show (fun s : ℝ => (1 - Real.exp (-(m : ℝ) * s)) ^ (n + 1)) =
          (fun s : ℝ => (1 - Real.exp (-(m : ℝ) * s)) * (1 - Real.exp (-(m : ℝ) * s)) ^ n) by
            ext s; ring]
      have hf1 : ContDiff ℝ r (fun s : ℝ => 1 - Real.exp (-(m : ℝ) * s)) :=
        contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
      have hf2 : ContDiff ℝ r (fun s : ℝ => (1 - Real.exp (-(m : ℝ) * s)) ^ n) := hf1.pow n
      rw [iteratedDeriv_fun_mul hf1.contDiffAt hf2.contDiffAt]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hlt : r - i < n := by omega
        rw [ih (r - i) hlt, mul_zero]
  unfold kernelP
  have hf1 : ContDiff ℝ r (fun s : ℝ => Real.exp (-(m : ℝ) * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf2 : ContDiff ℝ r (fun s : ℝ => (1 - Real.exp (-(m : ℝ) * s)) ^ N) :=
    (contDiff_const.sub hf1).pow N
  rw [iteratedDeriv_fun_mul hf1.contDiffAt hf2.contDiffAt]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [haux N (r - i) (by omega), mul_zero]

lemma iteratedDeriv_kernelP_bound (m N r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv r (kernelP m N) t| ≤ C * Real.exp (-(m : ℝ) * t) := by
  refine ⟨∑ j ∈ range (N + 1), |(N.choose j : ℝ) * ((m * (j + 1) : ℕ) : ℝ) ^ r|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun t ht => ?_⟩
  rw [iteratedDeriv_kernelP_eq_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hexp_le : Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) ≤ Real.exp (-(m : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have : 0 ≤ (m : ℝ) * (j : ℝ) * t := by positivity
    linarith
  have habs : |(-1 : ℝ) ^ j * (N.choose j : ℝ) * (-((m * (j + 1) : ℕ) : ℝ)) ^ r *
      Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t))| =
      |(N.choose j : ℝ) * ((m * (j + 1) : ℕ) : ℝ) ^ r| *
        Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_neg, abs_of_pos (Real.exp_pos _), abs_mul, abs_pow]
  rw [habs]
  exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)

lemma integrableOn_one_add_pow_mul_exp_neg {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ K * Real.exp (-(m : ℝ) * t)) (Set.Ioi 0) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 : ∀ j : ℕ, IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-(m : ℝ) * t)) (Set.Ioi 0) := by
    intro j
    have hg : IntegrableOn (fun t : ℝ => t ^ (((j + 1 : ℕ) : ℝ) - 1) * Real.exp (-((m : ℝ) * t))) (Set.Ioi 0) := by
      by_contra hn
      have heval := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (show (0 : ℝ) < (j + 1 : ℕ) by positivity) hm_pos
      rw [integral_undef hn] at heval
      have hpos : 0 < (1 / (m : ℝ)) ^ ((j + 1 : ℕ) : ℝ) * Real.Gamma (j + 1 : ℕ) := by
        have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (j + 1 : ℕ) by positivity)
        positivity
      linarith
    refine hg.congr_fun ?_ measurableSet_Ioi
    intro t _
    have hpow : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
    dsimp only
    rw [hpow, Real.rpow_natCast, neg_mul]
  have hbin : (fun t : ℝ => (1 + t) ^ K * Real.exp (-(m : ℝ) * t)) =
      fun t => ∑ j ∈ range (K + 1), (K.choose j : ℝ) * (t ^ j * Real.exp (-(m : ℝ) * t)) := by
    ext t
    rw [add_comm, add_pow, Finset.sum_mul]
    refine sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
  rw [hbin]
  exact integrable_finsetSum _ fun j _ => (h1 j).const_mul _

lemma tendsto_one_add_pow_mul_exp_neg_zero {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    Tendsto (fun t : ℝ => (1 + t) ^ K * Real.exp (-(m : ℝ) * t)) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 : Tendsto (fun u : ℝ => u ^ K / Real.exp u) atTop (𝓝 0) :=
    (Real.isLittleO_pow_exp_atTop (n := K)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun t : ℝ => (m : ℝ) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hm_pos
  have h3 := (h1.comp h2).const_mul ((2 / (m : ℝ)) ^ K)
  rw [mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [show -(m : ℝ) * t = -((m : ℝ) * t) by ring, Real.exp_neg, ← div_eq_mul_inv]
    have h1t : 1 + t ≤ 2 * t := by linarith
    have hpow : (1 + t) ^ K ≤ (2 * t) ^ K := pow_le_pow_left₀ (by linarith) h1t K
    have heq : (2 / (m : ℝ)) ^ K * (((m : ℝ) * t) ^ K / Real.exp ((m : ℝ) * t)) =
        (2 * t) ^ K / Real.exp ((m : ℝ) * t) := by
      rw [div_pow, mul_pow, mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_pow]
    rw [heq]
    exact div_le_div_of_nonneg_right hpow (Real.exp_pos _).le

lemma ibp_iterated {m N : ℕ} (hm : 1 ≤ m) {f : ℝ → ℂ}
    (hf_smooth : ContDiff ℝ N f)
    (hf_poly : ∀ r ≤ N, ∃ C K, 0 ≤ C ∧ ∀ t ≥ 0, ‖iteratedDeriv r f t‖ ≤ C * (1 + t) ^ K) :
    (∫ t in Set.Ioi (0 : ℝ), f t * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) =
      (-1 : ℂ) ^ N * ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv N f t * ((kernelP m N t : ℝ) : ℂ) := by
  have hP_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (kernelP m N) := by
    unfold kernelP
    have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Real.exp (-(m : ℝ) * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact h1.mul ((contDiff_const.sub h1).pow N)
  have hint_prod : ∀ r ≤ N, ∀ q : ℕ,
      IntegrableOn (fun t : ℝ => iteratedDeriv r f t * ((iteratedDeriv q (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro r hr q
    obtain ⟨C1, K, hC1, hbd1⟩ := hf_poly r hr
    obtain ⟨C2, hC2, hbd2⟩ := iteratedDeriv_kernelP_bound m N q
    have hdom := (integrableOn_one_add_pow_mul_exp_neg hm K).const_mul (C1 * C2)
    refine hdom.mono' ?_ ?_
    · have hc1 : Continuous (iteratedDeriv r f) :=
        hf_smooth.continuous_iteratedDeriv r (by exact_mod_cast hr)
      have hc2 : Continuous (iteratedDeriv q (kernelP m N)) :=
        hP_smooth.continuous_iteratedDeriv q le_top
      exact (hc1.mul (Complex.continuous_ofReal.comp hc2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ht0 : (0 : ℝ) < t := ht
      calc ‖iteratedDeriv r f t‖ * |iteratedDeriv q (kernelP m N) t|
          ≤ (C1 * (1 + t) ^ K) * (C2 * Real.exp (-(m : ℝ) * t)) :=
            mul_le_mul (hbd1 t ht0.le) (hbd2 t ht0.le) (abs_nonneg _) (by positivity)
        _ = C1 * C2 * ((1 + t) ^ K * Real.exp (-(m : ℝ) * t)) := by ring
  have hstep : ∀ r < N,
      (∫ t in Set.Ioi (0 : ℝ), iteratedDeriv r f t * ((iteratedDeriv (N - r) (kernelP m N) t : ℝ) : ℂ)) =
        -(∫ t in Set.Ioi (0 : ℝ), iteratedDeriv (r + 1) f t * ((iteratedDeriv (N - (r + 1)) (kernelP m N) t : ℝ) : ℂ)) := by
    intro r hr
    set q := N - (r + 1)
    have hq_succ : N - r = q + 1 := by omega
    rw [hq_succ]
    have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f t) t := by
      intro t _
      rw [iteratedDeriv_succ]
      exact (hf_smooth.differentiable_iteratedDeriv r (by exact_mod_cast hr) t).hasDerivAt
    have hv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ => ((iteratedDeriv q (kernelP m N) s : ℝ) : ℂ))
          ((iteratedDeriv (q + 1) (kernelP m N) t : ℝ) : ℂ) t := by
      intro t _
      rw [iteratedDeriv_succ]
      exact (hP_smooth.differentiable_iteratedDeriv q (by simp) t).hasDerivAt.ofReal_comp
    have hzero : Tendsto (fun t : ℝ => iteratedDeriv r f t * ((iteratedDeriv q (kernelP m N) t : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hc1 : ContinuousAt (iteratedDeriv r f) 0 :=
        (hf_smooth.continuous_iteratedDeriv r (by exact_mod_cast hr.le)).continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => ((iteratedDeriv q (kernelP m N) t : ℝ) : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp (hP_smooth.continuous_iteratedDeriv q le_top)).continuousAt
      have hprod : Tendsto (fun t : ℝ => iteratedDeriv r f t * ((iteratedDeriv q (kernelP m N) t : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (iteratedDeriv r f 0 * ((iteratedDeriv q (kernelP m N) 0 : ℝ) : ℂ))) :=
        (hc1.mul hc2).mono_left nhdsWithin_le_nhds
      rw [iteratedDeriv_kernelP_zero_of_lt m N q (by omega), Complex.ofReal_zero, mul_zero] at hprod
      exact hprod
    have hinfty : Tendsto (fun t : ℝ => iteratedDeriv r f t * ((iteratedDeriv q (kernelP m N) t : ℝ) : ℂ))
        atTop (𝓝 0) := by
      obtain ⟨C1, K, hC1, hbd1⟩ := hf_poly r hr.le
      obtain ⟨C2, hC2, hbd2⟩ := iteratedDeriv_kernelP_bound m N q
      have hlim : Tendsto (fun t : ℝ => C1 * C2 * ((1 + t) ^ K * Real.exp (-(m : ℝ) * t))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_one_add_pow_mul_exp_neg_zero hm K).const_mul (C1 * C2)
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖iteratedDeriv r f t‖ * |iteratedDeriv q (kernelP m N) t|
          ≤ (C1 * (1 + t) ^ K) * (C2 * Real.exp (-(m : ℝ) * t)) :=
            mul_le_mul (hbd1 t ht) (hbd2 t ht) (abs_nonneg _) (by positivity)
        _ = C1 * C2 * ((1 + t) ^ K * Real.exp (-(m : ℝ) * t)) := by ring
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv
      (hint_prod r hr.le (q + 1)) (hint_prod (r + 1) hr q) hzero hinfty
    simpa [sub_zero, zero_sub] using hibp
  have hind : ∀ r ≤ N,
      (∫ t in Set.Ioi (0 : ℝ), f t * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) =
        (-1 : ℂ) ^ r * ∫ t in Set.Ioi (0 : ℝ),
          iteratedDeriv r f t * ((iteratedDeriv (N - r) (kernelP m N) t : ℝ) : ℂ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [ih (by omega), hstep r (by omega), pow_succ]
      ring
  simpa using hind N le_rfl

-- =========================================================================
-- Section 3: Holomorphicity and Cauchy bound for hHol
-- =========================================================================

def poleTerm (a : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  a ^ (k - 1) / (z - a)

def hRaw (k : ℕ) (z : ℂ) : ℂ :=
  z ^ (k - 1) / (Complex.exp z - 1) -
    poleTerm (2 * Real.pi * I) k z -
    poleTerm (-(2 * Real.pi * I)) k z

def strip4Pi : Set ℂ := {z : ℂ | |z.im| < 4 * Real.pi}

lemma isOpen_strip4Pi : IsOpen strip4Pi :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma exp_sub_one_ne_zero_of_mem_strip {z : ℂ} (hz : z ∈ strip4Pi)
    (h0 : z ≠ 0) (hp : z ≠ 2 * Real.pi * I) (hm : z ≠ -(2 * Real.pi * I)) :
    Complex.exp z - 1 ≠ 0 := by
  intro heq
  have h1 : Complex.exp z = 1 := sub_eq_zero.mp heq
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, rfl⟩ := h1
  have him : |(n : ℝ) * (2 * Real.pi)| < 4 * Real.pi := by
    simpa [strip4Pi, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re] using hz
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at him
  have hn_lt : |(n : ℝ)| < 2 := by nlinarith [Real.pi_pos]
  have hn_int : |n| < 2 := by exact_mod_cast hn_lt
  have hn_abs := abs_lt.mp hn_int
  have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hm (by push_cast; ring)
  · exact h0 (by simp)
  · exact hp (by simp)

lemma tendsto_sub_div_exp_sub_one (a : ℂ) :
    Tendsto (fun z : ℂ => (z - a) / (Complex.exp (z - a) - 1)) (𝓝[≠] a) (𝓝 1) := by
  have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (z - a)) 1 a := by
    have h1 : HasDerivAt (fun z : ℂ => z - a) 1 a := (hasDerivAt_id a).sub_const a
    simpa [sub_self] using h1.cexp
  have hslope : Tendsto (fun z : ℂ => (Complex.exp (z - a) - 1) / (z - a)) (𝓝[≠] a) (𝓝 1) := by
    have h2 := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    simp [slope, sub_self, Complex.exp_zero, div_eq_inv_mul]
  have hinv := hslope.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [inv_div]

lemma isLittleO_of_tendsto_mul_zero {f : ℂ → ℂ} {a c : ℂ}
    (h : Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 0)) :
    (fun z => f z - c) =o[𝓝[≠] a] (fun z => (z - a)⁻¹) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto (fun z => (z - a) * c) (𝓝[≠] a) (𝓝 0) := by
      have : Tendsto (fun z => (z - a) * c) (𝓝 a) (𝓝 ((a - a) * c)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    have htot := h.sub hsub
    rw [sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [div_inv_eq_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with z hz hinv
    exact absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hz)

lemma hRaw_mul_tendsto_zero_0 {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun z : ℂ => (z - 0) * hRaw k z) (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => z ^ (k - 1) * ((z - 0) / (Complex.exp (z - 0) - 1))) (𝓝[≠] 0) (𝓝 0) := by
    have hp : Tendsto (fun z : ℂ => z ^ (k - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Tendsto (fun z : ℂ => z ^ (k - 1)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (k - 1))) :=
        (continuous_pow (k - 1)).continuousAt.tendsto
      have hz0 : (0 : ℂ) ^ (k - 1) = 0 := zero_pow (by omega)
      rw [hz0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using hp.mul (tendsto_sub_div_exp_sub_one 0)
  have h2 : Tendsto (fun z : ℂ => (z - 0) * poleTerm (2 * Real.pi * I) k z) (𝓝[≠] 0) (𝓝 0) := by
    have hne : (0 : ℂ) - 2 * Real.pi * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hc : ContinuousAt (fun z : ℂ => (z - 0) * poleTerm (2 * Real.pi * I) k z) 0 :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun z : ℂ => (z - 0) * poleTerm (-(2 * Real.pi * I)) k z) (𝓝[≠] 0) (𝓝 0) := by
    have hne : (0 : ℂ) - -(2 * Real.pi * I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have hc : ContinuousAt (fun z : ℂ => (z - 0) * poleTerm (-(2 * Real.pi * I)) k z) 0 :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have htot := (h1.sub h2).sub h3
  simp only [sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  unfold hRaw
  simp only [sub_zero]
  ring

lemma hRaw_mul_tendsto_zero_pos {k : ℕ} :
    Tendsto (fun z : ℂ => (z - 2 * Real.pi * I) * hRaw k z) (𝓝[≠] (2 * Real.pi * I)) (𝓝 0) := by
  set a : ℂ := 2 * Real.pi * I
  have ha_exp : ∀ z : ℂ, Complex.exp z = Complex.exp (z - a) := by
    intro z
    conv_lhs => rw [show z = (z - a) + a by ring]
    rw [Complex.exp_add]
    have : Complex.exp a = 1 := Complex.exp_two_pi_mul_I
    rw [this, mul_one]
  have h1 : Tendsto (fun z : ℂ => z ^ (k - 1) * ((z - a) / (Complex.exp (z - a) - 1)) - a ^ (k - 1))
      (𝓝[≠] a) (𝓝 0) := by
    have hp : Tendsto (fun z : ℂ => z ^ (k - 1)) (𝓝[≠] a) (𝓝 (a ^ (k - 1))) :=
      ((continuous_pow (k - 1)).continuousAt).mono_left nhdsWithin_le_nhds
    have hmul := hp.mul (tendsto_sub_div_exp_sub_one a)
    rw [mul_one] at hmul
    simpa only [sub_self] using hmul.sub (tendsto_const_nhds (x := a ^ (k - 1)))
  have h2 : Tendsto (fun z : ℂ => (z - a) * poleTerm (-a) k z) (𝓝[≠] a) (𝓝 0) := by
    have hne : a - (-a) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [a] at this
    have hc : ContinuousAt (fun z : ℂ => (z - a) * poleTerm (-a) k z) a :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have htot := h1.sub h2
  rw [sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - a ≠ 0 := sub_ne_zero.mpr hz
  unfold hRaw poleTerm
  rw [ha_exp z]
  have : (z - a) * (a ^ (k - 1) / (z - a)) = a ^ (k - 1) := mul_div_cancel₀ _ hne
  calc z ^ (k - 1) * ((z - a) / (Complex.exp (z - a) - 1)) - a ^ (k - 1) -
        (z - a) * ((-a) ^ (k - 1) / (z - -a))
      = (z - a) * (z ^ (k - 1) / (Complex.exp (z - a) - 1)) -
        (z - a) * (a ^ (k - 1) / (z - a)) -
        (z - a) * ((-a) ^ (k - 1) / (z - -a)) := by rw [this]; ring
    _ = _ := by ring

lemma hRaw_mul_tendsto_zero_neg {k : ℕ} :
    Tendsto (fun z : ℂ => (z - -(2 * Real.pi * I)) * hRaw k z) (𝓝[≠] (-(2 * Real.pi * I))) (𝓝 0) := by
  set a : ℂ := -(2 * Real.pi * I)
  have ha_exp : ∀ z : ℂ, Complex.exp z = Complex.exp (z - a) := by
    intro z
    conv_lhs => rw [show z = (z - a) + a by ring]
    rw [Complex.exp_add]
    have : Complex.exp a = 1 := by
      simp [a, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    rw [this, mul_one]
  have h1 : Tendsto (fun z : ℂ => z ^ (k - 1) * ((z - a) / (Complex.exp (z - a) - 1)) - a ^ (k - 1))
      (𝓝[≠] a) (𝓝 0) := by
    have hp : Tendsto (fun z : ℂ => z ^ (k - 1)) (𝓝[≠] a) (𝓝 (a ^ (k - 1))) :=
      ((continuous_pow (k - 1)).continuousAt).mono_left nhdsWithin_le_nhds
    have hmul := hp.mul (tendsto_sub_div_exp_sub_one a)
    rw [mul_one] at hmul
    simpa only [sub_self] using hmul.sub (tendsto_const_nhds (x := a ^ (k - 1)))
  have h2 : Tendsto (fun z : ℂ => (z - a) * poleTerm (2 * Real.pi * I) k z) (𝓝[≠] a) (𝓝 0) := by
    have hne : a - 2 * Real.pi * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp [a] at this; linarith [Real.pi_pos]
    have hc : ContinuousAt (fun z : ℂ => (z - a) * poleTerm (2 * Real.pi * I) k z) a :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have htot := h1.sub h2
  rw [sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z - a ≠ 0 := sub_ne_zero.mpr hz
  unfold hRaw poleTerm
  rw [ha_exp z]
  have : (z - a) * (a ^ (k - 1) / (z - a)) = a ^ (k - 1) := mul_div_cancel₀ _ hne
  calc z ^ (k - 1) * ((z - a) / (Complex.exp (z - a) - 1)) - a ^ (k - 1) -
        (z - a) * ((2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I))
      = (z - a) * (z ^ (k - 1) / (Complex.exp (z - a) - 1)) -
        (z - a) * ((2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I)) -
        (z - a) * (a ^ (k - 1) / (z - a)) := by rw [this]; ring
    _ = _ := by ring

def hHol (k : ℕ) : ℂ → ℂ :=
  Function.update
    (Function.update
      (Function.update (hRaw k) 0 (limUnder (𝓝[≠] 0) (hRaw k)))
      (2 * Real.pi * I) (limUnder (𝓝[≠] (2 * Real.pi * I)) (hRaw k)))
    (-(2 * Real.pi * I)) (limUnder (𝓝[≠] (-(2 * Real.pi * I))) (hRaw k))

lemma hHol_eq_hRaw {k : ℕ} {z : ℂ} (h0 : z ≠ 0) (hp : z ≠ 2 * Real.pi * I)
    (hm : z ≠ -(2 * Real.pi * I)) : hHol k z = hRaw k z := by
  unfold hHol
  simp [h0, hp, hm]

lemma hHol_differentiableOn {k : ℕ} (hk : 2 ≤ k) :
    DifferentiableOn ℂ (hHol k) strip4Pi := by
  set p1 : ℂ := 0
  set p2 : ℂ := 2 * Real.pi * I
  set p3 : ℂ := -(2 * Real.pi * I)
  have h12 : p1 ≠ p2 := by intro h; have := congrArg Complex.im h; simp [p1, p2] at this
  have h13 : p1 ≠ p3 := by intro h; have := congrArg Complex.im h; simp [p1, p3] at this
  have h23 : p2 ≠ p3 := by intro h; have := congrArg Complex.im h; simp [p2, p3] at this; linarith [Real.pi_pos]
  set s0 : Set ℂ := strip4Pi \ {p1, p2, p3}
  have hd0 : DifferentiableOn ℂ (hRaw k) s0 := by
    intro z hz
    have hzs : z ∈ strip4Pi := hz.1
    have hne1 : z ≠ p1 := fun h => hz.2 (by simp [h])
    have hne2 : z ≠ p2 := fun h => hz.2 (by simp [h])
    have hne3 : z ≠ p3 := fun h => hz.2 (by simp [h])
    have hexp : Complex.exp z - 1 ≠ 0 := exp_sub_one_ne_zero_of_mem_strip hzs hne1 hne2 hne3
    have d1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (k - 1) / (Complex.exp w - 1)) z :=
      (differentiableAt_id.pow (k - 1)).div (Complex.differentiableAt_exp.sub (differentiableAt_const 1)) hexp
    have d2 : DifferentiableAt ℂ (poleTerm p2 k) z :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne2)
    have d3 : DifferentiableAt ℂ (poleTerm p3 k) z :=
      (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne3)
    exact ((d1.sub d2).sub d3).differentiableWithinAt
  have hp1_mem : p1 ∈ strip4Pi := by simp [strip4Pi, p1]; positivity
  have hp2_mem : p2 ∈ strip4Pi := by simp [strip4Pi, p2, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  have hp3_mem : p3 ∈ strip4Pi := by simp [strip4Pi, p3, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  set f1 := Function.update (hRaw k) p1 (limUnder (𝓝[≠] p1) (hRaw k))
  have hs0_nhds1 : s0 ∈ 𝓝[≠] p1 := by
    have ho : IsOpen (strip4Pi \ {p2, p3}) := isOpen_strip4Pi.sdiff (Set.Finite.isClosed (by simp))
    have hmem : p1 ∈ strip4Pi \ {p2, p3} := ⟨hp1_mem, by simp [h12, h13]⟩
    have hnh : (strip4Pi \ {p2, p3}) ∈ 𝓝 p1 := ho.mem_nhds hmem
    have : (strip4Pi \ {p2, p3}) ∩ {p1}ᶜ ⊆ s0 := by
      intro z ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by simp_all⟩
    exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hnh) self_mem_nhdsWithin) this
  have hd1 : DifferentiableOn ℂ f1 (insert p1 s0) :=
    Complex.differentiableOn_update_limUnder_insert_of_isLittleO hs0_nhds1 hd0
      (isLittleO_of_tendsto_mul_zero (hRaw_mul_tendsto_zero_0 hk))
  have hf1_eq2 : f1 =ᶠ[𝓝[≠] p2] hRaw k := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h12.symm)] with z hz
    exact Function.update_of_ne hz _ _
  have hlim2 : limUnder (𝓝[≠] p2) f1 = limUnder (𝓝[≠] p2) (hRaw k) := by
    simp only [limUnder, Filter.map_congr hf1_eq2]
  set f2 := Function.update f1 p2 (limUnder (𝓝[≠] p2) (hRaw k))
  have hs1_nhds2 : insert p1 s0 ∈ 𝓝[≠] p2 := by
    have ho : IsOpen (strip4Pi \ {p3}) := isOpen_strip4Pi.sdiff isClosed_singleton
    have hmem : p2 ∈ strip4Pi \ {p3} := ⟨hp2_mem, by simp [h23]⟩
    have hnh : (strip4Pi \ {p3}) ∈ 𝓝 p2 := ho.mem_nhds hmem
    have : (strip4Pi \ {p3}) ∩ {p2}ᶜ ⊆ insert p1 s0 := by
      intro z ⟨⟨h1, h2⟩, h3⟩
      by_cases hz1 : z = p1
      · exact Or.inl hz1
      · exact Or.inr ⟨h1, by simp_all⟩
    exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hnh) self_mem_nhdsWithin) this
  have ho2 : (fun z => f1 z - f1 p2) =o[𝓝[≠] p2] fun z => (z - p2)⁻¹ := by
    apply isLittleO_of_tendsto_mul_zero
    exact hRaw_mul_tendsto_zero_pos.congr' (by filter_upwards [hf1_eq2] with z hz; rw [hz])
  have hd2 : DifferentiableOn ℂ f2 (insert p2 (insert p1 s0)) := by
    have := Complex.differentiableOn_update_limUnder_insert_of_isLittleO hs1_nhds2 hd1 ho2
    rwa [hlim2] at this
  have hf2_eq3 : f2 =ᶠ[𝓝[≠] p3] hRaw k := by
    have hne1 : ∀ᶠ z in 𝓝 p3, z ≠ p1 := isOpen_ne.mem_nhds h13.symm
    have hne2 : ∀ᶠ z in 𝓝 p3, z ≠ p2 := isOpen_ne.mem_nhds h23.symm
    filter_upwards [nhdsWithin_le_nhds (hne1.and hne2)] with z ⟨hz1, hz2⟩
    simp [f2, f1, hz1, hz2]
  have hlim3 : limUnder (𝓝[≠] p3) f2 = limUnder (𝓝[≠] p3) (hRaw k) := by
    simp only [limUnder, Filter.map_congr hf2_eq3]
  have hs2_nhds3 : insert p2 (insert p1 s0) ∈ 𝓝[≠] p3 := by
    have hnh : strip4Pi ∈ 𝓝 p3 := isOpen_strip4Pi.mem_nhds hp3_mem
    have : strip4Pi ∩ {p3}ᶜ ⊆ insert p2 (insert p1 s0) := by
      intro z ⟨h1, h3⟩
      by_cases hz2 : z = p2
      · exact Or.inl hz2
      · by_cases hz1 : z = p1
        · exact Or.inr (Or.inl hz1)
        · exact Or.inr (Or.inr ⟨h1, by simp_all⟩)
    exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hnh) self_mem_nhdsWithin) this
  have ho3 : (fun z => f2 z - f2 p3) =o[𝓝[≠] p3] fun z => (z - p3)⁻¹ := by
    apply isLittleO_of_tendsto_mul_zero
    exact hRaw_mul_tendsto_zero_neg.congr' (by filter_upwards [hf2_eq3] with z hz; rw [hz])
  have hd3 : DifferentiableOn ℂ (hHol k) (insert p3 (insert p2 (insert p1 s0))) := by
    have := Complex.differentiableOn_update_limUnder_insert_of_isLittleO hs2_nhds3 hd2 ho3
    rwa [hlim3] at this
  have hsub : strip4Pi ⊆ insert p3 (insert p2 (insert p1 s0)) := by
    intro z hz
    by_cases h3 : z = p3
    · exact Or.inl h3
    · by_cases h2 : z = p2
      · exact Or.inr (Or.inl h2)
      · by_cases h1 : z = p1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr ⟨hz, by simp [h1, h2, h3]⟩))
  exact hd3.mono hsub

lemma hHol_cauchy_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      ‖iteratedDeriv N (hHol k) (t : ℂ)‖ ≤
        (N.factorial : ℝ) * (C * (1 + t) ^ (k - 1)) / ((7 / 2 : ℝ) * Real.pi) ^ N := by
  set R : ℝ := (7 / 2 : ℝ) * Real.pi
  have hRpos : 0 < R := by positivity
  set K : Set ℂ := Set.Icc (-R) 1 ×ℂ Set.Icc (-R) R
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ strip4Pi := by
    intro z hz
    simp only [strip4Pi, Set.mem_ofPred_eq]
    have him : |z.im| ≤ R := abs_le.mpr hz.2
    dsimp only [R] at him
    linarith [Real.pi_pos]
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn ((hHol_differentiableOn hk).continuousOn.mono hK_sub)
  set C : ℝ := max (max M1 0) ((1 + R) ^ (k - 1) + 2 * (2 * Real.pi) ^ (k - 1))
  have hC0 : 0 ≤ C := le_trans (le_max_right M1 0) (le_max_left _ _)
  refine ⟨C, hC0, fun N t ht => ?_⟩
  have hball_sub : Metric.closedBall (t : ℂ) R ⊆ strip4Pi := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : |z.im| ≤ ‖z - (t : ℂ)‖ := by
      have := Complex.abs_im_le_norm (z - (t : ℂ))
      simpa using this
    simp only [strip4Pi, Set.mem_setOf_eq]
    dsimp only [R] at hz
    linarith [Real.pi_pos]
  have hdiff_cl : DiffContOnCl ℂ (hHol k) (Metric.ball (t : ℂ) R) := by
    apply ((hHol_differentiableOn hk).mono _).diffContOnCl
    exact Metric.closure_ball_subset_closedBall.trans hball_sub
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hRpos hdiff_cl
  intro z hz
  have hzn : ‖z - (t : ℂ)‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hre_ge : -R ≤ z.re := by
    have : |z.re - t| ≤ R := by
      have := Complex.abs_re_le_norm (z - (t : ℂ))
      simpa [hzn] using this
    linarith [(abs_le.mp this).1]
  have him_le : z.im ∈ Set.Icc (-R) R := by
    have : |z.im| ≤ R := by
      have := Complex.abs_im_le_norm (z - (t : ℂ))
      simpa [hzn] using this
    exact abs_le.mp this
  by_cases hre1 : z.re ≤ 1
  · have hzK : z ∈ K := ⟨⟨hre_ge, hre1⟩, him_le⟩
    have h1 : ‖hHol k z‖ ≤ M1 := hM1 z hzK
    have h1t : (1 : ℝ) ≤ (1 + t) ^ (k - 1) := one_le_pow₀ (by linarith)
    have hMC : M1 ≤ C := le_trans (le_max_left M1 0) (le_max_left _ _)
    calc ‖hHol k z‖ ≤ M1 := h1
      _ ≤ C := hMC
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + t) ^ (k - 1) := mul_le_mul_of_nonneg_left h1t hC0
  · push Not at hre1
    have hne0 : z ≠ 0 := by intro h; rw [h] at hre1; simp at hre1; linarith
    have hnep : z ≠ 2 * Real.pi * I := by intro h; rw [h] at hre1; simp at hre1; linarith
    have hnem : z ≠ -(2 * Real.pi * I) := by intro h; rw [h] at hre1; simp at hre1; linarith
    rw [hHol_eq_hRaw hne0 hnep hnem]
    unfold hRaw poleTerm
    have hexp_ge : 1 ≤ ‖Complex.exp z - 1‖ := by
      have h1 : Real.exp 1 ≤ ‖Complex.exp z‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre1.le
      have h2 : ‖Complex.exp z‖ - ‖(1 : ℂ)‖ ≤ ‖Complex.exp z - 1‖ := norm_sub_norm_le _ _
      simp only [norm_one] at h2
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      linarith
    have hdp : 1 ≤ ‖z - 2 * Real.pi * I‖ := by
      have := Complex.abs_re_le_norm (z - 2 * Real.pi * I)
      simp at this
      linarith [le_abs_self z.re]
    have hdm : 1 ≤ ‖z - -(2 * Real.pi * I)‖ := by
      have := Complex.abs_re_le_norm (z - -(2 * Real.pi * I))
      rw [sub_neg_eq_add]
      simp at this
      linarith [le_abs_self z.re]
    have hznorm : ‖z‖ ≤ (1 + R) * (1 + t) := by
      have htri : ‖z‖ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := by
        calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
          _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      rw [hzn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at htri
      nlinarith
    have ht1 : ‖z ^ (k - 1) / (Complex.exp z - 1)‖ ≤ (1 + R) ^ (k - 1) * (1 + t) ^ (k - 1) := by
      rw [norm_div, norm_pow]
      calc ‖z‖ ^ (k - 1) / ‖Complex.exp z - 1‖
          ≤ ‖z‖ ^ (k - 1) := div_le_self (by positivity) hexp_ge
        _ ≤ ((1 + R) * (1 + t)) ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hznorm _
        _ = (1 + R) ^ (k - 1) * (1 + t) ^ (k - 1) := mul_pow _ _ _
    have ht2 : ‖(2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I)‖ ≤ (2 * Real.pi) ^ (k - 1) := by
      rw [norm_div, norm_pow]
      have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hn]
      exact div_le_self (by positivity) hdp
    have ht3 : ‖(-(2 * Real.pi * I)) ^ (k - 1) / (z - -(2 * Real.pi * I))‖ ≤ (2 * Real.pi) ^ (k - 1) := by
      rw [norm_div, norm_pow, norm_neg]
      have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hn]
      exact div_le_self (by positivity) hdm
    have h1t : (1 : ℝ) ≤ (1 + t) ^ (k - 1) := one_le_pow₀ (by linarith)
    have hC2 : (1 + R) ^ (k - 1) + 2 * (2 * Real.pi) ^ (k - 1) ≤ C := le_max_right _ _
    have htri : ‖z ^ (k - 1) / (Complex.exp z - 1) - (2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I) -
        (-(2 * Real.pi * I)) ^ (k - 1) / (z - -(2 * Real.pi * I))‖ ≤
        ‖z ^ (k - 1) / (Complex.exp z - 1)‖ +
        ‖(2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I)‖ +
        ‖(-(2 * Real.pi * I)) ^ (k - 1) / (z - -(2 * Real.pi * I))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum : ‖z ^ (k - 1) / (Complex.exp z - 1)‖ +
        ‖(2 * Real.pi * I) ^ (k - 1) / (z - 2 * Real.pi * I)‖ +
        ‖(-(2 * Real.pi * I)) ^ (k - 1) / (z - -(2 * Real.pi * I))‖ ≤
        ((1 + R) ^ (k - 1) + 2 * (2 * Real.pi) ^ (k - 1)) * (1 + t) ^ (k - 1) := by
      have hp2 : 0 ≤ (2 * Real.pi) ^ (k - 1) := by positivity
      nlinarith
    exact htri.trans (hsum.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)))

lemma iteratedDeriv_inv_sub_complex {a : ℂ} (ha : a.im ≠ 0) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => ((s : ℂ) - a)⁻¹) t =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) / ((t : ℂ) - a) ^ (r + 1) := by
  have hne : ∀ s : ℝ, (s : ℂ) - a ≠ 0 := by
    intro s h; have := congrArg Complex.im h; simp at this; exact ha this
  induction r generalizing t with
  | zero => simp [div_eq_mul_inv]
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun s : ℝ => ((s : ℂ) - a)⁻¹) =
        fun s : ℝ => (-1 : ℂ) ^ r * (r.factorial : ℂ) / ((s : ℂ) - a) ^ (r + 1) from funext ih]
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) - a) 1 t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const a
      simpa using this
    have hpow : HasDerivAt (fun s : ℝ => ((s : ℂ) - a) ^ (r + 1))
        (((r + 1 : ℕ) : ℂ) * ((t : ℂ) - a) ^ r * 1) t := h1.pow (r + 1)
    have hinv : HasDerivAt (fun s : ℝ => (((s : ℂ) - a) ^ (r + 1))⁻¹)
        (-((((r + 1 : ℕ) : ℂ) * ((t : ℂ) - a) ^ r * 1)) / (((t : ℂ) - a) ^ (r + 1)) ^ 2) t :=
      hpow.inv (pow_ne_zero _ (hne t))
    have hmul : HasDerivAt (fun s : ℝ => (-1 : ℂ) ^ r * (r.factorial : ℂ) / ((s : ℂ) - a) ^ (r + 1))
        ((-1 : ℂ) ^ r * (r.factorial : ℂ) *
          (-((((r + 1 : ℕ) : ℂ) * ((t : ℂ) - a) ^ r * 1)) / (((t : ℂ) - a) ^ (r + 1)) ^ 2)) t := by
      simpa only [div_eq_mul_inv] using hinv.const_mul ((-1 : ℂ) ^ r * (r.factorial : ℂ))
    rw [hmul.deriv, Nat.factorial_succ, pow_succ]
    have hne_t := hne t
    push_cast
    field_simp [hne_t]
    ring

lemma iteratedDeriv_comp_ofReal_eq {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hR : ∀ t : ℝ, (t : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => f (s : ℂ)) t = iteratedDeriv r f (t : ℂ) := by
  have hsmooth : ContDiffOn ℂ ⊤ f U := hf.contDiffOn hU
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [show iteratedDeriv r (fun s : ℝ => f (s : ℂ)) = fun s : ℝ => iteratedDeriv r f (s : ℂ) from funext ih]
    have hd_at : DifferentiableAt ℂ (iteratedDeriv r f) (t : ℂ) := by
      have hlt : (r : WithTop ℕ∞) < ⊤ := by simp
      have hd_on : DifferentiableOn ℂ (iteratedDerivWithin r f U) U :=
        hsmooth.differentiableOn_iteratedDerivWithin hlt hU.uniqueDiffOn
      have hda := (hd_on (t : ℂ) (hR t)).differentiableAt (hU.mem_nhds (hR t))
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds (hR t)] with z hz
      exact (iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
        ((hsmooth.contDiffAt (hU.mem_nhds hz)).of_le le_top) hz).symm
    exact (hd_at.hasDerivAt.comp_ofReal).deriv

-- =========================================================================
-- Section 4: Contour shift for J m N via Cauchy's theorem on a rectangle
-- =========================================================================

def FKernel (m : ℕ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (-z)) / (z - 2 * Real.pi * m * I)

def integrandJ (m N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-z) / (z - 2 * Real.pi * m * I) * (FKernel m z) ^ N

def J (m N : ℕ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), integrandJ m N (t : ℂ)

lemma sub_two_pi_m_I_ne_zero {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z.im ≤ 0) :
    z - 2 * Real.pi * m * I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [Real.pi_pos]

lemma integrandJ_differentiableOn {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    DifferentiableOn ℂ (integrandJ m N) {z : ℂ | z.im ≤ 0} := by
  intro z hz
  have hne : z - 2 * Real.pi * m * I ≠ 0 := sub_two_pi_m_I_ne_zero hm hz
  have d1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w)) z :=
    Complex.differentiableAt_exp.comp z differentiableAt_id.neg
  have d2 : DifferentiableAt ℂ (fun w : ℂ => w - 2 * Real.pi * m * I) z :=
    differentiableAt_id.sub (differentiableAt_const _)
  have d3 : DifferentiableAt ℂ (FKernel m) z :=
    ((differentiableAt_const 1).sub d1).div d2 hne
  exact ((d1.div d2 hne).mul (d3.pow N)).differentiableWithinAt

lemma integrandJ_norm_bound {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {z : ℂ}
    (hre : 0 ≤ z.re) (him : z.im ≤ 0) :
    ‖integrandJ m N z‖ ≤
      (Real.exp (-z.re) / (2 * Real.pi * m)) * (2 / (2 * Real.pi * m)) ^ N := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  have hden : 2 * Real.pi * m ≤ ‖z - 2 * Real.pi * m * I‖ := by
    have h1 := Complex.abs_im_le_norm (z - 2 * Real.pi * m * I)
    have h2 : (z - 2 * Real.pi * m * I).im = z.im - 2 * Real.pi * m := by simp
    rw [h2, abs_of_nonpos (by linarith)] at h1
    linarith
  have hexp_norm : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by
    rw [Complex.norm_exp]; simp
  have hexp_le1 : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [hexp_norm, Real.exp_le_one_iff]; linarith
  have hnum : ‖1 - Complex.exp (-z)‖ ≤ 2 := by
    calc ‖1 - Complex.exp (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by simp [hexp_le1]
      _ = 2 := by norm_num
  have hF : ‖FKernel m z‖ ≤ 2 / (2 * Real.pi * m) := by
    unfold FKernel
    rw [norm_div]
    exact div_le_div₀ (by norm_num) hnum h2pi hden
  unfold integrandJ
  rw [norm_mul, norm_div, norm_pow, hexp_norm]
  have h1 : Real.exp (-z.re) / ‖z - 2 * Real.pi * m * I‖ ≤ Real.exp (-z.re) / (2 * Real.pi * m) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le h2pi hden
  exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hF N) (by positivity) (by positivity)

lemma integrandJ_integrableOn_horiz {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {a y : ℝ}
    (ha : 0 ≤ a) (hy : 0 ≤ y) :
    IntegrableOn (fun x : ℝ => integrandJ m N ((x : ℂ) - (y : ℂ) * I)) (Set.Ioi a) := by
  have hC : IntegrableOn (fun x : ℝ =>
      (Real.exp (-x) / (2 * Real.pi * m)) * (2 / (2 * Real.pi * m)) ^ N) (Set.Ioi a) := by
    have he : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi a) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) a
    exact (he.div_const (2 * Real.pi * m)).mul_const ((2 / (2 * Real.pi * m)) ^ N)
  refine hC.mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => integrandJ m N ((x : ℂ) - (y : ℂ) * I)) (Set.Ioi a) := by
      have hmap : Continuous (fun x : ℝ => (x : ℂ) - (y : ℂ) * I) :=
        Complex.continuous_ofReal.sub continuous_const
      refine ((integrandJ_differentiableOn hm N).continuousOn.comp hmap.continuousOn ?_)
      intro x _; simp [hy]
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ ((x : ℂ) - (y : ℂ) * I).re := by simp; linarith [hx.out]
    have hy' : ((x : ℂ) - (y : ℂ) * I).im ≤ 0 := by simp; linarith
    simpa using integrandJ_norm_bound hm N hx' hy'

lemma J_contour_shift {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {a y : ℝ}
    (ha : 0 < a) (hy : 0 < y) :
    J m N =
      (∫ x in (0 : ℝ)..a, integrandJ m N (x : ℂ)) -
      I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I)) +
      (∫ x in Set.Ioi a, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) := by
  have hint0 : IntegrableOn (fun x : ℝ => integrandJ m N (x : ℂ)) (Set.Ioi 0) := by
    simpa using integrandJ_integrableOn_horiz hm N (a := 0) (y := 0) le_rfl le_rfl
  have hsplit : J m N =
      (∫ x in (0 : ℝ)..a, integrandJ m N (x : ℂ)) +
      (∫ x in Set.Ioi a, integrandJ m N (x : ℂ)) := by
    unfold J
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi ha.le))]
    rw [intervalIntegral.integral_of_le ha.le]
  have hrect : ∀ R : ℝ, a ≤ R →
      (∫ x in a..R, integrandJ m N (x : ℂ)) =
        (∫ x in a..R, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) +
        I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((R : ℂ) + (s : ℂ) * I)) -
        I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I)) := by
    intro R hR
    set z1 : ℂ := (a : ℂ) - (y : ℂ) * I
    set z2 : ℂ := (R : ℂ)
    have hdiff : DifferentiableOn ℂ (integrandJ m N) (Set.uIcc z1.re z2.re ×ℂ Set.uIcc z1.im z2.im) := by
      refine (integrandJ_differentiableOn hm N).mono ?_
      intro z hz
      have him : z.im ∈ Set.uIcc (-y) 0 := by simpa [z1, z2] using hz.2
      rw [Set.uIcc_of_le (by linarith : -y ≤ 0)] at him
      exact him.2
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (integrandJ m N) z1 z2 hdiff
    have hz1_re : z1.re = a := by simp [z1]
    have hz1_im : z1.im = -y := by simp [z1]
    have hz2_re : z2.re = R := by simp [z2]
    have hz2_im : z2.im = 0 := by simp [z2]
    rw [hz1_re, hz1_im, hz2_re, hz2_im] at hcauchy
    simp only [Complex.ofReal_neg, neg_mul, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul,
      ← sub_eq_add_neg] at hcauchy
    linear_combination -hcauchy
  have ht_top : Tendsto (fun R : ℝ => ∫ x in a..R, integrandJ m N (x : ℂ)) atTop
      (𝓝 (∫ x in Set.Ioi a, integrandJ m N (x : ℂ))) := by
    have hi : IntegrableOn (fun x : ℝ => integrandJ m N (x : ℂ)) (Set.Ioi a) := by
      simpa using integrandJ_integrableOn_horiz hm N ha.le le_rfl
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hi tendsto_id
  have ht_bot : Tendsto (fun R : ℝ => ∫ x in a..R, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) atTop
      (𝓝 (∫ x in Set.Ioi a, integrandJ m N ((x : ℂ) - (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
      (integrandJ_integrableOn_horiz hm N ha.le hy.le) tendsto_id
  have ht_right : Tendsto (fun R : ℝ =>
      ∫ s in (-y)..(0 : ℝ), integrandJ m N ((R : ℂ) + (s : ℂ) * I)) atTop (𝓝 0) := by
    set K : ℝ := y * ((1 / (2 * Real.pi * m)) * (2 / (2 * Real.pi * m)) ^ N)
    have hlim : Tendsto (fun R : ℝ => K * Real.exp (-R)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hbd : ∀ s ∈ Set.uIoc (-y) (0 : ℝ),
        ‖integrandJ m N ((R : ℂ) + (s : ℂ) * I)‖ ≤
          (Real.exp (-R) / (2 * Real.pi * m)) * (2 / (2 * Real.pi * m)) ^ N := by
      intro s hs
      rw [Set.uIoc_of_le (by linarith : -y ≤ 0)] at hs
      have hre : 0 ≤ ((R : ℂ) + (s : ℂ) * I).re := by simp [hR]
      have him : ((R : ℂ) + (s : ℂ) * I).im ≤ 0 := by simp [hs.2]
      simpa using integrandJ_norm_bound hm N hre him
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(0 : ℝ) - (-y)| = y := by rw [sub_neg_eq_add, zero_add, abs_of_pos hy]
    rw [hlen] at hnorm
    calc ‖∫ s in (-y)..(0 : ℝ), integrandJ m N ((R : ℂ) + (s : ℂ) * I)‖
        ≤ (Real.exp (-R) / (2 * Real.pi * m)) * (2 / (2 * Real.pi * m)) ^ N * y := hnorm
      _ = K * Real.exp (-R) := by simp only [K]; ring
  have ht_rhs : Tendsto (fun R : ℝ =>
      (∫ x in a..R, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) +
      I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((R : ℂ) + (s : ℂ) * I)) -
      I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I))) atTop
      (𝓝 ((∫ x in Set.Ioi a, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) -
        I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I)))) := by
    have h1 := ht_bot.add (ht_right.const_mul I)
    rw [mul_zero, add_zero] at h1
    exact h1.sub tendsto_const_nhds
  have heq_tail : (∫ x in Set.Ioi a, integrandJ m N (x : ℂ)) =
      (∫ x in Set.Ioi a, integrandJ m N ((x : ℂ) - (y : ℂ) * I)) -
      I * (∫ s in (-y)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I)) :=
    tendsto_nhds_unique ht_top (ht_rhs.congr' (by filter_upwards [eventually_ge_atTop a] with R hR; exact (hrect R hR).symm))
  rw [hsplit, heq_tail]
  ring

-- =========================================================================
-- Section 5: Steepest descent bounds and Gaussian limit for J m N
-- =========================================================================

lemma tendsto_sqrt_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (C : ℝ) :
    Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * ρ ^ N * C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ 1) * ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ0 hρ1
  have h2 : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * ρ ^ N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) h1
    rw [pow_one]
    have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      cases N with
      | zero => simp
      | succ n =>
        have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hρ0 N)
  simpa using h2.mul_const C

lemma piece1_tendsto_zero {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        (∫ x in (0 : ℝ)..(p.1 - 1), integrandJ m N (x : ℂ))) atTop (𝓝 0) := by
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have hexp_lt : Real.exp p.1 < 2 * Real.pi * m + Real.exp 1 := saddle_exp_lt hm hp
  set a : ℝ := p.1 - 1
  have ha : 0 < a := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  set ρ : ℝ := Real.exp p.1 * (1 - Real.exp (-a)) / (2 * Real.pi * m)
  have hρ0 : 0 ≤ ρ := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one h2pi]
    have hmul : Real.exp p.1 * (1 - Real.exp (-a)) = Real.exp p.1 - Real.exp 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; dsimp only [a]; ring
    rw [hmul]
    linarith
  set C : ℝ := a / (2 * Real.pi * m)
  refine squeeze_zero_norm (fun N => ?_) (tendsto_sqrt_mul_pow_zero hρ0 hρ1 C)
  have hexpN : ‖Complex.exp ((N : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I))‖ = (Real.exp p.1) ^ N := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hexpN]
  have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) a,
      ‖integrandJ m N (x : ℂ)‖ ≤ (1 / (2 * Real.pi * m)) * ((1 - Real.exp (-a)) / (2 * Real.pi * m)) ^ N := by
    intro x hx
    rw [Set.uIoc_of_le ha.le] at hx
    have hden : 2 * Real.pi * m ≤ ‖(x : ℂ) - 2 * Real.pi * m * I‖ := by
      have h1 := Complex.abs_im_le_norm ((x : ℂ) - 2 * Real.pi * m * I)
      have h2 : ((x : ℂ) - 2 * Real.pi * m * I).im = -(2 * Real.pi * m) := by simp
      rw [h2, abs_neg, abs_of_pos h2pi] at h1
      exact h1
    have hexp1 : ‖Complex.exp (-(x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; simp [Real.exp_le_one_iff, hx.1.le]
    have hnum : ‖(1 : ℂ) - Complex.exp (-(x : ℂ))‖ ≤ 1 - Real.exp (-a) := by
      have heq : (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith [hx.1]); linarith)]
      have : Real.exp (-a) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
      linarith
    have hF : ‖FKernel m (x : ℂ)‖ ≤ (1 - Real.exp (-a)) / (2 * Real.pi * m) := by
      unfold FKernel
      rw [norm_div]
      exact div_le_div₀ (by
        have := Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith); linarith) hnum h2pi hden
    unfold integrandJ
    rw [norm_mul, norm_div, norm_pow]
    exact mul_le_mul (div_le_div₀ zero_le_one hexp1 h2pi hden)
      (pow_le_pow_left₀ (norm_nonneg _) hF N) (by positivity) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_pos ha] at hint
  calc Real.sqrt (N : ℝ) * Real.exp p.1 ^ N * ‖∫ x in (0 : ℝ)..a, integrandJ m N (x : ℂ)‖
      ≤ Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
          ((1 / (2 * Real.pi * m)) * ((1 - Real.exp (-a)) / (2 * Real.pi * m)) ^ N * a) := by
        gcongr
    _ = Real.sqrt (N : ℝ) * ρ ^ N * C := by
        dsimp only [ρ, C]
        rw [mul_div_assoc, mul_pow]
        ring

lemma piece2_delta_pos {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Set.Icc (0 : ℝ) p.2,
      δ ≤ ((p.1 - 1) ^ 2 + (2 * Real.pi * m + u) ^ 2) -
        Real.exp (2 * p.1) * (1 - 2 * Real.exp (-(p.1 - 1)) * Real.cos u + Real.exp (-2 * (p.1 - 1))) := by
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have hexp_lt : Real.exp p.1 < 2 * Real.pi * m + Real.exp 1 := saddle_exp_lt hm hp
  set a : ℝ := p.1 - 1
  let Δ : ℝ → ℝ := fun u =>
    a ^ 2 + (2 * Real.pi * m + u) ^ 2 -
      Real.exp (2 * p.1) * (1 - 2 * Real.exp (-a) * Real.cos u + Real.exp (-2 * a))
  have hΔ_eq : ∀ u : ℝ,
      Δ u = a ^ 2 + (2 * Real.pi * m + u) ^ 2 - Real.exp (2 * p.1) +
        2 * Real.exp (p.1 + 1) * Real.cos u - Real.exp 2 := by
    intro u
    dsimp only [Δ]
    have h1 : Real.exp (2 * p.1) * Real.exp (-a) = Real.exp (p.1 + 1) := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    have h2 : Real.exp (2 * p.1) * Real.exp (-2 * a) = Real.exp 2 := by
      rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
    linear_combination 2 * Real.cos u * h1 - h2
  have hd1 : ∀ u : ℝ, HasDerivAt Δ (2 * (2 * Real.pi * m + u) - 2 * Real.exp (p.1 + 1) * Real.sin u) u := by
    intro u
    have hf : Δ = fun t => a ^ 2 + (2 * Real.pi * m + t) ^ 2 - Real.exp (2 * p.1) +
        2 * Real.exp (p.1 + 1) * Real.cos t - Real.exp 2 := funext hΔ_eq
    rw [hf]
    have hA : HasDerivAt (fun t : ℝ => 2 * Real.pi * m + t) 1 u :=
      (hasDerivAt_id u).const_add (2 * Real.pi * (m : ℝ))
    have hsq : HasDerivAt (fun t : ℝ => (2 * Real.pi * m + t) ^ 2) (2 * (2 * Real.pi * m + u) ^ 1 * 1) u :=
      hA.pow 2
    have hcos : HasDerivAt (fun t : ℝ => 2 * Real.exp (p.1 + 1) * Real.cos t)
        (2 * Real.exp (p.1 + 1) * (-Real.sin u)) u :=
      (Real.hasDerivAt_cos u).const_mul _
    have htot : HasDerivAt (fun t : ℝ => a ^ 2 + (2 * Real.pi * m + t) ^ 2 - Real.exp (2 * p.1) +
        2 * Real.exp (p.1 + 1) * Real.cos t - Real.exp 2)
        ((2 * (2 * Real.pi * m + u) ^ 1 * 1) + (2 * Real.exp (p.1 + 1) * (-Real.sin u))) u :=
      ((((hsq.const_add (a ^ 2)).sub_const (Real.exp (2 * p.1))).add hcos).sub_const (Real.exp 2))
    convert htot using 1; ring
  have hd2 : ∀ u : ℝ, HasDerivAt (deriv Δ) (2 - 2 * Real.exp (p.1 + 1) * Real.cos u) u := by
    intro u
    have hf : deriv Δ = fun t => 2 * (2 * Real.pi * m + t) - 2 * Real.exp (p.1 + 1) * Real.sin t :=
      funext fun t => (hd1 t).deriv
    rw [hf]
    have h1 : HasDerivAt (fun t : ℝ => 2 * (2 * Real.pi * m + t)) 2 u := by
      have ha : HasDerivAt (fun t : ℝ => 2 * Real.pi * m + t) 1 u :=
        (hasDerivAt_id u).const_add (2 * Real.pi * (m : ℝ))
      simpa using ha.const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t => 2 * Real.exp (p.1 + 1) * Real.sin t)
        (2 * Real.exp (p.1 + 1) * Real.cos u) u :=
      (Real.hasDerivAt_sin u).const_mul _
    exact h1.sub h2
  have hconc : ConcaveOn ℝ (Set.Icc 0 p.2) Δ := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 p.2)
    · exact (fun u _ => (hd1 u).continuousAt.continuousWithinAt)
    · exact (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt)
    · exact (fun u _ => (hd2 u).differentiableAt.differentiableWithinAt)
    · intro u hu
      rw [interior_Icc] at hu
      rw [show deriv^[2] Δ u = deriv (deriv Δ) u by rfl, (hd2 u).deriv]
      have hcos_ge : Real.cos p.2 ≤ Real.cos u :=
        Real.cos_le_cos_of_nonneg_of_le_pi hu.1.le (by linarith [hp.2.2.1, Real.pi_pos]) hu.2.le
      have hexp_ge : Real.exp (p.1 + 1) * Real.cos u ≥ Real.exp 1 * (1 + p.1) := by
        rw [Real.exp_add, mul_comm (Real.exp p.1), mul_assoc]
        have h1 : Real.exp p.1 * Real.cos p.2 ≤ Real.exp p.1 * Real.cos u :=
          mul_le_mul_of_nonneg_left hcos_ge (Real.exp_pos _).le
        rw [hp.2.2.2.1] at h1
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
  have hΔ0 : 0 < Δ 0 := by
    dsimp only [Δ]
    rw [Real.cos_zero, mul_one]
    have hsq : 1 - 2 * Real.exp (-a) + Real.exp (-2 * a) = (1 - Real.exp (-a)) ^ 2 := by
      rw [show -2 * a = (-a) + (-a) by ring, Real.exp_add]; ring
    rw [hsq]
    have h1 : Real.exp (2 * p.1) * (1 - Real.exp (-a)) ^ 2 = (Real.exp p.1 - Real.exp 1) ^ 2 := by
      rw [show 2 * p.1 = p.1 + p.1 by ring, Real.exp_add, ← sq, ← mul_pow, mul_sub, mul_one, ← Real.exp_add]
      congr 2; dsimp only [a]; ring
    rw [h1, add_zero]
    have hpos1 : 0 < Real.exp p.1 - Real.exp 1 := by
      have : Real.exp 1 < Real.exp p.1 := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hpos2 : 0 < 2 * Real.pi * m := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have ha_pos : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hΔy : 0 < Δ p.2 := by
    rw [hΔ_eq p.2, saddle_exp_sq hp]
    have hcos : Real.exp (p.1 + 1) * Real.cos p.2 = Real.exp 1 * (1 + p.1) := by
      rw [Real.exp_add, mul_comm (Real.exp p.1), mul_assoc, hp.2.2.2.1]
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    rw [show 2 * Real.exp (p.1 + 1) * Real.cos p.2 = 2 * (Real.exp (p.1 + 1) * Real.cos p.2) by ring,
      hcos, he2]
    have hfac : a ^ 2 + (2 * Real.pi * m + p.2) ^ 2 -
        ((1 + p.1) ^ 2 + (2 * Real.pi * m + p.2) ^ 2) +
        2 * (Real.exp 1 * (1 + p.1)) - Real.exp 1 ^ 2 =
        (Real.exp 1 - 2) * (2 * p.1 - Real.exp 1) := by
      dsimp only [a]; ring
    rw [hfac]
    have he_gt : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith
  refine ⟨min (Δ 0) (Δ p.2), lt_min hΔ0 hΔy, fun u hu => ?_⟩
  have hy_pos : 0 < p.2 := hp.2.1
  set t : ℝ := u / p.2
  have ht0 : 0 ≤ t := div_nonneg hu.1 hy_pos.le
  have ht1 : t ≤ 1 := (div_le_one hy_pos).mpr hu.2
  have hu_comb : (1 - t) • (0 : ℝ) + t • p.2 = u := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ u hy_pos.ne'
  have hle := hconc.2 (Set.left_mem_Icc.mpr hy_pos.le) (Set.right_mem_Icc.mpr hy_pos.le)
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  rw [hu_comb] at hle
  have hmin1 : min (Δ 0) (Δ p.2) ≤ Δ 0 := min_le_left _ _
  have hmin2 : min (Δ 0) (Δ p.2) ≤ Δ p.2 := min_le_right _ _
  simp only [smul_eq_mul] at hle
  nlinarith

lemma piece2_tendsto_zero {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        (∫ s in (-p.2)..(0 : ℝ), integrandJ m N (((p.1 - 1 : ℝ) : ℂ) + (s : ℂ) * I)))
      atTop (𝓝 0) := by
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  obtain ⟨δ, hδ_pos, hδ⟩ := piece2_delta_pos hm hp
  set a : ℝ := p.1 - 1
  have ha : 0 < a := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  set M : ℝ := a ^ 2 + (2 * Real.pi * m + p.2) ^ 2
  have hM_pos : 0 < M := by positivity
  have hδ_le_M : δ ≤ M := by
    have h0 := hδ 0 ⟨le_rfl, hp.2.1.le⟩
    have hsq0 : 1 - 2 * Real.exp (-a) * Real.cos 0 + Real.exp (-2 * a) = (1 - Real.exp (-a)) ^ 2 := by
      rw [Real.cos_zero, mul_one, show -2 * a = (-a) + (-a) by ring, Real.exp_add]; ring
    rw [hsq0] at h0
    have hnn : 0 ≤ Real.exp (2 * p.1) * (1 - Real.exp (-a)) ^ 2 := by positivity
    have h1 : (2 * Real.pi * m + 0) ^ 2 ≤ (2 * Real.pi * m + p.2) ^ 2 := by
      have : 0 ≤ 2 * Real.pi * m := h2pi.le
      nlinarith [hp.2.1]
    dsimp only [M]; linarith
  set ρ : ℝ := Real.sqrt (1 - δ / M)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : 0 < δ / M := div_pos hδ_pos hM_pos
    linarith
  set C : ℝ := p.2 * (Real.exp (-a) / (2 * Real.pi * m))
  refine squeeze_zero_norm (fun N => ?_) (tendsto_sqrt_mul_pow_zero hρ0 hρ1 C)
  have hexpN : ‖Complex.exp ((N : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I))‖ = (Real.exp p.1) ^ N := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hexpN]
  have hbd : ∀ s ∈ Set.uIoc (-p.2) (0 : ℝ),
      ‖integrandJ m N ((a : ℂ) + (s : ℂ) * I)‖ ≤
        (Real.exp (-a) / (2 * Real.pi * m)) * (ρ * Real.exp (-p.1)) ^ N := by
    intro s hs
    rw [Set.uIoc_of_le (by linarith [hp.2.1] : -p.2 ≤ 0)] at hs
    set u : ℝ := -s
    have hu : u ∈ Set.Icc (0 : ℝ) p.2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hz_den : ‖((a : ℂ) + (s : ℂ) * I) - 2 * Real.pi * m * I‖ ^ 2 = a ^ 2 + (2 * Real.pi * m + u) ^ 2 := by
      have h1 : ((a : ℂ) + (s : ℂ) * I) - 2 * Real.pi * m * I =
          (a : ℂ) - ((2 * Real.pi * m + u : ℝ) : ℂ) * I := by
        dsimp only [u]; push_cast; ring
      rw [h1, Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have hz_num : ‖(1 : ℂ) - Complex.exp (-((a : ℂ) + (s : ℂ) * I))‖ ^ 2 =
        1 - 2 * Real.exp (-a) * Real.cos u + Real.exp (-2 * a) := by
      have h1 : -((a : ℂ) + (s : ℂ) * I) = ((-a : ℝ) : ℂ) + (u : ℂ) * I := by
        dsimp only [u]; push_cast; ring
      rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, one_re, mul_re, ofReal_re, add_re, cos_ofReal_re, mul_im, sin_ofReal_re,
        I_re, mul_zero, sin_ofReal_im, I_im, mul_one, sub_zero, add_zero, ofReal_im, zero_mul,
        sub_im, one_im, add_im, cos_ofReal_im, zero_add]
      have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
      have he2 : Real.exp (-2 * a) = Real.exp (-a) ^ 2 := by
        rw [show -2 * a = (-a) + (-a) by ring, Real.exp_add, sq]
      rw [he2]
      nlinarith [hsc]
    have hden_pos : 0 < a ^ 2 + (2 * Real.pi * m + u) ^ 2 := by positivity
    have hden_le_M : a ^ 2 + (2 * Real.pi * m + u) ^ 2 ≤ M := by
      dsimp only [M]
      have : 0 ≤ 2 * Real.pi * m + u := by linarith [hu.1, h2pi]
      nlinarith [hu.2]
    have hFsq : ‖FKernel m ((a : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ (ρ * Real.exp (-p.1)) ^ 2 := by
      unfold FKernel
      rw [norm_div, div_pow, hz_num, hz_den, div_le_iff₀ hden_pos]
      have hρsq : ρ ^ 2 = 1 - δ / M := Real.sq_sqrt (by rw [sub_nonneg, div_le_one hM_pos]; exact hδ_le_M)
      rw [mul_pow, hρsq, show Real.exp (-p.1) ^ 2 = (Real.exp (2 * p.1))⁻¹ by
        rw [Real.exp_neg, inv_pow, sq, ← Real.exp_add, ← two_mul]]
      have hgap := hδ u hu
      have hδM : δ / M * (a ^ 2 + (2 * Real.pi * m + u) ^ 2) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        exact mul_le_mul_of_nonneg_left hden_le_M hδ_pos.le
      have hexp_pos : 0 < Real.exp (2 * p.1) := Real.exp_pos _
      have hrhs_eq : (1 - δ / M) * (Real.exp (2 * p.1))⁻¹ * (a ^ 2 + (2 * Real.pi * m + u) ^ 2) =
          (1 - δ / M) * (a ^ 2 + (2 * Real.pi * m + u) ^ 2) / Real.exp (2 * p.1) := by ring
      rw [hrhs_eq, le_div_iff₀ hexp_pos]
      nlinarith
    have hF : ‖FKernel m ((a : ℂ) + (s : ℂ) * I)‖ ≤ ρ * Real.exp (-p.1) := by
      have hnn1 : 0 ≤ ‖FKernel m ((a : ℂ) + (s : ℂ) * I)‖ := norm_nonneg _
      have hnn2 : 0 ≤ ρ * Real.exp (-p.1) := by positivity
      nlinarith
    have hden_ge : 2 * Real.pi * m ≤ ‖((a : ℂ) + (s : ℂ) * I) - 2 * Real.pi * m * I‖ := by
      have h1 := Complex.abs_im_le_norm (((a : ℂ) + (s : ℂ) * I) - 2 * Real.pi * m * I)
      have h2 : (((a : ℂ) + (s : ℂ) * I) - 2 * Real.pi * m * I).im = s - 2 * Real.pi * m := by simp
      rw [h2, abs_of_nonpos (by linarith [hs.2, h2pi])] at h1
      linarith [hs.2]
    have hexp_norm : ‖Complex.exp (-((a : ℂ) + (s : ℂ) * I))‖ = Real.exp (-a) := by
      rw [Complex.norm_exp]; simp
    unfold integrandJ
    rw [norm_mul, norm_div, norm_pow, hexp_norm]
    exact mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le h2pi hden_ge)
      (pow_le_pow_left₀ (norm_nonneg _) hF N) (by positivity) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |(0 : ℝ) - (-p.2)| = p.2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos hp.2.1]
  rw [hlen] at hint
  calc Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
          ‖∫ s in (-p.2)..(0 : ℝ), integrandJ m N ((a : ℂ) + (s : ℂ) * I)‖
      ≤ Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
          ((Real.exp (-a) / (2 * Real.pi * m)) * (ρ * Real.exp (-p.1)) ^ N * p.2) := by
        gcongr
    _ = Real.sqrt (N : ℝ) * ρ ^ N * C := by
        have h1 : Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
            ((Real.exp (-a) / (2 * Real.pi * m)) * (ρ * Real.exp (-p.1)) ^ N * p.2) =
            Real.sqrt (N : ℝ) * ρ ^ N * C * (Real.exp p.1 * Real.exp (-p.1)) ^ N := by
          dsimp only [C]; rw [mul_pow, mul_pow]; ring
        rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow, mul_one]

def QFunc (_m : ℕ) (p : ℝ × ℝ) (t : ℝ) : ℂ :=
  let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
  (Complex.exp z0 - Complex.exp (-(t : ℂ))) / (Complex.exp z0 - 1 + (t : ℂ))

lemma QFunc_eq {m : ℕ} {p : ℝ × ℝ} (hp : IsSaddle m p) (t : ℝ) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Complex.exp z0 * FKernel m (z0 + (t : ℂ)) = QFunc m p t := by
  intro z0
  have hcexp := saddle_cexp hp
  have hden : z0 + (t : ℂ) - 2 * Real.pi * m * I = Complex.exp z0 - 1 + (t : ℂ) := by
    rw [hcexp]; dsimp only [z0]; push_cast; ring
  have hnum : Complex.exp z0 * (1 - Complex.exp (-(z0 + (t : ℂ)))) =
      Complex.exp z0 - Complex.exp (-(t : ℂ)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  unfold FKernel QFunc
  rw [mul_div_assoc', hnum, hden]

lemma QFunc_norm_sq_sub {m : ℕ} {p : ℝ × ℝ} (hp : IsSaddle m p) (t : ℝ) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    ‖Complex.exp z0 - 1 + (t : ℂ)‖ ^ 2 - ‖Complex.exp z0 - Complex.exp (-(t : ℂ))‖ ^ 2 =
      (Real.exp (-t) - (1 - t)) * (2 * p.1 + 1 + t - Real.exp (-t)) := by
  intro z0
  have hcexp := saddle_cexp hp
  have h1 : Complex.exp z0 - 1 + (t : ℂ) = ((p.1 + t : ℝ) : ℂ) - ((2 * Real.pi * m + p.2 : ℝ) : ℂ) * I := by
    rw [hcexp]; push_cast; ring
  have h2 : Complex.exp z0 - Complex.exp (-(t : ℂ)) =
      ((1 + p.1 - Real.exp (-t) : ℝ) : ℂ) - ((2 * Real.pi * m + p.2 : ℝ) : ℂ) * I := by
    rw [hcexp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
  have hnsq : ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ) * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  rw [h1, h2, hnsq, hnsq]
  ring

lemma exp_neg_sub_one_add_ge_quarter_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t ^ 2 / 4 ≤ Real.exp (-t) - 1 + t := by
  have ht1 : -1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
  have ht2 : t ≤ 1 / 2 := (abs_le.mp ht).2
  by_cases h0 : 0 ≤ t
  · let f : ℝ → ℝ := fun u => Real.exp (-u) - 1 + u - u ^ 2 / 4
    have hf1 : ∀ u, HasDerivAt f (-Real.exp (-u) + 1 - u / 2) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) ((2 * u ^ 1) / 4) u := by
        simpa using ((hasDerivAt_id u).pow 2).div_const 4
      have h3 : HasDerivAt f ((Real.exp (-u) * (-1) - 0 + 1) - (2 * u ^ 1) / 4) u :=
        ((h1.sub (hasDerivAt_const u (1 : ℝ))).add (hasDerivAt_id u)).sub h2
      convert h3 using 1; ring
    have hf2 : ∀ u, HasDerivAt (deriv f) (Real.exp (-u) - 1 / 2) u := by
      intro u
      have hd : deriv f = fun x => -Real.exp (-x) + 1 - x / 2 := funext fun x => (hf1 x).deriv
      rw [hd]
      have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-u) * (-1))) u :=
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).neg
      have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
      have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-x) + 1 - x / 2)
          (-(Real.exp (-u) * (-1)) + 0 - 1 / 2) u :=
        (h1.add (hasDerivAt_const u (1 : ℝ))).sub h2
      convert h3 using 1; ring
    have hmono' : MonotoneOn (deriv f) (Set.Icc (-1 / 2) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun u _ => (hf2 u).continuousAt.continuousWithinAt
      · exact fun u _ => (hf2 u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hf2 u).deriv]
        have h1 : Real.exp (-1 / 2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
        have h2 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg,
            lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          nlinarith
        linarith
    have hderiv0 : deriv f 0 = 0 := by rw [(hf1 0).deriv]; simp
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun u _ => (hf1 u).continuousAt.continuousWithinAt
      · exact fun u _ => (hf1 u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have := hmono' (by constructor <;> linarith) (by constructor <;> linarith [hu.1, hu.2]) hu.1.le
        linarith
    have hf0 : f 0 = 0 := by simp [f]
    have h0le := hmono (by constructor <;> norm_num) ⟨h0, ht2⟩ h0
    rw [hf0] at h0le
    dsimp only [f] at h0le; linarith
  · push Not at h0
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ -t by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    nlinarith

lemma QFunc_pow_tendsto {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) (s : ℝ) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Tendsto (fun N : ℕ => QFunc m p (s / Real.sqrt (N : ℝ)) ^ N) atTop
      (𝓝 (Complex.exp (-((s : ℂ) ^ 2 / (2 * (Complex.exp z0 - 1)))))) := by
  intro z0
  have hden_ne : ∀ t : ℝ, Complex.exp z0 - 1 + (t : ℂ) ≠ 0 := saddle_denom_ne_zero hm hp
  have hA_ne : Complex.exp z0 - 1 ≠ 0 := by simpa using hden_ne 0
  have hQ_eq : ∀ t : ℝ,
      QFunc m p t = 1 + (-(Complex.exp (-(t : ℂ)) - 1 + (t : ℂ)) / (Complex.exp z0 - 1 + (t : ℂ))) := by
    intro t
    unfold QFunc
    have hd := hden_ne t
    dsimp only [z0] at hd ⊢
    field_simp [hd]; ring
  simp_rw [hQ_eq]
  apply Complex.tendsto_one_add_pow_exp_of_tendsto
  by_cases hs : s = 0
  · subst hs; simp
  · have hu_tend : Tendsto (fun N : ℕ => s / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsq
    have hexp_ratio : Tendsto (fun u : ℝ => (Real.exp (-u) - 1 + u) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      have ho : (fun x : ℝ => Real.exp x - ∑ i ∈ range (2 + 1), x ^ i / (i.factorial : ℝ)) =o[𝓝[≠] 0]
          (· ^ 2) := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).mono nhdsWithin_le_nhds
      rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [self_mem_nhdsWithin] with x hx h0; exact absurd (sq_eq_zero_iff.mp h0) hx)] at ho
      have hneg0 : Tendsto (fun u : ℝ => -u) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hneg : Tendsto (fun u : ℝ => -u) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneg0 ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact neg_ne_zero.mpr hu
      have hc := ho.comp hneg
      have hadd := hc.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : u ≠ 0 := hu
      simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one, pow_zero, pow_one, div_one, zero_add, neg_sq]
      field_simp [hu0]
      ring
    have hu_within : Tendsto (fun N : ℕ => s / Real.sqrt (N : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by positivity
      exact div_ne_zero hs (Real.sqrt_pos.mpr hNpos).ne'
    have hnum_r : Tendsto (fun N : ℕ =>
        (Real.exp (-(s / Real.sqrt (N : ℝ))) - 1 + (s / Real.sqrt (N : ℝ))) / (s / Real.sqrt (N : ℝ)) ^ 2)
        atTop (𝓝 (1 / 2)) := hexp_ratio.comp hu_within
    have hnum_c : Tendsto (fun N : ℕ =>
        (((Real.exp (-(s / Real.sqrt (N : ℝ))) - 1 + (s / Real.sqrt (N : ℝ))) / (s / Real.sqrt (N : ℝ)) ^ 2 : ℝ) : ℂ))
        atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hnum_r
    have hden_c : Tendsto (fun N : ℕ => Complex.exp z0 - 1 + ((s / Real.sqrt (N : ℝ) : ℝ) : ℂ))
        atTop (𝓝 (Complex.exp z0 - 1)) := by
      have h0 : Tendsto (fun N : ℕ => ((s / Real.sqrt (N : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hu_tend
      rw [Complex.ofReal_zero] at h0
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have htot := (hnum_c.const_mul (-(s : ℂ) ^ 2)).div hden_c hA_ne
    have hlim_eq : -(s : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ) / (Complex.exp z0 - 1) =
        -((s : ℂ) ^ 2 / (2 * (Complex.exp z0 - 1))) := by
      push_cast; field_simp [hA_ne]
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < N := by positivity
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hsq_c : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNp).ne'
    have hd := hden_ne (s / Real.sqrt (N : ℝ))
    have hexp_c : Complex.exp (-((s / Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
        ((Real.exp (-(s / Real.sqrt (N : ℝ))) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, Complex.ofReal_exp]
    dsimp only [Pi.div_apply]
    rw [hexp_c]
    push_cast
    have hsq_c2 : ((Real.sqrt (N : ℝ) : ℂ) ^ 2) = (N : ℂ) := by
      exact_mod_cast hsq
    field_simp [hs_c, hsq_c, hd]
    rw [hsq_c2]
    ring

lemma piece3_local_tendsto {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
        (∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), integrandJ m N (z0 + (t : ℂ))))
      atTop (𝓝 (Complex.exp (-z0) * ((2 * Real.pi : ℂ) / (Complex.exp z0 - 1)) ^ ((1 : ℂ) / 2))) := by
  intro z0
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have hcexp := saddle_cexp hp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  have hA_ne : Complex.exp z0 - 1 ≠ 0 := by simpa using saddle_denom_ne_zero hm hp 0
  set A : ℂ := Complex.exp z0
  set M : ℝ := (‖A - 1‖ + 1) ^ 2
  have hM_pos : 0 < M := by positivity
  set κ : ℝ := 1 / (2 * M)
  have hκ_pos : 0 < κ := by positivity
  have hQ_gauss : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖QFunc m p t‖ ^ 2 ≤ Real.exp (-κ * t ^ 2) := by
    intro t ht
    have ht1 : -1 / 2 ≤ t := by linarith [(abs_le.mp ht).1]
    have hden_ne : A - 1 + (t : ℂ) ≠ 0 := saddle_denom_ne_zero hm hp t
    have hden_pos : 0 < ‖A - 1 + (t : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
    have hden_le : ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ M := by
      have htri : ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + 1 := by
        calc ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ = ‖A - 1‖ + |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖A - 1‖ + 1 := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsub := QFunc_norm_sq_sub hp t
    have h1 : t ^ 2 / 4 ≤ Real.exp (-t) - (1 - t) := by
      have := exp_neg_sub_one_add_ge_quarter_sq ht; linarith
    have h2 : 2 ≤ 2 * p.1 + 1 + t - Real.exp (-t) := by
      have he_le : Real.exp (-t) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have he_lt : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; ring
        have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hdiff_ge : t ^ 2 / 2 ≤ ‖A - 1 + (t : ℂ)‖ ^ 2 - ‖A - Complex.exp (-(t : ℂ))‖ ^ 2 := by
      rw [hsub]
      have ht_nn : 0 ≤ t ^ 2 / 4 := by positivity
      nlinarith
    have hQle : ‖QFunc m p t‖ ^ 2 ≤ 1 - κ * t ^ 2 := by
      unfold QFunc
      rw [norm_div, div_pow, div_le_iff₀ hden_pos]
      have hκM : κ * t ^ 2 * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ t ^ 2 / 2 := by
        dsimp only [κ]
        have : 1 / (2 * M) * t ^ 2 * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ 1 / (2 * M) * t ^ 2 * M := by gcongr
        have hsim : 1 / (2 * M) * t ^ 2 * M = t ^ 2 / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
    exact hQle.trans (by linarith [Real.add_one_le_exp (-κ * t ^ 2)])
  let pref : ℝ → ℂ := fun t => Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ))
  let fn : ℕ → ℝ → ℂ := fun N s =>
    Set.indicator (Set.Ioc (-(Real.sqrt (N : ℝ) / 2)) (Real.sqrt (N : ℝ) / 2))
      (fun s => pref (s / Real.sqrt (N : ℝ)) * QFunc m p (s / Real.sqrt (N : ℝ)) ^ N) s
  have hchange : ∀ N : ℕ, 1 ≤ N →
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
        (∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), integrandJ m N (z0 + (t : ℂ))) =
      ∫ s : ℝ, fn N s := by
    intro N hN
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsub_eq : ∀ t : ℝ,
        Complex.exp ((N : ℂ) * z0) * integrandJ m N (z0 + (t : ℂ)) = pref t * QFunc m p t ^ N := by
      intro t
      unfold integrandJ pref
      have hden : z0 + (t : ℂ) - 2 * Real.pi * m * I = A - 1 + (t : ℂ) := by
        rw [hcexp]; dsimp only [z0]; push_cast; ring
      rw [hden, ← QFunc_eq hp t, mul_pow, ← Complex.exp_nat_mul]
      ring
    calc Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
            (∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), integrandJ m N (z0 + (t : ℂ)))
        = Real.sqrt (N : ℝ) * ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2),
            Complex.exp ((N : ℂ) * z0) * integrandJ m N (z0 + (t : ℂ)) := by
          rw [mul_assoc, ← integral_const_mul]
      _ = Real.sqrt (N : ℝ) * ∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), pref t * QFunc m p t ^ N := by
          congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun t _ => hsub_eq t
      _ = (Real.sqrt (N : ℝ) : ℝ) • ∫ t in (-1 / 2 : ℝ)..(1 / 2), pref t * QFunc m p t ^ N := by
          rw [intervalIntegral.integral_of_le (by norm_num), Complex.real_smul]
      _ = ∫ s in (-(Real.sqrt (N : ℝ) / 2))..(Real.sqrt (N : ℝ) / 2),
            pref (s / Real.sqrt (N : ℝ)) * QFunc m p (s / Real.sqrt (N : ℝ)) ^ N := by
          have hcomp := intervalIntegral.smul_integral_comp_mul_left
            (f := fun t => pref t * QFunc m p t ^ N) (a := -(Real.sqrt (N : ℝ) / 2))
            (b := Real.sqrt (N : ℝ) / 2) ((Real.sqrt (N : ℝ))⁻¹)
          have h1 : (Real.sqrt (N : ℝ))⁻¹ * -(Real.sqrt (N : ℝ) / 2) = -1 / 2 := by
            field_simp [hsq_pos.ne']
          have h2 : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) / 2) = 1 / 2 := by
            field_simp [hsq_pos.ne']
          rw [h1, h2] at hcomp
          have hinv : Real.sqrt (N : ℝ) • (∫ x in (-1 / 2 : ℝ)..(1 / 2), pref x * QFunc m p x ^ N) =
              ∫ x in -(Real.sqrt (N : ℝ) / 2)..(Real.sqrt (N : ℝ) / 2),
                pref ((Real.sqrt (N : ℝ))⁻¹ * x) * QFunc m p ((Real.sqrt (N : ℝ))⁻¹ * x) ^ N := by
            rw [← hcomp, smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
          rw [hinv]
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [div_eq_inv_mul]
      _ = ∫ s : ℝ, fn N s := by
          rw [intervalIntegral.integral_of_le (by linarith),
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
  set M_pref : ℝ := Real.exp (1 / 2 - p.1) / (2 * Real.pi * m)
  have hpref_bd : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖pref t‖ ≤ M_pref := by
    intro t ht
    unfold pref
    rw [norm_div, Complex.norm_exp]
    have hre : (-(z0 + (t : ℂ))).re = -p.1 - t := by simp [z0]; ring
    rw [hre]
    have hexp_le : Real.exp (-p.1 - t) ≤ Real.exp (1 / 2 - p.1) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])
    have hden_ge : 2 * Real.pi * m ≤ ‖A - 1 + (t : ℂ)‖ := by
      have h1 := Complex.abs_im_le_norm (A - 1 + (t : ℂ))
      have h2 : (A - 1 + (t : ℂ)).im = -(2 * Real.pi * m + p.2) := by
        rw [hcexp]; simp
      rw [h2, abs_neg, abs_of_pos (by linarith [h2pi, hp.2.1])] at h1
      linarith [hp.2.1]
    exact div_le_div₀ (Real.exp_pos _).le hexp_le h2pi hden_ge
  let flim : ℝ → ℂ := fun s =>
    (Complex.exp (-z0) / (A - 1)) * Complex.exp (-(1 / (2 * (A - 1))) * (s : ℂ) ^ 2)
  have hbound_int : Integrable (fun s : ℝ => M_pref * Real.exp (-(κ / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < κ / 2)).const_mul M_pref
  have hdom : Tendsto (fun N : ℕ => ∫ s : ℝ, fn N s) atTop (𝓝 (∫ s : ℝ, flim s)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun s : ℝ => M_pref * Real.exp (-(κ / 2) * s ^ 2)) ?_ hbound_int ?_ ?_
    · intro N
      have hcont : Continuous (fun s : ℝ => pref (s / Real.sqrt (N : ℝ)) * QFunc m p (s / Real.sqrt (N : ℝ)) ^ N) := by
        have hdiv : Continuous (fun s : ℝ => s / Real.sqrt (N : ℝ)) := continuous_id.div_const _
        have hp_c : Continuous pref := by
          unfold pref
          exact (Complex.continuous_exp.comp (continuous_const.add Complex.continuous_ofReal).neg).div
            (continuous_const.add Complex.continuous_ofReal) (saddle_denom_ne_zero hm hp)
        have hq_c : Continuous (QFunc m p) := by
          unfold QFunc
          exact (continuous_const.sub (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).div
            (continuous_const.add Complex.continuous_ofReal) (saddle_denom_ne_zero hm hp)
        exact (hp_c.comp hdiv).mul ((hq_c.comp hdiv).pow N)
      exact (hcont.aestronglyMeasurable).indicator measurableSet_Ioc
    · intro N
      filter_upwards with s
      by_cases hs : s ∈ Set.Ioc (-(Real.sqrt (N : ℝ) / 2)) (Real.sqrt (N : ℝ) / 2)
      · dsimp only [fn]
        rw [Set.indicator_of_mem hs, norm_mul, norm_pow]
        have hN_pos : 0 < Real.sqrt (N : ℝ) := by linarith [hs.1, hs.2]
        have ht_le : |s / Real.sqrt (N : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos, abs_le]
          constructor <;> linarith [hs.1, hs.2]
        have hq1 := hQ_gauss (s / Real.sqrt (N : ℝ)) ht_le
        have hqN : ‖QFunc m p (s / Real.sqrt (N : ℝ))‖ ^ N ≤ Real.exp (-(κ / 2) * s ^ 2) := by
          have hsqN : (‖QFunc m p (s / Real.sqrt (N : ℝ))‖ ^ N) ^ 2 =
              (‖QFunc m p (s / Real.sqrt (N : ℝ))‖ ^ 2) ^ N := by ring
          have hexp2 : Real.exp (-(κ / 2) * s ^ 2) ^ 2 = Real.exp (-κ * s ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have hle_sq : (‖QFunc m p (s / Real.sqrt (N : ℝ))‖ ^ N) ^ 2 ≤ Real.exp (-(κ / 2) * s ^ 2) ^ 2 := by
            rw [hsqN, hexp2]
            have h1 := pow_le_pow_left₀ (sq_nonneg _) hq1 N
            rw [← Real.exp_nat_mul] at h1
            have hsq_eq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
            have hmul_eq : (N : ℝ) * (-κ * (s / Real.sqrt (N : ℝ)) ^ 2) = -κ * s ^ 2 := by
              rw [div_pow, hsq_eq]
              have hNne : (N : ℝ) ≠ 0 := by
                intro h0; rw [h0, Real.sqrt_zero] at hN_pos; linarith
              field_simp [hNne]
            rwa [hmul_eq] at h1
          have hnn1 : 0 ≤ ‖QFunc m p (s / Real.sqrt (N : ℝ))‖ ^ N := by positivity
          have hnn2 : 0 ≤ Real.exp (-(κ / 2) * s ^ 2) := (Real.exp_pos _).le
          nlinarith
        exact mul_le_mul (hpref_bd _ ht_le) hqN (by positivity) (by positivity)
      · dsimp only [fn]
        rw [Set.indicator_of_notMem hs, norm_zero]
        positivity
    · filter_upwards with s
      have hsq_top : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hmem_ev : ∀ᶠ N : ℕ in atTop, s ∈ Set.Ioc (-(Real.sqrt (N : ℝ) / 2)) (Real.sqrt (N : ℝ) / 2) := by
        have hgt : ∀ᶠ N : ℕ in atTop, 2 * (|s| + 1) ≤ Real.sqrt (N : ℝ) :=
          hsq_top.eventually_ge_atTop (2 * (|s| + 1))
        filter_upwards [hgt] with N hN
        have h1 := neg_abs_le s
        have h2 := le_abs_self s
        constructor <;> linarith
      have hpref_lim : Tendsto (fun N : ℕ => pref (s / Real.sqrt (N : ℝ))) atTop
          (𝓝 (Complex.exp (-z0) / (A - 1))) := by
        have hu : Tendsto (fun N : ℕ => s / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hsq_top
        have hcont : ContinuousAt pref 0 := by
          unfold pref
          exact (Complex.continuous_exp.comp (continuous_const.add Complex.continuous_ofReal).neg).continuousAt.div
            (continuous_const.add Complex.continuous_ofReal).continuousAt (by simpa using hA_ne)
        have h0 : Tendsto (fun N : ℕ => pref (s / Real.sqrt (N : ℝ))) atTop (𝓝 (pref 0)) :=
          hcont.tendsto.comp hu
        simpa [pref] using h0
      have hq_lim := QFunc_pow_tendsto hm hp s
      have hprod := hpref_lim.mul hq_lim
      have hflim_eq : Complex.exp (-z0) / (A - 1) * Complex.exp (-((s : ℂ) ^ 2 / (2 * (A - 1)))) = flim s := by
        dsimp only [flim, A]; congr 2; ring
      rw [hflim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [hmem_ev] with N hN
      dsimp only [fn]
      rw [Set.indicator_of_mem hN]
  have hgauss_eval : (∫ s : ℝ, flim s) =
      Complex.exp (-z0) * ((2 * Real.pi : ℂ) / (A - 1)) ^ ((1 : ℂ) / 2) := by
    dsimp only [flim]
    rw [integral_const_mul]
    set b : ℂ := 1 / (2 * (A - 1))
    have hA_re : 0 < (A - 1).re := by
      rw [hcexp]; simp [hp.1]
    have hb_re : 0 < b.re := by
      dsimp only [b]
      rw [one_div, Complex.inv_re]
      have h2re : (2 * (A - 1)).re = 2 * (A - 1).re := by simp
      have h2pos : 0 < Complex.normSq (2 * (A - 1)) :=
        Complex.normSq_pos.mpr (mul_ne_zero (by norm_num) hA_ne)
      rw [h2re]
      positivity
    have hg := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hg
    have hrew : (∫ s : ℝ, Complex.exp (-(1 / (2 * (A - 1))) * (s : ℂ) ^ 2)) =
        ((Real.pi : ℂ) / b) ^ ((1 : ℂ) / 2) := by
      convert hg using 2
    rw [hrew]
    have hpi_b : (Real.pi : ℂ) / b = (2 * Real.pi : ℂ) * (A - 1) := by
      dsimp only [b]; field_simp [hA_ne]
    rw [hpi_b]
    have h2pi_c : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_c.ne'
    have hprod_ne : (2 * Real.pi : ℂ) * (A - 1) ≠ 0 := mul_ne_zero h2pi_ne hA_ne
    have hdiv_ne : (2 * Real.pi : ℂ) / (A - 1) ≠ 0 := div_ne_zero h2pi_ne hA_ne
    have harg_w : |(A - 1).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hA_re)
    have hlog_mul : Complex.log ((2 * Real.pi : ℂ) * (A - 1)) =
        Complex.log (2 * Real.pi : ℂ) + Complex.log (A - 1) := by
      rw [Complex.log_mul h2pi_ne hA_ne]
      have harg2 : (2 * Real.pi : ℂ).arg = 0 := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.arg_ofReal_of_nonneg h2pi_c.le
      rw [harg2, zero_add]
      constructor <;> linarith [(abs_lt.mp harg_w).1, (abs_lt.mp harg_w).2, Real.pi_pos]
    have hlog_div : Complex.log ((2 * Real.pi : ℂ) / (A - 1)) =
        Complex.log (2 * Real.pi : ℂ) - Complex.log (A - 1) := by
      rw [div_eq_mul_inv, Complex.log_mul h2pi_ne (inv_ne_zero hA_ne)]
      · rw [Complex.log_inv]
        · ring
        · linarith [(abs_lt.mp harg_w).2, Real.pi_pos]
      · have harg2 : (2 * Real.pi : ℂ).arg = 0 := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
          exact Complex.arg_ofReal_of_nonneg h2pi_c.le
        have harg_inv : (A - 1)⁻¹.arg = -(A - 1).arg := by
          rw [Complex.arg_inv]
          have hne_pi : (A - 1).arg ≠ Real.pi := by linarith [(abs_lt.mp harg_w).2, Real.pi_pos]
          simp [hne_pi]
        rw [harg2, harg_inv, zero_add]
        constructor <;> linarith [(abs_lt.mp harg_w).1, (abs_lt.mp harg_w).2, Real.pi_pos]
    have hcpow_eq : ((2 * Real.pi : ℂ) * (A - 1)) ^ ((1 : ℂ) / 2) / (A - 1) =
        ((2 * Real.pi : ℂ) / (A - 1)) ^ ((1 : ℂ) / 2) := by
      rw [Complex.cpow_def_of_ne_zero hprod_ne, Complex.cpow_def_of_ne_zero hdiv_ne,
        hlog_mul, hlog_div, div_eq_iff hA_ne]
      conv_rhs => arg 2; rw [show A - 1 = Complex.exp (Complex.log (A - 1)) from (Complex.exp_log hA_ne).symm]
      rw [← Complex.exp_add]
      congr 1; ring
    calc Complex.exp (-z0) / (A - 1) * ((2 * Real.pi : ℂ) * (A - 1)) ^ ((1 : ℂ) / 2)
        = Complex.exp (-z0) * (((2 * Real.pi : ℂ) * (A - 1)) ^ ((1 : ℂ) / 2) / (A - 1)) := by ring
      _ = _ := by rw [hcpow_eq]
  rw [hgauss_eval] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (hchange N hN).symm

lemma piece3_left_tendsto_zero {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
        (∫ t in Set.Ioc (-1 : ℝ) (-1 / 2), integrandJ m N (z0 + (t : ℂ))))
      atTop (𝓝 0) := by
  intro z0
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have hcexp := saddle_cexp hp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  set A : ℂ := Complex.exp z0
  set M : ℝ := (‖A - 1‖ + 1) ^ 2
  have hM_pos : 0 < M := by positivity
  have hM_ge : 1 ≤ M := by
    have h1 : 1 ≤ ‖A - 1‖ + 1 := by linarith [norm_nonneg (A - 1)]
    dsimp only [M]; nlinarith
  set ρ : ℝ := Real.sqrt (1 - 1 / (8 * M))
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have : 0 < 1 / (8 * M) := by positivity
    linarith
  set C : ℝ := (1 / 2 : ℝ) * (Real.exp (1 - p.1) / (2 * Real.pi * m))
  refine squeeze_zero_norm (fun N => ?_) (tendsto_sqrt_mul_pow_zero hρ0 hρ1 C)
  have hsub_eq : ∀ t : ℝ,
      Complex.exp ((N : ℂ) * z0) * integrandJ m N (z0 + (t : ℂ)) =
        (Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ))) * QFunc m p t ^ N := by
    intro t
    unfold integrandJ
    have hden : z0 + (t : ℂ) - 2 * Real.pi * m * I = A - 1 + (t : ℂ) := by
      rw [hcexp]; dsimp only [z0]; push_cast; ring
    rw [hden, ← QFunc_eq hp t, mul_pow, ← Complex.exp_nat_mul]
    ring
  rw [mul_assoc, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioc fun t _ => hsub_eq t,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hbd : ∀ t ∈ Set.uIoc (-1 : ℝ) (-1 / 2),
      ‖(Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ))) * QFunc m p t ^ N‖ ≤
        (Real.exp (1 - p.1) / (2 * Real.pi * m)) * ρ ^ N := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at ht
    have hden_ne : A - 1 + (t : ℂ) ≠ 0 := saddle_denom_ne_zero hm hp t
    have hden_pos : 0 < ‖A - 1 + (t : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
    have hden_le : ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ M := by
      have htri : ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + 1 := by
        calc ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ = ‖A - 1‖ + |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖A - 1‖ + 1 := by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h1 : 1 / 8 ≤ Real.exp (-t) - (1 - t) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ -t by linarith [ht.2]) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith [ht.2]
    have h2 : 1 ≤ 2 * p.1 + 1 + t - Real.exp (-t) := by
      have he_le : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [ht.1])
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith [ht.1]
    have hsub := QFunc_norm_sq_sub hp t
    have hQsq : ‖QFunc m p t‖ ^ 2 ≤ ρ ^ 2 := by
      unfold QFunc
      rw [norm_div, div_pow, div_le_iff₀ hden_pos]
      have hρsq : ρ ^ 2 = 1 - 1 / (8 * M) := Real.sq_sqrt (by
        have : 1 / (8 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith)
      rw [hρsq]
      have hle1 : 1 / (8 * M) * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ 1 / 8 := by
        have : 1 / (8 * M) * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ 1 / (8 * M) * M := by gcongr
        have hsim : 1 / (8 * M) * M = 1 / 8 := by field_simp [hM_pos.ne']
        linarith
      nlinarith
    have hQ : ‖QFunc m p t‖ ≤ ρ := by nlinarith [norm_nonneg (QFunc m p t)]
    have hpref : ‖Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ))‖ ≤
        Real.exp (1 - p.1) / (2 * Real.pi * m) := by
      rw [norm_div, Complex.norm_exp]
      have hre : (-(z0 + (t : ℂ))).re = -p.1 - t := by simp [z0]; ring
      rw [hre]
      have hexp_le : Real.exp (-p.1 - t) ≤ Real.exp (1 - p.1) :=
        Real.exp_le_exp.mpr (by linarith [ht.1])
      have hden_ge : 2 * Real.pi * m ≤ ‖A - 1 + (t : ℂ)‖ := by
        have h1 := Complex.abs_im_le_norm (A - 1 + (t : ℂ))
        have h2 : (A - 1 + (t : ℂ)).im = -(2 * Real.pi * m + p.2) := by
          rw [hcexp]; simp
        rw [h2, abs_neg, abs_of_pos (by linarith [h2pi, hp.2.1])] at h1
        linarith [hp.2.1]
      exact div_le_div₀ (Real.exp_pos _).le hexp_le h2pi hden_ge
    rw [norm_mul, norm_pow]
    exact mul_le_mul hpref (pow_le_pow_left₀ (norm_nonneg _) hQ N) (by positivity) (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hlen : |(-1 / 2 : ℝ) - (-1)| = 1 / 2 := by norm_num
  rw [hlen] at hint
  calc Real.sqrt (N : ℝ) * ‖∫ t in (-1 : ℝ)..(-1 / 2),
          Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ)) * QFunc m p t ^ N‖
      ≤ Real.sqrt (N : ℝ) * ((Real.exp (1 - p.1) / (2 * Real.pi * m)) * ρ ^ N * (1 / 2)) := by
        gcongr
    _ = Real.sqrt (N : ℝ) * ρ ^ N * C := by dsimp only [C]; ring

lemma piece3_right_tendsto_zero {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
        (∫ t in Set.Ioi (1 / 2 : ℝ), integrandJ m N (z0 + (t : ℂ))))
      atTop (𝓝 0) := by
  intro z0
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have hcexp := saddle_cexp hp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2pi : 0 < 2 * Real.pi * m := by positivity
  set A : ℂ := Complex.exp z0
  set T : ℝ := 2 * (‖A‖ + 1)
  have hT_pos : 0 < T := by positivity
  set M : ℝ := (‖A - 1‖ + T) ^ 2
  have hM_ge : 1 ≤ M := by
    have h1 : 1 ≤ ‖A - 1‖ + T := by
      dsimp only [T]; linarith [norm_nonneg (A - 1), norm_nonneg A]
    dsimp only [M]; nlinarith
  have hM_pos : 0 < M := by linarith
  set ρ : ℝ := max (Real.sqrt (1 - 1 / (16 * M))) (1 / 2)
  have hρ0 : 0 ≤ ρ := le_trans (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := by
    refine max_lt ?_ (by norm_num)
    rw [Real.sqrt_lt' (by norm_num)]
    have h16 : 0 < 1 / (16 * M) := by positivity
    linarith
  have hQ_bd : ∀ t : ℝ, 1 / 2 < t → ‖QFunc m p t‖ ≤ ρ := by
    intro t ht
    by_cases htT : t ≤ T
    · refine le_trans ?_ (le_max_left _ _)
      have hden_ne : A - 1 + (t : ℂ) ≠ 0 := saddle_denom_ne_zero hm hp t
      have hden_pos : 0 < ‖A - 1 + (t : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
      have hden_le : ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ M := by
        have htri : ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + T := by
          calc ‖A - 1 + (t : ℂ)‖ ≤ ‖A - 1‖ + ‖(t : ℂ)‖ := norm_add_le _ _
            _ = ‖A - 1‖ + |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖A - 1‖ + T := by rw [abs_of_pos (by linarith)]; linarith
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h1 : 1 / 16 ≤ Real.exp (-t) - (1 - t) := by
        have hmono : MonotoneOn (fun u : ℝ => Real.exp (-u) - (1 - u)) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact ((Real.continuous_exp.comp continuous_neg).sub (continuous_const.sub continuous_id)).continuousOn
          · intro u _
            exact ((Real.differentiableAt_exp.comp u differentiableAt_id.neg).sub
              ((differentiableAt_const 1).sub differentiableAt_id)).differentiableWithinAt
          · intro u hu
            rw [interior_Ici] at hu
            have hd : HasDerivAt (fun x : ℝ => Real.exp (-x) - (1 - x)) (1 - Real.exp (-u)) u := by
              have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
                (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
              have h2 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
                (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
              have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x) - (1 - x))
                  (Real.exp (-u) * (-1) - (0 - 1)) u := h1.sub h2
              convert h3 using 1; ring
            rw [hd.deriv]
            have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.out])
            linarith
        have hhalf : 1 / 16 ≤ Real.exp (-(1 / 2 : ℝ)) - (1 - 1 / 2) := by
          have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hlt : Real.exp (1 / 2 : ℝ) < 16 / 9 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have hinv : 9 / 16 < Real.exp (-(1 / 2 : ℝ)) := by
            rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            linarith
          linarith
        exact hhalf.trans (hmono (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) ht.le)
      have h2 : 1 ≤ 2 * p.1 + 1 + t - Real.exp (-t) := by
        have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have hsub := QFunc_norm_sq_sub hp t
      have hQsq : ‖QFunc m p t‖ ^ 2 ≤ Real.sqrt (1 - 1 / (16 * M)) ^ 2 := by
        unfold QFunc
        rw [norm_div, div_pow, div_le_iff₀ hden_pos]
        have h16_le : 1 / (16 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        rw [Real.sq_sqrt (by linarith)]
        have hle1 : 1 / (16 * M) * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ 1 / 16 := by
          have : 1 / (16 * M) * ‖A - 1 + (t : ℂ)‖ ^ 2 ≤ 1 / (16 * M) * M := by gcongr
          have hsim : 1 / (16 * M) * M = 1 / 16 := by field_simp [hM_pos.ne']
          linarith
        nlinarith
      nlinarith [norm_nonneg (QFunc m p t), Real.sqrt_nonneg (1 - 1 / (16 * M))]
    · push Not at htT
      refine le_trans ?_ (le_max_right _ _)
      unfold QFunc
      rw [norm_div]
      have hnum : ‖A - Complex.exp (-(t : ℂ))‖ ≤ ‖A‖ + 1 := by
        calc ‖A - Complex.exp (-(t : ℂ))‖ ≤ ‖A‖ + ‖Complex.exp (-(t : ℂ))‖ := norm_sub_le _ _
          _ = ‖A‖ + Real.exp (-t) := by congr 1; rw [Complex.norm_exp]; simp
          _ ≤ ‖A‖ + 1 := by linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
      have hden : 2 * (‖A‖ + 1) ≤ ‖A - 1 + (t : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (A - 1 + (t : ℂ))
        have hre : (A - 1 + (t : ℂ)).re = p.1 + t := by rw [hcexp]; simp
        rw [hre, abs_of_pos (by linarith)] at h1
        dsimp only [T] at htT
        linarith
      have hden_pos' : 0 < ‖A - 1 + (t : ℂ)‖ := by linarith [norm_nonneg A]
      rw [div_le_iff₀ hden_pos']
      linarith
  set C : ℝ := (Real.exp (-p.1) / (2 * Real.pi * m)) * Real.exp (-1 / 2)
  refine squeeze_zero_norm (fun N => ?_) (tendsto_sqrt_mul_pow_zero hρ0 hρ1 C)
  have hsub_eq : ∀ t : ℝ,
      Complex.exp ((N : ℂ) * z0) * integrandJ m N (z0 + (t : ℂ)) =
        (Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ))) * QFunc m p t ^ N := by
    intro t
    unfold integrandJ
    have hden : z0 + (t : ℂ) - 2 * Real.pi * m * I = A - 1 + (t : ℂ) := by
      rw [hcexp]; dsimp only [z0]; push_cast; ring
    rw [hden, ← QFunc_eq hp t, mul_pow, ← Complex.exp_nat_mul]
    ring
  rw [mul_assoc, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi fun t _ => hsub_eq t]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hint_exp : IntegrableOn (fun t : ℝ => (Real.exp (-p.1) / (2 * Real.pi * m) * ρ ^ N) * Real.exp (-t)) (Set.Ioi (1 / 2)) := by
    have he : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (1 / 2)) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (1 / 2)
    exact he.const_mul _
  have hnorm_le : ‖∫ t in Set.Ioi (1 / 2 : ℝ),
      Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ)) * QFunc m p t ^ N‖ ≤
      ∫ t in Set.Ioi (1 / 2 : ℝ), (Real.exp (-p.1) / (2 * Real.pi * m) * ρ ^ N) * Real.exp (-t) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_exp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_div, norm_pow, Complex.norm_exp]
    have hre : (-(z0 + (t : ℂ))).re = -p.1 - t := by simp [z0]; ring
    rw [hre, show -p.1 - t = -p.1 + (-t) by ring, Real.exp_add]
    have hden_ge : 2 * Real.pi * m ≤ ‖A - 1 + (t : ℂ)‖ := by
      have h1 := Complex.abs_im_le_norm (A - 1 + (t : ℂ))
      have h2 : (A - 1 + (t : ℂ)).im = -(2 * Real.pi * m + p.2) := by
        rw [hcexp]; simp
      rw [h2, abs_neg, abs_of_pos (by linarith [h2pi, hp.2.1])] at h1
      linarith [hp.2.1]
    have h1 : Real.exp (-p.1) * Real.exp (-t) / ‖A - 1 + (t : ℂ)‖ ≤
        Real.exp (-p.1) * Real.exp (-t) / (2 * Real.pi * m) :=
      div_le_div_of_nonneg_left (by positivity) h2pi hden_ge
    have h2 : ‖QFunc m p t‖ ^ N ≤ ρ ^ N := pow_le_pow_left₀ (norm_nonneg _) (hQ_bd t ht) N
    calc Real.exp (-p.1) * Real.exp (-t) / ‖A - 1 + (t : ℂ)‖ * ‖QFunc m p t‖ ^ N
        ≤ Real.exp (-p.1) * Real.exp (-t) / (2 * Real.pi * m) * ρ ^ N :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp (-p.1) / (2 * Real.pi * m) * ρ ^ N * Real.exp (-t) := by ring
  have heval : (∫ t in Set.Ioi (1 / 2 : ℝ), Real.exp (-t)) = Real.exp (-1 / 2) := by
    have h := integral_exp_mul_Ioi (a := -1) (by norm_num) (1 / 2)
    rw [show (-1 / 2 : ℝ) = -(2⁻¹ : ℝ) by norm_num]
    simpa [neg_one_mul, div_neg, div_one, neg_neg] using h
  rw [integral_const_mul, heval] at hnorm_le
  calc Real.sqrt (N : ℝ) * ‖∫ t in Set.Ioi (1 / 2 : ℝ),
          Complex.exp (-(z0 + (t : ℂ))) / (A - 1 + (t : ℂ)) * QFunc m p t ^ N‖
      ≤ Real.sqrt (N : ℝ) * (Real.exp (-p.1) / (2 * Real.pi * m) * ρ ^ N * Real.exp (-1 / 2)) := by
        gcongr
    _ = Real.sqrt (N : ℝ) * ρ ^ N * C := by dsimp only [C]; ring

lemma J_asymptotic {m : ℕ} (hm : 1 ≤ m) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    let z0 : ℂ := (p.1 : ℂ) - (p.2 : ℂ) * I
    Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) * J m N) atTop
      (𝓝 (Complex.exp (-z0) * ((2 * Real.pi : ℂ) / (Complex.exp z0 - 1)) ^ ((1 : ℂ) / 2))) := by
  intro z0
  have hx2 : 2 < p.1 := saddle_x_gt_two hm hp
  have ha : 0 < p.1 - 1 := by linarith
  have hdecomp : ∀ N : ℕ,
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) * J m N =
        Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
          (∫ x in (0 : ℝ)..(p.1 - 1), integrandJ m N (x : ℂ)) -
        I * (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
          (∫ s in (-p.2)..(0 : ℝ), integrandJ m N (((p.1 - 1 : ℝ) : ℂ) + (s : ℂ) * I))) +
        Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
          (∫ t in Set.Ioc (-1 : ℝ) (-1 / 2), integrandJ m N (z0 + (t : ℂ))) +
        Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
          (∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), integrandJ m N (z0 + (t : ℂ))) +
        Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z0) *
          (∫ t in Set.Ioi (1 / 2 : ℝ), integrandJ m N (z0 + (t : ℂ))) := by
    intro N
    have hshift := J_contour_shift hm N ha hp.2.1
    have htrans : (∫ x in Set.Ioi (p.1 - 1), integrandJ m N ((x : ℂ) - (p.2 : ℂ) * I)) =
        ∫ t in Set.Ioi (-1 : ℝ), integrandJ m N (z0 + (t : ℂ)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_add_left_eq_self _ p.1]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioi (-1 : ℝ)
      · have hx : p.1 + t ∈ Set.Ioi (p.1 - 1) := by simp only [Set.mem_Ioi] at ht ⊢; linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem ht]
        congr 1; dsimp only [z0]; push_cast; ring
      · have hx : p.1 + t ∉ Set.Ioi (p.1 - 1) := by simp only [Set.mem_Ioi] at ht ⊢; linarith
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem ht]
    have hint3 : IntegrableOn (fun t : ℝ => integrandJ m N (z0 + (t : ℂ))) (Set.Ioi (-1 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ =>
          (Real.exp (-p.1) / (2 * Real.pi * m) * (2 / (2 * Real.pi * m)) ^ N) * Real.exp (-t))
          (Set.Ioi (-1 : ℝ)) := by
        have he : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi (-1 : ℝ)) := by
          simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (-1)
        exact he.const_mul _
      refine hdom.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ => integrandJ m N (z0 + (t : ℂ))) (Set.Ioi (-1 : ℝ)) := by
          have hmap : Continuous (fun t : ℝ => z0 + (t : ℂ)) := continuous_const.add Complex.continuous_ofReal
          refine (integrandJ_differentiableOn hm N).continuousOn.comp hmap.continuousOn ?_
          intro t _; simp [z0, hp.2.1.le]
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hre : 0 ≤ (z0 + (t : ℂ)).re := by simp [z0]; linarith [ht.out]
        have him : (z0 + (t : ℂ)).im ≤ 0 := by simp [z0, hp.2.1.le]
        have hbd := integrandJ_norm_bound hm N hre him
        have hre_eq : -(z0 + (t : ℂ)).re = -p.1 + (-t) := by simp [z0]; ring
        rw [hre_eq, Real.exp_add] at hbd
        calc ‖integrandJ m N (z0 + (t : ℂ))‖
            ≤ Real.exp (-p.1) * Real.exp (-t) / (2 * Real.pi * m) * (2 / (2 * Real.pi * m)) ^ N := hbd
          _ = Real.exp (-p.1) / (2 * Real.pi * m) * (2 / (2 * Real.pi * m)) ^ N * Real.exp (-t) := by ring
    have hsplit3 : (∫ t in Set.Ioi (-1 : ℝ), integrandJ m N (z0 + (t : ℂ))) =
        (∫ t in Set.Ioc (-1 : ℝ) (-1 / 2), integrandJ m N (z0 + (t : ℂ))) +
        (∫ t in Set.Ioc (-1 / 2 : ℝ) (1 / 2), integrandJ m N (z0 + (t : ℂ))) +
        (∫ t in Set.Ioi (1 / 2 : ℝ), integrandJ m N (z0 + (t : ℂ))) := by
      have u1 : Set.Ioi (-1 : ℝ) = Set.Ioc (-1) (-1 / 2) ∪ Set.Ioi (-1 / 2) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
      have u2 : Set.Ioi (-1 / 2 : ℝ) = Set.Ioc (-1 / 2) (1 / 2) ∪ Set.Ioi (1 / 2) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
      rw [u1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint3.mono_set Set.Ioc_subset_Ioi_self) (hint3.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
      have hint3' : IntegrableOn (fun t : ℝ => integrandJ m N (z0 + (t : ℂ))) (Set.Ioi (-1 / 2 : ℝ)) :=
        hint3.mono_set (Set.Ioi_subset_Ioi (by norm_num))
      rw [u2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint3'.mono_set Set.Ioc_subset_Ioi_self) (hint3'.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
      ring
    rw [hshift, htrans, hsplit3]
    ring
  simp_rw [hdecomp]
  have h1 := piece1_tendsto_zero hm hp
  have h2 := (piece2_tendsto_zero hm hp).const_mul I
  rw [mul_zero] at h2
  have h3 := piece3_left_tendsto_zero hm hp
  have h4 := piece3_local_tendsto hm hp
  have h5 := piece3_right_tendsto_zero hm hp
  have htot := (((h1.sub h2).add h3).add h4).add h5
  simpa only [sub_zero, zero_add, add_zero] using htot

-- =========================================================================
-- Section 6: Connecting remainder m k N to J m N and deriving limsup
-- =========================================================================

lemma remainder_eq_J_plus_H {m k N : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    remainder m k N =
      2 * (((2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)) * J m N).re +
      ((-1 : ℝ) ^ N / ((k - 1).factorial * (N.factorial : ℝ) * (m : ℝ) ^ N)) *
        (∫ t in Set.Ioi (0 : ℝ), iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hfac_k : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac_N : (N.factorial : ℝ) ≠ 0 := by positivity
  -- Rewrite remainder as complex real-part integral
  have hrem_c : remainder m k N =
      (1 / ((k - 1).factorial * (N.factorial : ℝ) * (m : ℝ) ^ N)) *
        (∫ t in Set.Ioi (0 : ℝ),
          (((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ))).re := by
    rw [remainder_eq_sum_integral hk]
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        (t ^ (k - 1) / (Real.exp t - 1)) *
          ∑ j ∈ range (N + 1), w N j * Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)) =
        (1 / ((N.factorial : ℝ) * (m : ℝ) ^ N)) *
          (((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)).re := by
      intro t _
      rw [← iteratedDeriv_N_kernelP hm N t]
      have hre : (((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)).re =
          (t ^ (k - 1) / (Real.exp t - 1)) * iteratedDeriv N (kernelP m N) t := by
        have hcoe : ((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) =
            (((t ^ (k - 1) / (Real.exp t - 1)) * iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) := by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_pow]
          push_cast; rfl
        rw [hcoe, Complex.ofReal_re]
      rw [hre]
      field_simp [hfac_N, hm_ne]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hre_int : (∫ t in Set.Ioi (0 : ℝ),
        (((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
          ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)).re) =
        (∫ t in Set.Ioi (0 : ℝ),
          (((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ))).re := by
      have hi : IntegrableOn (fun t : ℝ =>
          ((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
            ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
        obtain ⟨C, hC, hbd⟩ := iteratedDeriv_kernelP_bound m N N
        have hdom := (integrable_zeta_kernel hk).const_mul C
        refine hdom.mono' ?_ ?_
        · have hm1 : Measurable (fun t : ℝ => (t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) :=
            (Complex.measurable_ofReal.pow_const _).div
              ((Complex.measurable_exp.comp Complex.measurable_ofReal).sub measurable_const)
          have hP_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) (kernelP m N) := by
            unfold kernelP
            have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Real.exp (-(m : ℝ) * t)) :=
              Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
            exact h1.mul ((contDiff_const.sub h1).pow N)
          have hm2 : Measurable (fun t : ℝ => ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (hP_sm.continuous_iteratedDeriv N (by simp)).measurable
          exact (hm1.mul hm2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hcoe : ((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) *
              ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) =
              (((t ^ (k - 1) / (Real.exp t - 1)) * iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) := by
            rw [← Complex.ofReal_exp, ← Complex.ofReal_pow]; push_cast; rfl
          rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hpos : 0 < t ^ (k - 1) / (Real.exp t - 1) := by
            have ht0 : 0 < t := ht
            have hden : 0 < Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
            positivity
          rw [abs_of_pos hpos]
          have he1 : Real.exp (-(m : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
          have hb1 : |iteratedDeriv N (kernelP m N) t| ≤ C := by
            have := hbd t ht.out.le
            nlinarith
          nlinarith
      exact Complex.reCLM.integral_comp_comm hi
    rw [hre_int]
    field_simp [hfac_k, hfac_N, hm_ne]
  -- Split g_k(t) = poleTerm(2piI) + poleTerm(-2piI) + hHol k t on Ioi 0
  have hsplit_fun : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((t : ℂ) ^ (k - 1) / (Complex.exp (t : ℂ) - 1)) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) =
        poleTerm (2 * Real.pi * I) k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) +
        poleTerm (-(2 * Real.pi * I)) k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) +
        hHol k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) := by
    intro t ht
    have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hp : (t : ℂ) ≠ 2 * Real.pi * I := by
      intro h; have := congrArg Complex.im h; simp at this
    have hmn : (t : ℂ) ≠ -(2 * Real.pi * I) := by
      intro h; have := congrArg Complex.im h; simp at this
    rw [hHol_eq_hRaw h0 hp hmn]
    unfold hRaw
    ring
  -- Smoothness and polynomial bounds for poleTerm a k (t : ℂ) when a.im ≠ 0
  have hpole_ibp : ∀ (a : ℂ), a.im ≠ 0 →
      (∫ t in Set.Ioi (0 : ℝ), poleTerm a k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) =
        (N.factorial : ℂ) * a ^ (k - 1) *
          ∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - a) ^ (N + 1) := by
    intro a ha
    have hne : ∀ t : ℝ, (t : ℂ) - a ≠ 0 := by
      intro t h; have := congrArg Complex.im h; simp at this; exact ha this
    have hsm : ContDiff ℝ N (fun t : ℝ => poleTerm a k (t : ℂ)) := by
      have hfun : (fun t : ℝ => poleTerm a k (t : ℂ)) = fun t : ℝ => a ^ (k - 1) * ((t : ℂ) - a)⁻¹ := by
        ext t; unfold poleTerm; rw [div_eq_mul_inv]
      rw [hfun]
      exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.sub contDiff_const).fun_inv hne)
    have hderiv_pole : ∀ r (t : ℝ),
        iteratedDeriv r (fun s : ℝ => poleTerm a k (s : ℂ)) t =
          a ^ (k - 1) * ((-1 : ℂ) ^ r * (r.factorial : ℂ) / ((t : ℂ) - a) ^ (r + 1)) := by
      intro r t
      have hfun : (fun s : ℝ => poleTerm a k (s : ℂ)) = fun s : ℝ => a ^ (k - 1) * ((s : ℂ) - a)⁻¹ := by
        ext s; unfold poleTerm; rw [div_eq_mul_inv]
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub_complex ha]
    have hpoly : ∀ r ≤ N, ∃ C K, 0 ≤ C ∧ ∀ t ≥ 0,
        ‖iteratedDeriv r (fun s : ℝ => poleTerm a k (s : ℂ)) t‖ ≤ C * (1 + t) ^ K := by
      intro r _
      refine ⟨‖a ^ (k - 1)‖ * (r.factorial : ℝ) / |a.im| ^ (r + 1), 0, by positivity, fun t _ => ?_⟩
      simp only [hderiv_pole, pow_zero, mul_one, norm_mul, norm_div, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, Complex.norm_natCast]
      have hden : |a.im| ≤ ‖(t : ℂ) - a‖ := by
        have h1 := Complex.abs_im_le_norm ((t : ℂ) - a)
        simpa using h1
      have haim : 0 < |a.im| := abs_pos.mpr ha
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (pow_pos haim _) (pow_le_pow_left₀ haim.le hden _))
        (by positivity)
    rw [ibp_iterated hm hsm hpoly]
    simp_rw [hderiv_pole N]
    have hrew : ∀ t : ℝ,
        a ^ (k - 1) * ((-1 : ℂ) ^ N * (N.factorial : ℂ) / ((t : ℂ) - a) ^ (N + 1)) * ((kernelP m N t : ℝ) : ℂ) =
        ((-1 : ℂ) ^ N * (N.factorial : ℂ) * a ^ (k - 1)) * (((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - a) ^ (N + 1)) := by
      intro t; ring
    simp_rw [hrew, integral_const_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  -- Smoothness and polynomial bounds for hHol k (t : ℂ)
  have hh_sm : ContDiff ℝ N (fun t : ℝ => hHol k (t : ℂ)) := by
    have hC : ContDiffOn ℂ ⊤ (hHol k) strip4Pi := (hHol_differentiableOn hk).contDiffOn isOpen_strip4Pi
    have hR : ContDiffOn ℝ ⊤ (hHol k) strip4Pi := hC.restrict_scalars ℝ
    have hofR : ContDiff ℝ (N : ℕ∞) (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    refine (hR.of_le le_top).comp_contDiff hofR fun t => ?_
    simp [strip4Pi]; positivity
  have hh_deriv : ∀ r (t : ℝ),
      iteratedDeriv r (fun s : ℝ => hHol k (s : ℂ)) t = iteratedDeriv r (hHol k) (t : ℂ) :=
    iteratedDeriv_comp_ofReal_eq isOpen_strip4Pi (fun t => by simp [strip4Pi]; positivity)
      (hHol_differentiableOn hk)
  have hh_poly : ∀ r ≤ N, ∃ C K, 0 ≤ C ∧ ∀ t ≥ 0,
      ‖iteratedDeriv r (fun s : ℝ => hHol k (s : ℂ)) t‖ ≤ C * (1 + t) ^ K := by
    obtain ⟨C, hC, hbd⟩ := hHol_cauchy_bound hk
    intro r _
    refine ⟨(r.factorial : ℝ) * C / ((7 / 2 : ℝ) * Real.pi) ^ r, k - 1, by positivity, fun t ht => ?_⟩
    rw [hh_deriv r t]
    have h1 := hbd r t ht
    calc ‖iteratedDeriv r (hHol k) (t : ℂ)‖
        ≤ (r.factorial : ℝ) * (C * (1 + t) ^ (k - 1)) / ((7 / 2 : ℝ) * Real.pi) ^ r := h1
      _ = (r.factorial : ℝ) * C / ((7 / 2 : ℝ) * Real.pi) ^ r * (1 + t) ^ (k - 1) := by ring
  have hh_ibp := ibp_iterated hm hh_sm hh_poly
  simp_rw [hh_deriv N] at hh_ibp
  -- Integrability of the three pieces to split the integral
  have hint_piece : ∀ (f : ℝ → ℂ), Continuous f →
      (∃ C K, 0 ≤ C ∧ ∀ t ≥ 0, ‖f t‖ ≤ C * (1 + t) ^ K) →
      IntegrableOn (fun t : ℝ => f t * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro f hfc ⟨C1, K, hC1, hbd1⟩
    obtain ⟨C2, hC2, hbd2⟩ := iteratedDeriv_kernelP_bound m N N
    have hP_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) (kernelP m N) := by
      unfold kernelP
      have h1 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ => Real.exp (-(m : ℝ) * t)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      exact h1.mul ((contDiff_const.sub h1).pow N)
    refine ((integrableOn_one_add_pow_mul_exp_neg hm K).const_mul (C1 * C2)).mono' ?_ ?_
    · exact (hfc.mul (Complex.continuous_ofReal.comp (hP_sm.continuous_iteratedDeriv N le_top))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ht0 : (0 : ℝ) < t := ht
      calc ‖f t‖ * |iteratedDeriv N (kernelP m N) t|
          ≤ (C1 * (1 + t) ^ K) * (C2 * Real.exp (-(m : ℝ) * t)) :=
            mul_le_mul (hbd1 t ht0.le) (hbd2 t ht0.le) (abs_nonneg _) (by positivity)
        _ = C1 * C2 * ((1 + t) ^ K * Real.exp (-(m : ℝ) * t)) := by ring
  have haim_pos : (2 * Real.pi * I).im ≠ 0 := by simp
  have haim_neg : (-(2 * Real.pi * I)).im ≠ 0 := by simp
  have hint_p1 : IntegrableOn (fun t : ℝ => poleTerm (2 * Real.pi * I) k (t : ℂ) *
      ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine hint_piece _ ?_ ⟨‖(2 * Real.pi * I) ^ (k - 1)‖ / (2 * Real.pi), 0, by positivity, fun t _ => ?_⟩
    · unfold poleTerm
      exact continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
        (fun t h => haim_pos (by have := congrArg Complex.im h; simp at this))
    · unfold poleTerm
      rw [pow_zero, mul_one, norm_div]
      have hden : 2 * Real.pi ≤ ‖(t : ℂ) - 2 * Real.pi * I‖ := by
        have := Complex.abs_im_le_norm ((t : ℂ) - 2 * Real.pi * I)
        simpa [abs_of_pos Real.pi_pos] using this
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
  have hint_p2 : IntegrableOn (fun t : ℝ => poleTerm (-(2 * Real.pi * I)) k (t : ℂ) *
      ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine hint_piece _ ?_ ⟨‖(-(2 * Real.pi * I)) ^ (k - 1)‖ / (2 * Real.pi), 0, by positivity, fun t _ => ?_⟩
    · unfold poleTerm
      exact continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
        (fun t h => haim_neg (by have := congrArg Complex.im h; simp at this))
    · unfold poleTerm
      rw [pow_zero, mul_one, norm_div]
      have hden : 2 * Real.pi ≤ ‖(t : ℂ) - -(2 * Real.pi * I)‖ := by
        have := Complex.abs_im_le_norm ((t : ℂ) - -(2 * Real.pi * I))
        simpa [abs_of_pos Real.pi_pos] using this
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
  have hint_h : IntegrableOn (fun t : ℝ => hHol k (t : ℂ) *
      ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) := by
    obtain ⟨C, K, hC, hbd⟩ := hh_poly 0 (Nat.zero_le N)
    refine hint_piece _ (hh_sm.continuous) ⟨C, K, hC, fun t ht => by simpa using hbd t ht⟩
  -- Relate the two pole integrals to J m N and conj (J m N) via substitution z = m * t!
  have hpole_to_J : (∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - 2 * Real.pi * I) ^ (N + 1)) =
      (m : ℂ) ^ N * J m N := by
    unfold J
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun z : ℝ => integrandJ m N (z : ℂ)) (a := 0) hm_pos
    rw [mul_zero] at hcomp
    have hsmul : (m : ℝ) • (∫ t in Set.Ioi (0 : ℝ), integrandJ m N (((m : ℝ) * t : ℝ) : ℂ)) =
        ∫ z in Set.Ioi (0 : ℝ), integrandJ m N (z : ℂ) := by
      rw [hcomp, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    rw [← hsmul, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold integrandJ FKernel kernelP
    push_cast
    have hden : (m : ℂ) * (t : ℂ) - 2 * Real.pi * (m : ℂ) * I = (m : ℂ) * ((t : ℂ) - 2 * Real.pi * I) := by ring
    rw [hden, div_pow, mul_pow, pow_succ, neg_mul]
    have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm_ne
    have hne : (t : ℂ) - 2 * Real.pi * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp [hm_c, hne]
  have hpole_conj :
      ((-(2 * Real.pi * I)) ^ (k - 1) *
        ∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - -(2 * Real.pi * I)) ^ (N + 1)).re =
      ((2 * Real.pi * I) ^ (k - 1) *
        ∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - 2 * Real.pi * I) ^ (N + 1)).re := by
    have hconj_int : (∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - -(2 * Real.pi * I)) ^ (N + 1)) =
        starRingEnd ℂ (∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - 2 * Real.pi * I) ^ (N + 1)) := by
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp [map_div₀, map_pow, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    have hconj_a : (-(2 * Real.pi * I)) ^ (k - 1) = starRingEnd ℂ ((2 * Real.pi * I) ^ (k - 1)) := by
      simp [map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj_int, hconj_a, ← map_mul, Complex.conj_re]
  -- Assemble!
  have hint_p12 : IntegrableOn (fun t : ℝ =>
      poleTerm (2 * Real.pi * I) k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ) +
      poleTerm (-(2 * Real.pi * I)) k (t : ℂ) * ((iteratedDeriv N (kernelP m N) t : ℝ) : ℂ)) (Set.Ioi 0) :=
    hint_p1.add hint_p2
  rw [hrem_c, setIntegral_congr_fun measurableSet_Ioi hsplit_fun,
    integral_add hint_p12 hint_h, integral_add hint_p1 hint_p2,
    hpole_ibp (2 * Real.pi * I) haim_pos, hpole_ibp (-(2 * Real.pi * I)) haim_neg, hh_ibp]
  simp only [Complex.add_re]
  have hre_p1 : ((N.factorial : ℂ) * (2 * Real.pi * I) ^ (k - 1) *
      ∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - 2 * Real.pi * I) ^ (N + 1)).re =
      (N.factorial : ℝ) * (m : ℝ) ^ N * ((2 * Real.pi * I) ^ (k - 1) * J m N).re := by
    rw [hpole_to_J]
    have hmul : (N.factorial : ℂ) * (2 * Real.pi * I) ^ (k - 1) * ((m : ℂ) ^ N * J m N) =
        (((N.factorial : ℝ) * (m : ℝ) ^ N : ℝ) : ℂ) * ((2 * Real.pi * I) ^ (k - 1) * J m N) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  have hre_p2 : ((N.factorial : ℂ) * (-(2 * Real.pi * I)) ^ (k - 1) *
      ∫ t in Set.Ioi (0 : ℝ), ((kernelP m N t : ℝ) : ℂ) / ((t : ℂ) - -(2 * Real.pi * I)) ^ (N + 1)).re =
      (N.factorial : ℝ) * (m : ℝ) ^ N * ((2 * Real.pi * I) ^ (k - 1) * J m N).re := by
    rw [mul_assoc, show (N.factorial : ℂ) = ((N.factorial : ℝ) : ℂ) by rfl, Complex.re_ofReal_mul,
      hpole_conj, hpole_to_J]
    have hmul : (2 * Real.pi * I) ^ (k - 1) * ((m : ℂ) ^ N * J m N) =
        (((m : ℝ) ^ N : ℝ) : ℂ) * ((2 * Real.pi * I) ^ (k - 1) * J m N) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
    ring
  have hre_h : ((-1 : ℂ) ^ N * ∫ t in Set.Ioi (0 : ℝ),
      iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re =
      (-1 : ℝ) ^ N * (∫ t in Set.Ioi (0 : ℝ),
        iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re := by
    rw [show (-1 : ℂ) ^ N = (((-1 : ℝ) ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  have hre_div : (((2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)) * J m N).re =
      ((2 * Real.pi * I) ^ (k - 1) * J m N).re / ((k - 1).factorial : ℝ) := by
    rw [div_mul_eq_mul_div, show ((k - 1).factorial : ℂ) = (((k - 1).factorial : ℝ) : ℂ) by rfl,
      Complex.div_ofReal_re]
  rw [hre_p1, hre_p2, hre_h, hre_div]
  field_simp [hfac_k, hfac_N, hm_ne]
  ring

lemma H_rem_tendsto_zero {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * (Real.exp p.1) ^ N *
        (((-1 : ℝ) ^ N / ((k - 1).factorial * (N.factorial : ℝ) * (m : ℝ) ^ N)) *
          (∫ t in Set.Ioi (0 : ℝ), iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := hHol_cauchy_bound hk
  have hm_pos : (0 : ℝ) < m := by positivity
  have hfac_k : (0 : ℝ) < (k - 1).factorial := by positivity
  set R : ℝ := (7 / 2 : ℝ) * Real.pi
  have hR_pos : 0 < R := by positivity
  set ρ : ℝ := Real.exp p.1 / (R * (m : ℝ))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    dsimp only [ρ, R]
    rw [div_lt_one (by positivity)]
    exact saddle_exp_lt_seven_half_pi hm hp
  set I0 : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t) ^ (k - 1) * Real.exp (-(m : ℝ) * t)
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0 : ℝ) < t := ht; positivity
  set Ctot : ℝ := C * I0 / ((k - 1).factorial : ℝ)
  refine squeeze_zero_norm (fun N => ?_) (tendsto_sqrt_mul_pow_zero hρ0 hρ1 Ctot)
  have hfac_N : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have hre_le : |(∫ t in Set.Ioi (0 : ℝ), iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re| ≤
      (N.factorial : ℝ) * C / R ^ N * I0 := by
    have h1 := Complex.abs_re_le_norm (∫ t in Set.Ioi (0 : ℝ),
      iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ))
    refine h1.trans ((MeasureTheory.norm_integral_le_integral_norm _).trans ?_)
    have hint_dom := (integrableOn_one_add_pow_mul_exp_neg hm (k - 1)).const_mul ((N.factorial : ℝ) * C / R ^ N)
    have hmono : (∫ t in Set.Ioi (0 : ℝ), ‖iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)‖) ≤
        ∫ t in Set.Ioi (0 : ℝ), ((N.factorial : ℝ) * C / R ^ N) * ((1 + t) ^ (k - 1) * Real.exp (-(m : ℝ) * t)) := by
      refine MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_dom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hP_le : |kernelP m N t| ≤ Real.exp (-(m : ℝ) * t) := by
        unfold kernelP
        have he_le : Real.exp (-(m : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
        have h1e_nn : 0 ≤ 1 - Real.exp (-(m : ℝ) * t) := by linarith
        have h1e_le : 1 - Real.exp (-(m : ℝ) * t) ≤ 1 := by linarith [Real.exp_pos (-(m : ℝ) * t)]
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ h1e_nn h1e_le)
      have ht0 : (0 : ℝ) < t := ht
      have hh := hbd N t ht0.le
      calc ‖iteratedDeriv N (hHol k) (t : ℂ)‖ * |kernelP m N t|
          ≤ ((N.factorial : ℝ) * (C * (1 + t) ^ (k - 1)) / R ^ N) * Real.exp (-(m : ℝ) * t) :=
            mul_le_mul hh hP_le (abs_nonneg _) (by positivity)
        _ = (N.factorial : ℝ) * C / R ^ N * ((1 + t) ^ (k - 1) * Real.exp (-(m : ℝ) * t)) := by ring
    exact hmono.trans_eq (integral_const_mul _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos p.1),
    abs_of_pos (by positivity : 0 < ((k - 1).factorial : ℝ) * (N.factorial : ℝ) * (m : ℝ) ^ N)]
  calc Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
          (1 / (((k - 1).factorial : ℝ) * (N.factorial : ℝ) * (m : ℝ) ^ N) *
            |(∫ t in Set.Ioi (0 : ℝ), iteratedDeriv N (hHol k) (t : ℂ) * ((kernelP m N t : ℝ) : ℂ)).re|)
      ≤ Real.sqrt (N : ℝ) * Real.exp p.1 ^ N *
          (1 / (((k - 1).factorial : ℝ) * (N.factorial : ℝ) * (m : ℝ) ^ N) *
            ((N.factorial : ℝ) * C / R ^ N * I0)) := by gcongr
    _ = Real.sqrt (N : ℝ) * ρ ^ N * Ctot := by
        dsimp only [ρ, Ctot]
        rw [div_pow, mul_pow]
        field_simp [hfac_k.ne', hfac_N.ne', hm_pos.ne', hR_pos.ne']
        dsimp only [R]
        rw [mul_pow]
        ring

lemma cos_step_lower_bound {y : ℝ} (hy0 : 0 < y) (hy1 : y < Real.pi / 2) (α : ℝ) :
    Real.sin y / 3 ≤ max |Real.cos α| |Real.cos (α + y)| := by
  have hs_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy1⟩
  have hs_le : Real.sin y ≤ 1 := Real.sin_le_one y
  have hc_le : Real.cos y ≤ 1 := Real.cos_le_one y
  by_cases h : Real.sin y / 3 ≤ |Real.cos α|
  · exact le_trans h (le_max_left _ _)
  · push Not at h
    refine le_trans ?_ (le_max_right _ _)
    have hcos_lt : |Real.cos α| < 1 / 3 := by linarith
    have hcos_sq : Real.cos α ^ 2 ≤ 1 / 9 := by
      have : |Real.cos α| ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [abs_nonneg (Real.cos α)]
      rw [sq_abs] at this; linarith
    have hsin_sq : 4 / 9 ≤ Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hsin_ge : 2 / 3 ≤ |Real.sin α| := by
      have hsq : (2 / 3 : ℝ) ^ 2 ≤ |Real.sin α| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sin α)]
    rw [Real.cos_add]
    have htri : |Real.sin α * Real.sin y| - |Real.cos α * Real.cos y| ≤
        |Real.cos α * Real.cos y - Real.sin α * Real.sin y| := by
      have := abs_sub_abs_le_abs_sub (Real.sin α * Real.sin y) (Real.cos α * Real.cos y)
      rw [abs_sub_comm] at this
      exact this
    rw [abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos hc_pos] at htri
    nlinarith

lemma limsup_rpow_of_oscillatory {R : ℕ → ℝ} {c y : ℝ} {A : ℂ}
    (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < Real.pi / 2) (hA : A ≠ 0)
    (htend : Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * c ^ N * R N - 2 * (A * Complex.exp ((N : ℂ) * (y : ℂ) * I)).re)
      atTop (𝓝 0)) :
    limsup (fun N : ℕ => |R N| ^ (1 / (N : ℝ))) atTop = c⁻¹ := by
  have hc_pos : 0 < c := by linarith
  have hub_ev : ∀ᶠ N : ℕ in atTop, |R N| ^ (1 / (N : ℝ)) ≤ (2 * ‖A‖ + 1) ^ (1 / (N : ℝ)) * c⁻¹ := by
    have h1 : ∀ᶠ N : ℕ in atTop,
        |Real.sqrt (N : ℝ) * c ^ N * R N - 2 * (A * Complex.exp ((N : ℂ) * (y : ℂ) * I)).re| < 1 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp htend 1 zero_lt_one)).mono fun N hN => by
        simpa [Real.dist_eq] using hN
    filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := by positivity
    have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hN1
    have hre_bd : |2 * (A * Complex.exp ((N : ℂ) * (y : ℂ) * I)).re| ≤ 2 * ‖A‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Complex.abs_re_le_norm (A * Complex.exp ((N : ℂ) * (y : ℂ) * I))
      rw [norm_mul, Complex.norm_exp] at h1
      have hre0 : ((N : ℂ) * (y : ℂ) * I).re = 0 := by simp
      rw [hre0, Real.exp_zero, mul_one] at h1
      linarith
    have hprod : Real.sqrt (N : ℝ) * c ^ N * |R N| ≤ 2 * ‖A‖ + 1 := by
      have hab : |Real.sqrt (N : ℝ) * c ^ N * R N| ≤ 2 * ‖A‖ + 1 := by
        have := abs_sub_abs_le_abs_sub (Real.sqrt (N : ℝ) * c ^ N * R N)
          (2 * (A * Complex.exp ((N : ℂ) * (y : ℂ) * I)).re)
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (pow_pos hc_pos N)] at hab
      exact hab
    have hRle : |R N| ≤ (2 * ‖A‖ + 1) * (c ^ N)⁻¹ := by
      have hcn : 0 < c ^ N := pow_pos hc_pos N
      have hnn : 0 ≤ c ^ N * |R N| := mul_nonneg hcn.le (abs_nonneg (R N))
      have : c ^ N * |R N| ≤ 2 * ‖A‖ + 1 := by nlinarith
      rw [← div_eq_mul_inv, le_div_iff₀ hcn]; linarith
    have hrpow := Real.rpow_le_rpow (abs_nonneg (R N)) hRle (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast c N, ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel hNpos.ne', Real.rpow_one] at hrpow
    exact hrpow
  have hlim_up : Tendsto (fun N : ℕ => (2 * ‖A‖ + 1) ^ (1 / (N : ℝ)) * c⁻¹) atTop (𝓝 c⁻¹) := by
    have h1 : Tendsto (fun N : ℕ => (2 * ‖A‖ + 1) ^ (1 / (N : ℝ))) atTop (𝓝 ((2 * ‖A‖ + 1) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by positivity : (2 * ‖A‖ + 1) ≠ 0)).tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.rpow_zero] at h1
    simpa using h1.mul_const c⁻¹
  have hbd_above : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => |R N| ^ (1 / (N : ℝ))) := by
    have hup1 : ∀ᶠ N : ℕ in atTop, dist ((2 * ‖A‖ + 1) ^ (1 / (N : ℝ)) * c⁻¹) c⁻¹ < 1 :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_up 1 zero_lt_one)
    refine ⟨(2 * ‖A‖ + 1) * c⁻¹ + 1, ?_⟩
    simp only [eventually_map]
    filter_upwards [hub_ev, hup1] with N hN hN2
    have hM1 : (2 * ‖A‖ + 1) ^ (1 / (N : ℝ)) * c⁻¹ ≤ c⁻¹ + 1 := by
      simp only [Real.dist_eq] at hN2
      linarith [(abs_lt.mp hN2).2]
    have : c⁻¹ ≤ (2 * ‖A‖ + 1) * c⁻¹ := by
      have : (1 : ℝ) ≤ 2 * ‖A‖ + 1 := by linarith [norm_nonneg A]
      nlinarith [inv_pos.mpr hc_pos]
    linarith
  have hcobd_below : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ => |R N| ^ (1 / (N : ℝ))) :=
    isCoboundedUnder_le_of_le atTop fun N => Real.rpow_nonneg (abs_nonneg _) _
  have hle : limsup (fun N : ℕ => |R N| ^ (1 / (N : ℝ))) atTop ≤ c⁻¹ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hup : ∀ᶠ N : ℕ in atTop, dist ((2 * ‖A‖ + 1) ^ (1 / (N : ℝ)) * c⁻¹) c⁻¹ < ε :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_up ε hε)
    refine limsup_le_of_le hcobd_below ?_
    filter_upwards [hub_ev, hup] with N hN hN2
    simp only [Real.dist_eq] at hN2
    linarith [(abs_lt.mp hN2).2]
  have hge : c⁻¹ ≤ limsup (fun N : ℕ => |R N| ^ (1 / (N : ℝ))) atTop := by
    set δ : ℝ := ‖A‖ * Real.sin y / 3
    have hs_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
    have hδ_pos : 0 < δ := by
      have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
      positivity
    have hfreq : ∃ᶠ N : ℕ in atTop, (δ / Real.sqrt (N : ℝ)) ^ (1 / (N : ℝ)) * c⁻¹ ≤ |R N| ^ (1 / (N : ℝ)) := by
      rw [Filter.frequently_atTop]
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend δ hδ_pos
      intro M
      set N1 := max (max M N0) 1
      have hre_eq : ∀ n : ℕ,
          (A * Complex.exp ((n : ℂ) * (y : ℂ) * I)).re = ‖A‖ * Real.cos (A.arg + n * y) := by
        intro n
        have hAeq : A = (‖A‖ : ℂ) * Complex.exp (A.arg * I) := (Complex.norm_mul_exp_arg_mul_I A).symm
        conv_lhs => rw [hAeq]
        rw [mul_assoc, ← Complex.exp_add]
        have harg : (A.arg : ℂ) * I + (n : ℂ) * (y : ℂ) * I = ((A.arg + n * y : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          zero_mul, sub_zero]
      have hstep := cos_step_lower_bound hy0 hy1 (A.arg + N1 * y)
      have hstep' : ∃ n ∈ ({N1, N1 + 1} : Finset ℕ), Real.sin y / 3 ≤ |Real.cos (A.arg + n * y)| := by
        rcases le_max_iff.mp hstep with h1 | h2
        · exact ⟨N1, by simp, h1⟩
        · refine ⟨N1 + 1, by simp, ?_⟩
          have harg_eq : A.arg + ((N1 + 1 : ℕ) : ℝ) * y = A.arg + (N1 : ℝ) * y + y := by
            push_cast; ring
          rwa [harg_eq]
      obtain ⟨n, hn_mem, hn_cos⟩ := hstep'
      have hnM : M ≤ n := by
        rcases Finset.mem_insert.mp hn_mem with rfl | h2
        · exact le_trans (le_max_left M N0) (le_max_left _ _)
        · rw [Finset.mem_singleton.mp h2]
          exact le_trans (le_max_left M N0) (le_trans (le_max_left _ _) (Nat.le_succ _))
      have hnN0 : N0 ≤ n := by
        rcases Finset.mem_insert.mp hn_mem with rfl | h2
        · exact le_trans (le_max_right M N0) (le_max_left _ _)
        · rw [Finset.mem_singleton.mp h2]
          exact le_trans (le_max_right M N0) (le_trans (le_max_left _ _) (Nat.le_succ _))
      have hn1 : 1 ≤ n := by
        rcases Finset.mem_insert.mp hn_mem with rfl | h2
        · exact le_max_right _ _
        · rw [Finset.mem_singleton.mp h2]; omega
      refine ⟨n, hnM, ?_⟩
      have hdiff : |Real.sqrt (n : ℝ) * c ^ n * R n - 2 * (A * Complex.exp ((n : ℂ) * (y : ℂ) * I)).re| < δ := by
        simpa [Real.dist_eq] using hN0 n hnN0
      have hlead : 2 * δ ≤ |2 * (A * Complex.exp ((n : ℂ) * (y : ℂ) * I)).re| := by
        rw [hre_eq n, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (norm_nonneg A)]
        have h1 : ‖A‖ * (Real.sin y / 3) ≤ ‖A‖ * |Real.cos (A.arg + n * y)| :=
          mul_le_mul_of_nonneg_left hn_cos (norm_nonneg A)
        dsimp only [δ]; linarith
      have hlow : δ ≤ Real.sqrt (n : ℝ) * c ^ n * |R n| := by
        have htri := abs_sub_abs_le_abs_sub (2 * (A * Complex.exp ((n : ℂ) * (y : ℂ) * I)).re)
          (Real.sqrt (n : ℝ) * c ^ n * R n)
        rw [abs_sub_comm] at htri
        have hab : δ ≤ |Real.sqrt (n : ℝ) * c ^ n * R n| := by linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (pow_pos hc_pos n)] at hab
        exact hab
      have hn_pos : (0 : ℝ) < n := by positivity
      have hRge : (δ / Real.sqrt (n : ℝ)) * (c ^ n)⁻¹ ≤ |R n| := by
        rw [show δ / Real.sqrt (n : ℝ) * (c ^ n)⁻¹ = δ / (Real.sqrt (n : ℝ) * c ^ n) by ring,
          div_le_iff₀ (by positivity)]
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hRge (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_natCast c n, ← Real.rpow_mul hc_pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrpow
      exact hrpow
    have hlim_lo : Tendsto (fun N : ℕ => (δ / Real.sqrt (N : ℝ)) ^ (1 / (N : ℝ)) * c⁻¹) atTop (𝓝 c⁻¹) := by
      have h1 : Tendsto (fun N : ℕ => δ ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
        have h1' : Tendsto (fun N : ℕ => δ ^ (1 / (N : ℝ))) atTop (𝓝 (δ ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hδ_pos.ne').tendsto.comp
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa [Real.rpow_zero] using h1'
      have h2 : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ)) ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
        have hnat : Tendsto (fun N : ℕ => ((N : ℝ) ^ (1 / (N : ℝ)))) atTop (𝓝 1) :=
          tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
        have hsqrt : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) ^ (1 / (N : ℝ)))) atTop (𝓝 (Real.sqrt 1)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hnat
        rw [Real.sqrt_one] at hsqrt
        refine hsqrt.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNp : (0 : ℝ) ≤ N := by positivity
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hNp, ← Real.rpow_mul hNp, mul_comm]
      have h3 := h1.div h2 (by norm_num)
      rw [div_one] at h3
      have h4 : Tendsto (fun N : ℕ => (δ / Real.sqrt (N : ℝ)) ^ (1 / (N : ℝ))) atTop (𝓝 1) := by
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N _
        exact (Real.div_rpow hδ_pos.le (Real.sqrt_nonneg _) _).symm
      simpa using h4.mul_const c⁻¹
    refine le_of_forall_pos_sub_le fun ε hε => ?_
    refine le_limsup_of_frequently_le ?_ hbd_above
    have hev : ∀ᶠ N : ℕ in atTop, dist ((δ / Real.sqrt (N : ℝ)) ^ (1 / (N : ℝ)) * c⁻¹) c⁻¹ < ε :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_lo ε hε)
    refine (hfreq.and_eventually hev).mono fun N ⟨h1, h2⟩ => ?_
    simp only [Real.dist_eq] at h2
    linarith [(abs_lt.mp h2).1]
  exact le_antisymm hle hge

lemma remainder_asymptotic {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) {p : ℝ × ℝ} (hp : IsSaddle m p) :
    let z : ℂ := ↑p.1 - ↑p.2 * I
    let c : ℝ := Real.exp p.1
    Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * c ^ N * remainder m k N -
      2 * (((2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)) *
        ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) *
        Complex.exp (-z + (N : ℂ) * ↑p.2 * I)).re)
      atTop (𝓝 0) := by
  intro z c
  set K : ℂ := (2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)
  set L : ℂ := Complex.exp (-z) * ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2)
  have hJ : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N) atTop (𝓝 L) :=
    J_asymptotic hm hp
  have hJ_sub : Tendsto (fun N : ℕ =>
      Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N - L) atTop (𝓝 0) := by
    have h1 := hJ.sub (tendsto_const_nhds (x := L))
    simpa only [sub_self] using h1
  have hmain_part : Tendsto (fun N : ℕ =>
      2 * (K * Complex.exp ((N : ℂ) * ↑p.2 * I) *
        (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N - L)).re) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun N : ℕ => 2 * ‖K‖ * ‖Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N - L‖)
        atTop (𝓝 0) := by
      simpa using hJ_sub.norm.const_mul (2 * ‖K‖)
    refine squeeze_zero_norm (fun N => ?_) hlim0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hre := Complex.abs_re_le_norm (K * Complex.exp ((N : ℂ) * ↑p.2 * I) *
      (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N - L))
    rw [norm_mul, norm_mul, Complex.norm_exp] at hre
    have hre0 : ((N : ℂ) * ↑p.2 * I).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one] at hre
    linarith
  have hH := H_rem_tendsto_zero hm hk hp
  have htot := hmain_part.add hH
  rw [add_zero] at htot
  refine htot.congr fun N => ?_
  rw [remainder_eq_J_plus_H hm hk]
  have h1 : Real.sqrt (N : ℝ) * c ^ N * (2 * (K * J m N).re) =
      2 * (K * Complex.exp ((N : ℂ) * ↑p.2 * I) *
        (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N)).re := by
    have hc_eq : ((Real.sqrt (N : ℝ) * c ^ N : ℝ) : ℂ) =
        Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * ↑p.2 * I) * Complex.exp ((N : ℂ) * z) := by
      dsimp only [c, z]
      rw [mul_assoc, ← Complex.exp_add]
      have hexp_eq : (N : ℂ) * ↑p.2 * I + (N : ℂ) * (↑p.1 - ↑p.2 * I) = ((N * p.1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp_eq, ← Complex.ofReal_exp, Real.exp_nat_mul]
      push_cast; rfl
    have hre : (Real.sqrt (N : ℝ) * c ^ N) * (K * J m N).re =
        (((Real.sqrt (N : ℝ) * c ^ N : ℝ) : ℂ) * (K * J m N)).re := (Complex.re_ofReal_mul _ _).symm
    rw [mul_comm (2 : ℝ), ← mul_assoc, hre, hc_eq]
    have hring : (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * ↑p.2 * I) * Complex.exp ((N : ℂ) * z)) * (K * J m N) =
        K * Complex.exp ((N : ℂ) * ↑p.2 * I) * (Real.sqrt (N : ℝ) * Complex.exp ((N : ℂ) * z) * J m N) := by
      ring
    rw [hring]; ring
  have h2 : K * Complex.exp ((N : ℂ) * ↑p.2 * I) * L =
      K * ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) *
        Complex.exp (-z + (N : ℂ) * ↑p.2 * I) := by
    dsimp only [L]
    rw [Complex.exp_add]
    ring
  rw [mul_sub, Complex.sub_re, h2]
  dsimp only [K] at h1 ⊢
  linarith [h1]

end
end OMA.P_mo_312770_c3

open OMA.S_mo_312770_c3 OMA.P_mo_312770_c3

theorem OMA.solution : type_of% @OMA.S_mo_312770_c3.main := by
  intro m hm
  refine ⟨saddle_exists_unique hm, fun p hp => ?_⟩
  dsimp only
  refine ⟨Real.one_lt_exp_iff.mpr hp.1, fun k hk => ?_⟩
  have hasym := remainder_asymptotic hm hk hp
  refine ⟨zetaInt_eq_re_riemannZeta hk, hasym, ?_⟩
  set z : ℂ := ↑p.1 - ↑p.2 * I
  set A : ℂ := ((2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)) *
    ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) * Complex.exp (-z)
  have hA_ne : A ≠ 0 := by
    have h1 : (2 * Real.pi * I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h2 : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : Complex.exp z - 1 ≠ 0 := by simpa using saddle_denom_ne_zero hm hp 0
    have h4 : (2 * Real.pi : ℂ) / (Complex.exp z - 1) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (show (0 : ℝ) < 2 * Real.pi by positivity).ne') h3
    have h5 : ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h4]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero _ h1) h2) h5) (Complex.exp_ne_zero _)
  apply limsup_rpow_of_oscillatory (Real.one_lt_exp_iff.mpr hp.1) hp.2.1 hp.2.2.1 hA_ne
  refine hasym.congr fun N => ?_
  have hmul : ((2 * Real.pi * I) ^ (k - 1) / ((k - 1).factorial : ℂ)) *
      ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) *
      Complex.exp (-z + (N : ℂ) * ↑p.2 * I) =
      A * Complex.exp ((N : ℂ) * ↑p.2 * I) := by
    dsimp only [A]
    rw [Complex.exp_add]
    ring
  rw [hmul]
