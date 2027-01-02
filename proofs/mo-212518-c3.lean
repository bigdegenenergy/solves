import OMAStatements.S_mo_212518_c3

/-!
Proof of Closed-Form Bivariate Asymptotics for `mo-212518-c3`

The two-state transfer-matrix decomposition (`states` and `state_sum`) follows `mo-212518-c2`.
From this transfer matrix we obtain:
1. Direct inductive nonnegativity and exact support characterization for all `n, k`.
2. Real-analytic properties of `lam`, `amp`, `slope`, and `quadForm`, proving that `slope` is a
   strictly increasing bijection from `(0, ∞)` onto `(0, 3/2)` matching the smooth ACSV critical
   point equations.
3. Uniform closed-form saddle-point asymptotics on every compact interior cone `0 < a ≤ k/n ≤ b < 3/2`,
   via the exact Fourier circle integral of `P n (r e^{iθ})`, a weighted `ℓ¹` Perron-Frobenius
   two-step contraction for the outer arc `δ ≤ |θ| ≤ π`, and a uniform quadratic Taylor / Gaussian
   integral comparison on the local arc `|θ| ≤ δ`.
4. Immediate specialization of the general theorem at `a = b = 1` to the diagonal `k = n`.
-/

namespace OMA.P_mo_212518_c3

open Filter Finset MeasureTheory Polynomial Real Set
open scoped Topology

open OMA.S_mo_212518_c3

noncomputable section

/-! Section 1: Two-state transfer matrix, nonnegativity, and exact support -/

private def states : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n + 1 => ((states n).1 + (states n).2 * X, (states n).1 * X ^ 2 + (states n).2 * X)

private theorem state_sum (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + X ^ 2)
    (hr : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) (n : ℕ) :
    P n = (states n).1 + (states n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0, states]
  | one => simp [h1, states]
  | more n ih ih' =>
    rw [hr, ih', ih]
    simp only [states]
    ring

private theorem states_prop (n : ℕ) :
    (∀ k, 0 ≤ (states n).1.coeff k ∧ 0 ≤ (states n).2.coeff k) ∧
    (states n).1.coeff 0 = 1 ∧ (states n).2.coeff 0 = 0 ∧
    (states n).1.coeff 1 = 0 ∧ (states n).2.coeff 1 = 0 ∧
    (∀ k, 0 < (states n).1.coeff k ↔ k = 0 ∨ (3 ≤ k ∧ 2 * k ≤ 3 * n)) ∧
    (∀ k, 0 < (states n).2.coeff k ↔ 2 ≤ k ∧ 2 * k ≤ 3 * n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [states, coeff_zero, le_refl, and_true, coeff_one]
      split_ifs <;> norm_num
    · simp [states]
    · simp [states]
    · simp [states, coeff_one]
    · simp [states]
    · intro k
      simp only [states, coeff_one]
      split_ifs with hk
      · subst hk; simp
      · simp only [lt_self_iff_false, false_iff, not_or, not_and, not_le]
        exact ⟨hk, fun h => by omega⟩
    · intro k
      simp only [states, coeff_zero, lt_self_iff_false, false_iff, not_and, not_le]
      intro h; omega
  | succ n ih =>
    rcases ih with ⟨hnn, ha0, hb0, ha1, hb1, hsa, hsb⟩
    have hcoeffA : ∀ k, (states (n + 1)).1.coeff k =
        (states n).1.coeff k + if k = 0 then 0 else (states n).2.coeff (k - 1) := by
      intro k
      cases k with
      | zero => simp [states]
      | succ k => simp [states, coeff_mul_X]
    have hcoeffB : ∀ k, (states (n + 1)).2.coeff k =
        (if k < 2 then 0 else (states n).1.coeff (k - 2)) +
        (if k = 0 then 0 else (states n).2.coeff (k - 1)) := by
      intro k
      simp only [states, coeff_add, coeff_mul_X_pow']
      cases k with
      | zero => simp
      | succ k =>
        simp only [coeff_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        split_ifs with h1 h2 <;> first | rfl | omega
    have hnn' : ∀ k, 0 ≤ (states (n + 1)).1.coeff k ∧ 0 ≤ (states (n + 1)).2.coeff k := by
      intro k
      rw [hcoeffA, hcoeffB]
      constructor
      · refine add_nonneg (hnn k).1 ?_
        split_ifs
        · exact le_rfl
        · exact (hnn _).2
      · refine add_nonneg ?_ ?_
        · split_ifs
          · exact le_rfl
          · exact (hnn _).1
        · split_ifs
          · exact le_rfl
          · exact (hnn _).2
    have hpos_add : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → (0 < u + v ↔ 0 < u ∨ 0 < v) := by
      intro u v hu hv
      constructor
      · intro h; by_contra h'; push_neg at h'; linarith
      · rintro (h | h) <;> linarith
    refine ⟨hnn', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcoeffA 0]; simp [ha0]
    · rw [hcoeffB 0]; simp
    · rw [hcoeffA 1]; simp [ha1, hb0]
    · rw [hcoeffB 1]; simp [hb0]
    · intro k
      rw [hcoeffA k, hpos_add (hnn k).1 (by split_ifs; exact le_rfl; exact (hnn _).2)]
      rcases k with _ | k
      · simp [ha0]
      · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, hsa, hsb]
        omega
    · intro k
      rw [hcoeffB k, hpos_add (by split_ifs; exact le_rfl; exact (hnn _).1)
        (by split_ifs; exact le_rfl; exact (hnn _).2)]
      rcases k with _ | _ | k
      · simp
      · simp [hb0]
      · simp only [show ¬ (k + 2 < 2) by omega, ↓reduceIte,
          show k + 2 - 2 = k by omega,
          show k + 2 ≠ 0 by omega,
          show k + 2 - 1 = k + 1 by omega, hsa, hsb]
        omega

private theorem coeff_nonneg_and_support (P : ℕ → ℝ[X])
    (hs : ∀ n, P n = (states n).1 + (states n).2) :
    (∀ n k, 0 ≤ (P n).coeff k) ∧
    (∀ n, (P n).coeff 0 = 1 ∧ (P n).coeff 1 = 0) ∧
    (∀ n k, 2 ≤ k → (0 < (P n).coeff k ↔ 2 * k ≤ 3 * n + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k
    rw [hs, coeff_add]
    exact add_nonneg ((states_prop n).1 k).1 ((states_prop n).1 k).2
  · intro n
    rcases states_prop n with ⟨_, ha0, hb0, ha1, hb1, _, _⟩
    rw [hs, coeff_add, coeff_add, ha0, hb0, ha1, hb1]
    norm_num
  · intro n k hk
    rcases states_prop n with ⟨hnn, _, _, _, _, hsa, hsb⟩
    rw [hs, coeff_add]
    constructor
    · intro h
      have hor : 0 < (states n).1.coeff k ∨ 0 < (states n).2.coeff k := by
        by_contra h'; push_neg at h'; linarith
      rcases hor with ha | hb
      · rw [hsa] at ha; omega
      · rw [hsb] at hb; omega
    · intro h
      have hb : 0 < (states n).2.coeff k := (hsb k).mpr ⟨hk, h⟩
      linarith [(hnn k).1]

/-! Section 2: Real algebra, derivatives, and critical-point bijection -/

private theorem disc_pos {y : ℝ} (hy : 0 < y) : 0 < disc y := by
  unfold disc
  have hy3 : 0 < y ^ 3 := pow_pos hy 3
  nlinarith [sq_nonneg (1 - y)]

private theorem sqrt_disc_pos {y : ℝ} (hy : 0 < y) : 0 < √(disc y) :=
  Real.sqrt_pos.mpr (disc_pos hy)

private theorem sq_sqrt_disc {y : ℝ} (hy : 0 < y) : √(disc y) ^ 2 = disc y :=
  Real.sq_sqrt (disc_pos hy).le

private theorem lam_gt_one {y : ℝ} (hy : 0 < y) : 1 < lam y := by
  unfold lam
  have h1 : (1 - y) ^ 2 < disc y := by unfold disc; linarith [pow_pos hy 3]
  have h2 : |1 - y| < √(disc y) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have h3 : 1 - y < √(disc y) := lt_of_le_of_lt (le_abs_self _) h2
  linarith

private theorem lam_pos {y : ℝ} (hy : 0 < y) : 0 < lam y :=
  zero_lt_one.trans (lam_gt_one hy)

private theorem lam_sq {y : ℝ} (hy : 0 < y) : lam y ^ 2 = (1 + y) * lam y + y ^ 3 - y := by
  unfold lam
  have h := sq_sqrt_disc hy
  unfold disc at h ⊢
  linear_combination (1 / 4 : ℝ) * h

private def lamMinus (y : ℝ) : ℝ := (1 + y - √(disc y)) / 2

private theorem abs_lamMinus_lt {y : ℝ} (hy : 0 < y) : |lamMinus y| < lam y := by
  unfold lamMinus lam
  have hs := sqrt_disc_pos hy
  rw [abs_lt]
  constructor <;> linarith

private theorem amp_pos {y : ℝ} (hy : 0 < y) : 0 < amp y := by
  unfold amp
  have hs := sqrt_disc_pos hy
  have hnum : 0 < 1 - y + 2 * y ^ 2 + √(disc y) := by
    nlinarith [sq_nonneg (2 * y - 1)]
  positivity

private theorem quadForm_pos {y : ℝ} (hy : 0 < y) : 0 < quadForm y := by
  unfold quadForm
  have hs := sqrt_disc_pos hy
  have hl := lam_pos hy
  have hpoly : 0 < 2 * y ^ 3 + 17 * y ^ 2 - 16 * y + 9 := by
    nlinarith [sq_nonneg (4 * y - 2), sq_nonneg y]
  have hnum : 0 < (y + 1) * (2 * y ^ 3 + 17 * y ^ 2 - 16 * y + 9) +
      (y - 3) ^ 2 * √(disc y) := by
    nlinarith [sq_nonneg (y - 3)]
  positivity

private theorem hasDerivAt_disc (y : ℝ) :
    HasDerivAt disc (12 * y ^ 2 + 2 * y - 2) y := by
  have h : disc = fun t : ℝ => (1 - t) ^ 2 + 4 * t ^ 3 := rfl
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - y) ^ 1 * (-1)) y :=
    ((hasDerivAt_id y).const_sub 1).pow 2
  have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 3) (4 * (3 * y ^ 2)) y :=
    ((hasDerivAt_pow 3 y).const_mul 4)
  exact (h1.add h2).congr_deriv (by ring)

private theorem hasDerivAt_sqrt_disc {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => √(disc t)) ((6 * y ^ 2 + y - 1) / √(disc y)) y := by
  have h1 := (Real.hasDerivAt_sqrt (disc_pos hy).ne').comp y (hasDerivAt_disc y)
  exact h1.congr_deriv (by ring)

private theorem hasDerivAt_lam {y : ℝ} (hy : 0 < y) :
    HasDerivAt lam ((√(disc y) + 6 * y ^ 2 + y - 1) / (2 * √(disc y))) y := by
  have h0 : lam = fun t : ℝ => (1 + t + √(disc t)) / 2 := rfl
  rw [h0]
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y :=
    ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).congr_deriv (by ring)
  have h2 := (h1.add (hasDerivAt_sqrt_disc hy)).div_const 2
  exact h2.congr_deriv (by
    have hs : √(disc y) ≠ 0 := (sqrt_disc_pos hy).ne'
    field_simp [hs]; ring)

private theorem hasDerivAt_slope {y : ℝ} (hy : 0 < y) :
    HasDerivAt S_mo_212518_c3.slope (quadForm y / y) y := by
  have hs := sqrt_disc_pos hy
  have hl := lam_pos hy
  have hnum : HasDerivAt (fun t => t * lam t - t + 3 * t ^ 3)
      (lam y + y * ((√(disc y) + 6 * y ^ 2 + y - 1) / (2 * √(disc y))) - 1 + 9 * y ^ 2) y := by
    have h1 := ((hasDerivAt_id y).mul (hasDerivAt_lam hy)).sub (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (3 * (3 * y ^ 2)) y :=
      (hasDerivAt_pow 3 y).const_mul 3
    exact (h1.add h2).congr_deriv (by simp only [id]; ring)
  have hden : HasDerivAt (fun t => √(disc t) * lam t)
      (((6 * y ^ 2 + y - 1) / √(disc y)) * lam y +
        √(disc y) * ((√(disc y) + 6 * y ^ 2 + y - 1) / (2 * √(disc y)))) y :=
    (hasDerivAt_sqrt_disc hy).mul (hasDerivAt_lam hy)
  have hq : HasDerivAt S_mo_212518_c3.slope _ y := hnum.div hden (mul_ne_zero hs.ne' hl.ne')
  refine hq.congr_deriv ?_
  set s := √(disc y)
  have hs2 : s ^ 2 = (1 - y) ^ 2 + 4 * y ^ 3 := sq_sqrt_disc hy
  have hlam2 : 1 + y + s ≠ 0 := by positivity
  have hden_ne : y * s ^ 3 * (1 + y + s) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy.ne' (pow_ne_zero 3 hs.ne')) (pow_ne_zero 2 hlam2)
  apply mul_right_cancel₀ hden_ne
  unfold quadForm lam
  have hl_id :
      (((1 + y + s) / 2 + y * ((s + 6 * y ^ 2 + y - 1) / (2 * s)) - 1 + 9 * y ^ 2) *
          (s * ((1 + y + s) / 2)) -
        (y * ((1 + y + s) / 2) - y + 3 * y ^ 3) *
          ((6 * y ^ 2 + y - 1) / s * ((1 + y + s) / 2) +
            s * ((s + 6 * y ^ 2 + y - 1) / (2 * s)))) /
        (s * ((1 + y + s) / 2)) ^ 2 * (y * s ^ 3 * (1 + y + s) ^ 2) =
      s ^ 4 * y + 18 * s ^ 3 * y ^ 3 + 2 * s ^ 3 * y ^ 2 + 6 * s ^ 2 * y ^ 4 +
        18 * s ^ 2 * y ^ 3 + 3 * s ^ 2 * y ^ 2 - s ^ 2 * y - 72 * s * y ^ 6 -
        24 * s * y ^ 5 + 22 * s * y ^ 4 + 4 * s * y ^ 3 - 2 * s * y ^ 2 -
        36 * y ^ 7 - 48 * y ^ 6 - y ^ 5 + 13 * y ^ 4 + y ^ 3 - y ^ 2 := by
    field_simp [hs.ne', hy.ne', hlam2]; ring
  have hr_id :
      y ^ 3 * ((y + 1) * (2 * y ^ 3 + 17 * y ^ 2 - 16 * y + 9) + (y - 3) ^ 2 * s) /
        (2 * s ^ 3 * ((1 + y + s) / 2) ^ 2) / y * (y * s ^ 3 * (1 + y + s) ^ 2) =
      2 * s * y ^ 5 - 12 * s * y ^ 4 + 18 * s * y ^ 3 + 4 * y ^ 7 + 38 * y ^ 6 +
        2 * y ^ 5 - 14 * y ^ 4 + 18 * y ^ 3 := by
    field_simp [hs.ne', hy.ne', hlam2]; ring
  rw [hl_id, hr_id]
  linear_combination y * (s ^ 2 + 18 * s * y ^ 2 + 2 * s * y + 10 * y ^ 3 + 19 * y ^ 2 + y) * hs2

private theorem slope_continuousOn : ContinuousOn S_mo_212518_c3.slope (Ioi 0) :=
  fun _ hy => (hasDerivAt_slope hy).continuousAt.continuousWithinAt

private theorem slope_strictMonoOn : StrictMonoOn S_mo_212518_c3.slope (Ioi 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun y => quadForm y / y)
    (convex_Ioi 0) slope_continuousOn ?_ ?_
  · intro y hy
    rw [interior_Ioi] at hy
    exact (hasDerivAt_slope hy).hasDerivWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    exact div_pos (quadForm_pos hy) hy

private theorem slope_tendsto_zero : Tendsto S_mo_212518_c3.slope (𝓝[>] 0) (𝓝 0) := by
  have hdisc : ContinuousAt disc 0 := by unfold disc; fun_prop
  have hsqrt : ContinuousAt (fun y => √(disc y)) 0 := hdisc.sqrt
  have hlam : ContinuousAt lam 0 := by unfold lam; fun_prop
  have hslope : ContinuousAt S_mo_212518_c3.slope 0 := by
    unfold S_mo_212518_c3.slope
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_id.mul hlam).sub continuousAt_id).add (by fun_prop)
    · exact hsqrt.mul hlam
    · simp [disc, lam]
  have h0 : S_mo_212518_c3.slope 0 = 0 := by simp [S_mo_212518_c3.slope, disc, lam]
  have hlim := hslope.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h0] at hlim

private theorem slope_tendsto_top : Tendsto slope atTop (𝓝 (3 / 2)) := by
  have hinv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsqrt_inv : Tendsto (fun y : ℝ => (√y)⁻¹) atTop (𝓝 0) :=
    hinv.comp tendsto_sqrt_atTop
  have hdisc_ratio : Tendsto (fun y : ℝ => disc y / y ^ 3) atTop (𝓝 4) := by
    have h : Tendsto (fun y : ℝ => (y⁻¹) ^ 3 - 2 * (y⁻¹) ^ 2 + y⁻¹ + 4) atTop (𝓝 4) := by
      have := (((hinv.pow 3).sub ((hinv.pow 2).const_mul 2)).add hinv).add_const (4 : ℝ)
      simpa using this
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    unfold disc
    field_simp [hy.ne']
    ring
  have hsqrt_ratio : Tendsto (fun y : ℝ => √(disc y) / √(y ^ 3)) atTop (𝓝 2) := by
    have h := hdisc_ratio.sqrt
    rw [show √(4 : ℝ) = 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.sqrt_div (disc_pos hy).le]
  have hlam_ratio : Tendsto (fun y : ℝ => lam y / √(y ^ 3)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ => (√(y ^ 3))⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun y : ℝ => y ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact hinv.comp (tendsto_sqrt_atTop.comp ht)
    have h2 : Tendsto (fun y : ℝ => y / √(y ^ 3)) atTop (𝓝 0) := by
      refine hsqrt_inv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [show y ^ 3 = y ^ 2 * y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
      field_simp [hy.ne', (Real.sqrt_pos.mpr hy).ne']
    have h := ((h1.add h2).add hsqrt_ratio).div_const 2
    rw [show ((0 : ℝ) + 0 + 2) / 2 = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    unfold lam
    have hsq : 0 < √(y ^ 3) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hsq.ne']
  have hnum_ratio : Tendsto (fun y : ℝ => (y * lam y - y + 3 * y ^ 3) / y ^ 3) atTop (𝓝 3) := by
    have h1 : Tendsto (fun y : ℝ => (lam y / √(y ^ 3)) * (√y)⁻¹) atTop (𝓝 0) := by
      simpa using hlam_ratio.mul hsqrt_inv
    have h2 : Tendsto (fun y : ℝ => (y⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using hinv.pow 2
    have h := (h1.sub h2).add_const (3 : ℝ)
    rw [show (0 : ℝ) - 0 + 3 = 3 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsq : √(y ^ 3) = y * √y := by
      rw [show y ^ 3 = y ^ 2 * y by ring, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
    have hmul : lam y / √(y ^ 3) * (√y)⁻¹ = lam y / y ^ 2 := by
      rw [hsq, div_eq_mul_inv, mul_assoc, ← mul_inv, mul_assoc, Real.mul_self_sqrt hy.le, ← sq,
        div_eq_mul_inv]
    rw [hmul]
    field_simp [hy.ne']
  have hden_ratio : Tendsto (fun y : ℝ => (√(disc y) * lam y) / y ^ 3) atTop (𝓝 2) := by
    have h := hsqrt_ratio.mul hlam_ratio
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsq : √(y ^ 3) ^ 2 = y ^ 3 := Real.sq_sqrt (by positivity)
    rw [div_mul_div_comm, ← sq, hsq]
  have hfinal := hnum_ratio.div hden_ratio (by norm_num)
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  dsimp only [Pi.div_apply]
  unfold S_mo_212518_c3.slope
  have hy3 : y ^ 3 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ hy3]

private theorem slope_surj : Ioo (0 : ℝ) (3 / 2) ⊆ slope '' Ioi 0 :=
  isPreconnected_Ioi.intermediate_value_Ioo (le_principal_iff.mpr self_mem_nhdsWithin)
    (le_principal_iff.mpr (eventually_gt_atTop 0)) slope_continuousOn
    slope_tendsto_zero slope_tendsto_top

private theorem critY_spec {r : ℝ} (hr0 : 0 < r) (hr1 : r < 3 / 2) :
    0 < critY r ∧ slope (critY r) = r ∧ (∀ y, 0 < y → slope y = r → y = critY r) := by
  have hex : ∃ y : ℝ, 0 < y ∧ slope y = r := by
    obtain ⟨y, hy, hsy⟩ := slope_surj ⟨hr0, hr1⟩
    exact ⟨y, hy, hsy⟩
  have hcrit : 0 < critY r ∧ slope (critY r) = r := by
    unfold critY
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨hcrit.1, hcrit.2, fun y hy hsy => ?_⟩
  exact slope_strictMonoOn.injOn hy hcrit.1 (hsy.trans hcrit.2.symm)

private theorem crit_eqs {y : ℝ} (hy : 0 < y) :
    let x := (lam y)⁻¹
    denH x y = 0 ∧ x * denHx x y < 0 ∧
    slope y = (y * denHy x y) / (x * denHx x y) ∧
    amp y = numF x y / (-(x * denHx x y)) ∧
    0 < quadForm y ∧
    HasDerivAt slope (quadForm y / y) y := by
  dsimp only
  have hs := sqrt_disc_pos hy
  have hl := lam_pos hy
  have hsq := lam_sq hy
  have hdenH : denH (lam y)⁻¹ y = 0 := by
    unfold denH
    field_simp [hl.ne']
    linarith
  have hxHx : (lam y)⁻¹ * denHx (lam y)⁻¹ y = -√(disc y) / lam y := by
    unfold denHx
    field_simp [hl.ne']
    have hlam_def : 2 * lam y = 1 + y + √(disc y) := by unfold lam; ring
    nlinarith [hsq, hlam_def]
  refine ⟨hdenH, ?_, ?_, ?_, quadForm_pos hy, hasDerivAt_slope hy⟩
  · rw [hxHx]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hl
  · rw [hxHx]
    unfold S_mo_212518_c3.slope denHy
    field_simp [hl.ne', hs.ne']
    ring
  · rw [hxHx]
    unfold amp numF
    have hlam_def : 2 * lam y = 1 + y + √(disc y) := by unfold lam; ring
    field_simp [hl.ne', hs.ne']
    linarith

private theorem vals_at_one :
    disc 1 = 4 ∧ √(disc 1) = 2 ∧ lam 1 = 2 ∧ amp 1 = 1 ∧
    S_mo_212518_c3.slope 1 = 1 ∧ quadForm 1 = 1 / 2 ∧ critY 1 = 1 := by
  have hd : disc 1 = 4 := by unfold disc; norm_num
  have hsd : √(disc 1) = 2 := by rw [hd]; norm_num
  have hl : lam 1 = 2 := by unfold lam; rw [hsd]; norm_num
  have ha : amp 1 = 1 := by unfold amp; rw [hsd]; norm_num
  have hsl : S_mo_212518_c3.slope 1 = 1 := by unfold S_mo_212518_c3.slope; rw [hsd, hl]; norm_num
  have hq : quadForm 1 = 1 / 2 := by unfold quadForm; rw [hsd, hl]; norm_num
  have hc : critY 1 = 1 := by
    have h := (critY_spec (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)).2.2
    exact (h 1 zero_lt_one hsl).symm
  exact ⟨hd, hsd, hl, ha, hsl, hq, hc⟩

private theorem asymp_diag (n : ℕ) (hn : 1 ≤ n) :
    asymp n n = 2 ^ n / √(π * n) := by
  rcases vals_at_one with ⟨_, _, hl, ha, _, hq, hc⟩
  unfold asymp
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [div_self hn0, hc, ha, hl, hq, one_mul, one_pow, one_mul]
  congr 2
  ring

/-! Section 3: Fourier circle integral identity -/

private theorem integral_exp_int (m : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · have hmC : (Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast hm
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ θ ∈ uIcc (-π) π,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (m : ℂ))
      exact h2.congr_deriv (by field_simp [hmC])
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume (-π) π :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    have hper : Complex.exp (Complex.I * (m : ℂ) * (π : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-π : ℝ) : ℂ)) := by
      have h2 : Complex.I * (m : ℂ) * (π : ℂ) =
          Complex.I * (m : ℂ) * ((-π : ℝ) : ℂ) + (m : ℂ) * (2 * (π : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private theorem poly_fourier_coeff (p : ℝ[X]) (r : ℝ) (k : ℕ) :
    ((p.coeff k : ℝ) * r ^ k : ℂ) =
      (2 * π : ℂ)⁻¹ *
        ∫ θ in (-π)..π,
          Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) p *
            Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
  have hexp : ∀ θ : ℝ,
      Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) p *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      ∑ m ∈ p.support,
        ((p.coeff m : ℂ) * (r : ℂ) ^ m) *
          Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Complex.coe_algebraMap, ← hmul]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
    have hpi : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · simp only [sub_self, ↓reduceIte]
        field_simp [hpi]
      · intro m _ hmk
        have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro hk'; exact absurd hk hk'
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hk]
        simp
      · intro m hm
        have hmk : m ≠ k := fun h => hk (h ▸ hm)
        have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hne]
  · intro m _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! Section 4: Outer-arc Perron-Frobenius contraction on `δ ≤ |θ| ≤ π` -/

private def statesC (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 0)
  | n + 1 => ((statesC z n).1 + (statesC z n).2 * z,
              (statesC z n).1 * z ^ 2 + (statesC z n).2 * z)

private theorem aeval_states (z : ℂ) (n : ℕ) :
    (Polynomial.aeval z (states n).1, Polynomial.aeval z (states n).2) = statesC z n := by
  induction n with
  | zero => simp [states, statesC]
  | succ n ih =>
    have h1 : Polynomial.aeval z (states n).1 = (statesC z n).1 := congrArg Prod.fst ih
    have h2 : Polynomial.aeval z (states n).2 = (statesC z n).2 := congrArg Prod.snd ih
    simp [states, statesC, h1, h2]

private theorem aeval_P_eq_statesC (P : ℕ → ℝ[X])
    (hs : ∀ n, P n = (states n).1 + (states n).2) (z : ℂ) (n : ℕ) :
    Polynomial.aeval z (P n) = (statesC z n).1 + (statesC z n).2 := by
  have h := aeval_states z n
  have h1 : Polynomial.aeval z (states n).1 = (statesC z n).1 := congrArg Prod.fst h
  have h2 : Polynomial.aeval z (states n).2 = (statesC z n).2 := congrArg Prod.snd h
  rw [hs n, map_add, h1, h2]

private def wnorm (r : ℝ) (v : ℂ × ℂ) : ℝ :=
  r ^ 2 * ‖v.1‖ + (lam r - 1) * ‖v.2‖

private theorem wnorm_nonneg {r : ℝ} (hr : 0 < r) (v : ℂ × ℂ) : 0 ≤ wnorm r v := by
  unfold wnorm
  have h1 := lam_gt_one hr
  positivity

private theorem wnorm_step_one {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = r) (n : ℕ) :
    wnorm r (statesC z (n + 1)) ≤ lam r * wnorm r (statesC z n) := by
  change r ^ 2 * ‖(statesC z n).1 + (statesC z n).2 * z‖ +
      (lam r - 1) * ‖(statesC z n).1 * z ^ 2 + (statesC z n).2 * z‖ ≤
    lam r * (r ^ 2 * ‖(statesC z n).1‖ + (lam r - 1) * ‖(statesC z n).2‖)
  have h1 : 0 < lam r - 1 := sub_pos.mpr (lam_gt_one hr)
  have htri1 : ‖(statesC z n).1 + (statesC z n).2 * z‖ ≤
      ‖(statesC z n).1‖ + r * ‖(statesC z n).2‖ := by
    calc ‖(statesC z n).1 + (statesC z n).2 * z‖
        ≤ ‖(statesC z n).1‖ + ‖(statesC z n).2 * z‖ := norm_add_le _ _
      _ = ‖(statesC z n).1‖ + r * ‖(statesC z n).2‖ := by rw [norm_mul, hz, mul_comm]
  have htri2 : ‖(statesC z n).1 * z ^ 2 + (statesC z n).2 * z‖ ≤
      r ^ 2 * ‖(statesC z n).1‖ + r * ‖(statesC z n).2‖ := by
    calc ‖(statesC z n).1 * z ^ 2 + (statesC z n).2 * z‖
        ≤ ‖(statesC z n).1 * z ^ 2‖ + ‖(statesC z n).2 * z‖ := norm_add_le _ _
      _ = r ^ 2 * ‖(statesC z n).1‖ + r * ‖(statesC z n).2‖ := by
          rw [norm_mul, norm_pow, norm_mul, hz]; ring
  have hsq := lam_sq hr
  have hcb : r ^ 3 + (lam r - 1) * r = lam r * (lam r - 1) := by linarith [hsq]
  calc r ^ 2 * ‖(statesC z n).1 + (statesC z n).2 * z‖ +
        (lam r - 1) * ‖(statesC z n).1 * z ^ 2 + (statesC z n).2 * z‖
      ≤ r ^ 2 * (‖(statesC z n).1‖ + r * ‖(statesC z n).2‖) +
        (lam r - 1) * (r ^ 2 * ‖(statesC z n).1‖ + r * ‖(statesC z n).2‖) := by gcongr
    _ = lam r * (r ^ 2 * ‖(statesC z n).1‖ + (lam r - 1) * ‖(statesC z n).2‖) := by
        linear_combination ‖(statesC z n).2‖ * hcb

private def rhoOuter (r δ : ℝ) : ℝ :=
  1 - (lam r - 1) * (1 + r - √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ))) / lam r ^ 2

private theorem norm_one_add_rexp_le {r δ θ : ℝ} (hr : 0 < r)
    (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|) (hθπ : |θ| ≤ π) :
    ‖1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ)) := by
  have hcos : Real.cos θ ≤ Real.cos δ := by
    rw [← Real.cos_abs θ]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδθ.trans hθπ⟩ ⟨abs_nonneg θ, hθπ⟩ hδθ
  have hnorm_sq : ‖1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 + r) ^ 2 - 2 * r * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 1 + r * Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re, mul_comm Complex.I]
    have him : (1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = r * Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
    rw [hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hle : ‖1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
      (1 + r) ^ 2 - 2 * r * (1 - Real.cos δ) := by
    rw [hnorm_sq]
    nlinarith
  exact Real.le_sqrt_of_sq_le hle

private theorem rhoOuter_lt_one {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδπ : δ ≤ π) :
    0 ≤ rhoOuter r δ ∧ rhoOuter r δ < 1 := by
  unfold rhoOuter
  have hl1 : 0 < lam r - 1 := sub_pos.mpr (lam_gt_one hr)
  have hl0 : 0 < lam r := lam_pos hr
  have hcos : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hδ0.le, hδπ⟩ hδ0
  have hrad_nn : 0 ≤ (1 + r) ^ 2 - 2 * r * (1 - Real.cos δ) := by
    have hcos_nn : 0 ≤ 2 * r * (1 + Real.cos δ) :=
      mul_nonneg (by positivity) (by linarith [Real.neg_one_le_cos δ])
    nlinarith [sq_nonneg (1 - r)]
  have hrad_lt : (1 + r) ^ 2 - 2 * r * (1 - Real.cos δ) < (1 + r) ^ 2 := by nlinarith
  have hsqrt_lt : √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ)) < 1 + r := by
    conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + r)]
    exact Real.sqrt_lt_sqrt hrad_nn hrad_lt
  have hsq_pos : 0 ≤ √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ)) := Real.sqrt_nonneg _
  have hsq := lam_sq hr
  constructor
  · rw [sub_nonneg, div_le_one (sq_pos_of_pos hl0)]
    have hr3 : 0 ≤ r ^ 3 := by positivity
    nlinarith [hsq, hl1, hsq_pos, hr3]
  · rw [sub_lt_self_iff]
    exact div_pos (mul_pos hl1 (sub_pos.mpr hsqrt_lt)) (sq_pos_of_pos hl0)

private theorem wnorm_step_two {r δ θ : ℝ} (hr : 0 < r)
    (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|) (hθπ : |θ| ≤ π) (n : ℕ) :
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    wnorm r (statesC z (n + 2)) ≤ rhoOuter r δ * lam r ^ 2 * wnorm r (statesC z n) := by
  intro z
  have hz : ‖z‖ = r := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have h1z : ‖1 + z‖ ≤ √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ)) :=
    norm_one_add_rexp_le hr hδ0 hδθ hθπ
  set M := √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ))
  have hMle : M ≤ 1 + r := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + r)]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_one δ])
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  have hstep1 : (statesC z (n + 2)).1 =
      (1 + z ^ 3) * (statesC z n).1 + z * (1 + z) * (statesC z n).2 := by
    simp only [statesC]; ring
  have hstep2 : (statesC z (n + 2)).2 =
      z ^ 2 * (1 + z) * (statesC z n).1 + z ^ 2 * (1 + z) * (statesC z n).2 := by
    simp only [statesC]; ring
  have hA : ‖(statesC z (n + 2)).1‖ ≤
      (1 + r ^ 3) * ‖(statesC z n).1‖ + r * M * ‖(statesC z n).2‖ := by
    rw [hstep1]
    calc ‖(1 + z ^ 3) * (statesC z n).1 + z * (1 + z) * (statesC z n).2‖
        ≤ ‖(1 + z ^ 3) * (statesC z n).1‖ + ‖z * (1 + z) * (statesC z n).2‖ := norm_add_le _ _
      _ = ‖1 + z ^ 3‖ * ‖(statesC z n).1‖ + ‖z‖ * ‖1 + z‖ * ‖(statesC z n).2‖ := by
          simp only [norm_mul]
      _ ≤ (1 + r ^ 3) * ‖(statesC z n).1‖ + r * M * ‖(statesC z n).2‖ := by
          have h1z3 : ‖1 + z ^ 3‖ ≤ 1 + r ^ 3 := by
            calc ‖1 + z ^ 3‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 3‖ := norm_add_le _ _
              _ = 1 + r ^ 3 := by rw [norm_one, norm_pow, hz]
          rw [hz]
          gcongr
  have hB : ‖(statesC z (n + 2)).2‖ ≤
      r ^ 2 * M * ‖(statesC z n).1‖ + r ^ 2 * M * ‖(statesC z n).2‖ := by
    rw [hstep2]
    calc ‖z ^ 2 * (1 + z) * (statesC z n).1 + z ^ 2 * (1 + z) * (statesC z n).2‖
        ≤ ‖z ^ 2 * (1 + z) * (statesC z n).1‖ + ‖z ^ 2 * (1 + z) * (statesC z n).2‖ := norm_add_le _ _
      _ = ‖z ^ 2‖ * ‖1 + z‖ * ‖(statesC z n).1‖ + ‖z ^ 2‖ * ‖1 + z‖ * ‖(statesC z n).2‖ := by
          simp only [norm_mul]
      _ ≤ r ^ 2 * M * ‖(statesC z n).1‖ + r ^ 2 * M * ‖(statesC z n).2‖ := by
          rw [norm_pow, hz]
          gcongr
  have hl1 : 0 < lam r - 1 := sub_pos.mpr (lam_gt_one hr)
  have hl0 : 0 < lam r := lam_pos hr
  have hsq := lam_sq hr
  have hrho_def : rhoOuter r δ * lam r ^ 2 = lam r ^ 2 - (lam r - 1) * (1 + r - M) := by
    have hM_def : √((1 + r) ^ 2 - 2 * r * (1 - Real.cos δ)) = M := rfl
    unfold rhoOuter
    rw [hM_def]
    field_simp [hl0.ne']
  unfold wnorm
  rw [hrho_def]
  have hcoefA : r ^ 2 * (1 + r ^ 3) + (lam r - 1) * (r ^ 2 * M) =
      (lam r ^ 2 - (lam r - 1) * (1 + r - M)) * r ^ 2 := by
    nlinarith
  have hcoefB : r ^ 2 * (r * M) + (lam r - 1) * (r ^ 2 * M) ≤
      (lam r ^ 2 - (lam r - 1) * (1 + r - M)) * (lam r - 1) := by
    have hdiff : (lam r ^ 2 - (lam r - 1) * (1 + r - M)) * (lam r - 1) -
        (r ^ 2 * (r * M) + (lam r - 1) * (r ^ 2 * M)) =
        (1 + r - M) * (lam r ^ 2 - (lam r - 1) * (1 + r)) * (lam r - 1) / (1 + r) := by
      have h1r : (1 + r : ℝ) ≠ 0 := by positivity
      field_simp [h1r]
      linear_combination M * (lam r + r) * hsq
    have hpos1 : 0 ≤ 1 + r - M := sub_nonneg.mpr hMle
    have hpos2 : 0 ≤ lam r ^ 2 - (lam r - 1) * (1 + r) := by nlinarith
    have hpos3 : 0 ≤ (1 + r - M) * (lam r ^ 2 - (lam r - 1) * (1 + r)) * (lam r - 1) / (1 + r) := by
      positivity
    linarith
  nlinarith [norm_nonneg (statesC z n).1, norm_nonneg (statesC z n).2]

private theorem wnorm_outer_bound {r δ θ : ℝ} (hr : 0 < r)
    (hδ0 : 0 < δ) (hδθ : δ ≤ |θ|) (hθπ : |θ| ≤ π) (n : ℕ) :
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    wnorm r (statesC z n) ≤
      (if n % 2 = 0 then r ^ 2 else r ^ 2 * lam r) *
        (rhoOuter r δ) ^ (n / 2) * lam r ^ (2 * (n / 2)) := by
  intro z
  have hz : ‖z‖ = r := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hrho := rhoOuter_lt_one hr hδ0 (hδθ.trans hθπ)
  have hl0 := lam_pos hr
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [wnorm, statesC]
  | one =>
    have h1 := wnorm_step_one hr hz 0
    have h0 : wnorm r (statesC z 0) = r ^ 2 := by simp [wnorm, statesC]
    rw [h0] at h1
    simpa [mul_comm] using h1
  | more n ih _ =>
    have h2 := wnorm_step_two hr hδ0 hδθ hθπ n
    have hmod : (n + 2) % 2 = n % 2 := by omega
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hmod, hdiv]
    calc wnorm r (statesC z (n + 2))
        ≤ rhoOuter r δ * lam r ^ 2 * wnorm r (statesC z n) := h2
      _ ≤ rhoOuter r δ * lam r ^ 2 *
          ((if n % 2 = 0 then r ^ 2 else r ^ 2 * lam r) *
            rhoOuter r δ ^ (n / 2) * lam r ^ (2 * (n / 2))) := by
          gcongr
          exact mul_nonneg hrho.1 (sq_nonneg _)
      _ = (if n % 2 = 0 then r ^ 2 else r ^ 2 * lam r) *
            rhoOuter r δ ^ (n / 2 + 1) * lam r ^ (2 * (n / 2 + 1)) := by
          rw [pow_succ, show 2 * (n / 2 + 1) = 2 * (n / 2) + 2 by omega, pow_add]
          ring

private theorem outer_uniform_bound (P : ℕ → ℝ[X])
    (hs : ∀ n, P n = (states n).1 + (states n).2)
    {ya yb δ : ℝ} (hya : 0 < ya) (hyab : ya ≤ yb) (hδ0 : 0 < δ) (hδπ : δ ≤ π) :
    ∃ M η : ℝ, 0 ≤ M ∧ 0 ≤ η ∧ η < 1 ∧
      ∀ r ∈ Icc ya yb, ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π → ∀ n : ℕ,
        ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (P n)‖ ≤
          M * (η * lam r) ^ n := by
  have hK : IsCompact (Icc ya yb) := isCompact_Icc
  have hne : (Icc ya yb).Nonempty := ⟨ya, left_mem_Icc.mpr hyab⟩
  have hlam_cont : ContinuousOn lam (Icc ya yb) := by
    intro r hr
    exact (hasDerivAt_lam (hya.trans_le hr.1)).continuousAt.continuousWithinAt
  have hrho_cont : ContinuousOn (fun r => rhoOuter r δ) (Icc ya yb) := by
    unfold rhoOuter
    refine ContinuousOn.sub continuousOn_const ?_
    refine ContinuousOn.div ?_ (hlam_cont.pow 2) (fun r hr => (sq_pos_of_pos (lam_pos (hya.trans_le hr.1))).ne')
    refine ContinuousOn.mul (hlam_cont.sub continuousOn_const) ?_
    refine ContinuousOn.sub (continuousOn_const.add continuousOn_id) ?_
    exact ContinuousOn.sqrt (by fun_prop)
  obtain ⟨r_max, hr_max_mem, hr_max⟩ := hK.exists_isMaxOn hne hrho_cont
  have hrho_max := rhoOuter_lt_one (hya.trans_le hr_max_mem.1) hδ0 hδπ
  set ρ0 := max (rhoOuter r_max δ) (1 / 4)
  have hρ0_pos : 0 < ρ0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ0_lt : ρ0 < 1 := max_lt hrho_max.2 (by norm_num)
  set η := √ρ0
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hρ0_pos
  have hη_lt : η < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ0_pos.le hρ0_lt
  have hC_cont : ContinuousOn (fun r => r ^ 2 / min (r ^ 2) (lam r - 1)) (Icc ya yb) := by
    refine ContinuousOn.div (continuousOn_id.pow 2)
      ((continuousOn_id.pow 2).inf (hlam_cont.sub continuousOn_const)) ?_
    intro r hr
    have hr0 := hya.trans_le hr.1
    exact (lt_min (sq_pos_of_pos hr0) (sub_pos.mpr (lam_gt_one hr0))).ne'
  obtain ⟨rC, hrC_mem, hrC_max⟩ := hK.exists_isMaxOn hne hC_cont
  set C0 := rC ^ 2 / min (rC ^ 2) (lam rC - 1)
  have hC0_nn : 0 ≤ C0 := by
    have hr0 := hya.trans_le hrC_mem.1
    exact div_nonneg (sq_nonneg _) (lt_min (sq_pos_of_pos hr0) (sub_pos.mpr (lam_gt_one hr0))).le
  refine ⟨C0 / η, η, div_nonneg hC0_nn hη_pos.le, hη_pos.le, hη_lt, ?_⟩
  intro r hr θ hδθ hθπ n
  have hr0 := hya.trans_le hr.1
  have hl0 := lam_pos hr0
  have hl1 := sub_pos.mpr (lam_gt_one hr0)
  have hmin_pos : 0 < min (r ^ 2) (lam r - 1) := lt_min (sq_pos_of_pos hr0) hl1
  have hP_le : ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (P n)‖ ≤
      wnorm r (statesC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n) /
        min (r ^ 2) (lam r - 1) := by
    rw [aeval_P_eq_statesC P hs, le_div_iff₀ hmin_pos]
    calc ‖(statesC _ n).1 + (statesC _ n).2‖ * min (r ^ 2) (lam r - 1)
        ≤ (‖(statesC _ n).1‖ + ‖(statesC _ n).2‖) * min (r ^ 2) (lam r - 1) := by
          gcongr; exact norm_add_le _ _
      _ ≤ r ^ 2 * ‖(statesC _ n).1‖ + (lam r - 1) * ‖(statesC _ n).2‖ := by
          have h1 := min_le_left (r ^ 2) (lam r - 1)
          have h2 := min_le_right (r ^ 2) (lam r - 1)
          nlinarith [norm_nonneg (statesC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n).1,
            norm_nonneg (statesC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n).2]
  have hw := wnorm_outer_bound hr0 hδ0 hδθ hθπ n
  have hrho_le : rhoOuter r δ ≤ ρ0 := (hr_max hr).trans (le_max_left _ _)
  have hrho_nn : 0 ≤ rhoOuter r δ := (rhoOuter_lt_one hr0 hδ0 (hδθ.trans hθπ)).1
  have hCr_le : r ^ 2 / min (r ^ 2) (lam r - 1) ≤ C0 := hrC_max hr
  have hηsq : η ^ 2 = ρ0 := Real.sq_sqrt hρ0_pos.le
  calc ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (P n)‖
      ≤ wnorm r (statesC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) n) /
          min (r ^ 2) (lam r - 1) := hP_le
    _ ≤ ((if n % 2 = 0 then r ^ 2 else r ^ 2 * lam r) *
          rhoOuter r δ ^ (n / 2) * lam r ^ (2 * (n / 2))) /
          min (r ^ 2) (lam r - 1) := by gcongr
    _ ≤ ((if n % 2 = 0 then r ^ 2 else r ^ 2 * lam r) *
          ρ0 ^ (n / 2) * lam r ^ (2 * (n / 2))) /
          min (r ^ 2) (lam r - 1) := by gcongr
    _ ≤ (C0 / η) * (η * lam r) ^ n := by
          rw [mul_pow]
          have hpow_ρ : ρ0 ^ (n / 2) = η ^ (2 * (n / 2)) := by
            rw [pow_mul, hηsq]
          rw [hpow_ρ]
          by_cases hev : n % 2 = 0
          · have hn2 : 2 * (n / 2) = n := by omega
            rw [if_pos hev, hn2]
            have h1 : (r ^ 2 / min (r ^ 2) (lam r - 1)) ≤ C0 / η := by
              calc r ^ 2 / min (r ^ 2) (lam r - 1) ≤ C0 := hCr_le
                _ ≤ C0 / η := le_div_self hC0_nn hη_pos hη_lt.le
            calc r ^ 2 * η ^ n * lam r ^ n / min (r ^ 2) (lam r - 1)
                = (r ^ 2 / min (r ^ 2) (lam r - 1)) * (η ^ n * lam r ^ n) := by ring
              _ ≤ (C0 / η) * (η ^ n * lam r ^ n) := by gcongr
          · have hn2 : 2 * (n / 2) + 1 = n := by omega
            rw [if_neg hev]
            have hηn : η ^ (2 * (n / 2)) = η ^ n / η := by
              have : η ^ n = η ^ (2 * (n / 2)) * η := by
                conv_lhs => rw [← hn2, pow_succ]
              field_simp [hη_pos.ne']; linarith
            have hln : lam r * lam r ^ (2 * (n / 2)) = lam r ^ n := by
              conv_rhs => rw [← hn2, pow_succ, mul_comm]
            calc r ^ 2 * lam r * η ^ (2 * (n / 2)) * lam r ^ (2 * (n / 2)) /
                  min (r ^ 2) (lam r - 1)
                = (r ^ 2 / min (r ^ 2) (lam r - 1)) / η * (η ^ n * lam r ^ n) := by
                  rw [hηn, ← hln]; ring
              _ ≤ (C0 / η) * (η ^ n * lam r ^ n) := by gcongr

/-! Section 5: Local complex analyticity and derivatives near `θ = 0` -/

private def discC (z : ℂ) : ℂ := (1 - z) ^ 2 + 4 * z ^ 3
private def sqrtDiscC (z : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (discC z))
private def lamPlusC (z : ℂ) : ℂ := (1 + z + sqrtDiscC z) / 2
private def lamMinusC (z : ℂ) : ℂ := (1 + z - sqrtDiscC z) / 2
private def ampPlusC (z : ℂ) : ℂ := (1 + z ^ 2 - lamMinusC z) / sqrtDiscC z
private def ampMinusC (z : ℂ) : ℂ := (lamPlusC z - (1 + z ^ 2)) / sqrtDiscC z
private def alphaC (z : ℂ) : ℂ := (z * lamPlusC z - z + 3 * z ^ 3) / (sqrtDiscC z * lamPlusC z)
private def quadFormC (z : ℂ) : ℂ :=
  z ^ 3 * ((z + 1) * (2 * z ^ 3 + 17 * z ^ 2 - 16 * z + 9) +
    (z - 3) ^ 2 * sqrtDiscC z) /
  (2 * sqrtDiscC z ^ 3 * lamPlusC z ^ 2)

private theorem sqrtDiscC_sq {z : ℂ} (hz : discC z ≠ 0) : sqrtDiscC z ^ 2 = discC z := by
  unfold sqrtDiscC
  rw [sq, ← Complex.exp_add]
  have h1 : (1 / 2 : ℂ) * Complex.log (discC z) + (1 / 2 : ℂ) * Complex.log (discC z) =
      Complex.log (discC z) := by ring
  rw [h1, Complex.exp_log hz]

private theorem sqrtDiscC_ne_zero (z : ℂ) : sqrtDiscC z ≠ 0 := Complex.exp_ne_zero _

private theorem aeval_P_spectral (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X ^ 2)
    (hr : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n)
    {z : ℂ} (hz : discC z ≠ 0) (n : ℕ) :
    Polynomial.aeval z (P n) =
      ampPlusC z * lamPlusC z ^ n + ampMinusC z * lamMinusC z ^ n := by
  have hs0 : sqrtDiscC z ≠ 0 := sqrtDiscC_ne_zero z
  have hs2 : sqrtDiscC z ^ 2 = (1 - z) ^ 2 + 4 * z ^ 3 := sqrtDiscC_sq hz
  have hlp : lamPlusC z ^ 2 = (1 + z) * lamPlusC z + (z ^ 3 - z) := by
    unfold lamPlusC
    linear_combination (1 / 4 : ℂ) * hs2
  have hlm : lamMinusC z ^ 2 = (1 + z) * lamMinusC z + (z ^ 3 - z) := by
    unfold lamMinusC
    linear_combination (1 / 4 : ℂ) * hs2
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [h0, map_one, pow_zero, pow_zero, mul_one, mul_one]
    unfold ampPlusC ampMinusC lamPlusC lamMinusC
    field_simp [hs0]
    ring
  | one =>
    rw [h1, map_add, map_one, map_pow, aeval_X, pow_one, pow_one]
    unfold ampPlusC ampMinusC lamPlusC lamMinusC
    field_simp [hs0]
    ring
  | more n ih ih' =>
    rw [hr n]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, aeval_X]
    rw [ih', ih]
    have hp2 : lamPlusC z ^ (n + 2) = lamPlusC z ^ 2 * lamPlusC z ^ n := by ring
    have hm2 : lamMinusC z ^ (n + 2) = lamMinusC z ^ 2 * lamMinusC z ^ n := by ring
    rw [hp2, hm2, hlp, hlm]
    ring

private theorem complex_vals_real {r : ℝ} (hr : 0 < r) :
    discC (r : ℂ) = (disc r : ℂ) ∧
    sqrtDiscC (r : ℂ) = (√(disc r) : ℂ) ∧
    lamPlusC (r : ℂ) = (lam r : ℂ) ∧
    lamMinusC (r : ℂ) = (lamMinus r : ℂ) ∧
    ampPlusC (r : ℂ) = (amp r : ℂ) ∧
    alphaC (r : ℂ) = (slope r : ℂ) ∧
    quadFormC (r : ℂ) = (quadForm r : ℂ) := by
  have hd : discC (r : ℂ) = (disc r : ℂ) := by unfold discC disc; push_cast; ring
  have hsd : sqrtDiscC (r : ℂ) = (√(disc r) : ℂ) := by
    unfold sqrtDiscC
    rw [hd, ← Complex.ofReal_log (disc_pos hr).le]
    have h1 : (1 / 2 : ℂ) * (Real.log (disc r) : ℂ) = ((Real.log (disc r) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (disc_pos hr)]
    congr 2; ring
  have hlp : lamPlusC (r : ℂ) = (lam r : ℂ) := by
    unfold lamPlusC lam; rw [hsd]; push_cast; ring
  have hlm : lamMinusC (r : ℂ) = (lamMinus r : ℂ) := by
    unfold lamMinusC lamMinus; rw [hsd]; push_cast; ring
  have hap : ampPlusC (r : ℂ) = (amp r : ℂ) := by
    unfold ampPlusC amp; rw [hlm, hsd]; unfold lamMinus; push_cast; ring
  have hal : alphaC (r : ℂ) = (S_mo_212518_c3.slope r : ℂ) := by
    unfold alphaC S_mo_212518_c3.slope; rw [hlp, hsd]; push_cast; ring
  have hqf : quadFormC (r : ℂ) = (quadForm r : ℂ) := by
    unfold quadFormC quadForm; rw [hlp, hsd]; push_cast; ring
  exact ⟨hd, hsd, hlp, hlm, hap, hal, hqf⟩

private def phi (r θ : ℝ) : ℂ :=
  Complex.log (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
    Complex.log (lam r : ℂ) - Complex.I * (slope r : ℂ) * (θ : ℂ)

private def phi' (r θ : ℝ) : ℂ :=
  Complex.I * (alphaC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (slope r : ℂ))

private theorem phi_zero {r : ℝ} (hr : 0 < r) : phi r 0 = 0 := by
  unfold phi
  simp [(complex_vals_real hr).2.2.1]

private theorem phi'_zero {r : ℝ} (hr : 0 < r) : phi' r 0 = 0 := by
  unfold phi'
  simp [(complex_vals_real hr).2.2.2.2.2.1]

private theorem cexp_mul_phi {r θ : ℝ} (hr : 0 < r)
    (hlp_ne : lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0) (n : ℕ) :
    Complex.exp ((n : ℂ) * phi r θ) =
      (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / (lam r : ℂ)) ^ n *
        Complex.exp (-Complex.I * ((n : ℂ) * (slope r : ℂ)) * (θ : ℂ)) := by
  rw [Complex.exp_nat_mul]
  unfold phi
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hlp_ne,
    Complex.exp_log (by exact_mod_cast (lam_pos hr).ne'), div_eq_mul_inv,
    ← Complex.exp_neg, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

private theorem hasDerivAt_circ (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
  exact ((h1.cexp).const_mul (r : ℂ)).congr_deriv (by ring)

private theorem hasDerivAt_sqrtDiscC_circ {r θ : ℝ}
    (hd : 0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :
    let z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    HasDerivAt (fun t : ℝ => sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * z * (6 * z ^ 2 + z - 1) / sqrtDiscC z) θ := by
  intro z
  have hsp : discC z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hd)
  have hd_ne : discC z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hd; exact lt_irrefl 0 hd
  have hdisc_d : HasDerivAt (fun w : ℂ => discC w) (12 * z ^ 2 + 2 * z - 2) z := by
    have h1 : HasDerivAt (fun w : ℂ => (1 - w) ^ 2) (2 * (1 - z) ^ 1 * (-1)) z :=
      ((hasDerivAt_id z).const_sub 1).pow 2
    have h2 : HasDerivAt (fun w : ℂ => 4 * w ^ 3) (4 * (3 * z ^ 2)) z :=
      (hasDerivAt_pow 3 z).const_mul 4
    exact (h1.add h2).congr_deriv (by ring)
  have hcomp1 := hdisc_d.comp θ (hasDerivAt_circ r θ)
  have hcomp2 := (Complex.hasDerivAt_log hsp).comp θ hcomp1
  have hcomp3 : HasDerivAt (fun t : ℝ => sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) _ θ :=
    (hcomp2.const_mul (1 / 2 : ℂ)).cexp
  refine hcomp3.congr_deriv ?_
  have hs0 : sqrtDiscC z ≠ 0 := sqrtDiscC_ne_zero z
  have hs2 : sqrtDiscC z ^ 2 = discC z := sqrtDiscC_sq hd_ne
  change sqrtDiscC z * ((1 / 2 : ℂ) * ((discC z)⁻¹ * ((12 * z ^ 2 + 2 * z - 2) * (Complex.I * z)))) =
    Complex.I * z * (6 * z ^ 2 + z - 1) / sqrtDiscC z
  rw [← hs2]
  field_simp [hs0]
  ring

private theorem hasDerivAt_lamPlusC_circ {r θ : ℝ}
    (hd : 0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :
    let z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    HasDerivAt (fun t : ℝ => lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)) θ := by
  intro z
  have h1 := ((hasDerivAt_circ r θ).const_add (1 : ℂ)).add (hasDerivAt_sqrtDiscC_circ hd)
  have h2 : HasDerivAt (fun t : ℝ => lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) _ θ :=
    h1.div_const (2 : ℂ)
  refine h2.congr_deriv ?_
  have hs0 : sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := sqrtDiscC_ne_zero _
  dsimp only [z]
  field_simp [hs0]
  ring

private theorem hasDerivAt_phi {r θ : ℝ}
    (hd : 0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
    (hl : 0 < (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :
    HasDerivAt (phi r) (phi' r θ) θ := by
  set z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hsp : lamPlusC z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hl)
  have hl_ne : lamPlusC z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hl; exact lt_irrefl 0 hl
  have hlog := (Complex.hasDerivAt_log hsp).comp θ (hasDerivAt_lamPlusC_circ hd)
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (slope r : ℂ) * (t : ℂ))
      (Complex.I * (slope r : ℂ)) θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (slope r : ℂ))
  have htot : HasDerivAt (phi r) _ θ := (hlog.sub_const (Complex.log (lam r : ℂ))).sub hlin
  refine htot.congr_deriv ?_
  have hs0 : sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := sqrtDiscC_ne_zero _
  have hlam2 : 1 + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) +
      sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
    intro h; apply hl_ne; unfold lamPlusC; dsimp only [z]; rw [h]; simp
  unfold phi' alphaC lamPlusC
  dsimp only [z]
  field_simp [hlam2, hs0]
  ring

private theorem hasDerivAt_phi' {r θ : ℝ}
    (hd : 0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
    (hl : 0 < (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :
    HasDerivAt (phi' r) (-quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  set z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hd_ne : discC z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hd; exact lt_irrefl 0 hd
  have hl_ne : lamPlusC z ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hl; exact lt_irrefl 0 hl
  have hs0 := sqrtDiscC_ne_zero z
  have hs2 : sqrtDiscC z ^ 2 = (1 - z) ^ 2 + 4 * z ^ 3 := sqrtDiscC_sq hd_ne
  have hz_d := hasDerivAt_circ r θ
  have hs_d := hasDerivAt_sqrtDiscC_circ hd
  have hl_d := hasDerivAt_lamPlusC_circ hd
  have hnum : HasDerivAt (fun t : ℝ =>
      let w := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      w * lamPlusC w - w + 3 * w ^ 3)
      (Complex.I * z * lamPlusC z +
        z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)) -
        Complex.I * z + 9 * Complex.I * z ^ 3) θ := by
    have h1 := (hz_d.mul hl_d).sub hz_d
    have h2 : HasDerivAt (fun t : ℝ =>
        3 * ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 3)
        (3 * (3 * z ^ 2 * (Complex.I * z))) θ :=
      ((hz_d.pow 3).const_mul (3 : ℂ))
    exact (h1.add h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ =>
      let w := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
      sqrtDiscC w * lamPlusC w)
      ((Complex.I * z * (6 * z ^ 2 + z - 1) / sqrtDiscC z) * lamPlusC z +
        sqrtDiscC z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z))) θ :=
    hs_d.mul hl_d
  have hq := ((hnum.div hden (mul_ne_zero hs0 hl_ne)).sub_const (slope r : ℂ)).const_mul Complex.I
  dsimp only at hq
  have hq_eq :
      Complex.I *
        (((Complex.I * z * lamPlusC z +
            z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)) -
            Complex.I * z + 9 * Complex.I * z ^ 3) * (sqrtDiscC z * lamPlusC z) -
          (z * lamPlusC z - z + 3 * z ^ 3) *
            ((Complex.I * z * (6 * z ^ 2 + z - 1) / sqrtDiscC z) * lamPlusC z +
              sqrtDiscC z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)))) /
          (sqrtDiscC z * lamPlusC z) ^ 2) =
      -quadFormC z := by
    have hpull :
        Complex.I *
          (((Complex.I * z * lamPlusC z +
              z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)) -
              Complex.I * z + 9 * Complex.I * z ^ 3) * (sqrtDiscC z * lamPlusC z) -
            (z * lamPlusC z - z + 3 * z ^ 3) *
              ((Complex.I * z * (6 * z ^ 2 + z - 1) / sqrtDiscC z) * lamPlusC z +
                sqrtDiscC z * (Complex.I * z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)))) /
            (sqrtDiscC z * lamPlusC z) ^ 2) =
        -((z * lamPlusC z +
              z * (z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)) -
              z + 9 * z ^ 3) * (sqrtDiscC z * lamPlusC z) -
            (z * lamPlusC z - z + 3 * z ^ 3) *
              ((z * (6 * z ^ 2 + z - 1) / sqrtDiscC z) * lamPlusC z +
                sqrtDiscC z * (z * (sqrtDiscC z + 6 * z ^ 2 + z - 1) / (2 * sqrtDiscC z)))) /
            (sqrtDiscC z * lamPlusC z) ^ 2 := by
      field_simp [hs0, hl_ne]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hpull, neg_div]
    congr 1
    set s := sqrtDiscC z
    unfold quadFormC lamPlusC
    have hlam2 : 1 + z + s ≠ 0 := by
      intro h; apply hl_ne; unfold lamPlusC; rw [h]; simp
    have hden_ne : s ^ 3 * (1 + z + s) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hs0) (pow_ne_zero 2 hlam2)
    apply mul_right_cancel₀ hden_ne
    have hl_id :
        (((z * ((1 + z + s) / 2) + z * (z * (s + 6 * z ^ 2 + z - 1) / (2 * s)) - z + 9 * z ^ 3) *
            (s * ((1 + z + s) / 2)) -
          (z * ((1 + z + s) / 2) - z + 3 * z ^ 3) *
            ((z * (6 * z ^ 2 + z - 1) / s) * ((1 + z + s) / 2) +
              s * (z * (s + 6 * z ^ 2 + z - 1) / (2 * s)))) /
          (s * ((1 + z + s) / 2)) ^ 2) * (s ^ 3 * (1 + z + s) ^ 2) =
        s ^ 4 * z + 18 * s ^ 3 * z ^ 3 + 2 * s ^ 3 * z ^ 2 + 6 * s ^ 2 * z ^ 4 +
          18 * s ^ 2 * z ^ 3 + 3 * s ^ 2 * z ^ 2 - s ^ 2 * z - 72 * s * z ^ 6 -
          24 * s * z ^ 5 + 22 * s * z ^ 4 + 4 * s * z ^ 3 - 2 * s * z ^ 2 -
          36 * z ^ 7 - 48 * z ^ 6 - z ^ 5 + 13 * z ^ 4 + z ^ 3 - z ^ 2 := by
      field_simp [hs0, hlam2]; ring
    have hr_id :
        (z ^ 3 * ((z + 1) * (2 * z ^ 3 + 17 * z ^ 2 - 16 * z + 9) + (z - 3) ^ 2 * s) /
          (2 * s ^ 3 * ((1 + z + s) / 2) ^ 2)) * (s ^ 3 * (1 + z + s) ^ 2) =
        2 * s * z ^ 5 - 12 * s * z ^ 4 + 18 * s * z ^ 3 + 4 * z ^ 7 + 38 * z ^ 6 +
          2 * z ^ 5 - 14 * z ^ 4 + 18 * z ^ 3 := by
      field_simp [hs0, hlam2]; ring
    rw [hl_id, hr_id]
    linear_combination z * (s ^ 2 + 18 * s * z ^ 2 + 2 * s * z + 10 * z ^ 3 + 19 * z ^ 2 + z) * hs2
  rw [hq_eq] at hq
  exact hq

private theorem local_disc_pos_box {ya yb : ℝ} (hya : 0 < ya) (hyab : ya ≤ yb) :
    ∃ δ1' : ℝ, 0 < δ1' ∧ δ1' ≤ π / 3 ∧
      ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ1') δ1',
        0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re := by
  have hK : IsCompact (Icc ya yb) := isCompact_Icc
  have hne : (Icc ya yb).Nonempty := ⟨ya, left_mem_Icc.mpr hyab⟩
  have hbox1 : IsCompact (Icc ya yb ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
  have hdisc_re_cont : Continuous (fun p : ℝ × ℝ =>
      (discC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))).re) := by
    unfold discC; fun_prop
  obtain ⟨r_d, hr_d_mem, hr_d_min⟩ := hK.exists_isMinOn hne
    (show ContinuousOn disc (Icc ya yb) by unfold disc; fun_prop)
  have hd_min : 0 < disc r_d := disc_pos (hya.trans_le hr_d_mem.1)
  have huc1 := Metric.uniformContinuousOn_iff.mp
    (hbox1.uniformContinuousOn_of_continuous hdisc_re_cont.continuousOn)
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := huc1 (disc r_d / 2) (half_pos hd_min)
  let δ1' := min (δ1 / 2) (π / 3)
  have hδ1'_pos : 0 < δ1' := lt_min (half_pos hδ1_pos) (by positivity)
  have hδ1'_le_third : δ1' ≤ π / 3 := min_le_right _ _
  have hδ1'_le_pi : δ1' ≤ π := hδ1'_le_third.trans (by linarith [Real.pi_pos])
  refine ⟨δ1', hδ1'_pos, hδ1'_le_third, ?_⟩
  intro r hr θ hθ
  have hp1 : (r, θ) ∈ Icc ya yb ×ˢ Icc (-π) π :=
    ⟨hr, ⟨by linarith [hθ.1, hδ1'_le_pi], hθ.2.trans hδ1'_le_pi⟩⟩
  have hp0 : (r, (0 : ℝ)) ∈ Icc ya yb ×ˢ Icc (-π) π :=
    ⟨hr, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hdist : dist (r, θ) (r, (0 : ℝ)) < δ1 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg θ)]
    have habs : |θ| ≤ δ1' := abs_le.mpr hθ
    linarith [min_le_left (δ1 / 2) (π / 3)]
  have hclose := hδ1 (r, θ) hp1 (r, 0) hp0 hdist
  rw [Real.dist_eq] at hclose
  have hval0 : (discC ((r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))).re = disc r := by
    simp [(complex_vals_real (hya.trans_le hr.1)).1]
  rw [hval0] at hclose
  have hmin_r : disc r_d ≤ disc r := hr_d_min hr
  linarith [(abs_lt.mp hclose).1]

private theorem local_cont_K2 {ya yb δ1' : ℝ}
    (hdisc_pos_box : ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ1') δ1',
      0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) :
    let K2 := Icc ya yb ×ˢ Icc (-δ1') δ1'
    ContinuousOn (fun p : ℝ × ℝ => sqrtDiscC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 ∧
    ContinuousOn (fun p : ℝ × ℝ => lamPlusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 ∧
    ContinuousOn (fun p : ℝ × ℝ => lamMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 ∧
    ContinuousOn (fun p : ℝ × ℝ => ‖ampMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))‖) K2 := by
  intro K2
  have hsqrt_cont : ContinuousOn
      (fun p : ℝ × ℝ => sqrtDiscC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 := by
    intro p hp
    have hsp : discC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hdisc_pos_box p.1 hp.1 p.2 hp.2))
    have hc1 : ContinuousAt (fun q : ℝ × ℝ =>
        discC ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))) p := by unfold discC; fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ =>
        Complex.log (discC ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))))) p :=
      ContinuousAt.comp (g := Complex.log)
        (f := fun q : ℝ × ℝ => discC ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ))))
        (continuousAt_clog hsp) hc1
    have hc3 : ContinuousAt (fun q : ℝ × ℝ =>
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log (discC ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))))) p :=
      ContinuousAt.comp (g := Complex.exp)
        (f := fun q : ℝ × ℝ => (1 / 2 : ℂ) *
          Complex.log (discC ((q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)))))
        Complex.continuous_exp.continuousAt (continuousAt_const.mul hc2)
    exact hc3.continuousWithinAt
  have hlp_cont : ContinuousOn
      (fun p : ℝ × ℝ => lamPlusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 := by
    unfold lamPlusC
    exact ((continuousOn_const.add (by fun_prop)).add hsqrt_cont).div_const 2
  have hlm_cont : ContinuousOn
      (fun p : ℝ × ℝ => lamMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) K2 := by
    unfold lamMinusC
    exact ((continuousOn_const.add (by fun_prop)).sub hsqrt_cont).div_const 2
  have hampm_cont : ContinuousOn
      (fun p : ℝ × ℝ => ‖ampMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))‖) K2 := by
    refine continuous_norm.comp_continuousOn ?_
    unfold ampMinusC
    refine ContinuousOn.div (hlp_cont.sub (by fun_prop)) hsqrt_cont ?_
    intro p _; exact sqrtDiscC_ne_zero _
  exact ⟨hsqrt_cont, hlp_cont, hlm_cont, hampm_cont⟩

private theorem local_delta2 {ya yb δ1' : ℝ} (hya : 0 < ya) (hδ1'_pos : 0 < δ1')
    (hlp_cont : ContinuousOn
      (fun p : ℝ × ℝ => lamPlusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))))
      (Icc ya yb ×ˢ Icc (-δ1') δ1')) :
    ∃ δ2 : ℝ, 0 < δ2 ∧ δ2 ≤ δ1' ∧
      ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ2) δ2,
        0 < (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re := by
  have hK2 : IsCompact (Icc ya yb ×ˢ Icc (-δ1') δ1') := isCompact_Icc.prod isCompact_Icc
  have hlp_re_uc := Metric.uniformContinuousOn_iff.mp
    (hK2.uniformContinuousOn_of_continuous (Complex.continuous_re.comp_continuousOn hlp_cont))
  obtain ⟨d2, hd2_pos, hd2⟩ := hlp_re_uc (1 / 2) (by norm_num)
  refine ⟨min δ1' (d2 / 2), lt_min hδ1'_pos (half_pos hd2_pos), min_le_left _ _, ?_⟩
  intro r hr θ hθ
  have hr0 := hya.trans_le hr.1
  have hle1 : min δ1' (d2 / 2) ≤ δ1' := min_le_left _ _
  have hle2 : min δ1' (d2 / 2) ≤ d2 / 2 := min_le_right _ _
  have hp_mem : (r, θ) ∈ Icc ya yb ×ˢ Icc (-δ1') δ1' :=
    ⟨hr, ⟨by linarith only [hθ.1, hle1], hθ.2.trans hle1⟩⟩
  have hp0_mem : (r, (0 : ℝ)) ∈ Icc ya yb ×ˢ Icc (-δ1') δ1' :=
    ⟨hr, ⟨neg_nonpos.mpr hδ1'_pos.le, hδ1'_pos.le⟩⟩
  have hdist : dist (r, θ) (r, (0 : ℝ)) < d2 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg θ)]
    have habs : |θ| ≤ min δ1' (d2 / 2) := abs_le.mpr hθ
    linarith only [habs, hle2, hd2_pos]
  have hcl := hd2 (r, θ) hp_mem (r, 0) hp0_mem hdist
  simp only [Function.comp_apply, Real.dist_eq] at hcl
  have hval0 : (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))).re = lam r := by
    simp [(complex_vals_real hr0).2.2.1]
  rw [hval0] at hcl
  linarith only [(abs_lt.mp hcl).1, lam_gt_one hr0]

private theorem local_delta3 {ya yb δ1' : ℝ} (hya : 0 < ya) (hyab : ya ≤ yb) (hδ1'_pos : 0 < δ1')
    (hlm_cont : ContinuousOn
      (fun p : ℝ × ℝ => lamMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))))
      (Icc ya yb ×ˢ Icc (-δ1') δ1')) :
    ∃ δ3 ηm : ℝ, 0 < δ3 ∧ δ3 ≤ δ1' ∧ 0 ≤ ηm ∧ ηm < 1 ∧
      ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ3) δ3,
        ‖lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ ηm * lam r := by
  have hK : IsCompact (Icc ya yb) := isCompact_Icc
  have hne : (Icc ya yb).Nonempty := ⟨ya, left_mem_Icc.mpr hyab⟩
  have hK2 : IsCompact (Icc ya yb ×ˢ Icc (-δ1') δ1') := isCompact_Icc.prod isCompact_Icc
  have hlam_real_cont : ContinuousOn (fun p : ℝ × ℝ => lam p.1) (Icc ya yb ×ˢ Icc (-δ1') δ1') := by
    intro p hp
    have h1 := (hasDerivAt_lam (hya.trans_le hp.1.1)).continuousAt
    exact (h1.comp continuous_fst.continuousAt).continuousWithinAt
  have hratio_real_cont : ContinuousOn (fun r => |lamMinus r| / lam r) (Icc ya yb) := by
    have h1 : ContinuousOn lam (Icc ya yb) := fun r hr =>
      (hasDerivAt_lam (hya.trans_le hr.1)).continuousAt.continuousWithinAt
    have h2 : ContinuousOn lamMinus (Icc ya yb) := by
      unfold lamMinus
      exact ((continuousOn_const.add continuousOn_id).sub
        (ContinuousOn.sqrt (by unfold disc; fun_prop))).div_const 2
    exact (continuous_abs.comp_continuousOn h2).div h1 (fun r hr => (lam_pos (hya.trans_le hr.1)).ne')
  obtain ⟨r_m, hr_m_mem, hr_m_max⟩ := hK.exists_isMaxOn hne hratio_real_cont
  have hm_lt : |lamMinus r_m| / lam r_m < 1 :=
    (div_lt_one (lam_pos (hya.trans_le hr_m_mem.1))).mpr (abs_lamMinus_lt (hya.trans_le hr_m_mem.1))
  let gap := (1 - |lamMinus r_m| / lam r_m) / 2
  have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hm_lt)
  have hratio_cont : ContinuousOn
      (fun p : ℝ × ℝ => ‖lamMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))‖ / lam p.1)
      (Icc ya yb ×ˢ Icc (-δ1') δ1') :=
    (continuous_norm.comp_continuousOn hlm_cont).div hlam_real_cont
      (fun p hp => (lam_pos (hya.trans_le hp.1.1)).ne')
  have hratio_uc := Metric.uniformContinuousOn_iff.mp
    (hK2.uniformContinuousOn_of_continuous hratio_cont)
  obtain ⟨d3, hd3_pos, hd3⟩ := hratio_uc gap hgap_pos
  let ηm := |lamMinus r_m| / lam r_m + gap
  have hηm_nn : 0 ≤ ηm := add_nonneg (div_nonneg (abs_nonneg _) (lam_pos (hya.trans_le hr_m_mem.1)).le) hgap_pos.le
  have hηm_lt : ηm < 1 := by dsimp only [ηm, gap]; linarith only [hm_lt]
  refine ⟨min δ1' (d3 / 2), ηm, lt_min hδ1'_pos (half_pos hd3_pos), min_le_left _ _, hηm_nn, hηm_lt, ?_⟩
  intro r hr θ hθ
  have hr0 := hya.trans_le hr.1
  have hle1 : min δ1' (d3 / 2) ≤ δ1' := min_le_left _ _
  have hle3 : min δ1' (d3 / 2) ≤ d3 / 2 := min_le_right _ _
  have hp_mem : (r, θ) ∈ Icc ya yb ×ˢ Icc (-δ1') δ1' :=
    ⟨hr, ⟨by linarith only [hθ.1, hle1], hθ.2.trans hle1⟩⟩
  have hp0_mem : (r, (0 : ℝ)) ∈ Icc ya yb ×ˢ Icc (-δ1') δ1' :=
    ⟨hr, ⟨neg_nonpos.mpr hδ1'_pos.le, hδ1'_pos.le⟩⟩
  have hdist : dist (r, θ) (r, (0 : ℝ)) < d3 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg θ)]
    have habs : |θ| ≤ min δ1' (d3 / 2) := abs_le.mpr hθ
    linarith only [habs, hle3, hd3_pos]
  have hcl := hd3 (r, θ) hp_mem (r, 0) hp0_mem hdist
  simp only [Function.comp_apply, Real.dist_eq] at hcl
  have hval0 : ‖lamMinusC ((r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))‖ / lam r =
      |lamMinus r| / lam r := by
    simp [(complex_vals_real hr0).2.2.2.1, Real.norm_eq_abs]
  rw [hval0] at hcl
  have hle : ‖lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ / lam r ≤ ηm := by
    have hm_r : |lamMinus r| / lam r ≤ |lamMinus r_m| / lam r_m := hr_m_max hr
    have hηm_eq : ηm = |lamMinus r_m| / lam r_m + gap := rfl
    linarith only [(abs_lt.mp hcl).2, hm_r, hηm_eq]
  exact (div_le_iff₀ (lam_pos hr0)).mp hle

private theorem local_ampMinus_bound {ya yb δ1' : ℝ}
    (hampm_cont : ContinuousOn
      (fun p : ℝ × ℝ => ‖ampMinusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))‖)
      (Icc ya yb ×ˢ Icc (-δ1') δ1')) :
    ∃ Mm : ℝ, 0 ≤ Mm ∧
      ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ1') δ1',
        ‖ampMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ Mm := by
  have hK2 : IsCompact (Icc ya yb ×ˢ Icc (-δ1') δ1') := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mm, hMm⟩ := hK2.bddAbove_image hampm_cont
  exact ⟨max Mm 0, le_max_right _ _,
    fun r hr θ hθ => (hMm ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩).trans (le_max_left _ _)⟩

private theorem local_domain_exists {ya yb : ℝ} (hya : 0 < ya) (hyab : ya ≤ yb) :
    ∃ δ0 ηm Mm : ℝ, 0 < δ0 ∧ δ0 < π / 2 ∧ 0 ≤ ηm ∧ ηm < 1 ∧ 0 ≤ Mm ∧
      ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ0) δ0,
        0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re ∧
        0 < (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re ∧
        ‖lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ ηm * lam r ∧
        ‖ampMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ Mm := by
  obtain ⟨δ1', hδ1'_pos, hδ1'_le_third, hdisc_pos_box⟩ := local_disc_pos_box hya hyab
  obtain ⟨_, hlp_cont, hlm_cont, hampm_cont⟩ := local_cont_K2 hdisc_pos_box
  obtain ⟨δ2, hδ2_pos, hδ2_le, hlp_pos⟩ := local_delta2 hya hδ1'_pos hlp_cont
  obtain ⟨δ3, ηm, hδ3_pos, hδ3_le, hηm_nn, hηm_lt, hlm_bd⟩ := local_delta3 hya hyab hδ1'_pos hlm_cont
  obtain ⟨Mm, hMm_nn, hMm_bd⟩ := local_ampMinus_bound hampm_cont
  have hδ0_pos : 0 < min δ2 δ3 := lt_min hδ2_pos hδ3_pos
  have hδ0_le2 : min δ2 δ3 ≤ δ2 := min_le_left _ _
  have hδ0_le3 : min δ2 δ3 ≤ δ3 := min_le_right _ _
  have hδ0_le1 : min δ2 δ3 ≤ δ1' := hδ0_le2.trans hδ2_le
  have hδ0_lt_half_pi : min δ2 δ3 < π / 2 :=
    lt_of_le_of_lt (hδ0_le1.trans hδ1'_le_third) (by linarith only [Real.pi_pos])
  refine ⟨min δ2 δ3, ηm, Mm, hδ0_pos, hδ0_lt_half_pi, hηm_nn, hηm_lt, hMm_nn, ?_⟩
  intro r hr θ hθ
  have hθ1 : θ ∈ Icc (-δ1') δ1' := ⟨by linarith only [hθ.1, hδ0_le1], hθ.2.trans hδ0_le1⟩
  have hθ2 : θ ∈ Icc (-δ2) δ2 := ⟨by linarith only [hθ.1, hδ0_le2], hθ.2.trans hδ0_le2⟩
  have hθ3 : θ ∈ Icc (-δ3) δ3 := ⟨by linarith only [hθ.1, hδ0_le3], hθ.2.trans hδ0_le3⟩
  exact ⟨hdisc_pos_box r hr θ hθ1, hlp_pos r hr θ hθ2, hlm_bd r hr θ hθ3, hMm_bd r hr θ hθ1⟩

/-! Section 6: Elementary analytic lemmas and uniform cone asymptotic -/

private theorem norm_cexp_sub_le (z w : ℂ) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z - w‖ * Real.exp (max z.re w.re) := by
  let f : ℝ → ℂ := fun t => Complex.exp (w + (t : ℂ) * (z - w))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt f (Complex.exp (w + (t : ℂ) * (z - w)) * (z - w)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - w)).const_add w
    exact h1.cexp
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (w + (t : ℂ) * (z - w)) * (z - w)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : f 1 - f 0 = Complex.exp z - Complex.exp w := by
    simp [f]
  rw [← hsub, ← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z - w‖ * Real.exp (max z.re w.re))
    (f := fun t : ℝ => Complex.exp (w + (t : ℂ) * (z - w)) * (z - w))
    (a := 0) (b := 1) ?_
  · simpa using hbd
  · intro t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, Complex.norm_exp, mul_comm]
    gcongr
    have hre : (w + (t : ℂ) * (z - w)).re = (1 - t) * w.re + t * z.re := by
      simp [Complex.add_re, Complex.mul_re, Complex.sub_re]
      ring
    rw [hre]
    have h1 : w.re ≤ max z.re w.re := le_max_right _ _
    have h2 : z.re ≤ max z.re w.re := le_max_left _ _
    nlinarith [ht.1, ht.2]

private theorem quadratic_taylor_bound {f f' f'' : ℝ → ℂ} {v ε δ : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hderiv1 : ∀ t ∈ Icc (-δ) δ, HasDerivAt f (f' t) t)
    (hderiv2 : ∀ t ∈ Icc (-δ) δ, HasDerivAt f' (f'' t) t)
    (hcont2 : ContinuousOn f'' (Icc (-δ) δ))
    (hbd2 : ∀ t ∈ Icc (-δ) δ, ‖f'' t - (-(v : ℂ))‖ ≤ ε)
    {θ : ℝ} (hθ : θ ∈ Icc (-δ) δ) :
    ‖f θ + ((v / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ ≤ (ε / 2) * θ ^ 2 := by
  have hsub_Icc : ∀ t ∈ Icc (-δ) δ, uIcc 0 t ⊆ Icc (-δ) δ := by
    intro t ht s hs
    rcases le_total 0 t with h0t | ht0
    · rw [uIcc_of_le h0t] at hs
      exact ⟨by linarith [ht.2, hs.1], hs.2.trans ht.2⟩
    · rw [uIcc_of_ge ht0] at hs
      exact ⟨ht.1.trans hs.1, by linarith [ht.1, hs.2]⟩
  have hbd1 : ∀ t ∈ Icc (-δ) δ, ‖f' t + (v : ℂ) * (t : ℂ)‖ ≤ ε * |t| := by
    intro t ht
    have hsub := hsub_Icc t ht
    have hd : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun x : ℝ => f' x + (v : ℂ) * (x : ℂ)) (f'' s + (v : ℂ)) s := by
      intro s hs
      have hlin : HasDerivAt (fun x : ℝ => (v : ℂ) * (x : ℂ)) (v : ℂ) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (v : ℂ)
      exact (hderiv2 s (hsub hs)).add hlin
    have hint : IntervalIntegrable (fun s : ℝ => f'' s + (v : ℂ)) volume 0 t :=
      (hcont2.mono hsub).add continuousOn_const |>.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [hf'0, Complex.ofReal_zero, mul_zero, add_zero, sub_zero] at hftc
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
      (f := fun s : ℝ => f'' s + (v : ℂ)) (a := 0) (b := t) ?_
    · simpa [sub_zero] using hnorm
    · intro s hs
      have hmem : s ∈ Icc (-δ) δ := hsub (uIoc_subset_uIcc hs)
      simpa [sub_neg_eq_add] using hbd2 s hmem
  have hsub := hsub_Icc θ hθ
  have hcf' : ContinuousOn f' (Icc (-δ) δ) :=
    fun t ht => (hderiv2 t ht).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun t : ℝ => f' t + (v : ℂ) * (t : ℂ)) (Icc (-δ) δ) :=
    hcf'.add (by fun_prop)
  have hd0 : ∀ t ∈ uIcc 0 θ,
      HasDerivAt (fun x : ℝ => f x + ((v / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
        (f' t + (v : ℂ) * (t : ℂ)) t := by
    intro t ht
    have hq : HasDerivAt (fun x : ℝ => ((v / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
        ((v : ℂ) * (t : ℂ)) t := by
      have hp := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).const_mul ((v / 2 : ℝ) : ℂ)
      simp only [Complex.ofRealCLM_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        Complex.ofReal_one, mul_one] at hp
      have hpe : ((v / 2 : ℝ) : ℂ) * (2 * (t : ℂ)) = (v : ℂ) * (t : ℂ) := by
        push_cast; ring
      rwa [hpe] at hp
    exact (hderiv1 t (hsub ht)).add hq
  have hint0 : IntervalIntegrable (fun t : ℝ => f' t + (v : ℂ) * (t : ℂ)) volume 0 θ :=
    (hcont1.mono hsub).intervalIntegrable
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 hint0
  simp only [hf0, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, sub_zero] at hftc0
  rw [← hftc0]
  rcases le_total 0 θ with h0θ | hθ0
  · have hle := intervalIntegral.norm_integral_le_of_norm_le h0θ
      (f := fun t : ℝ => f' t + (v : ℂ) * (t : ℂ))
      (g := fun t : ℝ => ε * t) (Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    · have hint_lin : ∫ t in (0 : ℝ)..θ, ε * t = (ε / 2) * θ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
      linarith
    · have ht_mem : t ∈ Icc (-δ) δ := hsub (uIoc_subset_uIcc (by rwa [uIoc_of_le h0θ]))
      have ht_pos : 0 ≤ t := ht.1.le
      simpa [abs_of_nonneg ht_pos] using hbd1 t ht_mem
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hθ0
      (f := fun t : ℝ => f' t + (v : ℂ) * (t : ℂ))
      (g := fun t : ℝ => ε * (-t)) (Eventually.of_forall fun t ht => ?_)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    · have hint_lin : ∫ t in θ..(0 : ℝ), ε * (-t) = (ε / 2) * θ ^ 2 := by
        have : (fun t : ℝ => ε * (-t)) = (fun t : ℝ => (-ε) * t) := by ext t; ring
        rw [this, intervalIntegral.integral_const_mul, integral_id]
        ring
      linarith
    · have ht_mem : t ∈ Icc (-δ) δ := hsub (uIoc_subset_uIcc (by rwa [uIoc_of_ge hθ0]))
      have ht_neg : t ≤ 0 := ht.2
      simpa [abs_of_nonpos ht_neg] using hbd1 t ht_mem

private theorem sq_mul_exp_neg_le {B : ℝ} (hB : 0 < B) (θ : ℝ) :
    θ ^ 2 * Real.exp (-2 * B * θ ^ 2) ≤ (1 / B) * Real.exp (-B * θ ^ 2) := by
  have h1 : B * θ ^ 2 ≤ Real.exp (B * θ ^ 2) := by
    linarith [Real.add_one_le_exp (B * θ ^ 2)]
  have h2 : B * θ ^ 2 * Real.exp (-B * θ ^ 2) ≤ 1 := by
    rw [show -B * θ ^ 2 = -(B * θ ^ 2) by ring, Real.exp_neg]
    have hexp : 0 < Real.exp (B * θ ^ 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_le_one hexp]
    exact h1
  have h3 : Real.exp (-2 * B * θ ^ 2) = Real.exp (-B * θ ^ 2) * Real.exp (-B * θ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  have h4 : θ ^ 2 * Real.exp (-B * θ ^ 2) ≤ 1 / B := by
    rw [le_div_iff₀' hB]; linarith
  have h5 : 0 ≤ Real.exp (-B * θ ^ 2) := (Real.exp_pos _).le
  calc θ ^ 2 * (Real.exp (-B * θ ^ 2) * Real.exp (-B * θ ^ 2))
      = (θ ^ 2 * Real.exp (-B * θ ^ 2)) * Real.exp (-B * θ ^ 2) := by ring
    _ ≤ (1 / B) * Real.exp (-B * θ ^ 2) := by gcongr

private theorem gaussian_interval_le {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ) :
    ∫ θ in (-δ)..δ, Real.exp (-B * θ ^ 2) ≤ √(π / B) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc ∫ θ in Ioc (-δ) δ, Real.exp (-B * θ ^ 2)
      ≤ ∫ θ : ℝ, Real.exp (-B * θ ^ 2) :=
        setIntegral_le_integral (integrable_exp_neg_mul_sq hB)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = √(π / B) := integral_gaussian B

private theorem gaussian_tail_bound {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    0 ≤ √(π / A) - ∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2) ∧
    √(π / A) - ∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2) ≤
      Real.exp (-(A / 2) * δ ^ 2) * √(π / (A / 2)) := by
  have hA2 : 0 < A / 2 := half_pos hA
  have hint := integrable_exp_neg_mul_sq hA
  have hsplit := integral_add_compl (s := Ioc (-δ) δ) measurableSet_Ioc hint
  rw [integral_gaussian A, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] at hsplit
  have hdiff : √(π / A) - ∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2) =
      ∫ θ in (Ioc (-δ) δ)ᶜ, Real.exp (-A * θ ^ 2) := by linarith
  rw [hdiff]
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc.compl (fun _ _ => (Real.exp_pos _).le)
  · have hdom : ∀ θ ∈ (Ioc (-δ) δ)ᶜ,
        Real.exp (-A * θ ^ 2) ≤ Real.exp (-(A / 2) * δ ^ 2) * Real.exp (-(A / 2) * θ ^ 2) := by
      intro θ hθ
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : δ ^ 2 ≤ θ ^ 2 := by
        rw [mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hθ
        rcases hθ with h1 | h2
        · nlinarith
        · nlinarith
      nlinarith
    calc ∫ θ in (Ioc (-δ) δ)ᶜ, Real.exp (-A * θ ^ 2)
        ≤ ∫ θ in (Ioc (-δ) δ)ᶜ, Real.exp (-(A / 2) * δ ^ 2) * Real.exp (-(A / 2) * θ ^ 2) := by
          refine setIntegral_mono_on hint.integrableOn
            ((integrable_exp_neg_mul_sq hA2).const_mul _).integrableOn
            measurableSet_Ioc.compl hdom
      _ = Real.exp (-(A / 2) * δ ^ 2) * ∫ θ in (Ioc (-δ) δ)ᶜ, Real.exp (-(A / 2) * θ ^ 2) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(A / 2) * δ ^ 2) * ∫ θ : ℝ, Real.exp (-(A / 2) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (integrable_exp_neg_mul_sq hA2)
              (Eventually.of_forall fun _ => (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = Real.exp (-(A / 2) * δ ^ 2) * √(π / (A / 2)) := by rw [integral_gaussian (A / 2)]

private theorem local_cont_on_box {ya yb δ0 : ℝ}
    (hloc : ∀ r ∈ Icc ya yb, ∀ θ ∈ Icc (-δ0) δ0,
      let z := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      0 < (discC z).re ∧ 0 < (lamPlusC z).re) :
    let Kloc := Icc ya yb ×ˢ Icc (-δ0) δ0
    ContinuousOn (fun p : ℝ × ℝ => ampPlusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) Kloc ∧
    ContinuousOn (fun p : ℝ × ℝ => quadFormC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) Kloc := by
  intro Kloc
  obtain ⟨hsqrtC_cont, hlpC_cont, hlmC_cont, _⟩ :=
    local_cont_K2 (fun r hr θ hθ => (hloc r hr θ hθ).1)
  refine ⟨?_, ?_⟩
  · unfold ampPlusC
    exact ((continuousOn_const.add (by fun_prop)).sub hlmC_cont).div hsqrtC_cont
      (fun _ _ => sqrtDiscC_ne_zero _)
  · unfold quadFormC
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.mul (by fun_prop) ?_
      exact (by fun_prop : ContinuousOn (fun p : ℝ × ℝ =>
        (((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) + 1) *
          (2 * ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ^ 3 +
           17 * ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ^ 2 -
           16 * ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) + 9)) Kloc).add
        (ContinuousOn.mul (by fun_prop) hsqrtC_cont)
    · exact ((hsqrtC_cont.pow 3).const_mul 2).mul (hlpC_cont.pow 2)
    · intro p hp
      have hl_ne : lamPlusC ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ≠ 0 := by
        intro h; have hre := (hloc p.1 hp.1 p.2 hp.2).2; rw [h, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (sqrtDiscC_ne_zero _)))
        (pow_ne_zero 2 hl_ne)

private theorem cone_pointwise_error (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X ^ 2)
    (hr : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n)
    {n k : ℕ} (hn1 : 1 ≤ n)
    {r δ ε ηm Mm Mout ηout : ℝ}
    (hr_pos : 0 < r) (hr_crit : critY ((k : ℝ) / n) = r) (hslope_r : slope r = (k : ℝ) / n)
    (hδ_pos : 0 < δ) (hδ_lt_pi : δ < π)
    (hε_pos : 0 < ε) (hε_le : ε ≤ quadForm r / 4)
    (hMm_nn : 0 ≤ Mm) (hMout_nn : 0 ≤ Mout) (hηm_nn : 0 ≤ ηm) (hηout_nn : 0 ≤ ηout)
    (hloc_δ : ∀ θ ∈ Icc (-δ) δ,
      0 < (discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re ∧
      0 < (lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re ∧
      ‖lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ ηm * lam r ∧
      ‖ampMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ Mm)
    (hclose_q : ∀ θ ∈ Icc (-δ) δ,
      ‖-quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (-(quadForm r : ℂ))‖ ≤ ε)
    (hclose_a : ∀ θ ∈ Icc (-δ) δ,
      ‖ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)‖ ≤ ε)
    (houter : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ π →
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (P n)‖ ≤
        Mout * (ηout * lam r) ^ n) :
    |(P n).coeff k / asymp n k - 1| ≤
      (2 / amp r) * (1 + 4 * amp r / quadForm r) * ε +
      √2 * Real.exp (-(quadForm r * δ ^ 2 / 4) * (n : ℝ)) +
      (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * δ * Mm) * (√(n : ℝ) * ηm ^ n) +
      (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * π * Mout) * (√(n : ℝ) * ηout ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnslope : (n : ℝ) * slope r = (k : ℝ) := by rw [hslope_r]; field_simp [hn_pos.ne']
  have hσ_pos : 0 < quadForm r := quadForm_pos hr_pos
  have hc_pos : 0 < amp r := amp_pos hr_pos
  have hlam_pos : 0 < lam r := lam_pos hr_pos
  have hasymp_eq : asymp n k = amp r * lam r ^ n / (r ^ k * √(2 * π * n * quadForm r)) := by
    unfold asymp; simp only [hr_crit]
  have hasymp_pos : 0 < asymp n k := by rw [hasymp_eq]; positivity
  -- Continuity of local complex functions on `Icc (-δ) δ`
  have hsqrt_c : ContinuousOn
      (fun θ : ℝ => sqrtDiscC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) :=
    fun θ hθ => (hasDerivAt_sqrtDiscC_circ (hloc_δ θ hθ).1).continuousAt.continuousWithinAt
  have hlp_c : ContinuousOn
      (fun θ : ℝ => lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) :=
    fun θ hθ => (hasDerivAt_lamPlusC_circ (hloc_δ θ hθ).1).continuousAt.continuousWithinAt
  have hlm_c : ContinuousOn
      (fun θ : ℝ => lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) := by
    unfold lamMinusC
    exact ((continuousOn_const.add (by fun_prop)).sub hsqrt_c).div_const 2
  have hamp_c : ContinuousOn
      (fun θ : ℝ => ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) := by
    unfold ampPlusC
    exact ((continuousOn_const.add (by fun_prop)).sub hlm_c).div hsqrt_c
      (fun _ _ => sqrtDiscC_ne_zero _)
  have hampm_c : ContinuousOn
      (fun θ : ℝ => ampMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) := by
    unfold ampMinusC
    exact (hlp_c.sub (by fun_prop)).div hsqrt_c (fun _ _ => sqrtDiscC_ne_zero _)
  have hqC_cont_r : ContinuousOn
      (fun θ : ℝ => -quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Icc (-δ) δ) := by
    refine ContinuousOn.neg ?_
    unfold quadFormC
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.mul (by fun_prop) ?_
      exact (by fun_prop : ContinuousOn (fun θ : ℝ =>
        (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + 1) *
          (2 * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 3 +
           17 * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 -
           16 * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + 9)) (Icc (-δ) δ)).add
        (ContinuousOn.mul (by fun_prop) hsqrt_c)
    · exact ((hsqrt_c.pow 3).const_mul 2).mul (hlp_c.pow 2)
    · intro θ hθ
      have hl_ne : lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
        intro h; have hre := (hloc_δ θ hθ).2.1; rw [h, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (sqrtDiscC_ne_zero _)))
        (pow_ne_zero 2 hl_ne)
  -- Express via Fourier integral
  have hf_eq := poly_fourier_coeff (P n) r k
  let g : ℝ → ℂ := fun θ =>
    Polynomial.aeval ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) (P n) *
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
  have hg_cont : Continuous g :=
    ((Polynomial.continuous_aeval (P n)).comp (by fun_prop)).mul (by fun_prop)
  have hsplit1 : ∫ θ in (-π)..π, g θ =
      (∫ θ in (-π)..(-δ), g θ) + (∫ θ in (-δ)..δ, g θ) + (∫ θ in δ..π, g θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-π) (-δ))
      (hg_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-π) δ)
      (hg_cont.intervalIntegrable (μ := volume) δ π)
    rw [h1, h2]
  let g_plus : ℝ → ℂ := fun θ =>
    ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * phi r θ)
  let g_minus : ℝ → ℂ := fun θ =>
    ampMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      lamMinusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n *
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
  have hg_decomp : ∀ θ ∈ Icc (-δ) δ,
      g θ = ((lam r : ℂ) ^ n) * g_plus θ + g_minus θ := by
    intro θ hθ
    have hld := (hloc_δ θ hθ).1
    have hll := (hloc_δ θ hθ).2.1
    have hd_ne : discC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hld; exact lt_irrefl 0 hld
    have hl_ne : lamPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hll; exact lt_irrefl 0 hll
    dsimp only [g, g_plus, g_minus]
    rw [aeval_P_spectral P h0 h1 hr hd_ne n, add_mul, cexp_mul_phi hr_pos hl_ne n]
    have hnslopeC : (n : ℂ) * (slope r : ℂ) = (k : ℂ) := by exact_mod_cast hnslope
    rw [hnslopeC, div_pow]
    have hlr_ne : (lam r : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hlam_pos.ne')
    field_simp [hlr_ne]
  have hgp_cont : ContinuousOn g_plus (Icc (-δ) δ) := by
    have hphi_c : ContinuousOn (phi r) (Icc (-δ) δ) := fun θ hθ =>
      (hasDerivAt_phi (hloc_δ θ hθ).1 (hloc_δ θ hθ).2.1).continuousAt.continuousWithinAt
    exact hamp_c.mul (Complex.continuous_exp.comp_continuousOn (hphi_c.const_mul (n : ℂ)))
  have hgm_cont : ContinuousOn g_minus (Icc (-δ) δ) :=
    (hampm_c.mul (hlm_c.pow n)).mul (by fun_prop)
  have hint_local : ∫ θ in (-δ)..δ, g θ =
      (lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, g_plus θ) + ∫ θ in (-δ)..δ, g_minus θ := by
    have hcongr : ∫ θ in (-δ)..δ, g θ =
        ∫ θ in (-δ)..δ, ((lam r : ℂ) ^ n * g_plus θ + g_minus θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hθ
      exact hg_decomp θ hθ
    rw [hcongr, intervalIntegral.integral_add
      ((hgp_cont.const_mul _).intervalIntegrable_of_Icc (by linarith))
      (hgm_cont.intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_const_mul]
  let A : ℝ := (n : ℝ) * quadForm r / 2
  have hA_pos : 0 < A := by positivity
  let B : ℝ := (n : ℝ) * quadForm r / 8
  have hB_pos : 0 < B := by positivity
  let g_gauss : ℝ → ℂ := fun θ => ((amp r * Real.exp (-A * θ ^ 2) : ℝ) : ℂ)
  have hphi_taylor : ∀ θ ∈ Icc (-δ) δ,
      ‖phi r θ + ((quadForm r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ ≤ (ε / 2) * θ ^ 2 := by
    intro θ hθ
    exact quadratic_taylor_bound (phi_zero hr_pos) (phi'_zero hr_pos)
      (fun t ht => hasDerivAt_phi (hloc_δ t ht).1 (hloc_δ t ht).2.1)
      (fun t ht => hasDerivAt_phi' (hloc_δ t ht).1 (hloc_δ t ht).2.1)
      hqC_cont_r hclose_q hθ
  have hgp_sub_bd : ‖∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)‖ ≤
      ε * (1 + 4 * amp r / quadForm r) * √(π / B) := by
    have hpt : ∀ θ ∈ Icc (-δ) δ,
        ‖g_plus θ - g_gauss θ‖ ≤ ε * (1 + 4 * amp r / quadForm r) * Real.exp (-B * θ ^ 2) := by
      intro θ hθ
      have htay := hphi_taylor θ hθ
      have hre_phi : (phi r θ).re ≤ -(quadForm r / 4) * θ ^ 2 := by
        have h1 : |(phi r θ).re + (quadForm r / 2) * θ ^ 2| ≤ (ε / 2) * θ ^ 2 := by
          have := Complex.abs_re_le_norm (phi r θ + ((quadForm r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)
          have hre_eq : (phi r θ + ((quadForm r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2).re =
              (phi r θ).re + (quadForm r / 2) * θ ^ 2 := by
            simp [Complex.add_re, Complex.mul_re, sq]
          rw [hre_eq] at this
          exact this.trans htay
        have h2 := (abs_le.mp h1).2
        nlinarith only [h2, hε_le, hσ_pos, sq_nonneg θ]
      have hre_nphi : ((n : ℂ) * phi r θ).re ≤ -2 * B * θ ^ 2 := by
        have hre : ((n : ℂ) * phi r θ).re = (n : ℝ) * (phi r θ).re := by simp
        rw [hre]; dsimp only [B]; nlinarith only [hre_phi, hn_pos]
      have hre_A : ((-A * θ ^ 2 : ℝ) : ℂ).re ≤ -2 * B * θ ^ 2 := by
        simp only [Complex.ofReal_re, A, B]
        have hnn : 0 ≤ (n : ℝ) * quadForm r * θ ^ 2 := by positivity
        linarith only [hnn]
      have hexp_sub : ‖Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ)‖ ≤
          (ε / 2) * (n : ℝ) * θ ^ 2 * Real.exp (-2 * B * θ ^ 2) := by
        have h1 := norm_cexp_sub_le ((n : ℂ) * phi r θ) ((-A * θ ^ 2 : ℝ) : ℂ)
        have hdiff_eq : (n : ℂ) * phi r θ - ((-A * θ ^ 2 : ℝ) : ℂ) =
            (n : ℂ) * (phi r θ + ((quadForm r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) := by
          dsimp only [A]; push_cast; ring
        rw [hdiff_eq, norm_mul, Complex.norm_natCast] at h1
        have hmax : max ((n : ℂ) * phi r θ).re ((-A * θ ^ 2 : ℝ) : ℂ).re ≤ -2 * B * θ ^ 2 :=
          max_le hre_nphi hre_A
        calc ‖Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ)‖
            ≤ (n : ℝ) * ‖phi r θ + ((quadForm r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ *
                Real.exp (max ((n : ℂ) * phi r θ).re ((-A * θ ^ 2 : ℝ) : ℂ).re) := h1
          _ ≤ (n : ℝ) * ((ε / 2) * θ ^ 2) * Real.exp (-2 * B * θ ^ 2) := by gcongr
          _ = (ε / 2) * (n : ℝ) * θ ^ 2 * Real.exp (-2 * B * θ ^ 2) := by ring
      have hexp_norm : ‖Complex.exp ((n : ℂ) * phi r θ)‖ ≤ Real.exp (-B * θ ^ 2) := by
        rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; nlinarith only [hre_nphi, hB_pos, sq_nonneg θ]
      have hsplit_g : g_plus θ - g_gauss θ =
          (ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)) *
            Complex.exp ((n : ℂ) * phi r θ) +
          (amp r : ℂ) *
            (Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ)) := by
        dsimp only [g_plus, g_gauss]; rw [Complex.ofReal_mul, Complex.ofReal_exp]; ring
      rw [hsplit_g]
      have hsq_bd := sq_mul_exp_neg_le hB_pos θ
      have h1B : (n : ℝ) * (1 / B) = 8 / quadForm r := by
        dsimp only [B]; field_simp [hn_pos.ne', hσ_pos.ne']
      calc ‖(ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)) *
              Complex.exp ((n : ℂ) * phi r θ) +
            (amp r : ℂ) *
              (Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ))‖
          ≤ ‖(ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)) *
              Complex.exp ((n : ℂ) * phi r θ)‖ +
            ‖(amp r : ℂ) *
              (Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ))‖ :=
            norm_add_le _ _
        _ = ‖ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)‖ *
              ‖Complex.exp ((n : ℂ) * phi r θ)‖ +
            ‖(amp r : ℂ)‖ *
              ‖Complex.exp ((n : ℂ) * phi r θ) - Complex.exp ((-A * θ ^ 2 : ℝ) : ℂ)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ε * Real.exp (-B * θ ^ 2) +
            amp r * ((ε / 2) * (n : ℝ) * θ ^ 2 * Real.exp (-2 * B * θ ^ 2)) := by
            rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
            gcongr; exact hclose_a θ hθ
        _ = ε * Real.exp (-B * θ ^ 2) +
            (ε / 2) * amp r * (n : ℝ) * (θ ^ 2 * Real.exp (-2 * B * θ ^ 2)) := by ring
        _ ≤ ε * Real.exp (-B * θ ^ 2) +
            (ε / 2) * amp r * (n : ℝ) * ((1 / B) * Real.exp (-B * θ ^ 2)) := by gcongr
        _ = ε * (1 + 4 * amp r / quadForm r) * Real.exp (-B * θ ^ 2) := by
            have : (n : ℝ) * ((1 / B) * Real.exp (-B * θ ^ 2)) =
                (8 / quadForm r) * Real.exp (-B * θ ^ 2) := by rw [← mul_assoc, h1B]
            rw [mul_assoc ((ε / 2) * amp r), this]; ring
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -δ ≤ δ)
      (g := fun θ : ℝ => ε * (1 + 4 * amp r / quadForm r) * Real.exp (-B * θ ^ 2))
      (Eventually.of_forall fun θ hθ => hpt θ ⟨hθ.1.le, hθ.2⟩)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_int
    exact hnorm_int.trans (mul_le_mul_of_nonneg_left (gaussian_interval_le hB_pos hδ_pos.le) (by positivity))
  have hg_gauss_int : ∫ θ in (-δ)..δ, g_gauss θ =
      ((amp r * ∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2) : ℝ) : ℂ) := by
    dsimp only [g_gauss]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have hgm_bd : ‖∫ θ in (-δ)..δ, g_minus θ‖ ≤ (2 * δ * Mm) * (ηm * lam r) ^ n := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mm * (ηm * lam r) ^ n)
      (f := g_minus) (a := -δ) (b := δ) ?_
    · have hlen : |δ - (-δ)| = 2 * δ := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
      rw [hlen] at h1; linarith
    · intro θ hθ
      rw [uIoc_of_le (by linarith : -δ ≤ δ)] at hθ
      have hθm : θ ∈ Icc (-δ) δ := ⟨hθ.1.le, hθ.2⟩
      dsimp only [g_minus]
      have hexp1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, norm_mul, norm_pow, hexp1, mul_one]
      exact mul_le_mul (hloc_δ θ hθm).2.2.2
        (pow_le_pow_left₀ (norm_nonneg _) (hloc_δ θ hθm).2.2.1 n)
        (pow_nonneg (norm_nonneg _) n) hMm_nn
  have hout_bd_left : ‖∫ θ in (-π)..(-δ), g θ‖ ≤ π * Mout * (ηout * lam r) ^ n := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mout * (ηout * lam r) ^ n)
      (f := g) (a := -π) (b := -δ) ?_
    · have hlen : |-δ - (-π)| ≤ π := by rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ θ in (-π)..(-δ), g θ‖ ≤ Mout * (ηout * lam r) ^ n * |-δ - -π| := h1
        _ ≤ Mout * (ηout * lam r) ^ n * π := by gcongr
        _ = π * Mout * (ηout * lam r) ^ n := by ring
    · intro θ hθ
      rw [uIoc_of_le (by linarith : -π ≤ -δ)] at hθ
      dsimp only [g]
      have hexp1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, hexp1, mul_one]
      exact houter θ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
        (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])
  have hout_bd_right : ‖∫ θ in δ..π, g θ‖ ≤ π * Mout * (ηout * lam r) ^ n := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Mout * (ηout * lam r) ^ n)
      (f := g) (a := δ) (b := π) ?_
    · have hlen : |π - δ| ≤ π := by rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ θ in δ..π, g θ‖ ≤ Mout * (ηout * lam r) ^ n * |π - δ| := h1
        _ ≤ Mout * (ηout * lam r) ^ n * π := by gcongr
        _ = π * Mout * (ηout * lam r) ^ n := by ring
    · intro θ hθ
      rw [uIoc_of_le hδ_lt_pi.le] at hθ
      dsimp only [g]
      have hexp1 : ‖Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [norm_mul, hexp1, mul_one]
      exact houter θ (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2)
  have hmain_id : ((asymp n k * r ^ k : ℝ) : ℂ) =
      (2 * π : ℂ)⁻¹ * ((lam r : ℂ) ^ n * ((amp r * √(π / A) : ℝ) : ℂ)) := by
    have hrk : r ^ k ≠ 0 := by positivity
    have hreal : asymp n k * r ^ k = (2 * π)⁻¹ * (lam r ^ n * (amp r * √(π / A))) := by
      rw [hasymp_eq]
      have hsq_eq : √(π / A) / (2 * π) = 1 / √(2 * π * n * quadForm r) := by
        dsimp only [A]
        have h1 : π / ((n : ℝ) * quadForm r / 2) = 2 * π / ((n : ℝ) * quadForm r) := by ring
        rw [h1, Real.sqrt_div (by positivity), div_div, eq_div_iff (by positivity)]
        have h2 : √(2 * π * (n : ℝ) * quadForm r) = √(2 * π) * √((n : ℝ) * quadForm r) := by
          rw [mul_assoc (2 * π), Real.sqrt_mul (by positivity)]
        rw [h2]
        have h3 : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
        have h4 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
        have h5 : 0 < √((n : ℝ) * quadForm r) := Real.sqrt_pos.mpr (by positivity)
        field_simp [h4.ne', h5.ne']
        rw [Real.sq_sqrt (by positivity)]
      calc amp r * lam r ^ n / (r ^ k * √(2 * π * n * quadForm r)) * r ^ k
          = amp r * lam r ^ n * (1 / √(2 * π * n * quadForm r)) := by field_simp [hrk]
        _ = amp r * lam r ^ n * (√(π / A) / (2 * π)) := by rw [← hsq_eq]
        _ = (2 * π)⁻¹ * (lam r ^ n * (amp r * √(π / A))) := by ring
    exact_mod_cast hreal
  have hS_pos : 0 < asymp n k * r ^ k := mul_pos hasymp_pos (by positivity)
  have hrel_eq : (((P n).coeff k / asymp n k - 1 : ℝ) : ℂ) =
      (((asymp n k * r ^ k : ℝ) : ℂ))⁻¹ * (2 * π : ℂ)⁻¹ *
        ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
         (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ) +
         (∫ θ in (-δ)..δ, g_minus θ) +
         (∫ θ in (-π)..(-δ), g θ) +
         (∫ θ in δ..π, g θ)) := by
    have h1 : (((P n).coeff k * r ^ k : ℝ) : ℂ) - ((asymp n k * r ^ k : ℝ) : ℂ) =
        (2 * π : ℂ)⁻¹ *
          ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
           (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ) +
           (∫ θ in (-δ)..δ, g_minus θ) +
           (∫ θ in (-π)..(-δ), g θ) +
           (∫ θ in δ..π, g θ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, hf_eq, hsplit1, hint_local, hmain_id]
      have hsub_int : ∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ) =
          (∫ θ in (-δ)..δ, g_plus θ) - ∫ θ in (-δ)..δ, g_gauss θ :=
        intervalIntegral.integral_sub
          (hgp_cont.intervalIntegrable_of_Icc (by linarith))
          (Continuous.intervalIntegrable (by dsimp only [g_gauss]; fun_prop) _ _)
      rw [hsub_int, hg_gauss_int]; push_cast; ring
    have hlhs : (((P n).coeff k / asymp n k - 1 : ℝ) : ℂ) =
        (((asymp n k * r ^ k : ℝ) : ℂ))⁻¹ *
          ((((P n).coeff k * r ^ k : ℝ) : ℂ) - ((asymp n k * r ^ k : ℝ) : ℂ)) := by
      have ha_ne : (asymp n k : ℂ) ≠ 0 := by exact_mod_cast hasymp_pos.ne'
      have hrk_ne : (r : ℂ) ^ k ≠ 0 := by exact_mod_cast (pow_pos hr_pos k).ne'
      push_cast; field_simp [ha_ne, hrk_ne]
    rw [hlhs, h1]; ring
  have hscale_eq : (asymp n k * r ^ k)⁻¹ * (2 * π)⁻¹ =
      √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) := by
    rw [hasymp_eq]
    have hrk : r ^ k ≠ 0 := by positivity
    field_simp [hrk, hc_pos.ne', (pow_pos hlam_pos n).ne']
  have hterm1 : √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
      (lam r ^ n * (ε * (1 + 4 * amp r / quadForm r) * √(π / B))) =
      (2 / amp r) * (1 + 4 * amp r / quadForm r) * ε := by
    have hratio_sqrt : √(2 * π * n * quadForm r) * √(π / B) / (2 * π) = 2 := by
      dsimp only [B]
      have h1 : π / ((n : ℝ) * quadForm r / 8) = 8 * π / ((n : ℝ) * quadForm r) := by ring
      rw [h1, ← Real.sqrt_mul (by positivity)]
      have h2 : 2 * π * (n : ℝ) * quadForm r * (8 * π / ((n : ℝ) * quadForm r)) =
          (4 * π) ^ 2 := by field_simp [hn_pos.ne', hσ_pos.ne']; ring
      rw [h2, Real.sqrt_sq (by positivity)]; field_simp [Real.pi_pos.ne']; ring
    have hlam_ne : lam r ^ n ≠ 0 := (pow_pos hlam_pos n).ne'
    calc √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
          (lam r ^ n * (ε * (1 + 4 * amp r / quadForm r) * √(π / B)))
        = (√(2 * π * n * quadForm r) * √(π / B) / (2 * π)) / amp r *
          (1 + 4 * amp r / quadForm r) * ε := by field_simp [hlam_ne, hc_pos.ne']
      _ = (2 / amp r) * (1 + 4 * amp r / quadForm r) * ε := by rw [hratio_sqrt]
  have hterm2 : √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
      (lam r ^ n * (amp r * |(∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)|)) ≤
      √2 * Real.exp (-(quadForm r * δ ^ 2 / 4) * (n : ℝ)) := by
    have htail := gaussian_tail_bound hA_pos hδ_pos
    have habs_tail : |(∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)| ≤
        Real.exp (-(A / 2) * δ ^ 2) * √(π / (A / 2)) := by
      rw [abs_sub_comm, abs_of_nonneg htail.1]; exact htail.2
    have hratio_sqrt : √(2 * π * n * quadForm r) * √(π / (A / 2)) / (2 * π) = √2 := by
      dsimp only [A]
      have h1 : π / ((n : ℝ) * quadForm r / 2 / 2) = 4 * π / ((n : ℝ) * quadForm r) := by ring
      rw [h1, ← Real.sqrt_mul (by positivity)]
      have h2 : 2 * π * (n : ℝ) * quadForm r * (4 * π / ((n : ℝ) * quadForm r)) =
          2 * (2 * π) ^ 2 := by field_simp [hn_pos.ne', hσ_pos.ne']; ring
      rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      field_simp [Real.pi_pos.ne']
    have hexp_eq : -(A / 2) * δ ^ 2 = -(quadForm r * δ ^ 2 / 4) * (n : ℝ) := by
      dsimp only [A]; ring
    calc √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
          (lam r ^ n * (amp r * |(∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)|))
        ≤ √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
          (lam r ^ n * (amp r * (Real.exp (-(A / 2) * δ ^ 2) * √(π / (A / 2))))) := by gcongr
      _ = (√(2 * π * n * quadForm r) * √(π / (A / 2)) / (2 * π)) *
          Real.exp (-(A / 2) * δ ^ 2) := by field_simp [hc_pos.ne', (pow_pos hlam_pos n).ne']
      _ = √2 * Real.exp (-(quadForm r * δ ^ 2 / 4) * (n : ℝ)) := by rw [hratio_sqrt, hexp_eq]
  have hsq_split : √(2 * π * (n : ℝ) * quadForm r) = √(2 * π * quadForm r) * √(n : ℝ) := by
    rw [show 2 * π * (n : ℝ) * quadForm r = (2 * π * quadForm r) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hterm3 : √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
      ((2 * δ * Mm) * (ηm * lam r) ^ n) =
      √(2 * π * quadForm r) / (2 * π * amp r) * (2 * δ * Mm) * (√(n : ℝ) * ηm ^ n) := by
    rw [hsq_split, mul_pow]; field_simp [(pow_pos hlam_pos n).ne']
  have hterm4 : √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) *
      (2 * π * Mout * (ηout * lam r) ^ n) =
      √(2 * π * quadForm r) / (2 * π * amp r) * (2 * π * Mout) * (√(n : ℝ) * ηout ^ n) := by
    rw [hsq_split, mul_pow]; field_simp [(pow_pos hlam_pos n).ne']
  have hnorm_eq : |(P n).coeff k / asymp n k - 1| =
      ‖(((P n).coeff k / asymp n k - 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hrel_eq, norm_mul, norm_mul, norm_inv, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hS_pos.le,
    show ‖(2 * π : ℂ)‖ = 2 * π by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    hscale_eq]
  have htri :
      ‖(lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
       (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ) +
       (∫ θ in (-δ)..δ, g_minus θ) +
       (∫ θ in (-π)..(-δ), g θ) +
       (∫ θ in δ..π, g θ)‖ ≤
      lam r ^ n * (ε * (1 + 4 * amp r / quadForm r) * √(π / B)) +
      lam r ^ n * (amp r * |(∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)|) +
      (2 * δ * Mm) * (ηm * lam r) ^ n +
      2 * π * Mout * (ηout * lam r) ^ n := by
    have hnorm_lam : ‖(lam r : ℂ) ^ n‖ = lam r ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have h1 := norm_add_le
      ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
       (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ) +
       (∫ θ in (-δ)..δ, g_minus θ) + (∫ θ in (-π)..(-δ), g θ))
      (∫ θ in δ..π, g θ)
    have h2 := norm_add_le
      ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
       (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ) +
       (∫ θ in (-δ)..δ, g_minus θ))
      (∫ θ in (-π)..(-δ), g θ)
    have h3 := norm_add_le
      ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)) +
       (lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ))
      (∫ θ in (-δ)..δ, g_minus θ)
    have h4 := norm_add_le
      ((lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ)))
      ((lam r : ℂ) ^ n * ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ))
    have hp1 : ‖(lam r : ℂ) ^ n * (∫ θ in (-δ)..δ, (g_plus θ - g_gauss θ))‖ ≤
        lam r ^ n * (ε * (1 + 4 * amp r / quadForm r) * √(π / B)) := by
      rw [norm_mul, hnorm_lam]; gcongr
    have hp2 : ‖(lam r : ℂ) ^ n *
        ((amp r * ((∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)) : ℝ) : ℂ)‖ =
        lam r ^ n * (amp r * |(∫ θ in (-δ)..δ, Real.exp (-A * θ ^ 2)) - √(π / A)|) := by
      rw [norm_mul, hnorm_lam, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hc_pos.le]
    linarith only [h1, h2, h3, h4, hp1, hp2, hgm_bd, hout_bd_left, hout_bd_right]
  have hsc_nn : 0 ≤ √(2 * π * n * quadForm r) / (2 * π * amp r * lam r ^ n) := by positivity
  have hcomb := mul_le_mul_of_nonneg_left htri hsc_nn
  linarith only [hcomb, hterm1, hterm2, hterm3, hterm4]

private theorem cone_asymptotic (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X ^ 2)
    (hr : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 3 / 2) :
    Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / asymp p.1 p.2)
      ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | a * (p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ b * p.1})
      (𝓝 1) := by
  have hs := state_sum P h0 h1 hr
  set ya := critY a
  set yb := critY b
  have hya_spec := critY_spec ha (hab.trans_lt hb)
  have hyb_spec := critY_spec (ha.trans_le hab) hb
  have hya : 0 < ya := hya_spec.1
  have hyab : ya ≤ yb := by
    by_contra hlt; push_neg at hlt
    have := slope_strictMonoOn hyb_spec.1 hya_spec.1 hlt
    linarith [hya_spec.2.1, hyb_spec.2.1]
  have hcrit_mem : ∀ {r : ℝ}, a ≤ r → r ≤ b → critY r ∈ Icc ya yb := by
    intro r har hrb
    have hspec := critY_spec (ha.trans_le har) (hrb.trans_lt hb)
    constructor
    · by_contra hlt; push_neg at hlt
      have := slope_strictMonoOn hspec.1 hya_spec.1 hlt
      linarith [hspec.2.1, hya_spec.2.1]
    · by_contra hlt; push_neg at hlt
      have := slope_strictMonoOn hyb_spec.1 hspec.1 hlt
      linarith [hspec.2.1, hyb_spec.2.1]
  have hK : IsCompact (Icc ya yb) := isCompact_Icc
  have hne : (Icc ya yb).Nonempty := ⟨ya, left_mem_Icc.mpr hyab⟩
  have hlam_cont : ContinuousOn lam (Icc ya yb) := fun r hr =>
    (hasDerivAt_lam (hya.trans_le hr.1)).continuousAt.continuousWithinAt
  have hsd_cont : ContinuousOn (fun r => √(disc r)) (Icc ya yb) := fun r hr =>
    (hasDerivAt_sqrt_disc (hya.trans_le hr.1)).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn quadForm (Icc ya yb) := by
    unfold quadForm
    refine ContinuousOn.div ?_ ?_ ?_
    · refine (continuousOn_id.pow 3).mul ?_
      refine ContinuousOn.add ?_ ((continuousOn_id.sub continuousOn_const).pow 2 |>.mul hsd_cont)
      fun_prop
    · exact ((hsd_cont.pow 3).const_mul 2).mul (hlam_cont.pow 2)
    · intro r hr
      have hr0 := hya.trans_le hr.1
      exact (mul_pos (mul_pos (by norm_num) (pow_pos (sqrt_disc_pos hr0) 3))
        (sq_pos_of_pos (lam_pos hr0))).ne'
  have hamp_cont : ContinuousOn amp (Icc ya yb) := by
    unfold amp
    refine ContinuousOn.div ((by fun_prop : ContinuousOn (fun r : ℝ => 1 - r + 2 * r ^ 2) _).add hsd_cont)
      (hsd_cont.const_mul 2) ?_
    intro r hr; exact (mul_pos (by norm_num) (sqrt_disc_pos (hya.trans_le hr.1))).ne'
  obtain ⟨rq_min, hrq_min_mem, hrq_min⟩ := hK.exists_isMinOn hne hq_cont
  obtain ⟨rq_max, hrq_max_mem, hrq_max⟩ := hK.exists_isMaxOn hne hq_cont
  obtain ⟨rc_min, hrc_min_mem, hrc_min⟩ := hK.exists_isMinOn hne hamp_cont
  obtain ⟨rc_max, hrc_max_mem, hrc_max⟩ := hK.exists_isMaxOn hne hamp_cont
  set σmin := quadForm rq_min
  set σmax := quadForm rq_max
  set cmin := amp rc_min
  set cmax := amp rc_max
  have hσmin_pos : 0 < σmin := quadForm_pos (hya.trans_le hrq_min_mem.1)
  have hσmax_pos : 0 < σmax := quadForm_pos (hya.trans_le hrq_max_mem.1)
  have hcmin_pos : 0 < cmin := amp_pos (hya.trans_le hrc_min_mem.1)
  have hcmax_pos : 0 < cmax := amp_pos (hya.trans_le hrc_max_mem.1)
  obtain ⟨δ0, ηm, Mm, hδ0_pos, hδ0_lt, hηm_nn, hηm_lt, hMm_nn, hloc⟩ :=
    local_domain_exists hya hyab
  set Kloc := Icc ya yb ×ˢ Icc (-δ0) δ0
  have hKloc : IsCompact Kloc := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hampC_cont, hqC_cont⟩ :=
    local_cont_on_box (fun r hr θ hθ => ⟨(hloc r hr θ hθ).1, (hloc r hr θ hθ).2.1⟩)
  rw [Metric.tendsto_nhds]
  intro τ hτ
  set Kε := (2 / cmin) * (1 + 4 * cmax / σmin)
  have hKε_pos : 0 < Kε := by positivity
  set ε := min (σmin / 4) (τ / (8 * Kε))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_σ : ε ≤ σmin / 4 := min_le_left _ _
  have hε_bound : Kε * ε ≤ τ / 8 := by
    have h1 : ε ≤ τ / (8 * Kε) := min_le_right _ _
    calc Kε * ε ≤ Kε * (τ / (8 * Kε)) := by gcongr
      _ = τ / 8 := by field_simp [hKε_pos.ne']
  have huc_q := Metric.uniformContinuousOn_iff.mp
    (hKloc.uniformContinuousOn_of_continuous hqC_cont)
  have huc_a := Metric.uniformContinuousOn_iff.mp
    (hKloc.uniformContinuousOn_of_continuous hampC_cont)
  obtain ⟨δq, hδq_pos, hδq⟩ := huc_q ε hε_pos
  obtain ⟨δa, hδa_pos, hδa⟩ := huc_a ε hε_pos
  set δ := min δ0 (min (δq / 2) (δa / 2))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min (half_pos hδq_pos) (half_pos hδa_pos))
  have hδ_le0 : δ ≤ δ0 := min_le_left _ _
  have hδ_lt_pi : δ < π := lt_of_le_of_lt hδ_le0 (by linarith [hδ0_lt, Real.pi_pos])
  obtain ⟨Mout, ηout, hMout_nn, hηout_nn, hηout_lt, houter⟩ :=
    outer_uniform_bound P hs hya hyab hδ_pos hδ_lt_pi.le
  have htail_lim : Tendsto (fun n : ℕ => √2 * Real.exp (-(σmin * δ ^ 2 / 4) * (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(σmin * δ ^ 2 / 4) * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by positivity |> neg_lt_zero.mpr) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (√2)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htail_lim) (τ / 4) (by positivity)
  set Cm := √(2 * π * σmax) / (2 * π * cmin) * (2 * δ * Mm)
  have hCm_nn : 0 ≤ Cm := by positivity
  have hm_lim : Tendsto (fun n : ℕ => Cm * ((n : ℝ) ^ 1 * ηm ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hηm_nn hηm_lt).const_mul Cm
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hm_lim) (τ / 4) (by positivity)
  set Co := √(2 * π * σmax) / (2 * π * cmin) * (2 * π * Mout)
  have hCo_nn : 0 ≤ Co := by positivity
  have ho_lim : Tendsto (fun n : ℕ => Co * ((n : ℝ) ^ 1 * ηout ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 1 hηout_nn hηout_lt).const_mul Co
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp ho_lim) (τ / 4) (by positivity)
  set N0 := max 1 (max N1 (max N2 N3))
  rw [Filter.eventually_inf_principal]
  filter_upwards [(eventually_ge_atTop N0).prod_mk (eventually_ge_atTop (0 : ℕ))] with p hp hcone
  rcases p with ⟨n, k⟩
  dsimp only at hp hcone ⊢
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hp.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_a : a ≤ (k : ℝ) / n := (le_div_iff₀ hn_pos).mpr hcone.1
  have hk_b : (k : ℝ) / n ≤ b := (div_le_iff₀ hn_pos).mpr hcone.2
  set r := critY ((k : ℝ) / n)
  have hr_mem : r ∈ Icc ya yb := hcrit_mem hk_a hk_b
  have hr_pos : 0 < r := hya.trans_le hr_mem.1
  have hr_spec := critY_spec (ha.trans_le hk_a) (hk_b.trans_lt hb)
  have hσ_lo : σmin ≤ quadForm r := hrq_min hr_mem
  have hσ_hi : quadForm r ≤ σmax := hrq_max hr_mem
  have hc_lo : cmin ≤ amp r := hrc_min hr_mem
  have hc_hi : amp r ≤ cmax := hrc_max hr_mem
  have hclose_q : ∀ θ ∈ Icc (-δ) δ,
      ‖-quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (-(quadForm r : ℂ))‖ ≤ ε := by
    intro θ hθ
    have hp1 : (r, θ) ∈ Kloc := ⟨hr_mem, ⟨by linarith [hθ.1, hδ_le0], hθ.2.trans hδ_le0⟩⟩
    have hp0 : (r, (0 : ℝ)) ∈ Kloc := ⟨hr_mem, ⟨neg_nonpos.mpr hδ0_pos.le, hδ0_pos.le⟩⟩
    have hdist : dist (r, θ) (r, (0 : ℝ)) < δq := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg θ)]
      have habs : |θ| ≤ δ := abs_le.mpr hθ
      have : δ ≤ δq / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hcl := hδq (r, θ) hp1 (r, 0) hp0 hdist
    rw [dist_eq_norm] at hcl
    have hval0 : quadFormC ((r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) = (quadForm r : ℂ) := by
      simp [(complex_vals_real hr_pos).2.2.2.2.2.2]
    rw [hval0] at hcl
    have hneg : -quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (-(quadForm r : ℂ)) =
        -(quadFormC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (quadForm r : ℂ)) := by ring
    rw [hneg, norm_neg]; exact hcl.le
  have hclose_a : ∀ θ ∈ Icc (-δ) δ,
      ‖ampPlusC ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - (amp r : ℂ)‖ ≤ ε := by
    intro θ hθ
    have hp1 : (r, θ) ∈ Kloc := ⟨hr_mem, ⟨by linarith [hθ.1, hδ_le0], hθ.2.trans hδ_le0⟩⟩
    have hp0 : (r, (0 : ℝ)) ∈ Kloc := ⟨hr_mem, ⟨neg_nonpos.mpr hδ0_pos.le, hδ0_pos.le⟩⟩
    have hdist : dist (r, θ) (r, (0 : ℝ)) < δa := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg θ)]
      have habs : |θ| ≤ δ := abs_le.mpr hθ
      have : δ ≤ δa / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hcl := hδa (r, θ) hp1 (r, 0) hp0 hdist
    rw [dist_eq_norm] at hcl
    have hval0 : ampPlusC ((r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) = (amp r : ℂ) := by
      simp [(complex_vals_real hr_pos).2.2.2.2.1]
    rw [hval0] at hcl; exact hcl.le
  have hpt_err := cone_pointwise_error P h0 h1 hr hn1 hr_pos rfl hr_spec.2.1
    hδ_pos hδ_lt_pi hε_pos (hε_le_σ.trans (by linarith)) hMm_nn hMout_nn hηm_nn hηout_nn
    (fun θ hθ => hloc r hr_mem θ ⟨by linarith [hθ.1, hδ_le0], hθ.2.trans hδ_le0⟩)
    hclose_q hclose_a (fun θ h1 h2 => houter r hr_mem θ h1 h2 n)
  have hsqrt_n_le : √(n : ℝ) ≤ (n : ℝ) ^ 1 := by
    rw [pow_one]
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1']
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hn_pos.le)
  have hσ_pos : 0 < quadForm r := quadForm_pos hr_pos
  have hc_pos : 0 < amp r := amp_pos hr_pos
  have ht1 : (2 / amp r) * (1 + 4 * amp r / quadForm r) * ε ≤ τ / 8 := by
    have : (2 / amp r) * (1 + 4 * amp r / quadForm r) * ε ≤ Kε * ε := by
      simp only [Kε]; gcongr
    exact this.trans hε_bound
  have ht2 : √2 * Real.exp (-(quadForm r * δ ^ 2 / 4) * (n : ℝ)) < τ / 4 := by
    have hN1_app := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN1_app
    have hexp : Real.exp (-(quadForm r * δ ^ 2 / 4) * (n : ℝ)) ≤
        Real.exp (-(σmin * δ ^ 2 / 4) * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      gcongr
    exact lt_of_le_of_lt (by gcongr) hN1_app
  have ht3 : (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * δ * Mm) * (√(n : ℝ) * ηm ^ n) < τ / 4 := by
    have hN2_app := hN2 n
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hp.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN2_app
    have : (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * δ * Mm) * (√(n : ℝ) * ηm ^ n) ≤
        Cm * ((n : ℝ) ^ 1 * ηm ^ n) := by simp only [Cm]; gcongr
    exact lt_of_le_of_lt this hN2_app
  have ht4 : (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * π * Mout) * (√(n : ℝ) * ηout ^ n) < τ / 4 := by
    have hN3_app := hN3 n
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hp.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN3_app
    have : (√(2 * π * quadForm r) / (2 * π * amp r)) * (2 * π * Mout) * (√(n : ℝ) * ηout ^ n) ≤
        Co * ((n : ℝ) ^ 1 * ηout ^ n) := by simp only [Co]; gcongr
    exact lt_of_le_of_lt this hN3_app
  rw [Real.dist_eq]
  linarith only [hpt_err, ht1, ht2, ht3, ht4, hτ]

private theorem diag_asymptotic (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X ^ 2)
    (hr : ∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) :
    Tendsto (fun n : ℕ => (P n).coeff n / (2 ^ n / √(π * n))) atTop (𝓝 1) := by
  have hcone := cone_asymptotic P h0 h1 hr (a := 1) (b := 1)
    (by norm_num) le_rfl (by norm_num)
  have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop
      ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | (1 : ℝ) * (p.1 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ 1 * p.1}) := by
    rw [tendsto_inf, tendsto_principal]
    exact ⟨tendsto_id.prodMk tendsto_id, Eventually.of_forall fun n => by simp⟩
  have hcomp := hcone.comp hdiag
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, asymp_diag n hn]

end

end OMA.P_mo_212518_c3

theorem OMA.solution : type_of% @OMA.S_mo_212518_c3.main := by
  intro P h0 h1 hr
  have hs := OMA.P_mo_212518_c3.state_sum P h0 h1 hr
  rcases OMA.P_mo_212518_c3.coeff_nonneg_and_support P hs with ⟨hnn, h01, hsupp⟩
  refine ⟨hnn, h01, hsupp, OMA.P_mo_212518_c3.slope_strictMonoOn, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr0 hr1
    exact OMA.P_mo_212518_c3.critY_spec hr0 hr1
  · intro y hy
    exact OMA.P_mo_212518_c3.crit_eqs hy
  · intro a b ha hab hb
    exact OMA.P_mo_212518_c3.cone_asymptotic P h0 h1 hr ha hab hb
  · intro n hn
    exact OMA.P_mo_212518_c3.asymp_diag n hn
  · exact OMA.P_mo_212518_c3.diag_asymptotic P h0 h1 hr
