import OMAStatements.S_mo_239319_c3

/-!
Proof of the explicit Mehler-kernel Green function representation for `Δ - ‖x‖²` on `ℝ³`.

The directional-derivative setup on Schwartz functions follows the coordinate-line
differentiation pattern in `mo-239319-c2`. The explicit Mehler kernel integration,
joint `L¹` Fubini reduction, coordinatewise integration by parts, differentiation
under the integral sign, and semigroup boundary limits are proved directly.
-/

namespace OMA.P_mo_239319_c3

open OMA.S_mo_239319_c3 MeasureTheory Filter Topology Set
open scoped SchwartzMap Laplacian LineDeriv RealInnerProductSpace

noncomputable section

private def k1 (t a b : ℝ) : ℝ :=
  (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(((a ^ 2 + b ^ 2) * Real.cosh (2 * t) - 2 * a * b) /
      (2 * Real.sinh (2 * t))))

private def k1_da (t a b : ℝ) : ℝ :=
  -((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) * k1 t a b

private def k1_da2 (t a b : ℝ) : ℝ :=
  (-Real.cosh (2 * t) / Real.sinh (2 * t) +
    ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2) * k1 t a b

private def mehlerKernel_dt (t : ℝ) (x y : Space) : ℝ :=
  (-3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
    (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2) *
    mehlerKernel t x y

private lemma sinh_two_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh (2 * t) :=
  Real.sinh_pos_iff.mpr (by linarith)

private lemma two_pi_sinh_pos {t : ℝ} (ht : 0 < t) : 0 < 2 * Real.pi * Real.sinh (2 * t) :=
  mul_pos (mul_pos two_pos Real.pi_pos) (sinh_two_pos ht)

private lemma k1_pos {t : ℝ} (ht : 0 < t) (a b : ℝ) : 0 < k1 t a b :=
  mul_pos (Real.rpow_pos_of_pos (two_pi_sinh_pos ht) _) (Real.exp_pos _)

private lemma mehlerKernel_pos {t : ℝ} (ht : 0 < t) (x y : Space) : 0 < mehlerKernel t x y :=
  mul_pos (Real.rpow_pos_of_pos (two_pi_sinh_pos ht) _) (Real.exp_pos _)

private lemma inner_eq_sum (x y : Space) : ⟪x, y⟫ = ∑ i : Fin 3, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma mehlerKernel_eq_prod {t : ℝ} (ht : 0 < t) (x y : Space) :
    mehlerKernel t x y = ∏ i : Fin 3, k1 t (x i) (y i) := by
  unfold mehlerKernel k1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have h3 : ((2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2)) ^ (3 : ℕ) =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (two_pi_sinh_pos ht).le]
    congr 1
    norm_num
  rw [h3]
  congr 1
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq x, EuclideanSpace.real_norm_sq_eq y, inner_eq_sum]
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma k1_eq_gaussian {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    k1 t a b =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2)) *
      Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) *
        (a - b / Real.cosh (2 * t)) ^ 2) := by
  unfold k1
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have hC : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
  field_simp
  nlinarith [Real.cosh_sq (2 * t)]

private lemma mehlerKernel_eq_gaussian {t : ℝ} (ht : 0 < t) (x y : Space) :
    mehlerKernel t x y =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) *
      Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) *
        ‖x - (1 / Real.cosh (2 * t)) • y‖ ^ 2) := by
  unfold mehlerKernel
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have hC : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos (2 * t)).ne'
  have hnorm : ‖x - (1 / Real.cosh (2 * t)) • y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 / Real.cosh (2 * t) * ⟪x, y⟫ + (1 / Real.cosh (2 * t)) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hnorm]
  field_simp
  nlinarith [Real.cosh_sq (2 * t)]

private lemma exponent_wayA {t : ℝ} (ht : 0 < t) (x y : Space) :
    ((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) / (2 * Real.sinh (2 * t)) =
      ‖x - y‖ ^ 2 / 4 * (Real.cosh t / Real.sinh t) +
      ‖x + y‖ ^ 2 / 4 * (Real.sinh t / Real.cosh t) := by
  have hs : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h2s : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := Real.sinh_two_mul t
  have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  have h2c : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := Real.cosh_two_mul t
  rw [norm_sub_sq_real, norm_add_sq_real, h2s, h2c]
  field_simp
  linear_combination 8 * ⟪x, y⟫ * hcs

private lemma exponent_nonneg {t : ℝ} (ht : 0 < t) (x y : Space) :
    0 ≤ ((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) / (2 * Real.sinh (2 * t)) := by
  rw [exponent_wayA ht]
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  positivity

private lemma mehlerKernel_le_prefactor {t : ℝ} (ht : 0 < t) (x y : Space) :
    mehlerKernel t x y ≤ (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) := by
  unfold mehlerKernel
  have hexp : Real.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) /
      (2 * Real.sinh (2 * t)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [exponent_nonneg ht x y]
  calc _ ≤ (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos (two_pi_sinh_pos ht) _).le
    _ = _ := mul_one _

private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  let f : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
  have hf : ∀ s : ℝ, HasDerivAt f (s * Real.sinh s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
    exact h1.congr_deriv (by simp [id])
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hf s).deriv]
      exact mul_nonneg (le_of_lt hs) (Real.sinh_nonneg_iff.mpr (le_of_lt hs))
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp [f] at h0
  linarith

private lemma two_mul_le_sinh_two {t : ℝ} (ht : 0 ≤ t) : 2 * t ≤ Real.sinh (2 * t) := by
  let f : ℝ → ℝ := fun s => Real.sinh s - s
  have hf : ∀ s, HasDerivAt f (Real.cosh s - 1) s := fun s =>
    (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact fun s _ => (hf s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hf s).deriv]
      linarith [Real.one_le_cosh s]
  have h0 : f 0 ≤ f (2 * t) := hmono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (by linarith)) (by linarith)
  dsimp only [f] at h0
  rw [Real.sinh_zero, sub_zero] at h0
  linarith

private lemma continuousOn_mehlerKernel_t (x y : Space) :
    ContinuousOn (fun t => mehlerKernel t x y) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  have h1 : ContinuousAt (fun s => (2 * Real.pi * Real.sinh (2 * s)) ^ (-(3 : ℝ) / 2)) t :=
    ((continuousAt_const.mul (Real.continuous_sinh.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).rpow_const (Or.inl (two_pi_sinh_pos ht0).ne'))
  have h2 : ContinuousAt (fun s => Real.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * s) -
      2 * ⟪x, y⟫) / (2 * Real.sinh (2 * s))))) t := by
    refine Real.continuous_exp.continuousAt.comp (ContinuousAt.neg ?_)
    refine ContinuousAt.div ?_ ?_ (by have := sinh_two_pos ht0; positivity)
    · exact ((continuousAt_const.mul (Real.continuous_cosh.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).sub continuousAt_const)
    · exact continuousAt_const.mul (Real.continuous_sinh.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))
  exact (h1.mul h2).continuousWithinAt

private lemma integrableOn_mehlerKernel {x y : Space} (hxy : x ≠ y) :
    IntegrableOn (fun t => mehlerKernel t x y) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hc_pos : 0 < ‖x - y‖ ^ 2 / 4 := by
      have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      positivity
    set c := ‖x - y‖ ^ 2 / 4
    have hcont : ContinuousOn (fun t => mehlerKernel t x y) (Ioc 0 1) :=
      (continuousOn_mehlerKernel_t x y).mono (fun _ ht => ht.1)
    have hdom : IntegrableOn (fun _ : ℝ => (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2))
        (Ioc 0 1) := integrableOn_const (by simp)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mehlerKernel_pos ht0 x y).le]
    have hpref : (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) ≤
        (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) := by
      have hle : 4 * Real.pi * t ≤ 2 * Real.pi * Real.sinh (2 * t) := by
        have := two_mul_le_sinh_two ht0.le
        nlinarith [Real.pi_pos]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    have harg : c / t ≤ ((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) /
        (2 * Real.sinh (2 * t)) := by
      rw [exponent_wayA ht0]
      have h1 : 1 / t ≤ Real.cosh t / Real.sinh t := by
        rw [div_le_div_iff₀ ht0 (Real.sinh_pos_iff.mpr ht0)]
        simpa [mul_comm] using sinh_le_mul_cosh ht0.le
      have h2 : 0 ≤ ‖x + y‖ ^ 2 / 4 * (Real.sinh t / Real.cosh t) := by
        have := Real.sinh_pos_iff.mpr ht0
        have := Real.cosh_pos t
        positivity
      have h3 : c / t = c * (1 / t) := by ring
      have hc_eq : ‖x - y‖ ^ 2 / 4 = c := rfl
      rw [h3, hc_eq]
      linarith [mul_le_mul_of_nonneg_left h1 hc_pos.le]
    have hexp1 : Real.exp (-(((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * t) - 2 * ⟪x, y⟫) /
        (2 * Real.sinh (2 * t)))) ≤ Real.exp (-(c / t)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (-(c / t)) ≤ 2 * t ^ 2 / c ^ 2 := by
      have hu : 0 ≤ c / t := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hsq : (c / t) ^ 2 / 2 ≤ Real.exp (c / t) := by linarith
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have htne : t ≠ 0 := ht0.ne'
      have hcne : c ≠ 0 := hc_pos.ne'
      have : (c / t) ^ 2 / 2 * (2 * t ^ 2) = c ^ 2 := by field_simp
      nlinarith [sq_nonneg t]
    have hmul : (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (2 * t ^ 2 / c ^ 2) ≤
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2) := by
      rw [Real.mul_rpow (by positivity) ht0.le]
      have ht_pow : t ^ (-(3 : ℝ) / 2) * t ^ (2 : ℝ) = t ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add ht0]
        norm_num
      have ht_le : t ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by norm_num)
      have ht2 : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
      calc (4 * Real.pi) ^ (-(3 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2) * (2 * t ^ 2 / c ^ 2)
          = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2) * (t ^ (-(3 : ℝ) / 2) * t ^ (2 : ℝ)) := by
            rw [← ht2]; ring
        _ = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2) * t ^ ((1 : ℝ) / 2) := by rw [ht_pow]
        _ ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2) * 1 := by gcongr
        _ = _ := mul_one _
    calc mehlerKernel t x y
        ≤ (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-(c / t)) :=
          mul_le_mul hpref hexp1 (Real.exp_pos _).le (by positivity)
      _ ≤ (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * (2 * t ^ 2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ ≤ (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 / c ^ 2) := hmul
  · have hcont : ContinuousOn (fun t => mehlerKernel t x y) (Ioi 1) :=
      (continuousOn_mehlerKernel_t x y).mono (fun _ ht => show (0 : ℝ) < _ from lt_trans zero_lt_one ht)
    have hdom : IntegrableOn (fun t => (Real.pi / 2) ^ (-(3 : ℝ) / 2) * Real.exp ((-3) * t))
        (Ioi 1) := (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 1).const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (mehlerKernel_pos ht0 x y).le]
    have hsinh : Real.exp (2 * t) / 4 ≤ Real.sinh (2 * t) := by
      rw [Real.sinh_eq]
      have h4 : 2 ≤ Real.exp (4 * t) := by
        have := Real.add_one_le_exp (4 * t)
        linarith [ht.out]
      have hinv : Real.exp (-(2 * t)) ≤ Real.exp (2 * t) / 2 := by
        rw [Real.exp_neg, le_div_iff₀ two_pos]
        have : (Real.exp (2 * t))⁻¹ * 2 = 2 / Real.exp (2 * t) := by ring
        rw [this, div_le_iff₀ (Real.exp_pos _)]
        have : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
          rw [← Real.exp_add]; ring_nf
        linarith
      linarith
    have hle : Real.pi / 2 * Real.exp (2 * t) ≤ 2 * Real.pi * Real.sinh (2 * t) := by
      nlinarith [Real.pi_pos]
    calc mehlerKernel t x y
        ≤ (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) := mehlerKernel_le_prefactor ht0 x y
      _ ≤ (Real.pi / 2 * Real.exp (2 * t)) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      _ = (Real.pi / 2) ^ (-(3 : ℝ) / 2) * Real.exp ((-3) * t) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring

private lemma integrable_k1 {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun a => k1 t a b) := by
  simp_rw [k1_eq_gaussian ht]
  exact ((integrable_exp_neg_mul_sq (by
    have := Real.cosh_pos (2 * t); have := sinh_two_pos ht; positivity)).comp_sub_right
    (b / Real.cosh (2 * t))).const_mul _

private lemma integral_k1 {t : ℝ} (ht : 0 < t) (b : ℝ) :
    ∫ a : ℝ, k1 t a b =
      (Real.cosh (2 * t)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2)) := by
  simp_rw [k1_eq_gaussian ht]
  rw [integral_const_mul,
    integral_sub_right_eq_self
      (fun a => Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * a ^ 2)),
    integral_gaussian]
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  have hpiS : 0 < 2 * Real.pi * Real.sinh (2 * t) := two_pi_sinh_pos ht
  have hsqrt : √(Real.pi / (Real.cosh (2 * t) / (2 * Real.sinh (2 * t)))) =
      (2 * Real.pi * Real.sinh (2 * t)) ^ ((1 : ℝ) / 2) * (Real.cosh (2 * t)) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hdiv : Real.pi / (Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) =
        (2 * Real.pi * Real.sinh (2 * t)) / Real.cosh (2 * t) := by field_simp
    rw [hdiv, Real.div_rpow hpiS.le hC.le, div_eq_mul_inv, ← Real.rpow_neg hC.le]
    ring_nf
  rw [hsqrt]
  calc (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2)) *
        ((2 * Real.pi * Real.sinh (2 * t)) ^ ((1 : ℝ) / 2) * (Real.cosh (2 * t)) ^ (-(1 : ℝ) / 2))
      = ((2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2) *
          (2 * Real.pi * Real.sinh (2 * t)) ^ ((1 : ℝ) / 2)) *
        (Real.cosh (2 * t)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2)) := by ring
    _ = (Real.cosh (2 * t)) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2)) := by
        rw [← Real.rpow_add hpiS]; norm_num

private lemma integrable_mehlerKernel_x {t : ℝ} (ht : 0 < t) (y : Space) :
    Integrable (fun x : Space => mehlerKernel t x y) := by
  have mp := PiLp.volume_preserving_toLp (ι := Fin 3)
  rw [← mp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun x : Space => mehlerKernel t x y) ∘ WithLp.toLp 2 =
      fun x : Fin 3 → ℝ => ∏ i : Fin 3, k1 t (x i) (y i) := by
    ext x
    exact mehlerKernel_eq_prod ht (WithLp.toLp 2 x) y
  rw [heq]
  exact Integrable.fintype_prod (fun i : Fin 3 => integrable_k1 ht (y i))

private lemma integral_mehlerKernel_x {t : ℝ} (ht : 0 < t) (y : Space) :
    ∫ x : Space, mehlerKernel t x y =
      (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) := by
  have mp := PiLp.volume_preserving_toLp (ι := Fin 3)
  rw [← mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin 3 → ℝ => mehlerKernel t (WithLp.toLp 2 x) y) =
      fun x : Fin 3 → ℝ => ∏ i : Fin 3, k1 t (x i) (y i) := by
    ext x
    exact mehlerKernel_eq_prod ht (WithLp.toLp 2 x) y
  rw [heq, integral_fin_nat_prod_volume_eq_prod (fun i a => k1 t a (y i))]
  simp_rw [integral_k1 ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (Real.cosh_pos _).le, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq y]
  congr 1
  · congr 1; norm_num
  · congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]

private lemma integral_mehlerKernel_x_le {t : ℝ} (ht : 0 < t) (y : Space) :
    ∫ x : Space, mehlerKernel t x y ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp ((-3) * t) := by
  rw [integral_mehlerKernel_x ht y]
  have hexp : Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sinh_two_pos ht
    have := Real.cosh_pos (2 * t)
    exact neg_nonpos.mpr (by positivity)
  have hcosh : Real.exp (2 * t) / 2 ≤ Real.cosh (2 * t) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * t))]
  calc (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2))
      ≤ (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos (Real.cosh_pos _) _).le
    _ = (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) := mul_one _
    _ ≤ (Real.exp (2 * t) / 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hcosh (by norm_num)
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp ((-3) * t) := by
        rw [Real.div_rpow (Real.exp_pos _).le two_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg two_pos.le, ← Real.exp_mul]
        ring_nf

private lemma measurable_mehlerKernel (y : Space) :
    Measurable (fun p : ℝ × Space => mehlerKernel p.1 p.2 y) := by
  unfold mehlerKernel
  have h1 : Measurable (fun p : ℝ × Space =>
      (2 * Real.pi * Real.sinh (2 * p.1)) ^ (-(3 : ℝ) / 2)) :=
    ((measurable_const.mul (Real.continuous_sinh.measurable.comp
      (measurable_const.mul measurable_fst))).pow_const _)
  have h2 : Measurable (fun p : ℝ × Space =>
      Real.exp (-(((‖p.2‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * p.1) - 2 * ⟪p.2, y⟫) /
        (2 * Real.sinh (2 * p.1))))) := by
    refine Real.continuous_exp.measurable.comp (Measurable.neg (Measurable.div ?_ ?_))
    · exact (((continuous_norm.measurable.comp measurable_snd).pow_const 2 |>.add measurable_const).mul
        (Real.continuous_cosh.measurable.comp (measurable_const.mul measurable_fst))).sub
        (measurable_const.mul ((continuous_id.inner continuous_const).measurable.comp measurable_snd))
    · exact measurable_const.mul (Real.continuous_sinh.measurable.comp
        (measurable_const.mul measurable_fst))
  exact h1.mul h2

private lemma integrable_mehlerKernel_prod (y : Space) :
    Integrable (fun p : ℝ × Space => mehlerKernel p.1 p.2 y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff (measurable_mehlerKernel y).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrable_mehlerKernel_x ht y
  · have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp ((-3) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0).const_mul _
    have hm : AEStronglyMeasurable (fun t : ℝ => ∫ x : Space, ‖mehlerKernel t x y‖)
        (volume.restrict (Ioi 0)) :=
      (measurable_mehlerKernel y).norm.aestronglyMeasurable.integral_prod_right'
    refine hdom.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : ∀ x : Space, ‖mehlerKernel t x y‖ = mehlerKernel t x y :=
      fun x => Real.norm_of_nonneg (mehlerKernel_pos ht x y).le
    simp_rw [hnn]
    rw [Real.norm_of_nonneg (integral_nonneg fun x => (mehlerKernel_pos ht x y).le)]
    exact integral_mehlerKernel_x_le ht y

private lemma integrable_greenKernel (y : Space) :
    Integrable (fun x : Space => greenKernel x y) := by
  have h := (integrable_mehlerKernel_prod y).integral_prod_right
  simpa [greenKernel] using h.neg

private lemma integrable_greenKernel_mul_bounded (y : Space) {g : Space → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x : Space => greenKernel x y * g x) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hg_bdd 0)
  refine ((integrable_greenKernel y).norm.mul_const M).mono'
    ((integrable_greenKernel y).aestronglyMeasurable.mul hg_cont.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg_bdd x) (norm_nonneg _)

private lemma integral_greenKernel_fubini (y : Space) {g : Space → ℝ}
    (hg_cont : Continuous g) {M : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ M) :
    ∫ x : Space, greenKernel x y * g x =
      -∫ t in Ioi (0 : ℝ), ∫ x : Space, mehlerKernel t x y * g x := by
  have hprod : Integrable (fun p : ℝ × Space => mehlerKernel p.1 p.2 y * g p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrable_mehlerKernel_prod y).norm.mul_const M).mono'
      ((measurable_mehlerKernel y).aestronglyMeasurable.mul
        (hg_cont.comp continuous_snd).aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg_bdd p.2) (norm_nonneg _)
  have hswap := integral_integral_swap (f := fun t x => mehlerKernel t x y * g x) hprod
  calc ∫ x : Space, greenKernel x y * g x
      = ∫ x : Space, -(∫ t in Ioi (0 : ℝ), mehlerKernel t x y * g x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        unfold greenKernel
        rw [neg_mul, ← integral_mul_const]
    _ = -(∫ x : Space, ∫ t in Ioi (0 : ℝ), mehlerKernel t x y * g x) := integral_neg _
    _ = -∫ t in Ioi (0 : ℝ), ∫ x : Space, mehlerKernel t x y * g x := by
        rw [← hswap]

private lemma hasDerivAt_k1_a {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (fun r => k1 t r b) (k1_da t a b) a := by
  unfold k1 k1_da
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have harg : HasDerivAt
      (fun r => -(((r ^ 2 + b ^ 2) * Real.cosh (2 * t) - 2 * r * b) / (2 * Real.sinh (2 * t))))
      (-((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t))) a := by
    have h1 : HasDerivAt (fun r => r ^ 2 + b ^ 2) (2 * a) a := by
      simpa using ((hasDerivAt_pow 2 a).add_const (b ^ 2))
    have h2 : HasDerivAt (fun r => 2 * r * b) (2 * b) a := by
      have := ((hasDerivAt_id a).const_mul (2 : ℝ)).mul_const b
      simpa using this
    have h3 := ((h1.mul_const (Real.cosh (2 * t))).sub h2).div_const (2 * Real.sinh (2 * t)) |>.neg
    exact h3.congr_deriv (by field_simp)
  have h4 := harg.exp.const_mul ((2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2))
  exact h4.congr_deriv (by unfold k1; ring)

private lemma hasDerivAt_k1_da {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (fun r => k1_da t r b) (k1_da2 t a b) a := by
  unfold k1_da k1_da2
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have h1 : HasDerivAt (fun r => -((r * Real.cosh (2 * t) - b) / Real.sinh (2 * t)))
      (-(Real.cosh (2 * t) / Real.sinh (2 * t))) a := by
    have ha : HasDerivAt (fun r => r * Real.cosh (2 * t) - b) (Real.cosh (2 * t)) a := by
      simpa using ((hasDerivAt_id a).mul_const (Real.cosh (2 * t))).sub_const b
    exact (ha.div_const (Real.sinh (2 * t))).neg
  have h2 := h1.mul (hasDerivAt_k1_a ht a b)
  exact h2.congr_deriv (by unfold k1_da; ring)

private lemma hasDerivAt_mehlerKernel_t {t : ℝ} (ht : 0 < t) (x y : Space) :
    HasDerivAt (fun s => mehlerKernel s x y) (mehlerKernel_dt t x y) t := by
  unfold mehlerKernel mehlerKernel_dt
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have hpiS : 0 < 2 * Real.pi * Real.sinh (2 * t) := two_pi_sinh_pos ht
  have hsinh : HasDerivAt (fun s => Real.sinh (2 * s)) (2 * Real.cosh (2 * t)) t := by
    have h := (Real.hasDerivAt_sinh (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
    simpa [Function.comp_def, mul_comm] using h
  have hcosh : HasDerivAt (fun s => Real.cosh (2 * s)) (2 * Real.sinh (2 * t)) t := by
    have h := (Real.hasDerivAt_cosh (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
    simpa [Function.comp_def, mul_comm] using h
  have hpref : HasDerivAt (fun s => (2 * Real.pi * Real.sinh (2 * s)) ^ (-(3 : ℝ) / 2))
      ((-3 * Real.cosh (2 * t) / Real.sinh (2 * t)) *
        (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2)) t := by
    have hbase : HasDerivAt (fun s => 2 * Real.pi * Real.sinh (2 * s))
        (2 * Real.pi * (2 * Real.cosh (2 * t))) t := hsinh.const_mul (2 * Real.pi)
    have hrpow := hbase.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hpiS.ne')
    refine hrpow.congr_deriv ?_
    have hpow : (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2 - 1) =
        (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) / (2 * Real.pi * Real.sinh (2 * t)) := by
      rw [Real.rpow_sub hpiS, Real.rpow_one]
    rw [hpow]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  have harg : HasDerivAt
      (fun s => -(((‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * s) - 2 * ⟪x, y⟫) /
        (2 * Real.sinh (2 * s))))
      ((‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2) t := by
    have hnum : HasDerivAt (fun s => (‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * s) - 2 * ⟪x, y⟫)
        ((‖x‖ ^ 2 + ‖y‖ ^ 2) * (2 * Real.sinh (2 * t))) t :=
      (hcosh.const_mul _).sub_const _
    have hden : HasDerivAt (fun s => 2 * Real.sinh (2 * s))
        (2 * (2 * Real.cosh (2 * t))) t := hsinh.const_mul 2
    have hq := (hnum.div hden (by positivity)).neg
    exact hq.congr_deriv (by field_simp; nlinarith [Real.cosh_sq (2 * t)])
  have hmul := hpref.mul harg.exp
  exact hmul.congr_deriv (by unfold mehlerKernel; ring)

private lemma integrable_poly_k1 {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun a : ℝ => (1 + a ^ 2) * k1 t a b) := by
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  set c := Real.cosh (2 * t) / (2 * Real.sinh (2 * t))
  set m := b / Real.cosh (2 * t)
  have hc : 0 < c := by positivity
  set A := (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * b ^ 2))
  have hA : 0 < A := by positivity
  set K := A * (1 + 2 * m ^ 2 + 4 / c)
  have hdom : Integrable (fun a : ℝ => K * Real.exp (-(c / 2) * (a - m) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).comp_sub_right m).const_mul K
  have hcont : Continuous (fun a : ℝ => (1 + a ^ 2) * k1 t a b) := by
    unfold k1
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (k1_pos ht a b).le), k1_eq_gaussian ht]
  have hu : (a - m) ^ 2 * Real.exp (-c * (a - m) ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * (a - m) ^ 2) := by
    have h1 : c / 2 * (a - m) ^ 2 ≤ Real.exp (c / 2 * (a - m) ^ 2) := by
      linarith [Real.add_one_le_exp (c / 2 * (a - m) ^ 2)]
    have h2 : Real.exp (-c * (a - m) ^ 2) =
        Real.exp (-(c / 2) * (a - m) ^ 2) * (Real.exp (c / 2 * (a - m) ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 : (a - m) ^ 2 * (Real.exp (c / 2 * (a - m) ^ 2))⁻¹ ≤ 2 / c := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
      nlinarith
    calc (a - m) ^ 2 * (Real.exp (-(c / 2) * (a - m) ^ 2) * (Real.exp (c / 2 * (a - m) ^ 2))⁻¹)
        = ((a - m) ^ 2 * (Real.exp (c / 2 * (a - m) ^ 2))⁻¹) * Real.exp (-(c / 2) * (a - m) ^ 2) := by ring
      _ ≤ (2 / c) * Real.exp (-(c / 2) * (a - m) ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hexp_le : Real.exp (-c * (a - m) ^ 2) ≤ Real.exp (-(c / 2) * (a - m) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (a - m)]
  have ha2 : 1 + a ^ 2 ≤ (1 + 2 * m ^ 2) + 2 * (a - m) ^ 2 := by
    nlinarith [sq_nonneg (a - 2 * m)]
  have hstep : (1 + a ^ 2) * Real.exp (-c * (a - m) ^ 2) ≤
      (1 + 2 * m ^ 2 + 4 / c) * Real.exp (-(c / 2) * (a - m) ^ 2) := by
    calc (1 + a ^ 2) * Real.exp (-c * (a - m) ^ 2)
        ≤ ((1 + 2 * m ^ 2) + 2 * (a - m) ^ 2) * Real.exp (-c * (a - m) ^ 2) :=
          mul_le_mul_of_nonneg_right ha2 (Real.exp_pos _).le
      _ = (1 + 2 * m ^ 2) * Real.exp (-c * (a - m) ^ 2) +
          2 * ((a - m) ^ 2 * Real.exp (-c * (a - m) ^ 2)) := by ring
      _ ≤ (1 + 2 * m ^ 2) * Real.exp (-(c / 2) * (a - m) ^ 2) +
          2 * ((2 / c) * Real.exp (-(c / 2) * (a - m) ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 + 2 * m ^ 2)]
      _ = (1 + 2 * m ^ 2 + 4 / c) * Real.exp (-(c / 2) * (a - m) ^ 2) := by ring
  calc (1 + a ^ 2) * (A * Real.exp (-c * (a - m) ^ 2))
      = A * ((1 + a ^ 2) * Real.exp (-c * (a - m) ^ 2)) := by ring
    _ ≤ A * ((1 + 2 * m ^ 2 + 4 / c) * Real.exp (-(c / 2) * (a - m) ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep hA.le
    _ = K * Real.exp (-(c / 2) * (a - m) ^ 2) := by ring

private lemma integrable_k1_da {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun a => k1_da t a b) := by
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  set M := (Real.cosh (2 * t) + |b|) / Real.sinh (2 * t)
  have hcont : Continuous (fun a => k1_da t a b) := by
    unfold k1_da k1; fun_prop
  refine ((integrable_poly_k1 ht b).const_mul M).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with a
  unfold k1_da
  rw [norm_mul, Real.norm_of_nonneg (k1_pos ht a b).le, norm_neg, Real.norm_eq_abs,
    abs_div, abs_of_pos hS]
  have hnum : |a * Real.cosh (2 * t) - b| ≤ (Real.cosh (2 * t) + |b|) * (1 + a ^ 2) := by
    have ha : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_abs a, sq_nonneg (|a| - 1)]
    calc |a * Real.cosh (2 * t) - b|
        ≤ |a * Real.cosh (2 * t)| + |b| := abs_sub _ _
      _ = |a| * Real.cosh (2 * t) + |b| := by rw [abs_mul, abs_of_pos hC]
      _ ≤ (1 + a ^ 2) * Real.cosh (2 * t) + |b| * (1 + a ^ 2) := by
          nlinarith [abs_nonneg b, sq_nonneg a]
      _ = (Real.cosh (2 * t) + |b|) * (1 + a ^ 2) := by ring
  have hdiv : |a * Real.cosh (2 * t) - b| / Real.sinh (2 * t) ≤ M * (1 + a ^ 2) := by
    rw [div_le_iff₀ hS]
    calc |a * Real.cosh (2 * t) - b|
        ≤ (Real.cosh (2 * t) + |b|) * (1 + a ^ 2) := hnum
      _ = M * (1 + a ^ 2) * Real.sinh (2 * t) := by
          dsimp [M]; field_simp
  calc |a * Real.cosh (2 * t) - b| / Real.sinh (2 * t) * k1 t a b
      ≤ M * (1 + a ^ 2) * k1 t a b := mul_le_mul_of_nonneg_right hdiv (k1_pos ht a b).le
    _ = M * ((1 + a ^ 2) * k1 t a b) := by ring

private lemma integrable_k1_da2 {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Integrable (fun a => k1_da2 t a b) := by
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  set M := Real.cosh (2 * t) / Real.sinh (2 * t) +
    (2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) / Real.sinh (2 * t) ^ 2
  have hcont : Continuous (fun a => k1_da2 t a b) := by
    unfold k1_da2 k1; fun_prop
  refine ((integrable_poly_k1 ht b).const_mul M).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with a
  unfold k1_da2
  rw [norm_mul, Real.norm_of_nonneg (k1_pos ht a b).le, Real.norm_eq_abs]
  have h1 : |-Real.cosh (2 * t) / Real.sinh (2 * t) +
      ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2| ≤ M * (1 + a ^ 2) := by
    have hsq : (a * Real.cosh (2 * t) - b) ^ 2 ≤
        (2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) * (1 + a ^ 2) := by
      nlinarith [sq_nonneg (a * Real.cosh (2 * t) + b), sq_nonneg a, sq_nonneg b,
        sq_nonneg (Real.cosh (2 * t))]
    have h2 : ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2 ≤
        (2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + a ^ 2) := by
      rw [div_pow]
      have : (2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + a ^ 2) =
          ((2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) * (1 + a ^ 2)) / Real.sinh (2 * t) ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
    calc |-Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2|
        ≤ |-Real.cosh (2 * t) / Real.sinh (2 * t)| +
          |((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2| := abs_add_le _ _
      _ = Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2 := by
          rw [neg_div, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
      _ ≤ Real.cosh (2 * t) / Real.sinh (2 * t) * (1 + a ^ 2) +
          (2 * Real.cosh (2 * t) ^ 2 + 2 * b ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + a ^ 2) := by
          have : Real.cosh (2 * t) / Real.sinh (2 * t) ≤
              Real.cosh (2 * t) / Real.sinh (2 * t) * (1 + a ^ 2) := by
            nlinarith [sq_nonneg a, div_pos hC hS]
          linarith
      _ = M * (1 + a ^ 2) := by dsimp [M]; ring
  calc |-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((a * Real.cosh (2 * t) - b) / Real.sinh (2 * t)) ^ 2| * k1 t a b
      ≤ M * (1 + a ^ 2) * k1 t a b := mul_le_mul_of_nonneg_right h1 (k1_pos ht a b).le
    _ = M * ((1 + a ^ 2) * k1 t a b) := by ring

private def slice (i : Fin 3) (z : Fin 2 → ℝ) (s : ℝ) : Space :=
  WithLp.toLp 2 (i.insertNth s z)

private lemma slice_eq (i : Fin 3) (z : Fin 2 → ℝ) (s : ℝ) :
    slice i z s = slice i z 0 + s • EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  simp only [slice, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply]
  by_cases hj : j = i
  · subst hj
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Fin.succAbove_ne]

private lemma hasDerivAt_schwartz_slice (ψ : 𝓢(Space, ℝ)) (i : Fin 3) (z : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun r => ψ (slice i z r))
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} ψ (slice i z s)) s := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd : HasDerivAt (fun r => slice i z r) (EuclideanSpace.basisFun (Fin 3) ℝ i) s := by
    have h1 : (fun r => slice i z r) =
        fun r => slice i z 0 + r • EuclideanSpace.basisFun (Fin 3) ℝ i :=
      funext (slice_eq i z)
    rw [h1]
    simpa using ((hasDerivAt_id' s).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ i)).const_add
      (slice i z 0)
  exact ψ.differentiableAt.hasFDerivAt.comp_hasDerivAt s hd

private lemma integrable_mul_schwartz_slice {f : ℝ → ℝ} (hf : Integrable f)
    (ψ : 𝓢(Space, ℝ)) (i : Fin 3) (z : Fin 2 → ℝ) :
    Integrable (fun s => f s * ψ (slice i z s)) := by
  have hcont : Continuous (fun s => ψ (slice i z s)) := by
    have hslice : Continuous (fun s => slice i z s) := by
      have h1 : (fun s => slice i z s) =
          fun s => slice i z 0 + s • EuclideanSpace.basisFun (Fin 3) ℝ i :=
        funext (slice_eq i z)
      rw [h1]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact ψ.continuous.comp hslice
  refine (hf.norm.mul_const ‖ψ.toBoundedContinuousFunction‖).mono'
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with s
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (ψ.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _)

private lemma ibp_1d {t : ℝ} (ht : 0 < t) (y : Space) (φ : 𝓢(Space, ℝ))
    (i : Fin 3) (z : Fin 2 → ℝ) :
    ∫ s : ℝ, k1 t s (y i) *
      ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} φ) (slice i z s) =
    ∫ s : ℝ, k1_da2 t s (y i) * φ (slice i z s) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let ψ : 𝓢(Space, ℝ) := ∂_{b i} φ
  have h1 : ∫ s : ℝ, k1 t s (y i) * ∂_{b i} ψ (slice i z s) =
      -∫ s : ℝ, k1_da t s (y i) * ψ (slice i z s) := by
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun s _ => hasDerivAt_k1_a ht s (y i))
      (fun s _ => hasDerivAt_schwartz_slice ψ i z s)
      (integrable_mul_schwartz_slice (integrable_k1 ht (y i)) (∂_{b i} ψ) i z)
      (integrable_mul_schwartz_slice (integrable_k1_da ht (y i)) ψ i z)
      (integrable_mul_schwartz_slice (integrable_k1 ht (y i)) ψ i z)
  have h2 : ∫ s : ℝ, k1_da t s (y i) * ψ (slice i z s) =
      -∫ s : ℝ, k1_da2 t s (y i) * φ (slice i z s) := by
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun s _ => hasDerivAt_k1_da ht s (y i))
      (fun s _ => hasDerivAt_schwartz_slice φ i z s)
      (integrable_mul_schwartz_slice (integrable_k1_da ht (y i)) ψ i z)
      (integrable_mul_schwartz_slice (integrable_k1_da2 ht (y i)) φ i z)
      (integrable_mul_schwartz_slice (integrable_k1_da ht (y i)) φ i z)
  rw [h1, h2, neg_neg]

private lemma integrable_coord_factor {t : ℝ} (ht : 0 < t) (y : Space) (φ : 𝓢(Space, ℝ))
    (i : Fin 3) :
    Integrable (fun x : Space =>
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      mehlerKernel t x y * φ x) := by
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  set P := (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2)
  set M := P * (Real.cosh (2 * t) / Real.sinh (2 * t) +
    (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2)
  have hdom : Integrable (fun x : Space => M * (‖φ x‖ + ‖x‖ ^ 2 * ‖φ x‖)) :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume 2)).const_mul M
  have hcont : Continuous (fun x : Space =>
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      mehlerKernel t x y * φ x) := by
    have hmk : Continuous (fun x : Space => mehlerKernel t x y) := by
      unfold mehlerKernel
      refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg (Continuous.div_const ?_ _)))
      exact (((continuous_norm.pow 2).add continuous_const).mul continuous_const).sub
        (continuous_const.mul (continuous_id.inner continuous_const))
    have hfac : Continuous (fun x : Space =>
        -Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) := by
      have hcoord : Continuous (fun x : Space => x i) := PiLp.continuous_apply 2 _ i
      fun_prop
    exact (hfac.mul hmk).mul φ.continuous
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (mehlerKernel_pos ht x y).le]
  have hxi : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hfac : ‖-Real.cosh (2 * t) / Real.sinh (2 * t) +
      ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2‖ ≤
      (Real.cosh (2 * t) / Real.sinh (2 * t) +
        (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [Real.norm_eq_abs]
    have hsq : (x i * Real.cosh (2 * t) - y i) ^ 2 ≤
        (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg (x i * Real.cosh (2 * t) + y i), sq_nonneg (y i),
        sq_nonneg (Real.cosh (2 * t))]
    have h2 : ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2 ≤
        (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + ‖x‖ ^ 2) := by
      rw [div_pow]
      have : (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + ‖x‖ ^ 2) =
          ((2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) * (1 + ‖x‖ ^ 2)) / Real.sinh (2 * t) ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
    calc |-Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2|
        ≤ |-Real.cosh (2 * t) / Real.sinh (2 * t)| +
          |((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2| := abs_add_le _ _
      _ = Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2 := by
          rw [neg_div, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (sq_nonneg _)]
      _ ≤ Real.cosh (2 * t) / Real.sinh (2 * t) * (1 + ‖x‖ ^ 2) +
          (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2 * (1 + ‖x‖ ^ 2) := by
          nlinarith [sq_nonneg ‖x‖, div_pos hC hS]
      _ = _ := by ring
  have hmk := mehlerKernel_le_prefactor ht x y
  have hmk_nn : 0 ≤ mehlerKernel t x y := (mehlerKernel_pos ht x y).le
  calc ‖-Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2‖ *
        mehlerKernel t x y * ‖φ x‖
      ≤ ((Real.cosh (2 * t) / Real.sinh (2 * t) +
          (2 * Real.cosh (2 * t) ^ 2 + 2 * (y i) ^ 2) / Real.sinh (2 * t) ^ 2) * (1 + ‖x‖ ^ 2)) *
        P * ‖φ x‖ := by
        gcongr
    _ = M * (‖φ x‖ + ‖x‖ ^ 2 * ‖φ x‖) := by dsimp [M]; ring

private lemma ibp_3d_coord {t : ℝ} (ht : 0 < t) (y : Space) (φ : 𝓢(Space, ℝ)) (i : Fin 3) :
    ∫ x : Space, mehlerKernel t x y *
      ∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} φ) x =
    ∫ x : Space,
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      mehlerKernel t x y * φ x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Space :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have mp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 3)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have he_apply : ∀ p : ℝ × (Fin 2 → ℝ), e p = slice i p.2 p.1 := fun _ => rfl
  have hmk_slice : ∀ (z : Fin 2 → ℝ) (s : ℝ),
      mehlerKernel t (slice i z s) y =
        k1 t s (y i) * ∏ j : Fin 2, k1 t (z j) (y (i.succAbove j)) := by
    intro z s
    rw [mehlerKernel_eq_prod ht, Fin.prod_univ_succAbove _ i]
    simp [slice]
  have hInt1 : Integrable (fun x : Space => mehlerKernel t x y * ∂_{b i} (∂_{b i} φ) x) := by
    let ψ := ∂_{b i} (∂_{b i} φ)
    refine ((integrable_mehlerKernel_x ht y).norm.mul_const ‖ψ.toBoundedContinuousFunction‖).mono'
      ((integrable_mehlerKernel_x ht y).aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ψ.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _)
  have hInt2 := integrable_coord_factor ht y φ i
  have hInt1p := (mp.integrable_comp_emb e.measurableEmbedding).mpr hInt1
  have hInt2p := (mp.integrable_comp_emb e.measurableEmbedding).mpr hInt2
  rw [← mp.integral_comp e.measurableEmbedding, ← mp.integral_comp e.measurableEmbedding]
  rw [integral_prod_symm (fun p => mehlerKernel t (e p) y * ∂_{b i} (∂_{b i} φ) (e p)) hInt1p,
    integral_prod_symm (fun p =>
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        (((e p) i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      mehlerKernel t (e p) y * φ (e p)) hInt2p]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [he_apply, hmk_slice]
  have hL : (∫ s : ℝ,
      k1 t s (y i) * (∏ j : Fin 2, k1 t (z j) (y (i.succAbove j))) * ∂_{b i} (∂_{b i} φ) (slice i z s)) =
      (∏ j : Fin 2, k1 t (z j) (y (i.succAbove j))) *
        ∫ s : ℝ, k1 t s (y i) * ∂_{b i} (∂_{b i} φ) (slice i z s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => by ring)
  have hR : (∫ s : ℝ,
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((slice i z s i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      (k1 t s (y i) * ∏ j : Fin 2, k1 t (z j) (y (i.succAbove j))) * φ (slice i z s)) =
      (∏ j : Fin 2, k1 t (z j) (y (i.succAbove j))) *
        ∫ s : ℝ, k1_da2 t s (y i) * φ (slice i z s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have hsi : slice i z s i = s := by simp [slice]
    rw [hsi]
    unfold k1_da2
    ring
  rw [hL, hR, ibp_1d ht y φ i z]

private lemma integral_mehlerKernel_op {t : ℝ} (ht : 0 < t) (y : Space) (φ : 𝓢(Space, ℝ)) :
    ∫ x : Space, mehlerKernel t x y * (Δ φ x - ‖x‖ ^ 2 * φ x) =
      ∫ x : Space, mehlerKernel_dt t x y * φ x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hlap : ∀ x : Space, Δ φ x = ∑ i : Fin 3, ∂_{b i} (∂_{b i} φ) x := by
    intro x
    have := SchwartzMap.laplacian_eq_sum b φ
    exact congrArg (fun f : 𝓢(Space, ℝ) => f x) this
  have hInt_term : ∀ i : Fin 3,
      Integrable (fun x : Space => mehlerKernel t x y * ∂_{b i} (∂_{b i} φ) x) := by
    intro i
    let ψ := ∂_{b i} (∂_{b i} φ)
    refine ((integrable_mehlerKernel_x ht y).norm.mul_const ‖ψ.toBoundedContinuousFunction‖).mono'
      ((integrable_mehlerKernel_x ht y).aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ψ.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _)
  have hInt_pot : Integrable (fun x : Space => mehlerKernel t x y * (‖x‖ ^ 2 * φ x)) := by
    set P := (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2)
    refine ((φ.integrable_pow_mul volume 2).const_mul P).mono'
      ((integrable_mehlerKernel_x ht y).aestronglyMeasurable.mul
        ((continuous_norm.pow 2).mul φ.continuous).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (mehlerKernel_pos ht x y).le,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mehlerKernel_le_prefactor ht x y) (by positivity)
  have h1 : (∫ x : Space, mehlerKernel t x y * (Δ φ x - ‖x‖ ^ 2 * φ x)) =
      (∑ i : Fin 3, ∫ x : Space, mehlerKernel t x y * ∂_{b i} (∂_{b i} φ) x) -
        ∫ x : Space, mehlerKernel t x y * (‖x‖ ^ 2 * φ x) := by
    have hsub : (fun x : Space => mehlerKernel t x y * (Δ φ x - ‖x‖ ^ 2 * φ x)) =
        fun x : Space =>
          (∑ i : Fin 3, mehlerKernel t x y * ∂_{b i} (∂_{b i} φ) x) -
            mehlerKernel t x y * (‖x‖ ^ 2 * φ x) := by
      ext x
      rw [hlap x, mul_sub, Finset.mul_sum]
    rw [hsub, integral_sub (integrable_finsetSum _ fun i _ => hInt_term i) hInt_pot,
      integral_finsetSum _ fun i _ => hInt_term i]
  rw [h1]
  dsimp only [b]
  simp_rw [ibp_3d_coord ht y φ]
  rw [← integral_finsetSum _ fun i _ => integrable_coord_factor ht y φ i,
    ← integral_sub (integrable_finsetSum _ fun i _ => integrable_coord_factor ht y φ i) hInt_pot]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold mehlerKernel_dt
  have hS : Real.sinh (2 * t) ≠ 0 := (sinh_two_pos ht).ne'
  have hsum_eq :
      (∑ i : Fin 3,
        (-Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2)) - ‖x‖ ^ 2 =
      -3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
        (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq x, EuclideanSpace.real_norm_sq_eq y, inner_eq_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    have hsq : ∀ i : Fin 3, ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2 - (x i) ^ 2 =
        ((x i) ^ 2 + (y i) ^ 2 - 2 * (x i * y i) * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2 := by
      intro i
      field_simp
      nlinarith [Real.cosh_sq (2 * t)]
    have hsum2 : (∑ i : Fin 3, ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) -
        ∑ i : Fin 3, (x i) ^ 2 =
        (∑ i : Fin 3, (x i) ^ 2 + ∑ i : Fin 3, (y i) ^ 2 -
          2 * (∑ i : Fin 3, x i * y i) * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsq]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    have h3 : 3 * (-Real.cosh (2 * t) / Real.sinh (2 * t)) =
        -3 * Real.cosh (2 * t) / Real.sinh (2 * t) := by ring
    linarith
  have hL : (∑ i : Fin 3,
      (-Real.cosh (2 * t) / Real.sinh (2 * t) +
        ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2) *
      mehlerKernel t x y * φ x) - mehlerKernel t x y * (‖x‖ ^ 2 * φ x) =
      ((∑ i : Fin 3,
        (-Real.cosh (2 * t) / Real.sinh (2 * t) +
          ((x i * Real.cosh (2 * t) - y i) / Real.sinh (2 * t)) ^ 2)) - ‖x‖ ^ 2) *
      mehlerKernel t x y * φ x := by
    simp only [← Finset.sum_mul]
    ring
  dsimp only
  rw [hL, hsum_eq]

private lemma hasDerivAt_u {t₀ : ℝ} (ht₀ : 0 < t₀) (y : Space) (φ : 𝓢(Space, ℝ)) :
    HasDerivAt (fun t => ∫ x : Space, mehlerKernel t x y * φ x)
      (∫ x : Space, mehlerKernel_dt t₀ x y * φ x) t₀ := by
  set a := t₀ / 2
  set b := 2 * t₀
  have ha : 0 < a := by positivity
  have hs : Ioo a b ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (show a < t₀ by dsimp [a]; linarith) (show t₀ < b by dsimp [b]; linarith)
  have hSa : 0 < Real.sinh (2 * a) := sinh_two_pos ha
  set P := (2 * Real.pi * Real.sinh (2 * a)) ^ (-(3 : ℝ) / 2)
  set C1 := 3 * Real.cosh (2 * b) / Real.sinh (2 * a) +
    (1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) / Real.sinh (2 * a) ^ 2
  set M := P * C1
  let bound : Space → ℝ := fun x => M * (‖φ x‖ + ‖x‖ ^ 2 * ‖φ x‖)
  have hbound_int : Integrable bound :=
    (φ.integrable.norm.add (φ.integrable_pow_mul volume 2)).const_mul M
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x : Space => mehlerKernel t x y * φ x) volume :=
    Eventually.of_forall fun t =>
      ((measurable_mehlerKernel y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable
  have hF_int : Integrable (fun x : Space => mehlerKernel t₀ x y * φ x) := by
    refine ((integrable_mehlerKernel_x ht₀ y).norm.mul_const ‖φ.toBoundedContinuousFunction‖).mono'
      ((integrable_mehlerKernel_x ht₀ y).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm x) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (fun x : Space => mehlerKernel_dt t₀ x y * φ x) volume := by
    have hmk : Continuous (fun x : Space => mehlerKernel t₀ x y) := by
      unfold mehlerKernel
      refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg (Continuous.div_const ?_ _)))
      exact (((continuous_norm.pow 2).add continuous_const).mul continuous_const).sub
        (continuous_const.mul (continuous_id.inner continuous_const))
    have hfac : Continuous (fun x : Space =>
        -3 * Real.cosh (2 * t₀) / Real.sinh (2 * t₀) +
          (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t₀)) / Real.sinh (2 * t₀) ^ 2) := by
      refine continuous_const.add (Continuous.div_const ?_ _)
      exact ((continuous_norm.pow 2).add continuous_const).sub
        ((continuous_const.mul (continuous_id.inner continuous_const)).mul continuous_const)
    exact ((hfac.mul hmk).mul φ.continuous).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, ∀ t ∈ Ioo a b, ‖mehlerKernel_dt t x y * φ x‖ ≤ bound x := by
    refine Eventually.of_forall fun x t ht => ?_
    have ht0 : 0 < t := lt_trans ha ht.1
    have hSt_ge : Real.sinh (2 * a) ≤ Real.sinh (2 * t) :=
      Real.sinh_le_sinh.mpr (by linarith [ht.1])
    have hCt_le : Real.cosh (2 * t) ≤ Real.cosh (2 * b) := by
      rw [Real.cosh_le_cosh, abs_of_pos (by linarith), abs_of_pos (by linarith [ht.2])]
      linarith [ht.2]
    have hSt_pos : 0 < Real.sinh (2 * t) := sinh_two_pos ht0
    have hCt_pos : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
    have hmk_le : mehlerKernel t x y ≤ P := by
      calc mehlerKernel t x y
          ≤ (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) := mehlerKernel_le_prefactor ht0 x y
        _ ≤ P := Real.rpow_le_rpow_of_nonpos (two_pi_sinh_pos ha)
            (mul_le_mul_of_nonneg_left hSt_ge (by positivity)) (by norm_num)
    have hinner : 2 * |⟪x, y⟫| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      have hcs : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have hnum : |‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)| ≤
        (1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      calc |‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)|
          ≤ |‖x‖ ^ 2 + ‖y‖ ^ 2| + |2 * ⟪x, y⟫ * Real.cosh (2 * t)| := abs_sub _ _
        _ = (‖x‖ ^ 2 + ‖y‖ ^ 2) + 2 * |⟪x, y⟫| * Real.cosh (2 * t) := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_pos two_pos,
              abs_of_pos hCt_pos]
        _ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) + (‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * b) := by
            have : 2 * |⟪x, y⟫| * Real.cosh (2 * t) ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * Real.cosh (2 * b) :=
              mul_le_mul hinner hCt_le hCt_pos.le (by positivity)
            linarith
        _ = (1 + Real.cosh (2 * b)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ ≤ (1 + Real.cosh (2 * b)) * ((1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) := by
            have h1 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
              nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by ring
    have hfac : |-3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
        (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2| ≤
        C1 * (1 + ‖x‖ ^ 2) := by
      have hterm1 : 3 * Real.cosh (2 * t) / Real.sinh (2 * t) ≤
          3 * Real.cosh (2 * b) / Real.sinh (2 * a) := by
        exact div_le_div₀ (by positivity) (by linarith) hSa hSt_ge
      have hterm2 : |‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)| / Real.sinh (2 * t) ^ 2 ≤
          (1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) / Real.sinh (2 * a) ^ 2 * (1 + ‖x‖ ^ 2) := by
        have hS2 : Real.sinh (2 * a) ^ 2 ≤ Real.sinh (2 * t) ^ 2 :=
          pow_le_pow_left₀ hSa.le hSt_ge 2
        calc |‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)| / Real.sinh (2 * t) ^ 2
            ≤ ((1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) / Real.sinh (2 * a) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hS2
          _ = _ := by ring
      calc |-3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
            (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2|
          ≤ |-3 * Real.cosh (2 * t) / Real.sinh (2 * t)| +
            |(‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2| :=
            abs_add_le _ _
        _ = 3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
            |‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)| / Real.sinh (2 * t) ^ 2 := by
            rw [show -3 * Real.cosh (2 * t) / Real.sinh (2 * t) = -(3 * Real.cosh (2 * t) / Real.sinh (2 * t)) by ring,
              abs_neg, abs_of_pos (by positivity), abs_div, abs_of_pos (pow_pos hSt_pos 2)]
        _ ≤ 3 * Real.cosh (2 * b) / Real.sinh (2 * a) * (1 + ‖x‖ ^ 2) +
            (1 + Real.cosh (2 * b)) * (1 + ‖y‖ ^ 2) / Real.sinh (2 * a) ^ 2 * (1 + ‖x‖ ^ 2) := by
            have h1 : 3 * Real.cosh (2 * b) / Real.sinh (2 * a) ≤
                3 * Real.cosh (2 * b) / Real.sinh (2 * a) * (1 + ‖x‖ ^ 2) := by
              nlinarith [sq_nonneg ‖x‖, div_pos (mul_pos three_pos (Real.cosh_pos (2 * b))) hSa]
            linarith
        _ = C1 * (1 + ‖x‖ ^ 2) := by dsimp [C1]; ring
    unfold mehlerKernel_dt
    have hmk_nn : 0 ≤ mehlerKernel t x y := (mehlerKernel_pos ht0 x y).le
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hmk_nn, Real.norm_eq_abs]
    calc |-3 * Real.cosh (2 * t) / Real.sinh (2 * t) +
            (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ * Real.cosh (2 * t)) / Real.sinh (2 * t) ^ 2| *
          mehlerKernel t x y * ‖φ x‖
        ≤ (C1 * (1 + ‖x‖ ^ 2)) * P * ‖φ x‖ := by gcongr
      _ = bound x := by dsimp [bound, M]; ring
  have h_diff : ∀ᵐ x ∂volume, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => mehlerKernel s x y * φ x) (mehlerKernel_dt t x y * φ x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    exact (hasDerivAt_mehlerKernel_t (lt_trans ha ht.1) x y).mul_const (φ x)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2

private lemma integral_std_gaussian_3d :
    ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) = (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
  have mp := PiLp.volume_preserving_toLp (ι := Fin 3)
  rw [← mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun z : Fin 3 → ℝ => Real.exp (-(‖WithLp.toLp 2 z‖ ^ 2 / 2))) =
      fun z : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (z i) ^ 2) := by
    ext z
    rw [EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum]
    congr 1
    simp only [← Finset.mul_sum]
    ring
  rw [heq, integral_fin_nat_prod_volume_eq_prod (fun _ a => Real.exp (-(1 / 2 : ℝ) * a ^ 2))]
  simp_rw [integral_gaussian (1 / 2 : ℝ)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

private lemma integrable_std_gaussian_3d :
    Integrable (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) := by
  have mp := PiLp.volume_preserving_toLp (ι := Fin 3)
  rw [← mp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  have heq : (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) ∘ WithLp.toLp 2 =
      fun z : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (z i) ^ 2) := by
    ext z
    simp only [Function.comp_apply]
    rw [EuclideanSpace.real_norm_sq_eq, ← Real.exp_sum]
    congr 1
    simp only [← Finset.mul_sum]
    ring
  rw [heq]
  exact Integrable.fintype_prod (fun _ : Fin 3 => integrable_exp_neg_mul_sq (by norm_num))

private lemma tendsto_u_atTop (y : Space) (φ : 𝓢(Space, ℝ)) :
    Tendsto (fun t => ∫ x : Space, mehlerKernel t x y * φ x) atTop (𝓝 0) := by
  set M := ‖φ.toBoundedContinuousFunction‖
  have hM : 0 ≤ M := norm_nonneg _
  have htop : Tendsto (fun t : ℝ => (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp ((-3) * t) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp ((-3) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    simpa using (h1.const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const M
  refine squeeze_zero_norm' ?_ htop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  calc ‖∫ x : Space, mehlerKernel t x y * φ x‖
      ≤ ∫ x : Space, ‖mehlerKernel t x y * φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Space, mehlerKernel t x y * M := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          ((integrable_mehlerKernel_x ht y).mul_const M) (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (mehlerKernel_pos ht x y).le]
        exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
          (mehlerKernel_pos ht x y).le
    _ = (∫ x : Space, mehlerKernel t x y) * M := integral_mul_const _ _
    _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.exp ((-3) * t) * M :=
        mul_le_mul_of_nonneg_right (integral_mehlerKernel_x_le ht y) hM

private lemma u_eq_rescaled {t : ℝ} (ht : 0 < t) (y : Space) (φ : 𝓢(Space, ℝ)) :
    (∫ x : Space, mehlerKernel t x y * φ x) =
      (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) *
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
      ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) *
        φ ((1 / Real.cosh (2 * t)) • y + √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z) := by
  have hS : 0 < Real.sinh (2 * t) := sinh_two_pos ht
  have hC : 0 < Real.cosh (2 * t) := Real.cosh_pos (2 * t)
  set r := √(Real.sinh (2 * t) / Real.cosh (2 * t))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hS hC)
  set μy := (1 / Real.cosh (2 * t)) • y
  have h1 : (∫ x : Space, mehlerKernel t x y * φ x) =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) *
      ∫ x : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x - μy‖ ^ 2) * φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mehlerKernel_eq_gaussian ht x y]
    ring
  have hshift : (∫ x : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x - μy‖ ^ 2) * φ x) =
      ∫ x : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x‖ ^ 2) * φ (μy + x) := by
    have := integral_add_left_eq_self (μ := (volume : Measure Space))
      (fun x : Space => Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x - μy‖ ^ 2) * φ x)
      μy
    simpa [add_sub_cancel_left] using this.symm
  have hscale : (∫ x : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x‖ ^ 2) * φ (μy + x)) =
      r ^ 3 * ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) * φ (μy + r • z) := by
    have hcomp := Measure.integral_comp_smul (μ := (volume : Measure Space))
      (fun x : Space => Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x‖ ^ 2) * φ (μy + x))
      r
    rw [finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))] at hcomp
    set I := ∫ x : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖x‖ ^ 2) * φ (μy + x)
    have hcomp2 : I =
        r ^ 3 * ∫ z : Space, Real.exp (-(Real.cosh (2 * t) / (2 * Real.sinh (2 * t))) * ‖r • z‖ ^ 2) * φ (μy + r • z) := by
      have hr3 : r ^ 3 ≠ 0 := (pow_pos hr 3).ne'
      calc I = r ^ 3 * ((r ^ 3)⁻¹ * I) := by field_simp
        _ = r ^ 3 * _ := by rw [← hcomp]
    rw [hcomp2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    congr 2
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, Real.sq_sqrt (div_pos hS hC).le]
    field_simp
  rw [h1, hshift, hscale]
  have hpref : (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) * r ^ 3 =
      (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    have hr3 : r ^ 3 = (Real.sinh (2 * t)) ^ ((3 : ℝ) / 2) * (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2) := by
      rw [show r ^ 3 = r ^ (3 : ℝ) by exact (Real.rpow_natCast r 3).symm]
      dsimp only [r]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hS hC).le,
        Real.div_rpow hS.le hC.le, div_eq_mul_inv, ← Real.rpow_neg hC.le]
      ring_nf
    rw [hr3, Real.mul_rpow (by positivity) hS.le]
    calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.sinh (2 * t) ^ (-(3 : ℝ) / 2) *
          (Real.sinh (2 * t) ^ ((3 : ℝ) / 2) * Real.cosh (2 * t) ^ (-(3 : ℝ) / 2))
        = (Real.sinh (2 * t) ^ (-(3 : ℝ) / 2) * Real.sinh (2 * t) ^ ((3 : ℝ) / 2)) *
          Real.cosh (2 * t) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by ring
      _ = Real.cosh (2 * t) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_add hS]; norm_num
  calc (2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) *
        (r ^ 3 * ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) * φ (μy + r • z))
      = ((2 * Real.pi * Real.sinh (2 * t)) ^ (-(3 : ℝ) / 2) * r ^ 3) *
        Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)) *
        ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) * φ (μy + r • z) := by ring
    _ = _ := by rw [hpref]; ring

private lemma tendsto_u_nhdsGT_zero (y : Space) (φ : 𝓢(Space, ℝ)) :
    Tendsto (fun t => ∫ x : Space, mehlerKernel t x y * φ x) (𝓝[>] 0) (𝓝 (φ y)) := by
  have hcont_cosh : Tendsto (fun t : ℝ => Real.cosh (2 * t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.cosh (2 * t)) :=
      Real.continuous_cosh.comp (continuous_const.mul continuous_id)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hcont_sinh : Tendsto (fun t : ℝ => Real.sinh (2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Real.sinh (2 * t)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht_r : Tendsto (fun t : ℝ => √(Real.sinh (2 * t) / Real.cosh (2 * t))) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ => Real.sinh (2 * t) / Real.cosh (2 * t)) (𝓝[>] 0) (𝓝 (0 / 1)) :=
      hcont_sinh.div hcont_cosh one_ne_zero
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
  have ht_int : Tendsto
      (fun t : ℝ => ∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) *
        φ ((1 / Real.cosh (2 * t)) • y + √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z))
      (𝓝[>] 0)
      (𝓝 (∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) * φ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2)) * ‖φ.toBoundedContinuousFunction‖)
      ?_ ?_ (integrable_std_gaussian_3d.mul_const _) ?_
    · refine Eventually.of_forall fun t => ?_
      have hcont : Continuous (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2)) *
          φ ((1 / Real.cosh (2 * t)) • y + √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z)) := by
        have h1 : Continuous (fun z : Space => Real.exp (-(‖z‖ ^ 2 / 2))) :=
          Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 2 |>.neg)
        have h2 : Continuous (fun z : Space =>
            (1 / Real.cosh (2 * t)) • y + √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z) :=
          continuous_const.add (continuous_const_smul _)
        exact h1.mul (φ.continuous.comp h2)
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (φ.toBoundedContinuousFunction.norm_coe_le_norm _)
        (Real.exp_pos _).le
    · refine Eventually.of_forall fun z => ?_
      have harg : Tendsto
          (fun t : ℝ => (1 / Real.cosh (2 * t)) • y + √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z)
          (𝓝[>] 0) (𝓝 y) := by
        have h1 : Tendsto (fun t : ℝ => (1 / Real.cosh (2 * t)) • y) (𝓝[>] 0) (𝓝 ((1 / 1 : ℝ) • y)) :=
          (tendsto_const_nhds.div hcont_cosh one_ne_zero).smul_const y
        have h2 : Tendsto (fun t : ℝ => √(Real.sinh (2 * t) / Real.cosh (2 * t)) • z)
            (𝓝[>] 0) (𝓝 ((0 : ℝ) • z)) := ht_r.smul_const z
        simpa using h1.add h2
      exact (φ.continuous.continuousAt.tendsto.comp harg).const_mul _
  have ht_pref1 : Tendsto (fun t : ℝ => (Real.cosh (2 * t)) ^ (-(3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hcont_cosh.rpow_const (p := -(3 : ℝ) / 2) (Or.inl one_ne_zero)
  have ht_pref2 : Tendsto
      (fun t : ℝ => Real.exp (-(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
    have harg : Tendsto
        (fun t : ℝ => -(Real.sinh (2 * t) / (2 * Real.cosh (2 * t)) * ‖y‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ => Real.sinh (2 * t) / (2 * Real.cosh (2 * t)))
          (𝓝[>] 0) (𝓝 (0 / (2 * 1))) :=
        hcont_sinh.div (hcont_cosh.const_mul 2) (by norm_num)
      simpa using (hdiv.mul_const (‖y‖ ^ 2)).neg
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp harg
  have hprod := ((ht_pref1.mul ht_pref2).mul_const ((2 * Real.pi) ^ (-(3 : ℝ) / 2))).mul ht_int
  have hlim : 1 * 1 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
      (∫ z : Space, Real.exp (-(‖z‖ ^ 2 / 2)) * φ y) = φ y := by
    rw [integral_mul_const, integral_std_gaussian_3d]
    have hpi : 0 < 2 * Real.pi := by positivity
    calc 1 * 1 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ((2 * Real.pi) ^ ((3 : ℝ) / 2) * φ y)
        = ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 * Real.pi) ^ ((3 : ℝ) / 2)) * φ y := by ring
      _ = φ y := by rw [← Real.rpow_add hpi]; norm_num
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (u_eq_rescaled ht y φ).symm

private lemma main_eq (y : Space) (φ : 𝓢(Space, ℝ)) :
    Integrable (fun x : Space => greenKernel x y * (Δ φ x - ‖x‖ ^ 2 * φ x)) ∧
    ∫ x : Space, greenKernel x y * (Δ φ x - ‖x‖ ^ 2 * φ x) = φ y := by
  let ψ : 𝓢(Space, ℝ) :=
    (LineDeriv.laplacianCLM ℝ Space 𝓢(Space, ℝ) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ)) φ -
      SchwartzMap.smulLeftCLM ℝ (fun x : Space => ‖x‖ ^ 2) φ
  have hψ_eq : ∀ x : Space, ψ x = Δ φ x - ‖x‖ ^ 2 * φ x := by
    intro x
    simp [ψ, SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_norm_sq Space)]
  have hcont : Continuous (fun x : Space => Δ φ x - ‖x‖ ^ 2 * φ x) := by
    simpa only [← hψ_eq] using ψ.continuous
  have hbdd : ∀ x : Space, ‖Δ φ x - ‖x‖ ^ 2 * φ x‖ ≤ ‖ψ.toBoundedContinuousFunction‖ := by
    intro x
    rw [← hψ_eq x]
    exact ψ.toBoundedContinuousFunction.norm_coe_le_norm x
  refine ⟨integrable_greenKernel_mul_bounded y hcont hbdd, ?_⟩
  rw [integral_greenKernel_fubini y hcont hbdd]
  let u : ℝ → ℝ := fun t => if 0 < t then ∫ x : Space, mehlerKernel t x y * φ x else φ y
  let u' : ℝ → ℝ := fun t => ∫ x : Space, mehlerKernel t x y * (Δ φ x - ‖x‖ ^ 2 * φ x)
  have hu_cont : ContinuousWithinAt u (Ici 0) 0 := by
    rw [ContinuousWithinAt, show u 0 = φ y by simp [u]]
    have h1 : Tendsto u (𝓝[>] 0) (𝓝 (φ y)) := by
      refine (tendsto_u_nhdsGT_zero y φ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [u, ht.out]
    have h2 : Tendsto u (𝓝[≤] 0) (𝓝 (φ y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [u, not_lt.mpr ht.out]
    have hnhds : 𝓝[Ici (0 : ℝ)] 0 ≤ 𝓝[>] 0 ⊔ 𝓝[≤] 0 := by
      rw [← nhdsWithin_union]
      exact nhdsWithin_mono 0 (fun t _ => lt_or_ge 0 t)
    exact (Tendsto.sup h1 h2).mono_left hnhds
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := by
    intro t ht
    have h1 := hasDerivAt_u ht y φ
    rw [← integral_mehlerKernel_op ht y φ] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [u, hs.out]
  have hu'_int : IntegrableOn u' (Ioi 0) := by
    have hprod : Integrable (fun p : ℝ × Space => mehlerKernel p.1 p.2 y * (Δ φ p.2 - ‖p.2‖ ^ 2 * φ p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      refine ((integrable_mehlerKernel_prod y).norm.mul_const ‖ψ.toBoundedContinuousFunction‖).mono'
        ((measurable_mehlerKernel y).aestronglyMeasurable.mul
          (hcont.comp continuous_snd).aestronglyMeasurable) ?_
      filter_upwards with p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbdd p.2) (norm_nonneg _)
    exact hprod.integral_prod_left
  have hu_top : Tendsto u atTop (𝓝 0) := by
    refine (tendsto_u_atTop y φ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [u, ht]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hu_cont hu_deriv hu'_int hu_top
  simp only [u, lt_irrefl, ↓reduceIte, zero_sub] at hftc
  rw [hftc, neg_neg]

end
end OMA.P_mo_239319_c3

theorem OMA.solution : type_of% @OMA.S_mo_239319_c3.main :=
  ⟨fun _ _ hxy => OMA.P_mo_239319_c3.integrableOn_mehlerKernel hxy,
   fun y => OMA.P_mo_239319_c3.integrable_greenKernel y,
   fun y φ => OMA.P_mo_239319_c3.main_eq y φ⟩
