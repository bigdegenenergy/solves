import OMAStatements.S_mo_376132_c3

/-!
Proof of `OMA.S_mo_376132_c3.main` (a sharp `C^{1,1} ∩ H₀¹` counterexample to
https://mathoverflow.net/questions/376132 in dimension one).

Construction:
1. Define the smooth even function `v : ℝ → ℝ` solving `-v'' = v^3` globally on `ℝ`
   by inverting the smooth diffeomorphism
   `τ(θ) = ∫ α in 0..θ, √2 / √(1 + cos(α)^2)` and setting `v(t) = cos(τ⁻¹(t))`.
2. Pick `θ₁ = π / 4`, `t₁ = τ(θ₁) > 0`, where `v(t₁) > 0` and `v'(t₁) < 0`.
   Let `R = t₁ + v(t₁) / (-v'(t₁)) > t₁`, `a = t₁ / R ∈ (0, 1)`, and
   `m = R^2 * (-v'(t₁)) > 0`.
3. Define `u(x) = R * v(R * x)` for `|x| ≤ a` and `u(x) = m * (1 - |x|)` for `|x| > a`.
   Then `u ∈ C^{1,1}(ℝ) ∩ H₀¹(-1, 1)` is strictly positive on `(-1, 1)`, smooth on
   `D = (-a, a)` and on `(-1, 1) \ [-a, a]`, satisfies `-u'' = (u₊)^3` in `D` and
   `-u'' = 0 = (u₋)^3` in `(-1, 1) \ [-a, a]` under both conventions for `u₋`,
   satisfies the global weak PDE on `(-1, 1)`, and has `D ≠ Ω₊ = (-1, 1)`.
-/

namespace OMA.P_mo_376132_c3

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable def h (α : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt (1 + (Real.cos α) ^ 2)

noncomputable def g (θ : ℝ) : ℝ :=
  Real.sqrt ((1 + (Real.cos θ) ^ 2) / 2)

lemma one_le_one_add_cos_sq (α : ℝ) : 1 ≤ 1 + (Real.cos α) ^ 2 := by
  linarith [sq_nonneg (Real.cos α)]

lemma one_add_cos_sq_pos (α : ℝ) : 0 < 1 + (Real.cos α) ^ 2 := by
  linarith [sq_nonneg (Real.cos α)]

lemma one_add_cos_sq_le_two (α : ℝ) : 1 + (Real.cos α) ^ 2 ≤ 2 := by
  have h1 : (Real.cos α) ^ 2 ≤ 1 := Real.cos_sq_le_one α
  linarith

lemma one_le_h (α : ℝ) : 1 ≤ h α := by
  unfold h
  rw [one_le_div (Real.sqrt_pos.mpr (one_add_cos_sq_pos α))]
  exact Real.sqrt_le_sqrt (one_add_cos_sq_le_two α)

lemma h_pos (α : ℝ) : 0 < h α := lt_of_lt_of_le zero_lt_one (one_le_h α)

lemma h_neg (α : ℝ) : h (-α) = h α := by
  simp [h, Real.cos_neg]

lemma g_pos (θ : ℝ) : 0 < g θ := by
  unfold g
  exact Real.sqrt_pos.mpr (by linarith [sq_nonneg (Real.cos θ)])

lemma g_le_one (θ : ℝ) : g θ ≤ 1 := by
  unfold g
  have h1 : (1 + (Real.cos θ) ^ 2) / 2 ≤ 1 := by linarith [Real.cos_sq_le_one θ]
  calc Real.sqrt ((1 + (Real.cos θ) ^ 2) / 2)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
    _ = 1 := Real.sqrt_one

lemma g_sq (θ : ℝ) : (g θ) ^ 2 = (1 + (Real.cos θ) ^ 2) / 2 := by
  unfold g
  exact Real.sq_sqrt (by linarith [sq_nonneg (Real.cos θ)])

lemma inv_h_eq_g (θ : ℝ) : 1 / h θ = g θ := by
  unfold h g
  rw [Real.sqrt_div (by linarith [sq_nonneg (Real.cos θ)]), one_div_div]

lemma contDiff_h : ContDiff ℝ ∞ h := by
  unfold h
  have h1 : ContDiff ℝ ∞ (fun α : ℝ => 1 + (Real.cos α) ^ 2) :=
    contDiff_const.add (Real.contDiff_cos.pow 2)
  have h2 : ContDiff ℝ ∞ (fun α : ℝ => Real.sqrt (1 + (Real.cos α) ^ 2)) :=
    h1.sqrt (fun α => ne_of_gt (one_add_cos_sq_pos α))
  exact contDiff_const.div h2 (fun α => ne_of_gt (Real.sqrt_pos.mpr (one_add_cos_sq_pos α)))

lemma contDiff_g : ContDiff ℝ ∞ g := by
  unfold g
  have h1 : ContDiff ℝ ∞ (fun θ : ℝ => (1 + (Real.cos θ) ^ 2) / 2) :=
    (contDiff_const.add (Real.contDiff_cos.pow 2)).div_const 2
  exact h1.sqrt (fun θ => by linarith [sq_nonneg (Real.cos θ)])

noncomputable def τ (θ : ℝ) : ℝ := ∫ α in (0 : ℝ)..θ, h α

lemma hasStrictDerivAt_τ (θ : ℝ) : HasStrictDerivAt τ (h θ) θ :=
  intervalIntegral.integral_hasStrictDerivAt_right
    (contDiff_h.continuous.intervalIntegrable 0 θ)
    (contDiff_h.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_h.continuous.continuousAt

lemma hasDerivAt_τ (θ : ℝ) : HasDerivAt τ (h θ) θ :=
  (hasStrictDerivAt_τ θ).hasDerivAt

lemma deriv_τ : deriv τ = h :=
  funext fun θ => (hasDerivAt_τ θ).deriv

lemma continuous_τ : Continuous τ :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_τ θ).continuousAt

lemma τ_zero : τ 0 = 0 := intervalIntegral.integral_same

lemma τ_neg (θ : ℝ) : τ (-θ) = -τ θ := by
  unfold τ
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := θ) h
  simp only [h_neg, neg_zero] at h1
  rw [intervalIntegral.integral_symm 0 (-θ)] at h1
  linarith

lemma strictMono_τ : StrictMono τ :=
  strictMono_of_deriv_pos fun θ => by rw [deriv_τ]; exact h_pos θ

lemma le_τ_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : θ ≤ τ θ := by
  unfold τ
  have h1 := intervalIntegral.integral_mono_on hθ
    (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    (contDiff_h.continuous.intervalIntegrable (μ := volume) 0 θ)
    (fun α _ => one_le_h α)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  exact h1

lemma τ_le_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : τ θ ≤ θ := by
  have h1 : -θ ≤ τ (-θ) := le_τ_of_nonneg (neg_nonneg.mpr hθ)
  rw [τ_neg] at h1
  linarith

lemma surjective_τ : Function.Surjective τ := by
  intro y
  let M : ℝ := |y| + 1
  have hM : 0 ≤ M := by positivity
  have hle : -M ≤ M := by linarith
  have hlow : τ (-M) ≤ y := by
    have h1 := τ_le_of_nonpos (by linarith : -M ≤ 0)
    have h2 : -|y| ≤ y := neg_abs_le y
    linarith
  have hhigh : y ≤ τ M := by
    have h1 := le_τ_of_nonneg hM
    have h2 : y ≤ |y| := le_abs_self y
    linarith
  have hmem : y ∈ Icc (τ (-M)) (τ M) := ⟨hlow, hhigh⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle continuous_τ.continuousOn hmem
  exact ⟨x, hx⟩

noncomputable def τOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective τ strictMono_τ surjective_τ

noncomputable def θInv (t : ℝ) : ℝ := τOrderIso.symm t

lemma τ_θInv (t : ℝ) : τ (θInv t) = t := τOrderIso.apply_symm_apply t

lemma θInv_τ (θ : ℝ) : θInv (τ θ) = θ := τOrderIso.symm_apply_apply θ

lemma θInv_zero : θInv 0 = 0 := by
  simpa [τ_zero] using θInv_τ 0

lemma θInv_neg (t : ℝ) : θInv (-t) = -θInv t := by
  apply strictMono_τ.injective
  rw [τ_θInv, τ_neg, τ_θInv]

lemma strictMono_θInv : StrictMono θInv := τOrderIso.symm.strictMono

lemma continuous_θInv : Continuous θInv := τOrderIso.toHomeomorph.symm.continuous

lemma hasDerivAt_θInv (t : ℝ) : HasDerivAt θInv (g (θInv t)) t := by
  have h1 : HasDerivAt θInv (h (θInv t))⁻¹ t :=
    HasDerivAt.of_local_left_inverse continuous_θInv.continuousAt
      (hasDerivAt_τ (θInv t)) (ne_of_gt (h_pos _)) (Eventually.of_forall τ_θInv)
  rwa [← one_div, inv_h_eq_g] at h1

lemma deriv_θInv : deriv θInv = fun t => g (θInv t) :=
  funext fun t => (hasDerivAt_θInv t).deriv

lemma contDiff_θInv_nat : ∀ n : ℕ, ContDiff ℝ n θInv
  | 0 => contDiff_zero.mpr continuous_θInv
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_θInv t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [deriv_θInv]
    exact (contDiff_g.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_θInv_nat n)

lemma contDiff_θInv : ContDiff ℝ ∞ θInv :=
  contDiff_infty.mpr contDiff_θInv_nat

noncomputable def v (t : ℝ) : ℝ := Real.cos (θInv t)

lemma contDiff_v : ContDiff ℝ ∞ v :=
  Real.contDiff_cos.comp contDiff_θInv

lemma v_neg (t : ℝ) : v (-t) = v t := by
  simp [v, θInv_neg, Real.cos_neg]

lemma abs_v_le_one (t : ℝ) : |v t| ≤ 1 := Real.abs_cos_le_one _

lemma hasDerivAt_v (t : ℝ) : HasDerivAt v (-Real.sin (θInv t) * g (θInv t)) t :=
  (Real.hasDerivAt_cos (θInv t)).comp t (hasDerivAt_θInv t)

lemma deriv_v_eq (t : ℝ) : deriv v t = -Real.sin (θInv t) * g (θInv t) :=
  (hasDerivAt_v t).deriv

lemma abs_deriv_v_le_one (t : ℝ) : |deriv v t| ≤ 1 := by
  rw [deriv_v_eq, abs_mul, abs_neg]
  have h1 : |Real.sin (θInv t)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |g (θInv t)| ≤ 1 := by
    rw [abs_of_pos (g_pos _)]
    exact g_le_one _
  nlinarith [abs_nonneg (Real.sin (θInv t)), abs_nonneg (g (θInv t))]

lemma deriv_v_neg (t : ℝ) : deriv v (-t) = -deriv v t := by
  simp [deriv_v_eq, θInv_neg, Real.sin_neg, g, Real.cos_neg]

lemma hasDerivAt_g (θ : ℝ) : HasDerivAt g ((-Real.cos θ * Real.sin θ) / (2 * g θ)) θ := by
  unfold g
  have hcos := Real.hasDerivAt_cos θ
  have hsq : HasDerivAt (fun x => (Real.cos x) ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ := by
    have hmul : HasDerivAt (fun x => Real.cos x * Real.cos x) (2 * Real.cos θ * (-Real.sin θ)) θ :=
      (hcos.mul hcos).congr_deriv (by ring)
    simpa only [sq] using hmul
  have hnum : HasDerivAt (fun x => 1 + (Real.cos x) ^ 2) (2 * Real.cos θ * (-Real.sin θ)) θ :=
    hsq.const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun x => (1 + (Real.cos x) ^ 2) / 2) (-Real.cos θ * Real.sin θ) θ :=
    (hnum.div_const 2).congr_deriv (by ring)
  have hne : (1 + (Real.cos θ) ^ 2) / 2 ≠ 0 := by linarith [sq_nonneg (Real.cos θ)]
  exact hdiv.sqrt hne

lemma hasDerivAt_deriv_v (t : ℝ) : HasDerivAt (deriv v) (-(v t) ^ 3) t := by
  have hfn : deriv v = (fun θ => -Real.sin θ * g θ) ∘ θInv := funext deriv_v_eq
  rw [hfn]
  set θ := θInv t
  have h1 : HasDerivAt (fun x => -Real.sin x) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
  have h2 : HasDerivAt g ((-Real.cos θ * Real.sin θ) / (2 * g θ)) θ := hasDerivAt_g θ
  have hcomp : HasDerivAt ((fun θ => -Real.sin θ * g θ) ∘ θInv)
      ((-Real.cos θ * g θ + -Real.sin θ * (-Real.cos θ * Real.sin θ / (2 * g θ))) * g θ) t :=
    (h1.mul h2).comp t (hasDerivAt_θInv t)
  refine hcomp.congr_deriv ?_
  have hgpos : g θ ≠ 0 := ne_of_gt (g_pos θ)
  have hgsq : g θ ^ 2 = (1 + Real.cos θ ^ 2) / 2 := g_sq θ
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  change (-Real.cos θ * g θ + -Real.sin θ * (-Real.cos θ * Real.sin θ / (2 * g θ))) * g θ =
    -(Real.cos θ) ^ 3
  field_simp [hgpos]
  rw [hgsq, hsc]
  ring

lemma neg_deriv_deriv_v (t : ℝ) : -deriv (deriv v) t = (v t) ^ 3 := by
  rw [(hasDerivAt_deriv_v t).deriv, neg_neg]

noncomputable def θ₁ : ℝ := Real.pi / 4
noncomputable def t₁ : ℝ := τ θ₁
noncomputable def v₁ : ℝ := v t₁
noncomputable def s₁ : ℝ := -deriv v t₁
noncomputable def R : ℝ := t₁ + v₁ / s₁
noncomputable def a : ℝ := t₁ / R
noncomputable def m : ℝ := R ^ 2 * s₁

lemma θ₁_pos : 0 < θ₁ := by unfold θ₁; positivity

lemma θ₁_lt_half_pi : θ₁ < Real.pi / 2 := by unfold θ₁; linarith [Real.pi_pos]

lemma t₁_pos : 0 < t₁ := by
  unfold t₁
  rw [← τ_zero]
  exact strictMono_τ θ₁_pos

lemma θInv_t₁ : θInv t₁ = θ₁ := θInv_τ θ₁

lemma v₁_pos : 0 < v₁ := by
  unfold v₁ v
  rw [θInv_t₁]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, θ₁_pos], θ₁_lt_half_pi⟩

lemma s₁_pos : 0 < s₁ := by
  unfold s₁
  rw [deriv_v_eq, θInv_t₁, neg_mul, neg_neg]
  have hsin : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_pos_of_lt_pi θ₁_pos (by unfold θ₁; linarith [Real.pi_pos])
  exact mul_pos hsin (g_pos θ₁)

lemma R_pos : 0 < R := by
  unfold R
  have h1 : 0 < v₁ / s₁ := div_pos v₁_pos s₁_pos
  linarith [t₁_pos]

lemma t₁_lt_R : t₁ < R := by
  unfold R
  have h1 : 0 < v₁ / s₁ := div_pos v₁_pos s₁_pos
  linarith

lemma a_pos : 0 < a := div_pos t₁_pos R_pos

lemma a_lt_one : a < 1 := (div_lt_one R_pos).mpr t₁_lt_R

lemma a_mem : a ∈ Ioo (0 : ℝ) 1 := ⟨a_pos, a_lt_one⟩

lemma m_pos : 0 < m := mul_pos (sq_pos_of_pos R_pos) s₁_pos

lemma R_mul_a : R * a = t₁ := mul_div_cancel₀ t₁ (ne_of_gt R_pos)

lemma m_mul_one_sub_a : m * (1 - a) = R * v₁ := by
  unfold m a R
  have hR : t₁ + v₁ / s₁ ≠ 0 := ne_of_gt R_pos
  have hs : s₁ ≠ 0 := ne_of_gt s₁_pos
  have hden : t₁ * s₁ + v₁ ≠ 0 := by nlinarith [t₁_pos, s₁_pos, v₁_pos]
  field_simp [hR, hs, hden]
  ring

noncomputable def u (x : ℝ) : ℝ :=
  if |x| ≤ a then R * v (R * x) else m * (1 - |x|)

noncomputable def fMid (x : ℝ) : ℝ := R ^ 2 * deriv v (R * x)

noncomputable def clamp (x : ℝ) : ℝ := max (-a) (min a x)

noncomputable def w (x : ℝ) : ℝ := fMid (clamp x)

lemma fMid_at_a : fMid a = -m := by
  unfold fMid m s₁
  rw [R_mul_a]
  ring

lemma fMid_at_neg_a : fMid (-a) = m := by
  unfold fMid m s₁
  rw [mul_neg, R_mul_a, deriv_v_neg]

lemma clamp_eq_of_le_neg_a {x : ℝ} (hx : x ≤ -a) : clamp x = -a := by
  unfold clamp
  rw [min_eq_right (by linarith [a_pos]), max_eq_left hx]

lemma clamp_eq_of_mem_Icc {x : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : clamp x = x := by
  unfold clamp
  rw [min_eq_right h2, max_eq_right h1]

lemma clamp_eq_of_a_le {x : ℝ} (hx : a ≤ x) : clamp x = a := by
  unfold clamp
  rw [min_eq_left hx, max_eq_right (by linarith [a_pos])]

lemma w_eq_left {x : ℝ} (hx : x ≤ -a) : w x = m := by
  unfold w; rw [clamp_eq_of_le_neg_a hx, fMid_at_neg_a]

lemma w_eq_inner {x : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : w x = fMid x := by
  unfold w; rw [clamp_eq_of_mem_Icc h1 h2]

lemma w_eq_right {x : ℝ} (hx : a ≤ x) : w x = -m := by
  unfold w; rw [clamp_eq_of_a_le hx, fMid_at_a]

lemma w_neg (x : ℝ) : w (-x) = -w x := by
  by_cases h1 : x ≤ -a
  · rw [w_eq_left h1, w_eq_right (by linarith)]
  · by_cases h2 : a ≤ x
    · rw [w_eq_right h2, w_eq_left (by linarith), neg_neg]
    · push Not at h1 h2
      rw [w_eq_inner (le_of_lt h1) (le_of_lt h2),
        w_eq_inner (by linarith) (by linarith)]
      unfold fMid
      rw [mul_neg, deriv_v_neg]
      ring

lemma u_eq_inner {x : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : u x = R * v (R * x) := by
  unfold u
  rw [if_pos (abs_le.mpr ⟨h1, h2⟩)]

lemma u_eq_right {x : ℝ} (hx : a ≤ x) : u x = m * (1 - x) := by
  unfold u
  have hx0 : 0 ≤ x := le_trans (le_of_lt a_pos) hx
  by_cases hxa : x = a
  · subst hxa
    rw [if_pos (by rw [abs_of_nonneg hx0]), R_mul_a]
    exact m_mul_one_sub_a.symm
  · have hlt : a < x := lt_of_le_of_ne hx (Ne.symm hxa)
    rw [if_neg (by rw [abs_of_nonneg hx0]; linarith), abs_of_nonneg hx0]

lemma u_eq_left {x : ℝ} (hx : x ≤ -a) : u x = m * (1 + x) := by
  unfold u
  have hx0 : x ≤ 0 := le_trans hx (by linarith [a_pos])
  by_cases hxa : x = -a
  · subst hxa
    rw [if_pos (by rw [abs_neg, abs_of_pos a_pos]), mul_neg, R_mul_a, v_neg]
    change R * v₁ = m * (1 + -a)
    linarith [m_mul_one_sub_a]
  · have hlt : x < -a := lt_of_le_of_ne hx hxa
    rw [if_neg (by rw [abs_of_nonpos hx0]; linarith), abs_of_nonpos hx0]
    ring

lemma u_neg_one : u (-1) = 0 := by
  rw [u_eq_left (by linarith [a_lt_one])]
  ring

lemma u_one : u 1 = 0 := by
  rw [u_eq_right (le_of_lt a_lt_one)]
  ring

lemma hasDerivAt_inner (x : ℝ) : HasDerivAt (fun y => R * v (R * y)) (fMid x) x := by
  have h1 : HasDerivAt (fun y => R * y) R x := by
    simpa using (hasDerivAt_id x).const_mul R
  have h2 : HasDerivAt (fun y => v (R * y)) (deriv v (R * x) * R) x :=
    ((hasDerivAt_v (R * x)).congr_deriv (deriv_v_eq (R * x)).symm).comp x h1
  exact (h2.const_mul R).congr_deriv (by unfold fMid; ring)

lemma hasDerivAt_u (x : ℝ) : HasDerivAt u (w x) x := by
  rcases lt_trichotomy x (-a) with hlt | rfl | hgt
  · rw [w_eq_left (le_of_lt hlt)]
    have hlin : HasDerivAt (fun y => m * (1 + y)) m x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul m
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact u_eq_left (le_of_lt hy)
  · rw [w_eq_left le_rfl]
    have hL : HasDerivWithinAt u m (Iic (-a)) (-a) := by
      have hlin : HasDerivWithinAt (fun y => m * (1 + y)) m (Iic (-a)) (-a) := by
        simpa using (((hasDerivAt_id (-a)).const_add (1 : ℝ)).const_mul m).hasDerivWithinAt
      exact hlin.congr (fun y hy => u_eq_left hy) (u_eq_left le_rfl)
    have hR : HasDerivWithinAt u m (Ici (-a)) (-a) := by
      have hin : HasDerivWithinAt (fun y => R * v (R * y)) m (Ici (-a)) (-a) := by
        simpa [fMid_at_neg_a] using (hasDerivAt_inner (-a)).hasDerivWithinAt
      refine hin.congr_of_eventuallyEq ?_ (u_eq_inner le_rfl (by linarith [a_pos]))
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [a_pos] : -a < a)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact u_eq_inner hy2 (le_of_lt hy1)
    have hunion := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy x a with hlt2 | rfl | hgt2
    · rw [w_eq_inner (le_of_lt hgt) (le_of_lt hlt2)]
      refine (hasDerivAt_inner x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt2] with y hy
      exact u_eq_inner (le_of_lt hy.1) (le_of_lt hy.2)
    · rw [w_eq_right le_rfl]
      have hL : HasDerivWithinAt u (-m) (Iic a) a := by
        have hin : HasDerivWithinAt (fun y => R * v (R * y)) (-m) (Iic a) a := by
          simpa [fMid_at_a] using (hasDerivAt_inner a).hasDerivWithinAt
        refine hin.congr_of_eventuallyEq ?_ (u_eq_inner (by linarith [a_pos]) le_rfl)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [a_pos] : -a < a)),
          self_mem_nhdsWithin] with y hy1 hy2
        exact u_eq_inner (le_of_lt hy1) hy2
      have hR : HasDerivWithinAt u (-m) (Ici a) a := by
        have hlin : HasDerivWithinAt (fun y => m * (1 - y)) (-m) (Ici a) a := by
          have h0 : HasDerivAt (fun y => 1 - y) (-1) a := by
            simpa using (hasDerivAt_id a).const_sub (1 : ℝ)
          simpa using (h0.const_mul m).hasDerivWithinAt
        exact hlin.congr (fun y hy => u_eq_right hy) (u_eq_right le_rfl)
      have hunion := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [w_eq_right (le_of_lt hgt2)]
      have hlin : HasDerivAt (fun y => m * (1 - y)) (-m) x := by
        have h0 : HasDerivAt (fun y => 1 - y) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
        simpa using h0.const_mul m
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt2] with y hy
      exact u_eq_right (le_of_lt hy)

lemma deriv_u : deriv u = w := funext fun x => (hasDerivAt_u x).deriv

lemma hasDerivAt_fMid (x : ℝ) : HasDerivAt fMid (-R ^ 3 * (v (R * x)) ^ 3) x := by
  unfold fMid
  have h1 : HasDerivAt (fun y => R * y) R x := by
    simpa using (hasDerivAt_id x).const_mul R
  have h2 : HasDerivAt (fun y => deriv v (R * y)) (-(v (R * x)) ^ 3 * R) x :=
    (hasDerivAt_deriv_v (R * x)).comp x h1
  exact (h2.const_mul (R ^ 2)).congr_deriv (by ring)

noncomputable def lipConst : NNReal := ⟨R ^ 3, le_of_lt (pow_pos R_pos 3)⟩

lemma lipschitz_fMid : LipschitzWith lipConst fMid := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_fMid x).differentiableAt) ?_
  intro x
  rw [(hasDerivAt_fMid x).deriv]
  change ‖-R ^ 3 * (v (R * x)) ^ 3‖ ≤ R ^ 3
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (pow_pos R_pos 3), abs_pow]
  have hv : |v (R * x)| ^ 3 ≤ 1 := by
    have h1 := abs_v_le_one (R * x)
    nlinarith [abs_nonneg (v (R * x)), sq_nonneg (|v (R * x)|)]
  nlinarith [pow_pos R_pos 3]

lemma lipschitz_clamp : LipschitzWith 1 clamp := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold clamp
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := by
    intro c u v
    rw [abs_le]
    rcases le_total c u with hcu | huc <;> rcases le_total c v with hcv | hvc
    · rw [min_eq_left hcu, min_eq_left hcv, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    · rw [min_eq_left hcu, min_eq_right hvc]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [min_eq_right huc, min_eq_left hcv]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [min_eq_right huc, min_eq_right hvc]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := by
    intro c u v
    rw [abs_le]
    rcases le_total c u with hcu | huc <;> rcases le_total c v with hcv | hvc
    · rw [max_eq_right hcu, max_eq_right hcv]
      exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_right hcu, max_eq_left hvc]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [max_eq_left huc, max_eq_right hcv]
      constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]
    · rw [max_eq_left huc, max_eq_left hvc, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  exact (hmax (-a) (min a x) (min a y)).trans (hmin a x y)

lemma lipschitz_w : LipschitzWith lipConst w :=
  (lipschitz_fMid.comp lipschitz_clamp).weaken (le_of_eq (mul_one lipConst))

lemma continuous_w : Continuous w := lipschitz_w.continuous

lemma contDiff_one_u : ContDiff ℝ 1 u := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_u x).differentiableAt, ?_⟩
  rw [deriv_u]
  exact continuous_w

lemma contDiffOn_u_D : ContDiffOn ℝ ∞ u (Ioo (-a) a) := by
  have h1 : ContDiff ℝ ∞ (fun x => R * v (R * x)) :=
    contDiff_const.mul (contDiff_v.comp (contDiff_const.mul contDiff_id))
  exact h1.contDiffOn.congr fun x hx => u_eq_inner (le_of_lt hx.1) (le_of_lt hx.2)

lemma compl_closure_D_eq :
    Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a) = Ioo (-1) (-a) ∪ Ioo a 1 := by
  rw [closure_Ioo (by linarith [a_pos] : (-a : ℝ) ≠ a)]
  ext x
  simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union, not_and_or, not_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · left; exact ⟨h1, h3⟩
    · right; exact ⟨h3, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith [a_pos, a_lt_one]⟩, Or.inl h2⟩
    · exact ⟨⟨by linarith [a_pos, a_lt_one], h2⟩, Or.inr h1⟩

lemma contDiffOn_u_outer : ContDiffOn ℝ ∞ u (Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a)) := by
  rw [compl_closure_D_eq]
  intro x hx
  rcases hx with hxL | hxR
  · have hlin : ContDiffAt ℝ ∞ (fun y => m * (1 + y)) x :=
      (contDiff_const.mul (contDiff_const.add contDiff_id)).contDiffAt
    refine (hlin.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Iio_mem_nhds hxL.2] with y hy
    exact u_eq_left (le_of_lt hy)
  · have hlin : ContDiffAt ℝ ∞ (fun y => m * (1 - y)) x :=
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt
    refine (hlin.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioi_mem_nhds hxR.1] with y hy
    exact u_eq_right (le_of_lt hy)

lemma u_pos_on_Omega {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < u x := by
  by_cases h1 : |x| ≤ a
  · rw [u_eq_inner (abs_le.mp h1).1 (abs_le.mp h1).2]
    apply mul_pos R_pos
    unfold v
    apply Real.cos_pos_of_mem_Ioo
    have hRx1 : -t₁ ≤ R * x := by
      have := (abs_le.mp h1).1
      nlinarith [R_pos, R_mul_a]
    have hRx2 : R * x ≤ t₁ := by
      have := (abs_le.mp h1).2
      nlinarith [R_pos, R_mul_a]
    have hθ1 : -θ₁ ≤ θInv (R * x) := by
      have := strictMono_θInv.monotone hRx1
      rwa [θInv_neg, θInv_t₁] at this
    have hθ2 : θInv (R * x) ≤ θ₁ := by
      have := strictMono_θInv.monotone hRx2
      rwa [θInv_t₁] at this
    exact ⟨by linarith [θ₁_lt_half_pi], by linarith [θ₁_lt_half_pi]⟩
  · push Not at h1
    unfold u
    rw [if_neg (not_le.mpr h1)]
    have habs : |x| < 1 := abs_lt.mpr hx
    exact mul_pos m_pos (by linarith)

lemma pde_on_D {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    -deriv (deriv u) x = (OMA.S_mo_376132_c3.posPart u x) ^ 3 := by
  have hxΩ : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, a_lt_one], by linarith [hx.2, a_lt_one]⟩
  have hpos : 0 < u x := u_pos_on_Omega hxΩ
  have hposPart : OMA.S_mo_376132_c3.posPart u x = u x := max_eq_left (le_of_lt hpos)
  rw [hposPart, deriv_u]
  have hd : HasDerivAt w (-R ^ 3 * (v (R * x)) ^ 3) x := by
    refine (hasDerivAt_fMid x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact w_eq_inner (le_of_lt hy.1) (le_of_lt hy.2)
  rw [hd.deriv, u_eq_inner (le_of_lt hx.1) (le_of_lt hx.2)]
  ring

lemma pde_on_outer {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a)) :
    -deriv (deriv u) x = (OMA.S_mo_376132_c3.negPartNonneg u x) ^ 3 ∧
    -deriv (deriv u) x = (OMA.S_mo_376132_c3.negPartSigned u x) ^ 3 := by
  have hpos : 0 < u x := u_pos_on_Omega hx.1
  have hnn : OMA.S_mo_376132_c3.negPartNonneg u x = 0 := max_eq_right (by linarith)
  have hsn : OMA.S_mo_376132_c3.negPartSigned u x = 0 := min_eq_right (le_of_lt hpos)
  rw [hnn, hsn, zero_pow (by norm_num), deriv_u]
  rw [compl_closure_D_eq] at hx
  have hd0 : HasDerivAt w 0 x := by
    rcases hx with hxL | hxR
    · refine (hasDerivAt_const x m).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hxL.2] with y hy
      exact w_eq_left (le_of_lt hy)
    · refine (hasDerivAt_const x (-m)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hxR.1] with y hy
      exact w_eq_right (le_of_lt hy)
  rw [hd0.deriv, neg_zero]
  exact ⟨rfl, rfl⟩

lemma weak_pde (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ Ioo (-1 : ℝ) 1) :
    (∫ x in Ioo (-1 : ℝ) 1, deriv u x * deriv ψ x) =
      (∫ x in Ioo (-a) a, (OMA.S_mo_376132_c3.posPart u x) ^ 3 * ψ x) +
      (∫ x in Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a),
        (OMA.S_mo_376132_c3.negPartNonneg u x) ^ 3 * ψ x) ∧
    (∫ x in Ioo (-1 : ℝ) 1, deriv u x * deriv ψ x) =
      (∫ x in Ioo (-a) a, (OMA.S_mo_376132_c3.posPart u x) ^ 3 * ψ x) +
      (∫ x in Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a),
        (OMA.S_mo_376132_c3.negPartSigned u x) ^ 3 * ψ x) := by
  have hψ_neg1 : ψ (-1) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hsupp hmem
    linarith [this.1]
  have hψ_1 : ψ 1 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hsupp hmem
    linarith [this.2]
  have hψ_diff : ∀ x, HasDerivAt ψ (deriv ψ x) x :=
    fun x => (hψ.differentiable (by simp) x).hasDerivAt
  have hψ_dcont : Continuous (deriv ψ) :=
    (hψ.continuous_deriv (by simp))
  have hLHS_eq :
      (∫ x in Ioo (-1 : ℝ) 1, deriv u x * deriv ψ x) =
      (∫ x in (-1 : ℝ)..1, w x * deriv ψ x) := by
    rw [deriv_u, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint : ∀ c d : ℝ, IntervalIntegrable (fun x => w x * deriv ψ x) volume c d :=
    fun c d => (continuous_w.mul hψ_dcont).intervalIntegrable c d
  have hsplit :
      (∫ x in (-1 : ℝ)..1, w x * deriv ψ x) =
      (∫ x in (-1 : ℝ)..(-a), w x * deriv ψ x) +
      (∫ x in (-a)..a, w x * deriv ψ x) +
      (∫ x in a..1, w x * deriv ψ x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint (-1) (-a)) (hint (-a) a),
      intervalIntegral.integral_add_adjacent_intervals (hint (-1) a) (hint a 1)]
  have hL : (∫ x in (-1 : ℝ)..(-a), w x * deriv ψ x) = m * ψ (-a) := by
    have hcongr : (∫ x in (-1 : ℝ)..(-a), w x * deriv ψ x) =
        ∫ x in (-1 : ℝ)..(-a), m * deriv ψ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith [a_lt_one] : (-1 : ℝ) ≤ -a)] at hx
      rw [w_eq_left hx.2]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hψ_diff x)
        (hψ_dcont.intervalIntegrable _ _), hψ_neg1, sub_zero]
  have hR : (∫ x in a..1, w x * deriv ψ x) = m * ψ a := by
    have hcongr : (∫ x in a..1, w x * deriv ψ x) =
        ∫ x in a..1, (-m) * deriv ψ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (le_of_lt a_lt_one)] at hx
      rw [w_eq_right hx.1]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hψ_diff x)
        (hψ_dcont.intervalIntegrable _ _), hψ_1]
    ring
  have hM : (∫ x in (-a)..a, w x * deriv ψ x) =
      (-m) * ψ a - m * ψ (-a) + ∫ x in (-a)..a, (u x) ^ 3 * ψ x := by
    have hcongr : (∫ x in (-a)..a, w x * deriv ψ x) =
        ∫ x in (-a)..a, fMid x * deriv ψ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith [a_pos] : -a ≤ a)] at hx
      rw [w_eq_inner hx.1 hx.2]
    rw [hcongr]
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -a) (b := a)
      (u := fMid) (v := ψ)
      (u' := fun x => -R ^ 3 * (v (R * x)) ^ 3) (v' := deriv ψ)
      (fun x _ => hasDerivAt_fMid x)
      (fun x _ => hψ_diff x)
      (((continuous_const.mul ((contDiff_v.continuous.comp
        (continuous_const.mul continuous_id)).pow 3))).intervalIntegrable _ _)
      (hψ_dcont.intervalIntegrable _ _)
    rw [h_ibp, fMid_at_a, fMid_at_neg_a]
    have hcongr2 : (∫ x in (-a)..a, (-R ^ 3 * (v (R * x)) ^ 3) * ψ x) =
        -(∫ x in (-a)..a, (u x) ^ 3 * ψ x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith [a_pos] : -a ≤ a)] at hx
      rw [u_eq_inner hx.1 hx.2]
      ring
    rw [hcongr2]
    ring
  have hD_int : (∫ x in (-a)..a, (u x) ^ 3 * ψ x) =
      ∫ x in Ioo (-a) a, (OMA.S_mo_376132_c3.posPart u x) ^ 3 * ψ x := by
    rw [intervalIntegral.integral_of_le (by linarith [a_pos] : -a ≤ a),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hxΩ : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, a_lt_one], by linarith [hx.2, a_lt_one]⟩
    have hpos : 0 < u x := u_pos_on_Omega hxΩ
    rw [OMA.S_mo_376132_c3.posPart, max_eq_left (le_of_lt hpos)]
  have hOuter_nn :
      (∫ x in Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a),
        (OMA.S_mo_376132_c3.negPartNonneg u x) ^ 3 * ψ x) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hpos : 0 < u x := u_pos_on_Omega hx.1
    simp [OMA.S_mo_376132_c3.negPartNonneg, max_eq_right (by linarith : -u x ≤ 0)]
  have hOuter_sn :
      (∫ x in Ioo (-1 : ℝ) 1 \ closure (Ioo (-a) a),
        (OMA.S_mo_376132_c3.negPartSigned u x) ^ 3 * ψ x) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hpos : 0 < u x := u_pos_on_Omega hx.1
    simp [OMA.S_mo_376132_c3.negPartSigned, min_eq_right (le_of_lt hpos)]
  have hMain : (∫ x in Ioo (-1 : ℝ) 1, deriv u x * deriv ψ x) =
      ∫ x in Ioo (-a) a, (OMA.S_mo_376132_c3.posPart u x) ^ 3 * ψ x := by
    rw [hLHS_eq, hsplit, hL, hM, hR, ← hD_int]
    ring
  rw [hOuter_nn, hOuter_sn, add_zero]
  exact ⟨hMain, hMain⟩

lemma abs_w_le (x : ℝ) : |w x| ≤ R ^ 2 := by
  unfold w fMid
  rw [abs_mul, abs_of_pos (sq_pos_of_pos R_pos)]
  have h1 := abs_deriv_v_le_one (R * clamp x)
  nlinarith [sq_pos_of_pos R_pos]

lemma cauchy_schwarz_interval {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (∫ t in (-1 : ℝ)..x, f t) ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  set L : ℝ := x - (-1)
  have hL_nonneg : 0 ≤ L := by linarith
  have hL_le : L ≤ 2 := by linarith
  set A : ℝ := ∫ t in (-1 : ℝ)..x, f t
  set B : ℝ := ∫ t in (-1 : ℝ)..x, (f t) ^ 2
  have hB_le : B ≤ ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hf.pow 2).intervalIntegrable (μ := volume) (-1) x)
      ((hf.pow 2).intervalIntegrable (μ := volume) x 1)
    simp only [Pi.pow_apply] at hsplit
    have htail : 0 ≤ ∫ t in x..1, (f t) ^ 2 :=
      intervalIntegral.integral_nonneg hx2 fun t _ => sq_nonneg (f t)
    linarith
  have hB_nonneg : 0 ≤ B :=
    intervalIntegral.integral_nonneg hx1 fun t _ => sq_nonneg (f t)
  rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
  · have hx_eq : x = -1 := by linarith
    have hA0 : A = 0 := by simp [A, hx_eq]
    rw [hA0]
    nlinarith
  · have hnonneg : 0 ≤ ∫ t in (-1 : ℝ)..x, (L * f t - A) ^ 2 :=
      intervalIntegral.integral_nonneg hx1 fun t _ => sq_nonneg _
    have hexpand : (∫ t in (-1 : ℝ)..x, (L * f t - A) ^ 2) = L * (L * B - A ^ 2) := by
      have h1 : (fun t => (L * f t - A) ^ 2) =
          fun t => (L ^ 2 * (f t) ^ 2 - 2 * L * A * f t) + A ^ 2 := by
        ext t; ring
      rw [h1]
      have hi1 : IntervalIntegrable (fun t => L ^ 2 * (f t) ^ 2) volume (-1) x :=
        (continuous_const.mul (hf.pow 2)).intervalIntegrable (-1) x
      have hi2 : IntervalIntegrable (fun t => 2 * L * A * f t) volume (-1) x :=
        (continuous_const.mul hf).intervalIntegrable (-1) x
      have hi3 : IntervalIntegrable (fun _ : ℝ => A ^ 2) volume (-1) x :=
        continuous_const.intervalIntegrable (-1) x
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      change L ^ 2 * B - 2 * L * A * A + L * A ^ 2 = L * (L * B - A ^ 2)
      ring
    rw [hexpand] at hnonneg
    have hA2 : A ^ 2 ≤ L * B := by nlinarith
    nlinarith

lemma inH01_u : OMA.S_mo_376132_c3.InH01UnitInterval u := by
  refine ⟨u_neg_one, u_one, ?_⟩
  intro ε hε
  set M : ℝ := R ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  set C : ℝ := 2 * M + 1
  have hC_ge_one : 1 ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  set δ : ℝ := min (1 / 4) (ε / (100 * C ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (100 * C ^ 2) := min_le_right _ _
  have hδ_le_one : δ ≤ 1 := by linarith
  have h_err_small : 2 * δ ^ 2 + 4 * δ * C ^ 2 < ε / 4 := by
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    have h1 : δ ^ 2 ≤ δ * C ^ 2 := by nlinarith
    have h2 : δ * C ^ 2 ≤ ε / 100 := by
      have := (le_div_iff₀ (by positivity : 0 < 100 * C ^ 2)).mp hδ_le_eps
      linarith
    linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn
    (a := (-1 : ℝ)) (b := 1) w continuous_w.continuousOn δ hδ_pos
  let Q : ℝ → ℝ := fun x => (P.eval x - P.eval (-x)) / 2
  have hP_contDiff : ContDiff ℝ ∞ (fun x => P.eval x) := by
    have heq : (fun x => P.eval x) =
        fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
      ext x; exact P.eval_eq_sum_range x
    rw [heq]
    exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)
  have hQ_contDiff : ContDiff ℝ ∞ Q :=
    (hP_contDiff.sub (hP_contDiff.comp contDiff_neg)).div_const 2
  have hQ_odd : ∀ x, Q (-x) = -Q x := by
    intro x; simp [Q]; ring
  have hQ_near : ∀ x ∈ Icc (-1 : ℝ) 1, |w x - Q x| < δ := by
    intro x hx
    have hneg : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : |w x - P.eval x| < δ := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hP x hx
    have h2 : |w (-x) - P.eval (-x)| < δ := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hP (-x) hneg
    have heq : w x - Q x = ((w x - P.eval x) - (w (-x) - P.eval (-x))) / 2 := by
      rw [w_neg]; simp [Q]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (w x - P.eval x) (w (-x) - P.eval (-x))
    linarith
  let b : ContDiffBump (0 : ℝ) :=
    ⟨1 - 2 * δ, 1 - δ, by linarith, by linarith⟩
  let η : ℝ → ℝ := fun x => (b x + b (-x)) / 2
  have hη_contDiff : ContDiff ℝ ∞ η :=
    (b.contDiff.add (b.contDiff.comp contDiff_neg)).div_const 2
  have hη_even : ∀ x, η (-x) = η x := by
    intro x; simp [η]; ring
  have hη_nonneg : ∀ x, 0 ≤ η x := fun x => by
    have h1 := b.nonneg (x := x)
    have h2 := b.nonneg (x := -x)
    dsimp [η]; linarith
  have hη_le_one : ∀ x, η x ≤ 1 := fun x => by
    have h1 := b.le_one (x := x)
    have h2 := b.le_one (x := -x)
    dsimp [η]; linarith
  have hη_one : ∀ x, |x| ≤ 1 - 2 * δ → η x = 1 := by
    intro x hx
    have h1 : b x = 1 := b.one_of_mem_closedBall (by simpa [b, Real.dist_eq] using hx)
    have h2 : b (-x) = 1 := b.one_of_mem_closedBall (by simpa [b, Real.dist_eq, abs_neg] using hx)
    dsimp [η]; linarith
  have hη_zero : ∀ x, 1 - δ ≤ |x| → η x = 0 := by
    intro x hx
    have h1 : b x = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hx)
    have h2 : b (-x) = 0 := b.zero_of_le_dist (by simpa [b, Real.dist_eq, abs_neg] using hx)
    dsimp [η]; linarith
  let q : ℝ → ℝ := fun x => η x * Q x
  have hq_contDiff : ContDiff ℝ ∞ q := hη_contDiff.mul hQ_contDiff
  have hq_odd : ∀ x, q (-x) = -q x := fun x => by
    dsimp [q]; rw [hη_even, hQ_odd]; ring
  have hq_zero_outer : ∀ x, 1 - δ ≤ |x| → q x = 0 := fun x hx => by
    dsimp [q]; rw [hη_zero x hx, zero_mul]
  let φ : ℝ → ℝ := fun x => ∫ t in (-1 : ℝ)..x, q t
  have hφ_hasDeriv : ∀ x, HasDerivAt φ (q x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hq_contDiff.continuous.intervalIntegrable (-1) x)
      (hq_contDiff.continuous.stronglyMeasurableAtFilter _ _)
      hq_contDiff.continuous.continuousAt
  have hφ_deriv : deriv φ = q := funext fun x => (hφ_hasDeriv x).deriv
  have hφ_contDiff : ContDiff ℝ ∞ φ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hφ_hasDeriv x).differentiableAt, by rw [hφ_deriv]; exact hq_contDiff⟩
  have hq_int_zero : (∫ t in (-1 : ℝ)..1, q t) = 0 := by
    have h1 := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) q
    simp only [hq_odd, intervalIntegral.integral_neg, neg_neg] at h1
    linarith
  have hφ_supp : tsupport φ ⊆ Ioo (-1 : ℝ) 1 := by
    have hsub : Function.support φ ⊆ Icc (-(1 - δ)) (1 - δ) := by
      intro x hx
      by_contra hnot
      apply hx
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · dsimp [φ]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        apply hq_zero_outer
        rw [mem_uIcc] at ht
        rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      · dsimp [φ]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hq_contDiff.continuous.intervalIntegrable (μ := volume) (-1) 1)
          (hq_contDiff.continuous.intervalIntegrable (μ := volume) 1 x)
        rw [← hsplit, hq_int_zero, zero_add]
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
          intervalIntegral.integral_zero]
        apply hq_zero_outer
        rw [mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
    have hcl : tsupport φ ⊆ Icc (-(1 - δ)) (1 - δ) :=
      closure_minimal hsub isClosed_Icc
    exact hcl.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_bound_C : ∀ x ∈ Icc (-1 : ℝ) 1, (w x - q x) ^ 2 ≤ C ^ 2 := by
    intro x hx
    have hw : |w x| ≤ M := (abs_w_le x).trans (by linarith)
    have hQ : |Q x| ≤ M + δ := by
      have h1 := hQ_near x hx
      have h2 := abs_sub_abs_le_abs_sub (Q x) (w x)
      rw [abs_sub_comm] at h2
      linarith
    have hq_abs : |q x| ≤ M + δ := by
      dsimp [q]
      rw [abs_mul, abs_of_nonneg (hη_nonneg x)]
      nlinarith [hη_le_one x, abs_nonneg (Q x)]
    have hdiff : |w x - q x| ≤ C := by
      have htri := abs_sub (w x) (q x)
      linarith
    nlinarith [sq_abs (w x - q x), abs_nonneg (w x - q x)]
  have h_bound_mid : ∀ x ∈ Icc (-(1 - 2 * δ)) (1 - 2 * δ), (w x - q x) ^ 2 ≤ δ ^ 2 := by
    intro x hx
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hη1 : η x = 1 := hη_one x (abs_le.mpr hx)
    have hqeq : q x = Q x := by dsimp [q]; rw [hη1, one_mul]
    rw [hqeq]
    have h1 := le_of_lt (hQ_near x hx1)
    nlinarith [sq_abs (w x - Q x), abs_nonneg (w x - Q x)]
  have hint_wq : ∀ c d : ℝ, IntervalIntegrable (fun x => (w x - q x) ^ 2) volume c d :=
    fun c d => ((continuous_w.sub hq_contDiff.continuous).pow 2).intervalIntegrable c d
  set E : ℝ := ∫ x in (-1 : ℝ)..1, (w x - q x) ^ 2
  have hE_lt : E < ε / 4 := by
    have hsplit : E =
        (∫ x in (-1 : ℝ)..(-(1 - 2 * δ)), (w x - q x) ^ 2) +
        (∫ x in (-(1 - 2 * δ))..(1 - 2 * δ), (w x - q x) ^ 2) +
        (∫ x in (1 - 2 * δ)..1, (w x - q x) ^ 2) := by
      dsimp [E]
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_wq (-1) (-(1 - 2 * δ))) (hint_wq (-(1 - 2 * δ)) (1 - 2 * δ)),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_wq (-1) (1 - 2 * δ)) (hint_wq (1 - 2 * δ) 1)]
    have h1 : (∫ x in (-1 : ℝ)..(-(1 - 2 * δ)), (w x - q x) ^ 2) ≤ 2 * δ * C ^ 2 := by
      have hm := intervalIntegral.integral_mono_on (by linarith : (-1 : ℝ) ≤ -(1 - 2 * δ))
        (hint_wq _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx => h_bound_C x ⟨hx.1, by linarith [hx.2]⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have h2 : (∫ x in (-(1 - 2 * δ))..(1 - 2 * δ), (w x - q x) ^ 2) ≤ 2 * δ ^ 2 := by
      have hm := intervalIntegral.integral_mono_on (by linarith : -(1 - 2 * δ) ≤ 1 - 2 * δ)
        (hint_wq _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx => h_bound_mid x hx)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      nlinarith
    have h3 : (∫ x in (1 - 2 * δ)..1, (w x - q x) ^ 2) ≤ 2 * δ * C ^ 2 := by
      have hm := intervalIntegral.integral_mono_on (by linarith : 1 - 2 * δ ≤ 1)
        (hint_wq _ _) (continuous_const.intervalIntegrable _ _)
        (fun x hx => h_bound_C x ⟨by linarith [hx.1], hx.2⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have h_deriv_est : (∫ x in Ioo (-1 : ℝ) 1, (deriv u x - deriv φ x) ^ 2) < ε := by
    rw [deriv_u, hφ_deriv, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    linarith
  have h_val_est : (∫ x in Ioo (-1 : ℝ) 1, (u x - φ x) ^ 2) < ε := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpt : ∀ x ∈ Icc (-1 : ℝ) 1, (u x - φ x) ^ 2 ≤ 2 * E := by
      intro x hx
      have hftc : u x - φ x = ∫ t in (-1 : ℝ)..x, (w t - q t) := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (-1 : ℝ)) (b := x) (f := fun t => u t - φ t) (f' := fun t => w t - q t)
          (fun t _ => (hasDerivAt_u t).sub (hφ_hasDeriv t))
          ((continuous_w.sub hq_contDiff.continuous).intervalIntegrable (-1) x)
        have hφ0 : φ (-1) = 0 := by simp [φ]
        rw [u_neg_one, hφ0, sub_self, sub_zero] at h1
        exact h1.symm
      rw [hftc]
      exact cauchy_schwarz_interval (continuous_w.sub hq_contDiff.continuous) hx.1 hx.2
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (((continuous_pow 2).comp
        (contDiff_one_u.continuous.sub hφ_contDiff.continuous)).intervalIntegrable (μ := volume) (-1) 1)
      (continuous_const.intervalIntegrable (μ := volume) (-1) 1)
      hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [Function.comp_apply, Pi.sub_apply] at hm
    linarith
  exact ⟨φ, hφ_contDiff, hφ_supp, h_val_est, h_deriv_est⟩

lemma D_ne_Omega_pos :
    Ioo (-a) a ≠ {x ∈ Ioo (-1 : ℝ) 1 | 0 < u x} := by
  intro heq
  have hx₀Ω : (a + 1) / 2 ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [a_pos, a_lt_one], by linarith [a_lt_one]⟩
  have hx₀_mem : (a + 1) / 2 ∈ {x ∈ Ioo (-1 : ℝ) 1 | 0 < u x} :=
    ⟨hx₀Ω, u_pos_on_Omega hx₀Ω⟩
  rw [← heq] at hx₀_mem
  linarith [hx₀_mem.2, a_lt_one]

end OMA.P_mo_376132_c3

theorem OMA.solution : type_of% @OMA.S_mo_376132_c3.main := by
  refine ⟨OMA.P_mo_376132_c3.a, OMA.P_mo_376132_c3.a_mem, OMA.P_mo_376132_c3.u, ?_⟩
  refine ⟨OMA.P_mo_376132_c3.contDiff_one_u,
    ⟨OMA.P_mo_376132_c3.lipConst, by
      rw [OMA.P_mo_376132_c3.deriv_u]; exact OMA.P_mo_376132_c3.lipschitz_w⟩,
    OMA.P_mo_376132_c3.contDiffOn_u_D,
    OMA.P_mo_376132_c3.contDiffOn_u_outer,
    OMA.P_mo_376132_c3.inH01_u,
    fun _ hx => OMA.P_mo_376132_c3.u_pos_on_Omega hx,
    fun _ hx => OMA.P_mo_376132_c3.pde_on_D hx,
    fun _ hx => OMA.P_mo_376132_c3.pde_on_outer hx,
    OMA.P_mo_376132_c3.weak_pde,
    OMA.P_mo_376132_c3.D_ne_Omega_pos⟩
