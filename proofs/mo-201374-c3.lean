import OMAStatements.S_mo_201374_c3

/-!
Complete proof of `OMA.S_mo_201374_c3.main` for MathOverflow 201374 (Thales Style Level Sets).

The inner-integration derivative lemma `sliceDeriv` is adapted from `mo-201374-c2`.
The proof establishes:
1. Exact solid-angle integration properties, continuity, and a unified frontier/closure lemma.
2. For two congruent separated rectangles: exact elementary eight-arctan equation, symmetries,
   midplane strict maximality on the symmetry axis, existence of the critical saddle solid angle
   `q_crit`, and the three topological regimes (`q > q_crit`, `q = q_crit`, `q < q_crit`).
3. For a circular disk: rotational symmetry, exact scaling and star-shaped uniqueness on every
   non-horizontal ray, exact axial intercept, rim boundary circle, conical contact angle `q / 2`,
   Paxton's exact complete elliptic-integral equation, and refutation of all nonzero degree-2
   polynomials (spheres, hemispheres, circular ellipsoids, and general quadrics) via a fourth-order
   radial expansion around the axial intercept.
-/

namespace OMA.P_mo_201374_c3

open MeasureTheory Set Filter Topology Pointwise OMA.S_mo_201374_c3

/-! Section 1: Kernel, polar integration, continuity, and boundary lemma -/

lemma eye_apply_0 (x y z : ℝ) : eye x y z 0 = x := rfl
lemma eye_apply_1 (x y z : ℝ) : eye x y z 1 = y := rfl
lemma eye_apply_2 (x y z : ℝ) : eye x y z 2 = z := rfl

lemma eye_eta (p : Eye) : p = eye (p 0) (p 1) (p 2) := by
  ext i; fin_cases i <;> rfl

lemma continuous_eye_of {α : Type*} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun a => eye (f₀ a) (f₁ a) (f₂ a)) := by
  have hpi : Continuous (fun a => (![f₀ a, f₁ a, f₂ a] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

lemma eventually_nhdsWithin_Ioi_zero {P : ℝ → Prop}
    (h : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), P x) :
    ∃ η > 0, ∀ x, 0 < x → x < η → P x := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨η, hη, hp⟩ := h
  exact ⟨η, hη, fun x hx0 hxη => hp (by simp [Real.dist_eq, abs_of_pos hx0, hxη]) hx0⟩

noncomputable def ker (p : Eye) (q : ℝ × ℝ) : ℝ :=
  |p 2| / (Real.sqrt ((q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2)) ^ 3

lemma ker_pos {p : Eye} (hp : p 2 ≠ 0) (q : ℝ × ℝ) : 0 < ker p q := by
  unfold ker
  have h1 : 0 < |p 2| := abs_pos.mpr hp
  have h2 : 0 < (q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2 := by positivity
  positivity

lemma ker_nonneg (p : Eye) (q : ℝ × ℝ) : 0 ≤ ker p q := by
  unfold ker; positivity

lemma ker_le_inv_sq {p : Eye} (hp : p 2 ≠ 0) (q : ℝ × ℝ) : ker p q ≤ 1 / (p 2) ^ 2 := by
  unfold ker
  have h0 : 0 < |p 2| := abs_pos.mpr hp
  have hsq : (p 2) ^ 2 ≤ (q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2 := by nlinarith
  have hrt : |p 2| ≤ Real.sqrt ((q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hpow : |p 2| ^ 3 ≤ (Real.sqrt ((q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ h0.le hrt 3
  calc |p 2| / (Real.sqrt ((q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2)) ^ 3
      ≤ |p 2| / |p 2| ^ 3 := div_le_div_of_nonneg_left h0.le (by positivity) hpow
    _ = 1 / (p 2) ^ 2 := by
        rw [show |p 2| ^ 3 = |p 2| * |p 2| ^ 2 by ring, sq_abs]
        field_simp [h0.ne']

lemma continuous_ker {p : Eye} (hp : p 2 ≠ 0) : Continuous (ker p) := by
  unfold ker
  apply Continuous.div continuous_const
  · fun_prop
  · intro q
    have : 0 < (q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2 := by positivity
    positivity

lemma hasDerivAt_radial (h : ℝ) (hh : 0 < h) (r : ℝ) :
    HasDerivAt (fun s => -h / Real.sqrt (s ^ 2 + h ^ 2))
      (h * r / (Real.sqrt (r ^ 2 + h ^ 2)) ^ 3) r := by
  have hd : 0 < r ^ 2 + h ^ 2 := by positivity
  have hs : 0 < Real.sqrt (r ^ 2 + h ^ 2) := Real.sqrt_pos.mpr hd
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + h ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (h ^ 2))
  have h2 : HasDerivAt (fun s => Real.sqrt (s ^ 2 + h ^ 2))
      ((2 * r) / (2 * Real.sqrt (r ^ 2 + h ^ 2))) r := h1.sqrt hd.ne'
  have h3 := (hasDerivAt_const r (-h)).div h2 hs.ne'
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt (r ^ 2 + h ^ 2) ^ 2 = r ^ 2 + h ^ 2 := Real.sq_sqrt hd.le
  rw [show Real.sqrt (r ^ 2 + h ^ 2) ^ 3 =
      Real.sqrt (r ^ 2 + h ^ 2) ^ 2 * Real.sqrt (r ^ 2 + h ^ 2) by ring, hsq]
  field_simp [hs.ne']
  rw [hsq]
  ring

lemma integral_radial_Ioc {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    ∫ s in Ioc 0 r, h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3 =
      1 - h / Real.sqrt (r ^ 2 + h ^ 2) := by
  rw [← intervalIntegral.integral_of_le hr]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -h / Real.sqrt (s ^ 2 + h ^ 2))]
  · rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hh.le]
    field_simp [hh.ne']
    ring
  · intro s _
    exact hasDerivAt_radial h hh s
  · apply Continuous.intervalIntegrable
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

lemma integral_radial_Icc {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) :
    ∫ s in Icc a b, h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3 =
      h / Real.sqrt (a ^ 2 + h ^ 2) - h / Real.sqrt (b ^ 2 + h ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -h / Real.sqrt (s ^ 2 + h ^ 2))]
  · ring
  · intro s _
    exact hasDerivAt_radial h hh s
  · apply Continuous.intervalIntegrable
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro s
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

lemma tendsto_neg_div_sqrt_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (fun s : ℝ => -h / Real.sqrt (s ^ 2 + h ^ 2)) atTop (nhds 0) := by
  have hsq : Tendsto (fun s : ℝ => Real.sqrt (s ^ 2 + h ^ 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) tendsto_id
    by_cases hs : 0 ≤ s
    · calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
        _ ≤ Real.sqrt (s ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg h])
    · push_neg at hs
      exact le_trans hs.le (Real.sqrt_nonneg _)
  simpa using tendsto_const_nhds.div_atTop hsq

lemma integrableOn_radial_Ioi {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) (Ioi 0) volume := by
  have hcont : ContinuousWithinAt (fun s => -h / Real.sqrt (s ^ 2 + h ^ 2)) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    apply Continuous.div continuous_const (by fun_prop)
    intro s; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact integrableOn_Ioi_deriv_of_nonneg hcont
    (fun s _ => hasDerivAt_radial h hh s)
    (fun s (hs : 0 < s) => by positivity) (tendsto_neg_div_sqrt_atTop hh)

lemma integral_radial_Ioi {h : ℝ} (hh : 0 < h) :
    ∫ s in Ioi (0 : ℝ), h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3 = 1 := by
  have hcont : ContinuousWithinAt (fun s => -h / Real.sqrt (s ^ 2 + h ^ 2)) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    apply Continuous.div continuous_const (by fun_prop)
    intro s; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun s _ => hasDerivAt_radial h hh s)
      (integrableOn_radial_Ioi hh) (tendsto_neg_div_sqrt_atTop hh)]
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hh.le]
  field_simp [hh.ne']
  ring

lemma ker_integrable_univ {p : Eye} (hp : p 2 ≠ 0) : Integrable (ker p) volume := by
  have hh : 0 < |p 2| := abs_pos.mpr hp
  let f₀ : ℝ × ℝ → ℝ := fun q => |p 2| / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (p 2) ^ 2)) ^ 3
  have hf₀_cont : Continuous f₀ := by
    apply Continuous.div continuous_const (by fun_prop)
    intro q
    exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hf₀_nn : ∀ q, 0 ≤ f₀ q := fun q => by unfold f₀; positivity
  have hf₀_int : Integrable f₀ volume := by
    refine ⟨hf₀_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint : ∫⁻ q : ℝ × ℝ, ‖f₀ q‖ₑ =
        ∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (|p 2| * x.1 / (Real.sqrt (x.1 ^ 2 + |p 2| ^ 2)) ^ 3) := by
      rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx => ?_
      have hx1 : 0 < x.1 := hx.1
      have hsq : (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 = x.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq x.2; nlinarith
      simp only [polarCoord_symm_apply, smul_eq_mul, Real.enorm_eq_ofReal (hf₀_nn _)]
      rw [← ENNReal.ofReal_mul hx1.le]
      congr 1
      simp only [f₀, hsq, sq_abs]; ring
    rw [hlint, Measure.volume_eq_prod]
    rw [setLIntegral_prod _ (by fun_prop)]
    have hconst : ∀ r : ℝ,
        ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (|p 2| * r / (Real.sqrt (r ^ 2 + |p 2| ^ 2)) ^ 3) =
          ENNReal.ofReal (|p 2| * r / (Real.sqrt (r ^ 2 + |p 2| ^ 2)) ^ 3) * volume (Ioo (-Real.pi) Real.pi) :=
      fun r => setLIntegral_const _ _
    have hmeas_r : Measurable (fun r : ℝ => ENNReal.ofReal (|p 2| * r / (Real.sqrt (r ^ 2 + |p 2| ^ 2)) ^ 3)) := by
      fun_prop
    simp_rw [hconst]
    rw [lintegral_mul_const _ hmeas_r]
    have hrad_fin : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (|p 2| * r / (Real.sqrt (r ^ 2 + |p 2| ^ 2)) ^ 3) < ⊤ := by
      have hfi := (integrableOn_radial_Ioi hh).2
      rw [HasFiniteIntegral] at hfi
      refine lt_of_le_of_lt (le_of_eq ?_) hfi
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      rw [Real.enorm_eq_ofReal (by positivity)]
    exact ENNReal.mul_lt_top hrad_fin measure_Ioo_lt_top
  have hshift : ker p = fun q => f₀ (q + (-p 0, -p 1)) := by
    ext ⟨x, y⟩; simp [ker, f₀, sub_eq_add_neg]
  rw [hshift]
  exact hf₀_int.comp_add_right (-p 0, -p 1)

lemma integral_ker_univ {p : Eye} (hp : p 2 ≠ 0) : ∫ q : ℝ × ℝ, ker p q = 2 * Real.pi := by
  have hh : 0 < |p 2| := abs_pos.mpr hp
  let f₀ : ℝ × ℝ → ℝ := fun q => |p 2| / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + (p 2) ^ 2)) ^ 3
  have hshift : ∫ q : ℝ × ℝ, ker p q = ∫ q : ℝ × ℝ, f₀ q := by
    have : ker p = fun q => f₀ (q + (-p 0, -p 1)) := by
      ext ⟨x, y⟩; simp [ker, f₀, sub_eq_add_neg]
    rw [this, integral_add_right_eq_self]
  rw [hshift, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hEq : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • f₀ (polarCoord.symm x) =
        (|p 2| * x.1 / (Real.sqrt (x.1 ^ 2 + |p 2| ^ 2)) ^ 3) * (1 : ℝ) := by
    intro x _
    simp only [f₀, polarCoord_symm_apply, smul_eq_mul, sq_abs, mul_one]
    have : (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 = x.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq x.2; nlinarith
    rw [this]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [Measure.volume_eq_prod,
      setIntegral_prod_mul (fun s : ℝ => |p 2| * s / (Real.sqrt (s ^ 2 + |p 2| ^ 2)) ^ 3) (fun _ : ℝ => (1 : ℝ)),
      integral_radial_Ioi hh]
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

lemma ker_integrableOn {p : Eye} (hp : p 2 ≠ 0) (S : Set (ℝ × ℝ)) :
    IntegrableOn (ker p) S volume :=
  (ker_integrable_univ hp).integrableOn

lemma solidAngle_eq_setIntegral {S : Set (ℝ × ℝ)} {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle S p = ∫ q in S, ker p q := by
  unfold solidAngle ker; rw [if_neg hp]

lemma solidAngle_disk_centered {x₀ y₀ h r : ℝ} (hh : h ≠ 0) (hr : 0 ≤ r) :
    solidAngle {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2} (eye x₀ y₀ h) =
      2 * Real.pi * (1 - |h| / Real.sqrt (r ^ 2 + h ^ 2)) := by
  have hhpos : 0 < |h| := abs_pos.mpr hh
  rw [solidAngle_eq_setIntegral hh]
  rw [← integral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet]
  let g : ℝ × ℝ → ℝ := Set.indicator {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}
    (fun q => |h| / (Real.sqrt (q.1 ^ 2 + q.2 ^ 2 + h ^ 2)) ^ 3)
  have hshift : ∫ q, Set.indicator {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2}
      (ker (eye x₀ y₀ h)) q = ∫ q, g q := by
    have : Set.indicator {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2}
        (ker (eye x₀ y₀ h)) = fun q => g (q + (-x₀, -y₀)) := by
      ext ⟨x, y⟩
      simp [g, ker, Set.indicator, eye_apply_0, eye_apply_1, eye_apply_2, sub_eq_add_neg]
    rw [this, integral_add_right_eq_self]
  rw [hshift, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hEq : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • g (polarCoord.symm x) =
        (Set.indicator (Ioc 0 r) (fun s => |h| * s / (Real.sqrt (s ^ 2 + |h| ^ 2)) ^ 3) x.1) * (1 : ℝ) := by
    intro x hx
    have hx1 : 0 < x.1 := hx.1
    have hsq : (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 = x.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq x.2; nlinarith
    simp only [g, polarCoord_symm_apply, smul_eq_mul, mul_one, Set.indicator, Set.mem_setOf_eq,
      Set.mem_Ioc, hsq, sq_abs]
    by_cases hle : x.1 ≤ r
    · have hle2 : x.1 ^ 2 ≤ r ^ 2 := by nlinarith
      rw [if_pos hle2, if_pos ⟨hx1, hle⟩]; ring
    · have hgt2 : ¬ x.1 ^ 2 ≤ r ^ 2 := by push_neg at hle ⊢; nlinarith
      rw [if_neg hgt2, if_neg (fun hc => hle hc.2)]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [Measure.volume_eq_prod,
      setIntegral_prod_mul
        (fun s : ℝ => Set.indicator (Ioc 0 r) (fun s => |h| * s / (Real.sqrt (s ^ 2 + |h| ^ 2)) ^ 3) s)
        (fun _ : ℝ => (1 : ℝ))]
  have hrad : ∫ s in Ioi (0 : ℝ),
      Set.indicator (Ioc 0 r) (fun s => |h| * s / (Real.sqrt (s ^ 2 + |h| ^ 2)) ^ 3) s =
      1 - |h| / Real.sqrt (r ^ 2 + h ^ 2) := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    rw [integral_radial_Ioc hhpos hr, sq_abs]
  rw [hrad]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

lemma solidAngle_mono {S T : Set (ℝ × ℝ)} {p : Eye} (hp : p 2 ≠ 0)
    (hST : S ⊆ T) : solidAngle S p ≤ solidAngle T p := by
  rw [solidAngle_eq_setIntegral hp, solidAngle_eq_setIntegral hp]
  exact setIntegral_mono_set (ker_integrableOn hp T)
    (ae_of_all _ fun q => ker_nonneg p q) (Eventually.of_forall hST)

lemma solidAngle_add_compl {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle S p + solidAngle Sᶜ p = 2 * Real.pi := by
  rw [solidAngle_eq_setIntegral hp, solidAngle_eq_setIntegral hp]
  rw [integral_add_compl hS (ker_integrable_univ hp)]
  exact integral_ker_univ hp

lemma solidAngle_pos_of_ball {S : Set (ℝ × ℝ)} {p : Eye} (hp : p 2 ≠ 0)
    {x₀ y₀ r : ℝ} (hr : 0 < r)
    (hsub : {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2} ⊆ S) :
    0 < solidAngle S p := by
  have h1 : 0 < solidAngle {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2} p := by
    rw [solidAngle_eq_setIntegral hp]
    let B := {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2}
    have hB_pos : 0 < volume B := by
      have hsq : Icc (x₀ - r / 2) (x₀ + r / 2) ×ˢ Icc (y₀ - r / 2) (y₀ + r / 2) ⊆ B := by
        intro q ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        show (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2
        nlinarith
      have hvol : 0 < volume (Icc (x₀ - r / 2) (x₀ + r / 2) ×ˢ Icc (y₀ - r / 2) (y₀ + r / 2)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        have : 0 < ENNReal.ofReal ((x₀ + r / 2) - (x₀ - r / 2)) := ENNReal.ofReal_pos.mpr (by linarith)
        have : 0 < ENNReal.ofReal ((y₀ + r / 2) - (y₀ - r / 2)) := ENNReal.ofReal_pos.mpr (by linarith)
        positivity
      exact lt_of_lt_of_le hvol (measure_mono hsq)
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun q => ker_nonneg p q) (ker_integrableOn hp B)).mpr (by
        have hsup : Function.support (ker p) = univ := by
          ext q; simp [(ker_pos hp q).ne']
        simpa [hsup] using hB_pos)
  exact lt_of_lt_of_le h1 (solidAngle_mono hp hsub)

lemma solidAngle_lt_two_pi_of_compl_ball {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {p : Eye}
    (hp : p 2 ≠ 0) {x₀ y₀ r : ℝ} (hr : 0 < r)
    (hsub : {q : ℝ × ℝ | (q.1 - x₀) ^ 2 + (q.2 - y₀) ^ 2 ≤ r ^ 2} ⊆ Sᶜ) :
    solidAngle S p < 2 * Real.pi := by
  have hpos := solidAngle_pos_of_ball hp hr hsub
  have hsum := solidAngle_add_compl hS hp
  linarith

lemma continuousOn_solidAngle_of_bounded {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    ContinuousOn (solidAngle S) {p : Eye | p 2 ≠ 0} := by
  intro p₀ hp₀
  have h0 : 0 < |p₀ 2| := abs_pos.mpr hp₀
  let U : Set Eye := {p : Eye | |p₀ 2| / 2 < |p 2|}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj 2).continuous)
  have hp₀U : p₀ ∈ U := by show |p₀ 2| / 2 < |p₀ 2|; linarith
  have hU_sub : U ⊆ {p : Eye | p 2 ≠ 0} := fun p hp => by
    intro h2; simp [U, h2] at hp; linarith
  have hcontU : ContinuousOn (fun p => ∫ q in S, ker p q) U := by
    apply continuousOn_of_dominated (bound := fun _ => 1 / (|p₀ 2| / 2) ^ 2)
    · intro p hp
      exact (continuous_ker (hU_sub hp)).aestronglyMeasurable
    · intro p hp
      refine ae_of_all _ fun q => ?_
      rw [Real.norm_of_nonneg (ker_nonneg p q)]
      calc ker p q ≤ 1 / (p 2) ^ 2 := ker_le_inv_sq (hU_sub hp) q
        _ ≤ 1 / (|p₀ 2| / 2) ^ 2 := by
            rw [← sq_abs (p 2)]
            have hlt : |p₀ 2| / 2 < |p 2| := hp
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · exact integrableOn_const hfin
    · refine ae_of_all _ fun q => ?_
      apply ContinuousOn.div
      · exact (continuous_abs.comp (EuclideanSpace.proj 2).continuous).continuousOn
      · apply ContinuousOn.pow
        apply ContinuousOn.sqrt
        have h0c : Continuous (fun p : Eye => p 0) := (EuclideanSpace.proj 0).continuous
        have h1c : Continuous (fun p : Eye => p 1) := (EuclideanSpace.proj 1).continuous
        have h2c : Continuous (fun p : Eye => p 2) := (EuclideanSpace.proj 2).continuous
        fun_prop
      · intro p hp
        have hne : p 2 ≠ 0 := hU_sub hp
        have hp2pos : 0 < (p 2) ^ 2 := sq_pos_of_ne_zero hne
        have hsum : 0 < (q.1 - p 0) ^ 2 + (q.2 - p 1) ^ 2 + (p 2) ^ 2 := by
          linarith [sq_nonneg (q.1 - p 0), sq_nonneg (q.2 - p 1)]
        exact pow_ne_zero 3 (Real.sqrt_pos.mpr hsum).ne'
  have hEq : EqOn (solidAngle S) (fun p => ∫ q in S, ker p q) U :=
    fun p hp => solidAngle_eq_setIntegral (hU_sub hp)
  have hcw : ContinuousWithinAt (solidAngle S) U p₀ := (hcontU p₀ hp₀U).congr hEq (hEq hp₀U)
  exact (hcw.continuousAt (hU_open.mem_nhds hp₀U)).continuousWithinAt

lemma mem_interior_ball {α : Type*} [MetricSpace α] {S : Set α} {x : α} (hx : x ∈ interior S) :
    ∃ δ > 0, Metric.ball x δ ⊆ S := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  exact ⟨δ, hδ, hb.trans interior_subset⟩

lemma tendsto_div_sqrt_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ => h / Real.sqrt (c ^ 2 + h ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt (fun h : ℝ => h / Real.sqrt (c ^ 2 + h ^ 2)) 0 := by
    apply ContinuousAt.div continuousAt_id
    · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousAt
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have ht : Tendsto (fun h : ℝ => h / Real.sqrt (c ^ 2 + h ^ 2)) (nhds 0) (nhds 0) := by
    simpa using hcont.tendsto
  exact ht.mono_left nhdsWithin_le_nhds

lemma mem_closure_levelSet_iff_frontier {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hfr : frontier S ⊆ closure (interior S) ∩ closure (interior Sᶜ))
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2 * Real.pi)
    {p : Eye} (hp2 : p 2 = 0) :
    p ∈ closure (levelSet S q) ↔ (p 0, p 1) ∈ frontier S := by
  constructor
  · intro hcl
    by_contra hnot
    have hcases : (p 0, p 1) ∈ interior S ∨ (p 0, p 1) ∈ interior Sᶜ := by
      rw [frontier, sdiff_eq, Set.mem_inter_iff, not_and_or] at hnot
      rcases hnot with h1 | h2
      · right; rw [interior_compl]; exact h1
      · left; exact not_not.mp h2
    rcases hcases with hin | hout
    · obtain ⟨δ, hδ, hball⟩ := mem_interior_ball hin
      have hlim : Tendsto (fun h : ℝ => 2 * Real.pi * (1 - h / Real.sqrt ((δ / 4) ^ 2 + h ^ 2)))
          (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi)) := by
        have h1 := tendsto_div_sqrt_zero (show 0 < δ / 4 by linarith)
        have h2 := (tendsto_const_nhds (x := (1 : ℝ)).sub h1).const_mul (2 * Real.pi)
        simpa using h2
      obtain ⟨η, hη, hη_prop⟩ := eventually_nhdsWithin_Ioi_zero (hlim.eventually (Ioi_mem_nhds hq2))
      let ε := min (δ / 4) η
      have hε : 0 < ε := lt_min (by linarith) hη
      rw [Metric.mem_closure_iff] at hcl
      obtain ⟨p', hp'L, hdist⟩ := hcl ε hε
      have hp'2 : p' 2 ≠ 0 := by
        intro h0; have := hp'L.2; unfold solidAngle at this; rw [if_pos h0] at this; linarith
      have hd0 : |p' 0 - p 0| < δ / 4 := by
        calc |p' 0 - p 0| = ‖(p' - p) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 0
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ δ / 4 := min_le_left _ _
      have hd1 : |p' 1 - p 1| < δ / 4 := by
        calc |p' 1 - p 1| = ‖(p' - p) 1‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 1
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ δ / 4 := min_le_left _ _
      have hd2 : |p' 2| < η := by
        calc |p' 2| = ‖(p' - p) 2‖ := by simp [hp2, Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 2
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ η := min_le_right _ _
      have hBsub : {w : ℝ × ℝ | (w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2 ≤ (δ / 4) ^ 2} ⊆ S := by
        intro w hw
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hw1 : |w.1 - p' 0| ≤ δ / 4 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.1 - p' 0) ^ 2)
              ≤ Real.sqrt ((w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ / 4 := Real.sqrt_sq (by linarith)
        have hw2 : |w.2 - p' 1| ≤ δ / 4 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.2 - p' 1) ^ 2)
              ≤ Real.sqrt ((w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ / 4 := Real.sqrt_sq (by linarith)
        constructor
        · rw [Real.dist_eq]
          calc |w.1 - p 0| = |(w.1 - p' 0) + (p' 0 - p 0)| := by ring_nf
            _ ≤ |w.1 - p' 0| + |p' 0 - p 0| := abs_add_le _ _
            _ < δ / 4 + δ / 4 := by linarith
            _ < δ := by linarith
        · rw [Real.dist_eq]
          calc |w.2 - p 1| = |(w.2 - p' 1) + (p' 1 - p 1)| := by ring_nf
            _ ≤ |w.2 - p' 1| + |p' 1 - p 1| := abs_add_le _ _
            _ < δ / 4 + δ / 4 := by linarith
            _ < δ := by linarith
      have hge := solidAngle_mono hp'2 hBsub
      have hcen : solidAngle {w : ℝ × ℝ | (w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2 ≤ (δ / 4) ^ 2} p' =
          2 * Real.pi * (1 - |p' 2| / Real.sqrt ((δ / 4) ^ 2 + |p' 2| ^ 2)) := by
        have hp'eq : p' = eye (p' 0) (p' 1) (p' 2) := eye_eta p'
        have htmp := solidAngle_disk_centered (x₀ := p' 0) (y₀ := p' 1) hp'2 (show (0 : ℝ) ≤ δ / 4 by linarith)
        rw [← hp'eq, ← sq_abs (p' 2)] at htmp
        exact htmp
      have hgt := hη_prop |p' 2| (abs_pos.mpr hp'2) hd2
      linarith [hp'L.2]
    · obtain ⟨δ, hδ, hball⟩ := mem_interior_ball hout
      have hlim : Tendsto (fun h : ℝ => 2 * Real.pi * (h / Real.sqrt ((δ / 4) ^ 2 + h ^ 2)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (tendsto_div_sqrt_zero (show 0 < δ / 4 by linarith)).const_mul (2 * Real.pi)
      obtain ⟨η, hη, hη_prop⟩ := eventually_nhdsWithin_Ioi_zero (hlim.eventually (Iio_mem_nhds hq0))
      let ε := min (δ / 4) η
      have hε : 0 < ε := lt_min (by linarith) hη
      rw [Metric.mem_closure_iff] at hcl
      obtain ⟨p', hp'L, hdist⟩ := hcl ε hε
      have hp'2 : p' 2 ≠ 0 := by
        intro h0; have := hp'L.2; unfold solidAngle at this; rw [if_pos h0] at this; linarith
      have hd0 : |p' 0 - p 0| < δ / 4 := by
        calc |p' 0 - p 0| = ‖(p' - p) 0‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 0
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ δ / 4 := min_le_left _ _
      have hd1 : |p' 1 - p 1| < δ / 4 := by
        calc |p' 1 - p 1| = ‖(p' - p) 1‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 1
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ δ / 4 := min_le_left _ _
      have hd2 : |p' 2| < η := by
        calc |p' 2| = ‖(p' - p) 2‖ := by simp [hp2, Real.norm_eq_abs]
          _ ≤ ‖p' - p‖ := PiLp.norm_apply_le (p' - p) 2
          _ = dist p' p := (dist_eq_norm p' p).symm
          _ < ε := by rwa [dist_comm]
          _ ≤ η := min_le_right _ _
      have hBsub : {w : ℝ × ℝ | (w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2 ≤ (δ / 4) ^ 2} ⊆ Sᶜ := by
        intro w hw
        apply hball
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hw1 : |w.1 - p' 0| ≤ δ / 4 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.1 - p' 0) ^ 2)
              ≤ Real.sqrt ((w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ / 4 := Real.sqrt_sq (by linarith)
        have hw2 : |w.2 - p' 1| ≤ δ / 4 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.2 - p' 1) ^ 2)
              ≤ Real.sqrt ((w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ / 4 := Real.sqrt_sq (by linarith)
        constructor
        · rw [Real.dist_eq]
          calc |w.1 - p 0| = |(w.1 - p' 0) + (p' 0 - p 0)| := by ring_nf
            _ ≤ |w.1 - p' 0| + |p' 0 - p 0| := abs_add_le _ _
            _ < δ / 4 + δ / 4 := by linarith
            _ < δ := by linarith
        · rw [Real.dist_eq]
          calc |w.2 - p 1| = |(w.2 - p' 1) + (p' 1 - p 1)| := by ring_nf
            _ ≤ |w.2 - p' 1| + |p' 1 - p 1| := abs_add_le _ _
            _ < δ / 4 + δ / 4 := by linarith
            _ < δ := by linarith
      have hge := solidAngle_mono hp'2 hBsub
      have hsum := solidAngle_add_compl hS hp'2
      have hcen : solidAngle {w : ℝ × ℝ | (w.1 - p' 0) ^ 2 + (w.2 - p' 1) ^ 2 ≤ (δ / 4) ^ 2} p' =
          2 * Real.pi * (1 - |p' 2| / Real.sqrt ((δ / 4) ^ 2 + |p' 2| ^ 2)) := by
        have hp'eq : p' = eye (p' 0) (p' 1) (p' 2) := eye_eta p'
        have htmp := solidAngle_disk_centered (x₀ := p' 0) (y₀ := p' 1) hp'2 (show (0 : ℝ) ≤ δ / 4 by linarith)
        rw [← hp'eq, ← sq_abs (p' 2)] at htmp
        exact htmp
      have hlt := hη_prop |p' 2| (abs_pos.mpr hp'2) hd2
      linarith [hp'L.2]
  · intro hmem
    obtain ⟨hin_cl, hout_cl⟩ := hfr hmem
    rw [Metric.mem_closure_iff]
    intro ε hε
    rw [Metric.mem_closure_iff] at hin_cl hout_cl
    obtain ⟨a, ha_int, ha_dist⟩ := hin_cl (ε / 4) (by linarith)
    obtain ⟨b, hb_int, hb_dist⟩ := hout_cl (ε / 4) (by linarith)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := mem_interior_ball ha_int
    obtain ⟨δ₂, hδ₂, hball₂⟩ := mem_interior_ball hb_int
    have hlim1 : Tendsto (fun h : ℝ => 2 * Real.pi * (1 - h / Real.sqrt ((δ₁ / 2) ^ 2 + h ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_div_sqrt_zero (show 0 < δ₁ / 2 by linarith))).const_mul (2 * Real.pi)
    have hlim2 : Tendsto (fun h : ℝ => 2 * Real.pi * (h / Real.sqrt ((δ₂ / 2) ^ 2 + h ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_div_sqrt_zero (show 0 < δ₂ / 2 by linarith)).const_mul (2 * Real.pi)
    obtain ⟨η₁, hη₁, h1⟩ := eventually_nhdsWithin_Ioi_zero (hlim1.eventually (Ioi_mem_nhds hq2))
    obtain ⟨η₂, hη₂, h2⟩ := eventually_nhdsWithin_Ioi_zero (hlim2.eventually (Iio_mem_nhds hq0))
    let h := min (ε / 4) (min (η₁ / 2) (η₂ / 2))
    have hh : 0 < h := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hΩa : q < solidAngle S (eye a.1 a.2 h) := by
      have hB : {w : ℝ × ℝ | (w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 ≤ (δ₁ / 2) ^ 2} ⊆ S := by
        intro w hw
        apply hball₁
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hw1 : |w.1 - a.1| ≤ δ₁ / 2 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.1 - a.1) ^ 2)
              ≤ Real.sqrt ((w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ₁ / 2) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ₁ / 2 := Real.sqrt_sq (by linarith)
        have hw2 : |w.2 - a.2| ≤ δ₁ / 2 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.2 - a.2) ^ 2)
              ≤ Real.sqrt ((w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ₁ / 2) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ₁ / 2 := Real.sqrt_sq (by linarith)
        exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq]; linarith⟩
      have hge := solidAngle_mono (show eye a.1 a.2 h 2 ≠ 0 from hh.ne') hB
      rw [solidAngle_disk_centered hh.ne' (by linarith), abs_of_pos hh] at hge
      have hlt1 : h < η₁ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
      have hgt := h1 h hh hlt1
      linarith
    have hΩb : solidAngle S (eye b.1 b.2 h) < q := by
      have hB : {w : ℝ × ℝ | (w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2 ≤ (δ₂ / 2) ^ 2} ⊆ Sᶜ := by
        intro w hw
        apply hball₂
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hw1 : |w.1 - b.1| ≤ δ₂ / 2 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.1 - b.1) ^ 2)
              ≤ Real.sqrt ((w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ₂ / 2) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ₂ / 2 := Real.sqrt_sq (by linarith)
        have hw2 : |w.2 - b.2| ≤ δ₂ / 2 := by
          rw [← Real.sqrt_sq_eq_abs]
          calc Real.sqrt ((w.2 - b.2) ^ 2)
              ≤ Real.sqrt ((w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ ≤ Real.sqrt ((δ₂ / 2) ^ 2) := Real.sqrt_le_sqrt hw
            _ = δ₂ / 2 := Real.sqrt_sq (by linarith)
        exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq]; linarith⟩
      have hge := solidAngle_mono (show eye b.1 b.2 h 2 ≠ 0 from hh.ne') hB
      have hsum := solidAngle_add_compl hS (show eye b.1 b.2 h 2 ≠ 0 from hh.ne')
      rw [solidAngle_disk_centered hh.ne' (by linarith), abs_of_pos hh] at hge
      have hlt2 : h < η₂ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
      have hlt := h2 h hh hlt2
      linarith
    let γ : ℝ → Eye := fun t => eye ((1 - t) * a.1 + t * b.1) ((1 - t) * a.2 + t * b.2) h
    have hγ_cont : Continuous γ := continuous_eye_of (by fun_prop) (by fun_prop) continuous_const
    have hf_cont : ContinuousOn (fun t => solidAngle S (γ t)) (Icc 0 1) := by
      apply (continuousOn_solidAngle_of_bounded hS hfin).comp hγ_cont.continuousOn
      intro t _; exact hh.ne'
    have hq_mem : q ∈ Icc (solidAngle S (γ 1)) (solidAngle S (γ 0)) := by
      have h0 : γ 0 = eye a.1 a.2 h := by ext i; fin_cases i <;> simp [γ, eye]
      have h1 : γ 1 = eye b.1 b.2 h := by ext i; fin_cases i <;> simp [γ, eye]
      rw [h0, h1]; exact ⟨hΩb.le, hΩa.le⟩
    obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont hq_mem
    refine ⟨γ t, ⟨fun h0 => absurd h0 hh.ne', hqt⟩, ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖p - γ t‖ ≤ |p 0 - γ t 0| + |p 1 - γ t 1| + |p 2 - γ t 2| := by
      calc ‖p - γ t‖ = Real.sqrt (∑ i : Fin 3, ‖(p - γ t) i‖ ^ 2) := EuclideanSpace.norm_eq (p - γ t)
        _ ≤ |p 0 - γ t 0| + |p 1 - γ t 1| + |p 2 - γ t 2| := by
            rw [Fin.sum_univ_three]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hnn : 0 ≤ |p 0 - γ t 0| + |p 1 - γ t 1| + |p 2 - γ t 2| := by positivity
            rw [Real.sqrt_le_iff]
            refine ⟨hnn, ?_⟩
            have h0 := sq_abs (p 0 - γ t 0)
            have h1 := sq_abs (p 1 - γ t 1)
            have h2 := sq_abs (p 2 - γ t 2)
            nlinarith [abs_nonneg (p 0 - γ t 0), abs_nonneg (p 1 - γ t 1), abs_nonneg (p 2 - γ t 2)]
    have ha0 : |p 0 - a.1| < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff] at ha_dist; simpa [Real.dist_eq] using ha_dist.1
    have ha1 : |p 1 - a.2| < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff] at ha_dist; simpa [Real.dist_eq] using ha_dist.2
    have hb0 : |p 0 - b.1| < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff] at hb_dist; simpa [Real.dist_eq] using hb_dist.1
    have hb1 : |p 1 - b.2| < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff] at hb_dist; simpa [Real.dist_eq] using hb_dist.2
    have ht0 : |p 0 - γ t 0| < ε / 4 := by
      have : p 0 - γ t 0 = (1 - t) * (p 0 - a.1) + t * (p 0 - b.1) := by
        simp [γ, eye_apply_0]; ring
      rw [this]
      calc |(1 - t) * (p 0 - a.1) + t * (p 0 - b.1)|
          ≤ |(1 - t) * (p 0 - a.1)| + |t * (p 0 - b.1)| := abs_add_le _ _
        _ = (1 - t) * |p 0 - a.1| + t * |p 0 - b.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ < (1 - t) * (ε / 4) + t * (ε / 4) := by
            by_cases htz : t = 0
            · rw [htz]; linarith
            · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
              nlinarith [ht.2, ha0, hb0]
        _ = ε / 4 := by ring
    have ht1 : |p 1 - γ t 1| < ε / 4 := by
      have : p 1 - γ t 1 = (1 - t) * (p 1 - a.2) + t * (p 1 - b.2) := by
        simp [γ, eye_apply_1]; ring
      rw [this]
      calc |(1 - t) * (p 1 - a.2) + t * (p 1 - b.2)|
          ≤ |(1 - t) * (p 1 - a.2)| + |t * (p 1 - b.2)| := abs_add_le _ _
        _ = (1 - t) * |p 1 - a.2| + t * |p 1 - b.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ < (1 - t) * (ε / 4) + t * (ε / 4) := by
            by_cases htz : t = 0
            · rw [htz]; linarith
            · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htz)
              nlinarith [ht.2, ha1, hb1]
        _ = ε / 4 := by ring
    have ht2 : |p 2 - γ t 2| ≤ ε / 4 := by
      simp only [hp2, γ, eye_apply_2, zero_sub, abs_neg, abs_of_pos hh]
      exact min_le_left _ _
    linarith

/-! Section 2: Two congruent separated rectangles -/

lemma sliceDeriv (a d z x : ℝ) (hd : 0 < d) :
    HasDerivAt (fun t => z * ((t - a) / Real.sqrt ((t - a) ^ 2 + d)) / d)
      (z / (Real.sqrt ((x - a) ^ 2 + d)) ^ 3) x := by
  have h : 0 < (x - a) ^ 2 + d := by positivity
  have hs := Real.sqrt_pos.2 h
  have ht : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id' x).sub_const a
  have hu := (((ht.pow 2).add_const d).sqrt h.ne')
  refine (((ht.div hu hs.ne').const_mul z).div_const d).congr_deriv ?_
  simp only [Pi.pow_apply]
  have he : Real.sqrt ((x - a) ^ 2 + d) ^ 2 = (x - a) ^ 2 + d := Real.sq_sqrt h.le
  rw [show Real.sqrt ((x - a) ^ 2 + d) ^ 3 =
      Real.sqrt ((x - a) ^ 2 + d) ^ 2 * Real.sqrt ((x - a) ^ 2 + d) by ring, he]
  field_simp [hs.ne', h.ne', hd.ne']
  rw [he]
  ring

lemma rectCornerDeriv (u y₀ h y : ℝ) (hh : 0 < h) :
    HasDerivAt (fun t => rectCorner u (t - y₀) h)
      (h * (u / Real.sqrt (u ^ 2 + ((y - y₀) ^ 2 + h ^ 2))) / ((y - y₀) ^ 2 + h ^ 2)) y := by
  unfold rectCorner
  set v := y - y₀
  have hrad : 0 < u ^ 2 + v ^ 2 + h ^ 2 := by positivity
  set s := Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hrad
  have hdv : HasDerivAt (fun t => t - y₀) 1 y := (hasDerivAt_id' y).sub_const y₀
  have hnum : HasDerivAt (fun t => u * (t - y₀)) (u * 1) y := hdv.const_mul u
  have hinner : HasDerivAt (fun t => u ^ 2 + (t - y₀) ^ 2 + h ^ 2) (2 * v) y := by
    have := ((hdv.pow 2).const_add (u ^ 2)).add_const (h ^ 2)
    simpa [v] using this
  have hsqrt : HasDerivAt (fun t => Real.sqrt (u ^ 2 + (t - y₀) ^ 2 + h ^ 2))
      (2 * v / (2 * s)) y := hinner.sqrt hrad.ne'
  have hden : HasDerivAt (fun t => h * Real.sqrt (u ^ 2 + (t - y₀) ^ 2 + h ^ 2))
      (h * (2 * v / (2 * s))) y := hsqrt.const_mul h
  have hq := (hnum.div hden (mul_ne_zero hh.ne' hs.ne')).arctan
  refine hq.congr_deriv ?_
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 + h ^ 2 := Real.sq_sqrt hrad.le
  have hadd : u ^ 2 + (v ^ 2 + h ^ 2) = u ^ 2 + v ^ 2 + h ^ 2 := by ring
  change 1 / (1 + (u * v / (h * s)) ^ 2) *
      ((u * 1 * (h * s) - u * v * (h * (2 * v / (2 * s)))) / (h * s) ^ 2) =
    h * (u / Real.sqrt (u ^ 2 + (v ^ 2 + h ^ 2))) / (v ^ 2 + h ^ 2)
  rw [hadd]
  change 1 / (1 + (u * v / (h * s)) ^ 2) *
      ((u * 1 * (h * s) - u * v * (h * (2 * v / (2 * s)))) / (h * s) ^ 2) =
    h * (u / s) / (v ^ 2 + h ^ 2)
  have h1 : 1 + (u * v / (h * s)) ^ 2 = ((u ^ 2 + h ^ 2) * (v ^ 2 + h ^ 2)) / (h * s) ^ 2 := by
    field_simp [hh.ne', hs.ne']
    rw [hsq]; ring
  have h2 : u * 1 * (h * s) - u * v * (h * (2 * v / (2 * s))) = u * h * (u ^ 2 + h ^ 2) / s := by
    field_simp [hs.ne']
    rw [hsq]; ring
  rw [h1, h2]
  have hd1 : v ^ 2 + h ^ 2 ≠ 0 := by positivity
  have hd3 : u ^ 2 + h ^ 2 ≠ 0 := by positivity
  field_simp [hh.ne', hs.ne', hd1, hd3]

lemma solidAngle_rect_eq_rectFormula {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle (Icc a₁ a₂ ×ˢ Icc b₁ b₂) p = rectFormula a₁ a₂ b₁ b₂ p := by
  have hh : 0 < |p 2| := abs_pos.mpr hp
  rw [solidAngle_eq_setIntegral hp]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod (ker p) (by simpa [Measure.volume_eq_prod] using ker_integrableOn hp (Icc a₁ a₂ ×ˢ Icc b₁ b₂))]
  have hinner : ∀ x, ∫ y in Icc b₁ b₂, ker p (x, y) =
      |p 2| * ((b₂ - p 1) / Real.sqrt ((b₂ - p 1) ^ 2 + ((x - p 0) ^ 2 + (p 2) ^ 2))) /
        ((x - p 0) ^ 2 + (p 2) ^ 2) -
      |p 2| * ((b₁ - p 1) / Real.sqrt ((b₁ - p 1) ^ 2 + ((x - p 0) ^ 2 + (p 2) ^ 2))) /
        ((x - p 0) ^ 2 + (p 2) ^ 2) := by
    intro x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
    have hEq : (fun y => ker p (x, y)) =
        (fun y => |p 2| / (Real.sqrt ((y - p 1) ^ 2 + ((x - p 0) ^ 2 + (p 2) ^ 2))) ^ 3) := by
      ext y; unfold ker; congr 3; ring
    rw [hEq]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y _
      exact sliceDeriv (p 1) ((x - p 0) ^ 2 + (p 2) ^ 2) |p 2| y (by positivity)
    · apply Continuous.intervalIntegrable
      apply Continuous.div continuous_const (by fun_prop)
      intro y
      exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  simp_rw [hinner]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  have hderiv : ∀ x ∈ uIcc a₁ a₂,
      HasDerivAt (fun t => rectCorner (b₂ - p 1) (t - p 0) |p 2| - rectCorner (b₁ - p 1) (t - p 0) |p 2|)
        (|p 2| * ((b₂ - p 1) / Real.sqrt ((b₂ - p 1) ^ 2 + ((x - p 0) ^ 2 + (p 2) ^ 2))) /
          ((x - p 0) ^ 2 + (p 2) ^ 2) -
        |p 2| * ((b₁ - p 1) / Real.sqrt ((b₁ - p 1) ^ 2 + ((x - p 0) ^ 2 + (p 2) ^ 2))) /
          ((x - p 0) ^ 2 + (p 2) ^ 2)) x := by
    intro x _
    have h1 := rectCornerDeriv (b₂ - p 1) (p 0) |p 2| x hh
    have h2 := rectCornerDeriv (b₁ - p 1) (p 0) |p 2| x hh
    rw [sq_abs] at h1 h2
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · unfold rectFormula rectCorner
    have hcomm : ∀ u v h, u * v / (h * Real.sqrt (u ^ 2 + v ^ 2 + h ^ 2)) =
        v * u / (h * Real.sqrt (v ^ 2 + u ^ 2 + h ^ 2)) := by
      intro u v h; congr 1; ring; congr 2; ring
    simp only [hcomm]
    ring
  · apply Continuous.intervalIntegrable
    apply Continuous.sub
    · apply Continuous.div (Continuous.mul continuous_const (Continuous.div continuous_const (by fun_prop) (fun x => by positivity))) (by fun_prop) (fun x => by positivity)
    · apply Continuous.div (Continuous.mul continuous_const (Continuous.div continuous_const (by fun_prop) (fun x => by positivity))) (by fun_prop) (fun x => by positivity)

lemma solidAngle_twoRects_eq_formula {b w g : ℝ} (hb : 0 < b) (hw : 0 < w) (hg : 0 < g)
    {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle (twoRects b w g) p = twoRectsFormula b w g p := by
  rw [solidAngle_eq_setIntegral hp]
  unfold twoRects twoRectsFormula
  have hdisj : Disjoint (Icc (-g - w) (-g) ×ˢ Icc (-b) b) (Icc g (g + w) ×ˢ Icc (-b) b) := by
    rw [Set.disjoint_left]
    intro q h1 h2
    linarith [h1.1.2, h2.1.1]
  have hm2 : MeasurableSet (Icc g (g + w) ×ˢ Icc (-b) b) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_union hdisj hm2 (ker_integrableOn hp _) (ker_integrableOn hp _)]
  rw [← solidAngle_eq_setIntegral hp, ← solidAngle_eq_setIntegral hp]
  rw [solidAngle_rect_eq_rectFormula (by linarith) (by linarith) hp]
  rw [solidAngle_rect_eq_rectFormula (by linarith) (by linarith) hp]

lemma measurableSet_twoRects (b w g : ℝ) : MeasurableSet (twoRects b w g) :=
  (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)

lemma volume_twoRects_ne_top (b w g : ℝ) : volume (twoRects b w g) ≠ ⊤ := by
  unfold twoRects
  have h1 : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have h2 : volume (Icc g (g + w) ×ˢ Icc (-b) b) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  exact ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨h1.lt_top, h2.lt_top⟩))

lemma frontier_twoRects_sub {b w g : ℝ} (hb : 0 < b) (hw : 0 < w) (_hg : 0 < g) :
    frontier (twoRects b w g) ⊆
      closure (interior (twoRects b w g)) ∩ closure (interior (twoRects b w g)ᶜ) := by
  have hcl : IsClosed (twoRects b w g) :=
    (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
  intro x hx
  have hx_mem : x ∈ twoRects b w g := hcl.closure_eq ▸ hx.1
  have hx_nint : x ∉ interior (twoRects b w g) := hx.2
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    rcases hx_mem with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    · let c : ℝ × ℝ := (-g - w / 2, 0)
      let δ := min (1 / 2 : ℝ) (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1)))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let y : ℝ × ℝ := ((1 - δ) * x.1 + δ * c.1, (1 - δ) * x.2 + δ * c.2)
      refine ⟨y, ?_, ?_⟩
      · have hopen : IsOpen (Ioo (-g - w) (-g) ×ˢ Ioo (-b) b) := isOpen_Ioo.prod isOpen_Ioo
        have hsub : Ioo (-g - w) (-g) ×ˢ Ioo (-b) b ⊆ twoRects b w g :=
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans subset_union_left
        apply interior_maximal hsub hopen
        simp only [y, c, Set.mem_prod, Set.mem_Ioo]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · rw [Prod.dist_eq, max_lt_iff]
        have hdx : |x.1 - y.1| = δ * |x.1 - c.1| := by
          have : x.1 - y.1 = δ * (x.1 - c.1) := by ring
          rw [this, abs_mul, abs_of_pos hδ]
        have hdy : |x.2 - y.2| = δ * |x.2 - c.2| := by
          have : x.2 - y.2 = δ * (x.2 - c.2) := by ring
          rw [this, abs_mul, abs_of_pos hδ]
        have hle : δ ≤ ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1)) := min_le_right _ _
        have hm : 0 < max (|x.1 - c.1|) (|x.2 - c.2|) + 1 := by positivity
        constructor
        · rw [Real.dist_eq, hdx]
          calc δ * |x.1 - c.1| ≤ (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * |x.1 - c.1| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ < (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1) := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                linarith [le_max_left |x.1 - c.1| |x.2 - c.2|]
            _ = ε / 2 := by field_simp
            _ < ε := by linarith
        · rw [Real.dist_eq, hdy]
          calc δ * |x.2 - c.2| ≤ (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * |x.2 - c.2| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ < (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1) := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                linarith [le_max_right |x.1 - c.1| |x.2 - c.2|]
            _ = ε / 2 := by field_simp
            _ < ε := by linarith
    · let c : ℝ × ℝ := (g + w / 2, 0)
      let δ := min (1 / 2 : ℝ) (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1)))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let y : ℝ × ℝ := ((1 - δ) * x.1 + δ * c.1, (1 - δ) * x.2 + δ * c.2)
      refine ⟨y, ?_, ?_⟩
      · have hopen : IsOpen (Ioo g (g + w) ×ˢ Ioo (-b) b) := isOpen_Ioo.prod isOpen_Ioo
        have hsub : Ioo g (g + w) ×ˢ Ioo (-b) b ⊆ twoRects b w g :=
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans subset_union_right
        apply interior_maximal hsub hopen
        simp only [y, c, Set.mem_prod, Set.mem_Ioo]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · rw [Prod.dist_eq, max_lt_iff]
        have hdx : |x.1 - y.1| = δ * |x.1 - c.1| := by
          have : x.1 - y.1 = δ * (x.1 - c.1) := by ring
          rw [this, abs_mul, abs_of_pos hδ]
        have hdy : |x.2 - y.2| = δ * |x.2 - c.2| := by
          have : x.2 - y.2 = δ * (x.2 - c.2) := by ring
          rw [this, abs_mul, abs_of_pos hδ]
        have hle : δ ≤ ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1)) := min_le_right _ _
        have hm : 0 < max (|x.1 - c.1|) (|x.2 - c.2|) + 1 := by positivity
        constructor
        · rw [Real.dist_eq, hdx]
          calc δ * |x.1 - c.1| ≤ (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * |x.1 - c.1| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ < (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1) := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                linarith [le_max_left |x.1 - c.1| |x.2 - c.2|]
            _ = ε / 2 := by field_simp
            _ < ε := by linarith
        · rw [Real.dist_eq, hdy]
          calc δ * |x.2 - c.2| ≤ (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * |x.2 - c.2| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
            _ < (ε / (2 * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1))) * (max (|x.1 - c.1|) (|x.2 - c.2|) + 1) := by
                apply mul_lt_mul_of_pos_left _ (by positivity)
                linarith [le_max_right |x.1 - c.1| |x.2 - c.2|]
            _ = ε / 2 := by field_simp
            _ < ε := by linarith
  · rw [hcl.isOpen_compl.interior_eq, closure_compl]
    exact hx_nint

lemma rectCorner_neg_left (u v h : ℝ) : rectCorner (-u) v h = -rectCorner u v h := by
  unfold rectCorner
  rw [← Real.arctan_neg]
  congr 1; ring_nf

lemma rectCorner_neg_right (u v h : ℝ) : rectCorner u (-v) h = -rectCorner u v h := by
  unfold rectCorner
  rw [← Real.arctan_neg]
  congr 1; ring_nf

lemma twoRectsFormula_symm {b w g : ℝ} {p p' : Eye}
    (hx : |p 0| = |p' 0|) (hy : |p 1| = |p' 1|) (hz : |p 2| = |p' 2|) :
    twoRectsFormula b w g p = twoRectsFormula b w g p' := by
  have hnegx : ∀ q : Eye, twoRectsFormula b w g (eye (-q 0) (q 1) (q 2)) = twoRectsFormula b w g q := by
    intro q
    unfold twoRectsFormula rectFormula
    simp only [eye_apply_0, eye_apply_1, eye_apply_2]
    have h1 : -g - -q 0 = -(g - q 0) := by ring
    have h2 : -g - w - -q 0 = -(g + w - q 0) := by ring
    have h3 : g + w - -q 0 = -(-g - w - q 0) := by ring
    have h4 : g - -q 0 = -(-g - q 0) := by ring
    rw [h1, h2, h3, h4]
    simp only [rectCorner_neg_left]
    ring
  have hnegy : ∀ q : Eye, twoRectsFormula b w g (eye (q 0) (-q 1) (q 2)) = twoRectsFormula b w g q := by
    intro q
    unfold twoRectsFormula rectFormula
    simp only [eye_apply_0, eye_apply_1, eye_apply_2]
    have h1 : b - -q 1 = -(-b - q 1) := by ring
    have h2 : -b - -q 1 = -(b - q 1) := by ring
    rw [h1, h2]
    simp only [rectCorner_neg_right]
    ring
  have hdep : ∀ q q' : Eye, q 0 = q' 0 → q 1 = q' 1 → |q 2| = |q' 2| →
      twoRectsFormula b w g q = twoRectsFormula b w g q' := by
    intro q q' h0 h1 h2
    unfold twoRectsFormula rectFormula
    rw [h0, h1, h2]
  rcases abs_eq_abs.mp hx with hx1 | hx1 <;> rcases abs_eq_abs.mp hy with hy1 | hy1
  · exact hdep p p' hx1 hy1 hz
  · rw [← hnegy p']
    exact hdep p (eye (p' 0) (-p' 1) (p' 2)) hx1 hy1 hz
  · rw [← hnegx p']
    exact hdep p (eye (-p' 0) (p' 1) (p' 2)) hx1 hy1 hz
  · rw [← hnegy p', ← hnegx (eye (p' 0) (-p' 1) (p' 2))]
    exact hdep p (eye (-p' 0) (-p' 1) (p' 2)) hx1 hy1 hz

lemma interval_symm_shift_gt {d b y : ℝ} (hd : 0 < d) (hb : 0 < b) (hy : 0 < y) :
    ∫ t in (-b)..b, (1 : ℝ) / (Real.sqrt (d + (t - y) ^ 2)) ^ 3 <
      ∫ t in (-b)..b, (1 : ℝ) / (Real.sqrt (d + t ^ 2)) ^ 3 := by
  let f : ℝ → ℝ := fun u => 1 / (Real.sqrt (d + u ^ 2)) ^ 3
  have hf_cont : Continuous f := by
    apply Continuous.div continuous_const (by fun_prop)
    intro u; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hf_even : ∀ u, f (-u) = f u := by intro u; simp [f]
  have hshift : ∫ t in (-b)..b, f (t - y) = ∫ u in (-b - y)..(b - y), f u :=
    intervalIntegral.integral_comp_sub_right f y
  change ∫ t in (-b)..b, f (t - y) < ∫ t in (-b)..b, f t
  rw [hshift]
  have hdiff : (∫ u in (-b)..b, f u) - (∫ u in (-b - y)..(b - y), f u) =
      (∫ u in (b - y)..b, f u) - (∫ u in (-b - y)..(-b), f u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-b - y) (-b) (μ := volume))
      (hf_cont.intervalIntegrable (-b) (b - y) (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-b) (b - y) (μ := volume))
      (hf_cont.intervalIntegrable (b - y) b (μ := volume))
    linarith
  have hsub1 : ∫ u in (b - y)..b, f u = ∫ s in (0 : ℝ)..y, f (b - s) := by
    have := intervalIntegral.integral_comp_sub_left f b (a := 0) (b := y)
    simpa using this.symm
  have hsub2 : ∫ u in (-b - y)..(-b), f u = ∫ s in (0 : ℝ)..y, f (b + s) := by
    have := intervalIntegral.integral_comp_sub_left f (-b) (a := 0) (b := y)
    have hEq : (fun s => f (-b - s)) = (fun s => f (b + s)) := by
      ext s; rw [← hf_even (b + s)]; congr 1; ring
    rw [hEq] at this
    simpa using this.symm
  have hc1 : Continuous (fun s => f (b - s)) := hf_cont.comp (continuous_const.sub continuous_id)
  have hc2 : Continuous (fun s => f (b + s)) := hf_cont.comp (continuous_const.add continuous_id)
  have hpos : 0 < ∫ s in (0 : ℝ)..y, (f (b - s) - f (b + s)) := by
    apply intervalIntegral.integral_pos hy (hc1.sub hc2).continuousOn
    · intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hsq : (b - s) ^ 2 ≤ (b + s) ^ 2 := by nlinarith
      have hrt : Real.sqrt (d + (b - s) ^ 2) ≤ Real.sqrt (d + (b + s) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hpow : (Real.sqrt (d + (b - s) ^ 2)) ^ 3 ≤ (Real.sqrt (d + (b + s) ^ 2)) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 3
      have hpos1 : 0 < (Real.sqrt (d + (b - s) ^ 2)) ^ 3 := by positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hpow)
    · refine ⟨y / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hsq : (b - y / 2) ^ 2 < (b + y / 2) ^ 2 := by nlinarith
      have hrt : Real.sqrt (d + (b - y / 2) ^ 2) < Real.sqrt (d + (b + y / 2) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hpow : (Real.sqrt (d + (b - y / 2) ^ 2)) ^ 3 < (Real.sqrt (d + (b + y / 2) ^ 2)) ^ 3 :=
        pow_lt_pow_left₀ hrt (Real.sqrt_nonneg _) (by norm_num)
      have hpos1 : 0 < (Real.sqrt (d + (b - y / 2) ^ 2)) ^ 3 := by positivity
      exact sub_pos.mpr (one_div_lt_one_div_of_lt hpos1 hpow)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hpos
  linarith

lemma twoRects_midplane_lt {b w g y z : ℝ} (hb : 0 < b) (hw : 0 < w) (hg : 0 < g)
    (hz : z ≠ 0) (hy : y ≠ 0) :
    solidAngle (twoRects b w g) (eye 0 y z) < solidAngle (twoRects b w g) (eye 0 0 |z|) := by
  have hy_pos : ∀ y' : ℝ, 0 < y' →
      solidAngle (twoRects b w g) (eye 0 y' |z|) < solidAngle (twoRects b w g) (eye 0 0 |z|) := by
    intro y' hy'
    have hzp : |z| ≠ 0 := abs_ne_zero.mpr hz
    have hrect : ∀ a₁ a₂ : ℝ, a₁ < a₂ →
        solidAngle (Icc a₁ a₂ ×ˢ Icc (-b) b) (eye 0 y' |z|) <
          solidAngle (Icc a₁ a₂ ×ˢ Icc (-b) b) (eye 0 0 |z|) := by
      intro a₁ a₂ ha
      rw [solidAngle_eq_setIntegral hzp, solidAngle_eq_setIntegral hzp]
      rw [Measure.volume_eq_prod]
      rw [setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using ker_integrableOn hzp _)]
      rw [setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using ker_integrableOn hzp _)]
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le ha.le, ← intervalIntegral.integral_of_le ha.le]
      have hlt : ∀ x : ℝ, (∫ t in Icc (-b) b, ker (eye 0 y' |z|) (x, t)) <
          (∫ t in Icc (-b) b, ker (eye 0 0 |z|) (x, t)) := by
        intro x
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith)]
        have h1 : (fun t => ker (eye 0 y' |z|) (x, t)) =
            fun t => |z| * (1 / (Real.sqrt ((x ^ 2 + z ^ 2) + (t - y') ^ 2)) ^ 3) := by
          ext t; unfold ker; simp [eye_apply_0, eye_apply_1, eye_apply_2, abs_abs, sq_abs]
          ring_nf
        have h2 : (fun t => ker (eye 0 0 |z|) (x, t)) =
            fun t => |z| * (1 / (Real.sqrt ((x ^ 2 + z ^ 2) + t ^ 2)) ^ 3) := by
          ext t; unfold ker; simp [eye_apply_0, eye_apply_1, eye_apply_2, abs_abs, sq_abs]
          ring_nf
        rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact mul_lt_mul_of_pos_left
          (interval_symm_shift_gt (by positivity : 0 < x ^ 2 + z ^ 2) hb hy') (abs_pos.mpr hz)
      have hcont : ∀ y₀ : ℝ, Continuous (fun x => ∫ t in Icc (-b) b, ker (eye 0 y₀ |z|) (x, t)) := by
        intro y₀
        have : (fun x => ∫ t in Icc (-b) b, ker (eye 0 y₀ |z|) (x, t)) =
            fun x => |z| * ((b - y₀) / Real.sqrt ((b - y₀) ^ 2 + (x ^ 2 + z ^ 2))) / (x ^ 2 + z ^ 2) -
              |z| * ((-b - y₀) / Real.sqrt ((-b - y₀) ^ 2 + (x ^ 2 + z ^ 2))) / (x ^ 2 + z ^ 2) := by
          ext x
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          have hEq : (fun t => ker (eye 0 y₀ |z|) (x, t)) =
              (fun t => |z| / (Real.sqrt ((t - y₀) ^ 2 + (x ^ 2 + z ^ 2))) ^ 3) := by
            ext t; unfold ker; simp [eye_apply_0, eye_apply_1, eye_apply_2, abs_abs, sq_abs]; congr 3; ring
          rw [hEq]
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro t _; exact sliceDeriv y₀ (x ^ 2 + z ^ 2) |z| t (by positivity)
          · apply Continuous.intervalIntegrable
            apply Continuous.div continuous_const (by fun_prop)
            intro t; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
        rw [this]
        apply Continuous.sub
        · apply Continuous.div (Continuous.mul continuous_const (Continuous.div continuous_const (by fun_prop) (fun x => by positivity))) (by fun_prop) (fun x => by positivity)
        · apply Continuous.div (Continuous.mul continuous_const (Continuous.div continuous_const (by fun_prop) (fun x => by positivity))) (by fun_prop) (fun x => by positivity)
      have hpos : 0 < ∫ x in a₁..a₂,
          ((∫ t in Icc (-b) b, ker (eye 0 0 |z|) (x, t)) -
            (∫ t in Icc (-b) b, ker (eye 0 y' |z|) (x, t))) := by
        apply intervalIntegral.integral_pos ha
        · exact ((hcont 0).sub (hcont y')).continuousOn
        · intro x _; exact sub_nonneg.mpr (hlt x).le
        · exact ⟨(a₁ + a₂) / 2, ⟨by linarith, by linarith⟩, sub_pos.mpr (hlt _)⟩
      rw [intervalIntegral.integral_sub ((hcont 0).intervalIntegrable _ _) ((hcont y').intervalIntegrable _ _)] at hpos
      linarith
    have hdisj : Disjoint (Icc (-g - w) (-g) ×ˢ Icc (-b) b) (Icc g (g + w) ×ˢ Icc (-b) b) := by
      rw [Set.disjoint_left]; intro q h1 h2; linarith [h1.1.2, h2.1.1]
    have hm2 : MeasurableSet (Icc g (g + w) ×ˢ Icc (-b) b) := measurableSet_Icc.prod measurableSet_Icc
    have hsplit : ∀ p : Eye, p 2 ≠ 0 →
        solidAngle (twoRects b w g) p =
          solidAngle (Icc (-g - w) (-g) ×ˢ Icc (-b) b) p +
          solidAngle (Icc g (g + w) ×ˢ Icc (-b) b) p := by
      intro p hp
      rw [solidAngle_eq_setIntegral hp, solidAngle_eq_setIntegral hp, solidAngle_eq_setIntegral hp]
      exact setIntegral_union hdisj hm2 (ker_integrableOn hp _) (ker_integrableOn hp _)
    rw [hsplit _ hzp, hsplit _ hzp]
    linarith [hrect (-g - w) (-g) (by linarith), hrect g (g + w) (by linarith)]
  have hsymm : solidAngle (twoRects b w g) (eye 0 y z) = solidAngle (twoRects b w g) (eye 0 |y| |z|) := by
    rw [solidAngle_twoRects_eq_formula hb hw hg hz,
        solidAngle_twoRects_eq_formula hb hw hg (abs_ne_zero.mpr hz)]
    exact twoRectsFormula_symm (by simp [eye_apply_0]) (by simp [eye_apply_1, abs_abs])
      (by simp [eye_apply_2, abs_abs])
  rw [hsymm]
  exact hy_pos |y| (abs_pos.mpr hy)

lemma exists_twoRects_crit {b w g : ℝ} (hb : 0 < b) (hw : 0 < w) (hg : 0 < g) :
    ∃ q_crit z_star : ℝ,
      0 < q_crit ∧ q_crit < 2 * Real.pi ∧ 0 < z_star ∧
      twoRectsFormula b w g (eye 0 0 z_star) = q_crit ∧
      (∀ p : Eye, p 0 = 0 → p 2 ≠ 0 → twoRectsFormula b w g p ≤ q_crit) ∧
      Tendsto (fun z => solidAngle (twoRects b w g) (eye 0 0 z)) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (fun z => solidAngle (twoRects b w g) (eye 0 0 z)) atTop (nhds 0) := by
  let f : ℝ → ℝ := fun z => solidAngle (twoRects b w g) (eye 0 0 z)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    apply (continuousOn_solidAngle_of_bounded (measurableSet_twoRects b w g) (volume_twoRects_ne_top b w g)).comp
    · exact (continuous_eye_of continuous_const continuous_const continuous_id).continuousOn
    · intro z hz; exact ne_of_gt hz
  have hf_lim0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hB : {q : ℝ × ℝ | (q.1 - 0) ^ 2 + (q.2 - 0) ^ 2 ≤ (g / 2) ^ 2} ⊆ (twoRects b w g)ᶜ := by
      intro q hq hmem
      have hq1 : |q.1| ≤ g / 2 := by
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt (q.1 ^ 2) ≤ Real.sqrt ((q.1 - 0) ^ 2 + (q.2 - 0) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ ≤ Real.sqrt ((g / 2) ^ 2) := Real.sqrt_le_sqrt hq
          _ = g / 2 := Real.sqrt_sq (by linarith)
      rcases hmem with ⟨⟨_, hx2⟩, _⟩ | ⟨⟨hx1, _⟩, _⟩
      · linarith [neg_abs_le q.1]
      · linarith [le_abs_self q.1]
    have hupper : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ f z ∧ f z ≤ 2 * Real.pi * (z / Real.sqrt ((g / 2) ^ 2 + z ^ 2)) := by
      intro z hz
      have hz0 : z ≠ 0 := ne_of_gt hz
      refine ⟨by dsimp only [f]; rw [solidAngle_eq_setIntegral hz0]; exact setIntegral_nonneg (measurableSet_twoRects b w g) (fun q _ => ker_nonneg _ q), ?_⟩
      dsimp only [f]
      have hge := solidAngle_mono (show eye 0 0 z 2 ≠ 0 from hz0) hB
      have hsum := solidAngle_add_compl (measurableSet_twoRects b w g) (show eye 0 0 z 2 ≠ 0 from hz0)
      rw [solidAngle_disk_centered hz0 (by linarith), abs_of_pos hz] at hge
      linarith
    have htop : Tendsto (fun z : ℝ => 2 * Real.pi * (z / Real.sqrt ((g / 2) ^ 2 + z ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_div_sqrt_zero (show 0 < g / 2 by linarith)).const_mul (2 * Real.pi)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (eventually_nhdsWithin_of_forall fun z hz => (hupper z hz).1)
      (eventually_nhdsWithin_of_forall fun z hz => (hupper z hz).2)
  have hf_limInf : Tendsto f atTop (nhds 0) := by
    have hvol : (volume (twoRects b w g)).toReal ≤ 4 * b * w := by
      unfold twoRects
      have h1 : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      have h2 : volume (Icc g (g + w) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      have hle : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b ∪ Icc g (g + w) ×ˢ Icc (-b) b) ≤
          ENNReal.ofReal (4 * b * w) := by
        calc volume _ ≤ volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b) + volume (Icc g (g + w) ×ˢ Icc (-b) b) :=
              measure_union_le _ _
          _ = ENNReal.ofReal (2 * b * w) + ENNReal.ofReal (2 * b * w) := by rw [h1, h2]
          _ = ENNReal.ofReal (4 * b * w) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      calc (volume (twoRects b w g)).toReal ≤ (ENNReal.ofReal (4 * b * w)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = 4 * b * w := ENNReal.toReal_ofReal (by positivity)
    have hupper : ∀ z > (0 : ℝ), 0 ≤ f z ∧ f z ≤ (4 * b * w) / z ^ 2 := by
      intro z hz
      have hz0 : z ≠ 0 := ne_of_gt hz
      have heye : eye 0 0 z 2 ≠ 0 := hz0
      refine ⟨by dsimp only [f]; rw [solidAngle_eq_setIntegral heye]; exact setIntegral_nonneg (measurableSet_twoRects b w g) (fun q _ => ker_nonneg _ q), ?_⟩
      dsimp only [f]
      rw [solidAngle_eq_setIntegral heye]
      calc ∫ q in twoRects b w g, ker (eye 0 0 z) q
          ≤ ∫ _ in twoRects b w g, (1 / z ^ 2) := by
            apply setIntegral_mono_on (ker_integrableOn heye _)
              (integrableOn_const (volume_twoRects_ne_top b w g)) (measurableSet_twoRects b w g)
            intro q _
            exact ker_le_inv_sq heye q
        _ = (volume (twoRects b w g)).toReal * (1 / z ^ 2) := by
            simp [Measure.real, setIntegral_const]
        _ ≤ (4 * b * w) * (1 / z ^ 2) := mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = (4 * b * w) / z ^ 2 := by ring
    have htop : Tendsto (fun z : ℝ => (4 * b * w) / z ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (eventually_atTop.mpr ⟨1, fun z hz => (hupper z (by linarith)).1⟩)
      (eventually_atTop.mpr ⟨1, fun z hz => (hupper z (by linarith)).2⟩)
  have hf1_pos : 0 < f 1 := by
    let r := min (w / 4) (b / 4)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    apply solidAngle_pos_of_ball (show eye 0 0 1 2 ≠ 0 by rw [eye_apply_2]; norm_num) hr
      (x₀ := g + w / 2) (y₀ := 0)
    intro q hq
    right
    have hq' : (q.1 - (g + w / 2)) ^ 2 + (q.2 - 0) ^ 2 ≤ r ^ 2 := hq
    have h1 : |q.1 - (g + w / 2)| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((q.1 - (g + w / 2)) ^ 2) ≤ Real.sqrt ((q.1 - (g + w / 2)) ^ 2 + (q.2 - 0) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hq'
        _ = r := Real.sqrt_sq hr.le
    have h2 : |q.2| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (q.2 ^ 2) ≤ Real.sqrt ((q.1 - (g + w / 2)) ^ 2 + (q.2 - 0) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hq'
        _ = r := Real.sqrt_sq hr.le
    have hrw : r ≤ w / 4 := min_le_left _ _
    have hrb : r ≤ b / 4 := min_le_right _ _
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    exact ⟨⟨by linarith [h1'.1, hrw, hw, hg], by linarith [h1'.2, hrw, hw, hg]⟩,
           ⟨by linarith [h2'.1, hrb, hb], by linarith [h2'.2, hrb, hb]⟩⟩
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := eventually_nhdsWithin_Ioi_zero (hf_lim0.eventually (Iio_mem_nhds hf1_pos))
  let δ := min (1 / 2 : ℝ) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨M₀, hM₀_prop⟩ := eventually_atTop.mp (hf_limInf.eventually (Iio_mem_nhds hf1_pos))
  let M := max 2 M₀
  have h1_mem : (1 : ℝ) ∈ Icc δ M := ⟨le_trans (min_le_left _ _) (by norm_num), le_trans (by norm_num) (le_max_left _ _)⟩
  have hcomp : IsCompact (Icc δ M) := isCompact_Icc
  have hcont_Icc : ContinuousOn f (Icc δ M) := hf_cont.mono (fun z hz => lt_of_lt_of_le hδ hz.1)
  obtain ⟨z_star, hz_mem, hz_max⟩ := hcomp.exists_isMaxOn ⟨1, h1_mem⟩ hcont_Icc
  have hz_pos : 0 < z_star := lt_of_lt_of_le hδ hz_mem.1
  refine ⟨f z_star, z_star, lt_of_lt_of_le hf1_pos (hz_max h1_mem), ?_, hz_pos, ?_, ?_, hf_lim0, hf_limInf⟩
  · apply solidAngle_lt_two_pi_of_compl_ball (measurableSet_twoRects b w g) hz_pos.ne' (x₀ := 0) (y₀ := 0) (r := g / 2) (by linarith)
    intro q hq hmem
    have hq1 : |q.1| ≤ g / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (q.1 ^ 2) ≤ Real.sqrt ((q.1 - 0) ^ 2 + (q.2 - 0) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ Real.sqrt ((g / 2) ^ 2) := Real.sqrt_le_sqrt hq
        _ = g / 2 := Real.sqrt_sq (by linarith)
    rcases hmem with ⟨⟨_, hx2⟩, _⟩ | ⟨⟨hx1, _⟩, _⟩
    · linarith [neg_abs_le q.1]
    · linarith [le_abs_self q.1]
  · exact (solidAngle_twoRects_eq_formula hb hw hg hz_pos.ne').symm
  · intro p hp0 hp2
    rw [← solidAngle_twoRects_eq_formula hb hw hg hp2]
    have hp_eq : p = eye 0 (p 1) (p 2) := by
      ext i; fin_cases i
      · exact hp0
      · rfl
      · rfl
    rw [hp_eq]
    have hle_axis : solidAngle (twoRects b w g) (eye 0 (p 1) (p 2)) ≤ f |p 2| := by
      by_cases hp1 : p 1 = 0
      · rw [hp1]
        dsimp only [f]
        rw [solidAngle_twoRects_eq_formula hb hw hg (show eye 0 0 (p 2) 2 ≠ 0 from hp2),
            solidAngle_twoRects_eq_formula hb hw hg (show eye 0 0 |p 2| 2 ≠ 0 from abs_ne_zero.mpr hp2)]
        exact (twoRectsFormula_symm (p := eye 0 0 (p 2)) (p' := eye 0 0 |p 2|) rfl rfl
          (by simp [eye_apply_2, abs_abs])).le
      · exact (twoRects_midplane_lt hb hw hg hp2 hp1).le
    have hle_max : f |p 2| ≤ f z_star := by
      have hz2 : 0 < |p 2| := abs_pos.mpr hp2
      by_cases h1 : |p 2| < δ
      · have hlt : |p 2| < δ₀ := lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (by linarith))
        have := hδ₀_prop |p 2| hz2 hlt
        exact le_trans this.le (hz_max h1_mem)
      · by_cases h2 : M < |p 2|
        · have := hM₀_prop |p 2| (le_trans (le_max_right 2 M₀) h2.le)
          exact le_trans this.le (hz_max h1_mem)
        · exact hz_max ⟨not_lt.mp h1, not_lt.mp h2⟩
    exact le_trans hle_axis hle_max

/-! Section 3: Disk symmetries, star-shapedness, axial intercept, frontier, rim limit -/

lemma measurableSet_disk (R : ℝ) : MeasurableSet (disk R) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma volume_disk_ne_top (R : ℝ) : volume (disk R) ≠ ⊤ := by
  have hsub : disk R ⊆ Icc (-|R|) |R| ×ˢ Icc (-|R|) |R| := by
    intro q hq
    have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 := hq
    have h1 : |q.1| ≤ |R| := by
      rw [← sq_le_sq]; nlinarith [sq_nonneg q.2]
    have h2 : |q.2| ≤ |R| := by
      rw [← sq_le_sq]; nlinarith [sq_nonneg q.1]
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hfin : volume (Icc (-|R|) |R| ×ˢ Icc (-|R|) |R|) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin.lt_top)

lemma frontier_disk_eq {R : ℝ} (hR : 0 < R) :
    frontier (disk R) = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = R ^ 2} := by
  have hcl : IsClosed (disk R) := isClosed_le (by fun_prop) continuous_const
  have hint : interior (disk R) = {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} := by
    apply subset_antisymm
    · intro q hq
      obtain ⟨δ, hδ, hb⟩ := mem_interior_ball hq
      have hle : q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 := interior_subset (s := disk R) hq
      show q.1 ^ 2 + q.2 ^ 2 < R ^ 2
      by_contra hlt
      have heq : q.1 ^ 2 + q.2 ^ 2 = R ^ 2 := le_antisymm hle (not_lt.mp hlt)
      let t := 1 + δ / (2 * R)
      have ht : 1 < t := by
        have hpos : 0 < δ / (2 * R) := by positivity
        dsimp [t]; linarith
      have hq' : (t * q.1, t * q.2) ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hq1 : |q.1| ≤ R := by nlinarith [sq_abs q.1, sq_nonneg q.2]
        have hq2 : |q.2| ≤ R := by nlinarith [sq_abs q.2, sq_nonneg q.1]
        have hd1 : |t * q.1 - q.1| = (δ / (2 * R)) * |q.1| := by
          have : t * q.1 - q.1 = (δ / (2 * R)) * q.1 := by dsimp [t]; ring
          rw [this, abs_mul, abs_of_pos (by positivity)]
        have hd2 : |t * q.2 - q.2| = (δ / (2 * R)) * |q.2| := by
          have : t * q.2 - q.2 = (δ / (2 * R)) * q.2 := by dsimp [t]; ring
          rw [this, abs_mul, abs_of_pos (by positivity)]
        constructor
        · rw [Real.dist_eq, hd1]
          calc (δ / (2 * R)) * |q.1| ≤ (δ / (2 * R)) * R := mul_le_mul_of_nonneg_left hq1 (by positivity)
            _ = δ / 2 := by field_simp
            _ < δ := by linarith
        · rw [Real.dist_eq, hd2]
          calc (δ / (2 * R)) * |q.2| ≤ (δ / (2 * R)) * R := mul_le_mul_of_nonneg_left hq2 (by positivity)
            _ = δ / 2 := by field_simp
            _ < δ := by linarith
      have hmem : (t * q.1) ^ 2 + (t * q.2) ^ 2 ≤ R ^ 2 := hb hq'
      have hsq : (t * q.1) ^ 2 + (t * q.2) ^ 2 = t ^ 2 * R ^ 2 := by
        calc (t * q.1) ^ 2 + (t * q.2) ^ 2 = t ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
          _ = t ^ 2 * R ^ 2 := by rw [heq]
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      have ht2 : 1 < t ^ 2 := by nlinarith
      nlinarith
    · have hsub : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} ⊆ disk R :=
        fun q (hq : q.1 ^ 2 + q.2 ^ 2 < R ^ 2) => show q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 from hq.le
      have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} :=
        isOpen_lt (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const
      exact interior_maximal hsub hopen
  rw [frontier, hcl.closure_eq, hint]
  ext q
  simp only [Set.mem_diff, disk, Set.mem_setOf_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

lemma frontier_disk_sub {R : ℝ} (hR : 0 < R) :
    frontier (disk R) ⊆ closure (interior (disk R)) ∩ closure (interior (disk R)ᶜ) := by
  have hcl : IsClosed (disk R) := isClosed_le (by fun_prop) continuous_const
  intro q hq
  rw [frontier_disk_eq hR] at hq
  have hqeq : q.1 ^ 2 + q.2 ^ 2 = R ^ 2 := hq
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (1 / 2 : ℝ) (ε / (2 * R))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : ℝ × ℝ := ((1 - δ) * q.1, (1 - δ) * q.2)
    refine ⟨y, ?_, ?_⟩
    · have hopen : IsOpen {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < R ^ 2} :=
        isOpen_lt (f := fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) (by fun_prop) continuous_const
      have hsub : {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < R ^ 2} ⊆ disk R :=
        fun w (hw : w.1 ^ 2 + w.2 ^ 2 < R ^ 2) => show w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 from hw.le
      apply interior_maximal hsub hopen
      show ((1 - δ) * q.1) ^ 2 + ((1 - δ) * q.2) ^ 2 < R ^ 2
      have hsq : ((1 - δ) * q.1) ^ 2 + ((1 - δ) * q.2) ^ 2 = (1 - δ) ^ 2 * R ^ 2 := by
        calc ((1 - δ) * q.1) ^ 2 + ((1 - δ) * q.2) ^ 2 = (1 - δ) ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
          _ = (1 - δ) ^ 2 * R ^ 2 := by rw [hqeq]
      have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
      have h1d : (1 - δ) ^ 2 < 1 := by nlinarith
      nlinarith
    · rw [Prod.dist_eq, max_lt_iff]
      have hq1 : |q.1| ≤ R := by nlinarith [sq_abs q.1, sq_nonneg q.2]
      have hq2 : |q.2| ≤ R := by nlinarith [sq_abs q.2, sq_nonneg q.1]
      have hd1 : |q.1 - y.1| = δ * |q.1| := by
        have : q.1 - y.1 = δ * q.1 := by ring
        rw [this, abs_mul, abs_of_pos hδ]
      have hd2 : |q.2 - y.2| = δ * |q.2| := by
        have : q.2 - y.2 = δ * q.2 := by ring
        rw [this, abs_mul, abs_of_pos hδ]
      have hle : δ ≤ ε / (2 * R) := min_le_right _ _
      constructor
      · rw [Real.dist_eq, hd1]
        calc δ * |q.1| ≤ (ε / (2 * R)) * R := mul_le_mul hle hq1 (abs_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp
          _ < ε := by linarith
      · rw [Real.dist_eq, hd2]
        calc δ * |q.2| ≤ (ε / (2 * R)) * R := mul_le_mul hle hq2 (abs_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp
          _ < ε := by linarith
  · rw [hcl.isOpen_compl.interior_eq, closure_compl]
    intro hint
    have := (frontier_disk_eq hR ▸ hq : q ∈ frontier (disk R)).2
    exact this hint

lemma solidAngle_disk_polar_origin {R : ℝ} (hR : 0 ≤ R) {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle (disk R) p =
      ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
        r * ker p (r * Real.cos θ, r * Real.sin θ) := by
  rw [solidAngle_eq_setIntegral hp, ← integral_indicator (measurableSet_disk R)]
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hEq : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • Set.indicator (disk R) (ker p) (polarCoord.symm x) =
        Set.indicator (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi)
          (fun y : ℝ × ℝ => y.1 * ker p (y.1 * Real.cos y.2, y.1 * Real.sin y.2)) x := by
    intro x hx
    have hx1 : 0 < x.1 := hx.1
    have hsq : (x.1 * Real.cos x.2) ^ 2 + (x.1 * Real.sin x.2) ^ 2 = x.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq x.2; nlinarith
    simp only [polarCoord_symm_apply, smul_eq_mul, Set.indicator, disk, Set.mem_setOf_eq,
      Set.mem_prod, Set.mem_Ioc, hsq]
    by_cases hle : x.1 ≤ R
    · have hle2 : x.1 ^ 2 ≤ R ^ 2 := by nlinarith
      rw [if_pos hle2, if_pos ⟨⟨hx1, hle⟩, hx.2⟩]
    · have hgt2 : ¬ x.1 ^ 2 ≤ R ^ 2 := by push_neg at hle ⊢; nlinarith
      rw [if_neg hgt2, if_neg (fun hc => hle hc.1.2)]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi ∩ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi =
      Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi :=
    inter_eq_right.mpr (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)
  rw [hinter, Measure.volume_eq_prod]
  have hint : IntegrableOn (fun y : ℝ × ℝ => y.1 * ker p (y.1 * Real.cos y.2, y.1 * Real.sin y.2))
      (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hc : Continuous (fun y : ℝ × ℝ => y.1 * ker p (y.1 * Real.cos y.2, y.1 * Real.sin y.2)) := by
      have hkc := continuous_ker hp
      fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ hint]
  rw [← intervalIntegral.integral_of_le hR]
  congr 1; ext r
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

lemma solidAngle_disk_rot {R : ℝ} (hR : 0 ≤ R) {p : Eye} (hp : p 2 ≠ 0) :
    solidAngle (disk R) p = solidAngle (disk R) (eye (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) 0 |p 2|) := by
  have hp' : eye (Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) 0 |p 2| 2 ≠ 0 := abs_ne_zero.mpr hp
  rw [solidAngle_disk_polar_origin hR hp, solidAngle_disk_polar_origin hR hp']
  set ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  by_cases hρ : ρ = 0
  · have h0 : p 0 = 0 := by
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p 0 ^ 2 + p 1 ^ 2)]
      nlinarith
    have h1 : p 1 = 0 := by
      have : p 0 ^ 2 + p 1 ^ 2 = 0 := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p 0 ^ 2 + p 1 ^ 2)]
      nlinarith
    congr 1; ext r; congr 1; ext θ
    unfold ker; simp [eye_apply_0, eye_apply_1, eye_apply_2, h0, h1, hρ, abs_abs, sq_abs]
  · let φ := Complex.arg (⟨p 0, p 1⟩ : ℂ)
    have hcos : ρ * Real.cos φ = p 0 := by
      have hnorm : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ρ := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [ρ, sq]
      simpa [φ, hnorm] using Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
    have hsin : ρ * Real.sin φ = p 1 := by
      have hnorm : ‖(⟨p 0, p 1⟩ : ℂ)‖ = ρ := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [ρ, sq]
      simpa [φ, hnorm] using Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
    congr 1; ext r
    let g : ℝ → ℝ := fun θ => r * ker (eye ρ 0 |p 2|) (r * Real.cos θ, r * Real.sin θ)
    have hg_eq : ∀ θ, r * ker p (r * Real.cos θ, r * Real.sin θ) = g (θ - φ) := by
      intro θ
      unfold g ker
      simp only [eye_apply_0, eye_apply_1, eye_apply_2, abs_abs, sq_abs, sub_zero]
      congr 4
      have hcs : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ := Real.cos_sub θ φ
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ - φ)
      have hρ2 : p 0 ^ 2 + p 1 ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
      calc (r * Real.cos θ - p 0) ^ 2 + (r * Real.sin θ - p 1) ^ 2 + p 2 ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (p 0 ^ 2 + p 1 ^ 2)
            - 2 * r * (Real.cos θ * p 0 + Real.sin θ * p 1) + p 2 ^ 2 := by ring
        _ = r ^ 2 + ρ ^ 2 - 2 * r * (Real.cos θ * (ρ * Real.cos φ) + Real.sin θ * (ρ * Real.sin φ)) + p 2 ^ 2 := by
            rw [h1, hρ2, ← hcos, ← hsin]; ring
        _ = r ^ 2 * (Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2) + ρ ^ 2
            - 2 * r * ρ * Real.cos (θ - φ) + p 2 ^ 2 := by
            rw [h2, hcs]; ring
        _ = (r * Real.cos (θ - φ) - ρ) ^ 2 + (r * Real.sin (θ - φ)) ^ 2 + p 2 ^ 2 := by ring
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_comp_sub_right g φ]
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; unfold g ker; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hstep := hper.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    have h1 : -Real.pi - φ + 2 * Real.pi = Real.pi - φ := by ring
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h1, h2] at hstep
    exact hstep

lemma solidAngle_disk_scale {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {u : Eye} (hu : u 2 ≠ 0) :
    solidAngle (disk R) (r • u) = solidAngle (disk (R / r)) u := by
  have hru : (r • u) 2 ≠ 0 := by simp [mul_ne_zero hr.ne' hu]
  rw [solidAngle_eq_setIntegral hru, solidAngle_eq_setIntegral hu]
  have hsmul : r • disk (R / r) = disk R := by
    ext ⟨x, y⟩
    simp only [Set.mem_smul_set, disk, Set.mem_setOf_eq, Prod.smul_mk, smul_eq_mul]
    constructor
    · rintro ⟨⟨a, b⟩, hab, h1⟩
      have hx : r * a = x := congr_arg Prod.fst h1
      have hy : r * b = y := congr_arg Prod.snd h1
      subst hx; subst hy
      have hab' : a ^ 2 + b ^ 2 ≤ (R / r) ^ 2 := hab
      have : (r * a) ^ 2 + (r * b) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2) := by ring
      rw [this]
      calc r ^ 2 * (a ^ 2 + b ^ 2) ≤ r ^ 2 * (R / r) ^ 2 := mul_le_mul_of_nonneg_left hab' (by positivity)
        _ = R ^ 2 := by field_simp [hr.ne']
    · intro hxy
      refine ⟨(x / r, y / r), ?_, ?_⟩
      · show (x / r) ^ 2 + (y / r) ^ 2 ≤ (R / r) ^ 2
        have : (x / r) ^ 2 + (y / r) ^ 2 = (x ^ 2 + y ^ 2) / r ^ 2 := by ring
        rw [this, div_pow]
        exact div_le_div_of_nonneg_right hxy (by positivity)
      · ext <;> simp [mul_div_cancel₀ _ hr.ne']
  rw [← hsmul]
  have hcomp := MeasureTheory.Measure.setIntegral_comp_smul (μ := (volume : Measure (ℝ × ℝ)))
    (ker (r • u)) (disk (R / r)) hr.ne'
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfin, abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹)] at hcomp
  have hker : ∀ q : ℝ × ℝ, ker (r • u) (r • q) = (r ^ 2)⁻¹ * ker u q := by
    intro ⟨x, y⟩
    unfold ker
    simp only [PiLp.smul_apply, smul_eq_mul, Prod.smul_mk, abs_mul, abs_of_pos hr]
    have hsq : (r * x - r * u 0) ^ 2 + (r * y - r * u 1) ^ 2 + (r * u 2) ^ 2 =
        r ^ 2 * ((x - u 0) ^ 2 + (y - u 1) ^ 2 + (u 2) ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le, mul_pow]
    have hd : 0 < (Real.sqrt ((x - u 0) ^ 2 + (y - u 1) ^ 2 + (u 2) ^ 2)) ^ 3 := by
      have : 0 < (x - u 0) ^ 2 + (y - u 1) ^ 2 + (u 2) ^ 2 := by positivity
      positivity
    field_simp [hr.ne', hd.ne']
  have hEq : (∫ q in disk (R / r), ker (r • u) (r • q)) =
      (r ^ 2)⁻¹ * ∫ q in disk (R / r), ker u q := by
    simp_rw [hker]
    rw [integral_const_mul]
  rw [hEq, smul_eq_mul] at hcomp
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr.ne')) hcomp.symm

lemma disk_ray_strictAnti {R : ℝ} (hR : 0 < R) {u : Eye} (hu2 : u 2 ≠ 0) :
    StrictAntiOn (fun r : ℝ => solidAngle (disk R) (r • u)) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [solidAngle_disk_scale hR hr₁ hu2, solidAngle_disk_scale hR hr₂ hu2]
  have hRr : R / r₂ < R / r₁ := div_lt_div_of_pos_left hR hr₁ hlt
  have hRr2_pos : 0 < R / r₂ := div_pos hR hr₂
  have hsub : disk (R / r₂) ⊆ disk (R / r₁) := by
    intro w hw; show w.1 ^ 2 + w.2 ^ 2 ≤ (R / r₁) ^ 2
    have : (R / r₂) ^ 2 ≤ (R / r₁) ^ 2 := by nlinarith
    linarith [show w.1 ^ 2 + w.2 ^ 2 ≤ (R / r₂) ^ 2 from hw]
  rw [solidAngle_eq_setIntegral hu2, solidAngle_eq_setIntegral hu2]
  have hdiff : ∫ w in disk (R / r₁), ker u w =
      (∫ w in disk (R / r₂), ker u w) + (∫ w in disk (R / r₁) \ disk (R / r₂), ker u w) := by
    rw [← setIntegral_union disjoint_sdiff_self_right
          ((measurableSet_disk _).diff (measurableSet_disk _))
          (ker_integrableOn hu2 _) (ker_integrableOn hu2 _),
        union_sdiff_cancel hsub]
  have hpos : 0 < ∫ w in disk (R / r₁) \ disk (R / r₂), ker u w := by
    rw [← solidAngle_eq_setIntegral hu2]
    set rmid := (R / r₁ + R / r₂) / 2
    set rad := (R / r₁ - R / r₂) / 4
    have hrad : 0 < rad := by dsimp [rad]; linarith
    apply solidAngle_pos_of_ball hu2 hrad (x₀ := rmid) (y₀ := 0)
    intro w hw
    have hw1 : |w.1 - rmid| ≤ rad := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((w.1 - rmid) ^ 2) ≤ Real.sqrt ((w.1 - rmid) ^ 2 + (w.2 - 0) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hw
        _ = rad := Real.sqrt_sq hrad.le
    have hw2 : |w.2| ≤ rad := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (w.2 ^ 2) ≤ Real.sqrt ((w.1 - rmid) ^ 2 + (w.2 - 0) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hw
        _ = rad := Real.sqrt_sq hrad.le
    rw [abs_le] at hw1 hw2
    refine ⟨?_, ?_⟩
    · show w.1 ^ 2 + w.2 ^ 2 ≤ (R / r₁) ^ 2
      have h1 : w.1 ≤ rmid + rad := by linarith
      have h2 : 0 ≤ w.1 := by dsimp [rmid, rad] at hw1 ⊢; linarith
      have h3 : w.1 ^ 2 + w.2 ^ 2 ≤ (rmid + rad) ^ 2 + rad ^ 2 := by nlinarith
      have h4 : (rmid + rad) ^ 2 + rad ^ 2 ≤ (R / r₁) ^ 2 := by
        dsimp [rmid, rad]; nlinarith
      linarith
    · show ¬ (w.1 ^ 2 + w.2 ^ 2 ≤ (R / r₂) ^ 2)
      push_neg
      have h1 : R / r₂ < w.1 := by dsimp [rmid, rad] at hw1 ⊢; linarith
      nlinarith [sq_nonneg w.2]
  linarith

lemma disk_ray_unique {R q : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq2 : q < 2 * Real.pi)
    {u : Eye} (hu2 : u 2 ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ (r • u) ∈ levelSet (disk R) q := by
  let f : ℝ → ℝ := fun r => solidAngle (disk R) (r • u)
  have hf_eq : ∀ r > 0, f r = solidAngle (disk (R / r)) u := fun r hr => solidAngle_disk_scale hR hr hu2
  have hf_anti : StrictAntiOn f (Ioi 0) := disk_ray_strictAnti hR hu2
  have hf_cont : ContinuousOn f (Ioi 0) := by
    apply (continuousOn_solidAngle_of_bounded (measurableSet_disk R) (volume_disk_ne_top R)).comp
    · exact (continuous_id.smul continuous_const).continuousOn
    · intro r hr; simp [mul_ne_zero (ne_of_gt hr) hu2]
  have hf_lim0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi)) := by
    have hEq : f =ᶠ[nhdsWithin 0 (Ioi 0)] fun r => ∫ w, Set.indicator (disk (R / r)) (ker u) w := by
      refine eventually_nhdsWithin_of_forall fun r hr => ?_
      rw [hf_eq r hr, solidAngle_eq_setIntegral hu2, ← integral_indicator (measurableSet_disk _)]
    rw [tendsto_congr' hEq, ← integral_ker_univ hu2]
    apply tendsto_integral_filter_of_dominated_convergence (ker u)
    · exact eventually_nhdsWithin_of_forall fun r _ =>
        (continuous_ker hu2).aestronglyMeasurable.indicator (measurableSet_disk _)
    · exact eventually_nhdsWithin_of_forall fun r _ => ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => ker_nonneg u _) w)]
        exact Set.indicator_le_self' (fun _ _ => ker_nonneg u _) w
    · exact ker_integrable_univ hu2
    · refine ae_of_all _ fun w => ?_
      have hdiv : Tendsto (fun r : ℝ => R / r) (nhdsWithin 0 (Ioi 0)) atTop :=
        Tendsto.const_mul_atTop hR tendsto_inv_nhdsGT_zero
      have hev := hdiv.eventually (eventually_ge_atTop (Real.sqrt (w.1 ^ 2 + w.2 ^ 2) + 1))
      refine tendsto_const_nhds.congr' (hev.mono fun r hr => ?_)
      have hmem : w ∈ disk (R / r) := by
        show w.1 ^ 2 + w.2 ^ 2 ≤ (R / r) ^ 2
        have hsq := Real.sq_sqrt (by positivity : 0 ≤ w.1 ^ 2 + w.2 ^ 2)
        nlinarith [Real.sqrt_nonneg (w.1 ^ 2 + w.2 ^ 2)]
      simp [Set.indicator_of_mem hmem]
  have hf_limInf : Tendsto f atTop (nhds 0) := by
    have hEq : f =ᶠ[atTop] fun r => ∫ w, Set.indicator (disk (R / r)) (ker u) w := by
      refine eventually_atTop.mpr ⟨1, fun r hr => ?_⟩
      rw [hf_eq r (by linarith), solidAngle_eq_setIntegral hu2, ← integral_indicator (measurableSet_disk _)]
    rw [tendsto_congr' hEq, show (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) by simp]
    apply tendsto_integral_filter_of_dominated_convergence (ker u)
    · exact Filter.Eventually.of_forall fun r =>
        (continuous_ker hu2).aestronglyMeasurable.indicator (measurableSet_disk _)
    · exact Filter.Eventually.of_forall fun r => ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => ker_nonneg u _) w)]
        exact Set.indicator_le_self' (fun _ _ => ker_nonneg u _) w
    · exact ker_integrable_univ hu2
    · have hne0 : ∀ᵐ w : ℝ × ℝ ∂volume, w ≠ (0, 0) := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with w hw
      have hwpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
        by_contra h; push_neg at h
        have h1 : w.1 = 0 := by nlinarith
        have h2 : w.2 = 0 := by nlinarith
        exact hw (Prod.ext h1 h2)
      have hdiv : Tendsto (fun r : ℝ => R / r) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
      have hev := hdiv.eventually (Iio_mem_nhds (Real.sqrt_pos.mpr hwpos))
      refine tendsto_const_nhds.congr' (hev.and (eventually_gt_atTop 0) |>.mono fun r ⟨hr1, hr2⟩ => ?_)
      have hnmem : w ∉ disk (R / r) := by
        show ¬ (w.1 ^ 2 + w.2 ^ 2 ≤ (R / r) ^ 2)
        push_neg
        have hsq := Real.sq_sqrt hwpos.le
        have : 0 < R / r := div_pos hR hr2
        nlinarith [Real.sqrt_nonneg (w.1 ^ 2 + w.2 ^ 2)]
      simp [Set.indicator_of_notMem hnmem]
  obtain ⟨δ, hδ, hδ_prop⟩ := eventually_nhdsWithin_Ioi_zero (hf_lim0.eventually (Ioi_mem_nhds hq2))
  let r₁ := δ / 2
  have hr₁ : 0 < r₁ := half_pos hδ
  have hf₁ : q < f r₁ := hδ_prop r₁ hr₁ (half_lt_self hδ)
  obtain ⟨M, hM_prop⟩ := eventually_atTop.mp (hf_limInf.eventually (Iio_mem_nhds hq0))
  let r₂ := max (r₁ + 1) M
  have hr₁₂ : r₁ ≤ r₂ := le_trans (by linarith) (le_max_left _ _)
  have hf₂ : f r₂ < q := hM_prop r₂ (le_max_right _ _)
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc' hr₁₂ (hf_cont.mono fun x hx => lt_of_lt_of_le hr₁ hx.1)
    ⟨hf₂.le, hf₁.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_mem.1
  refine ⟨r, ⟨hr_pos, fun h0 => absurd h0 (by simp [mul_ne_zero hr_pos.ne' hu2]), hfr⟩, ?_⟩
  intro r' ⟨hr'_pos, _, hfr'⟩
  exact hf_anti.injOn hr'_pos hr_pos (hfr'.trans hfr.symm)

lemma solidAngle_disk_axis {R z : ℝ} (hR : 0 ≤ R) (hz : 0 < z) :
    solidAngle (disk R) (eye 0 0 z) = 2 * Real.pi * (1 - z / Real.sqrt (R ^ 2 + z ^ 2)) := by
  have hEq : disk R = {q : ℝ × ℝ | (q.1 - 0) ^ 2 + (q.2 - 0) ^ 2 ≤ R ^ 2} := by
    ext q; simp [disk]
  rw [hEq, solidAngle_disk_centered hz.ne' hR, abs_of_pos hz]

lemma disk_axis_iff {R q z : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq2 : q < 2 * Real.pi) (hz : 0 < z) :
    eye 0 0 z ∈ levelSet (disk R) q ↔
      z = R * (2 * Real.pi - q) / Real.sqrt (q * (4 * Real.pi - q)) := by
  have hq4 : 0 < q * (4 * Real.pi - q) := mul_pos hq0 (by linarith)
  have hsq : Real.sqrt (q * (4 * Real.pi - q)) ^ 2 = q * (4 * Real.pi - q) := Real.sq_sqrt hq4.le
  constructor
  · intro ⟨_, hΩ⟩
    rw [solidAngle_disk_axis hR.le hz] at hΩ
    have h1 : z / Real.sqrt (R ^ 2 + z ^ 2) = (2 * Real.pi - q) / (2 * Real.pi) := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi] at hΩ ⊢
      linarith
    have h2 : z * (2 * Real.pi) = (2 * Real.pi - q) * Real.sqrt (R ^ 2 + z ^ 2) := by
      have hs : Real.sqrt (R ^ 2 + z ^ 2) ≠ 0 := by positivity
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hs, hpi] at h1
      linarith
    have h3 : (z * (2 * Real.pi)) ^ 2 = ((2 * Real.pi - q) * Real.sqrt (R ^ 2 + z ^ 2)) ^ 2 := by rw [h2]
    have h3' : z ^ 2 * (2 * Real.pi) ^ 2 = (2 * Real.pi - q) ^ 2 * (R ^ 2 + z ^ 2) := by
      calc z ^ 2 * (2 * Real.pi) ^ 2 = (z * (2 * Real.pi)) ^ 2 := by ring
        _ = ((2 * Real.pi - q) * Real.sqrt (R ^ 2 + z ^ 2)) ^ 2 := h3
        _ = (2 * Real.pi - q) ^ 2 * Real.sqrt (R ^ 2 + z ^ 2) ^ 2 := by ring
        _ = (2 * Real.pi - q) ^ 2 * (R ^ 2 + z ^ 2) := by rw [Real.sq_sqrt (by positivity)]
    have h4 : z ^ 2 * (q * (4 * Real.pi - q)) = (R * (2 * Real.pi - q)) ^ 2 := by linarith [h3']
    have h5 : (z * Real.sqrt (q * (4 * Real.pi - q))) ^ 2 = (R * (2 * Real.pi - q)) ^ 2 := by
      rw [mul_pow, hsq]; exact h4
    have hlhs : 0 ≤ z * Real.sqrt (q * (4 * Real.pi - q)) := by positivity
    have hrhs : 0 ≤ R * (2 * Real.pi - q) := mul_nonneg hR.le (by linarith)
    have h6 : z * Real.sqrt (q * (4 * Real.pi - q)) = R * (2 * Real.pi - q) := by nlinarith
    exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hq4).ne' h6
  · intro hz_eq
    refine ⟨fun h0 => absurd h0 hz.ne', ?_⟩
    rw [solidAngle_disk_axis hR.le hz, hz_eq]
    have hrad : R ^ 2 + (R * (2 * Real.pi - q) / Real.sqrt (q * (4 * Real.pi - q))) ^ 2 =
        (R * (2 * Real.pi) / Real.sqrt (q * (4 * Real.pi - q))) ^ 2 := by
      rw [div_pow (R * (2 * Real.pi - q)), div_pow (R * (2 * Real.pi)), hsq]
      rw [← mul_div_cancel_right₀ (R ^ 2) hq4.ne', ← add_div]
      congr 1; ring
    have hnn : 0 ≤ R * (2 * Real.pi) / Real.sqrt (q * (4 * Real.pi - q)) := by
      have : 0 < Real.sqrt (q * (4 * Real.pi - q)) := Real.sqrt_pos.mpr hq4
      positivity
    rw [hrad, Real.sqrt_sq hnn]
    have hs : Real.sqrt (q * (4 * Real.pi - q)) ≠ 0 := (Real.sqrt_pos.mpr hq4).ne'
    have hdiv : (R * (2 * Real.pi - q) / Real.sqrt (q * (4 * Real.pi - q))) /
        (R * (2 * Real.pi) / Real.sqrt (q * (4 * Real.pi - q))) =
        (2 * Real.pi - q) / (2 * Real.pi) := by
      rw [div_div_div_cancel_right₀ hs, mul_div_mul_left _ _ hR.ne']
    rw [hdiv, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    ring

lemma solidAngle_halfPlane_eq {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    ∫ q in {q : ℝ × ℝ | q.1 ≤ 0}, ker (eye (Real.cos α) 0 (Real.sin α)) q = 2 * α := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hp : eye (Real.cos α) 0 (Real.sin α) 2 ≠ 0 := hsin.ne'
  have hset : {q : ℝ × ℝ | q.1 ≤ 0} = Iic (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨u, v⟩; simp
  rw [hset, Measure.volume_eq_prod]
  rw [setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using ker_integrableOn hp _)]
  have hinner : ∀ u : ℝ, ∫ v : ℝ, ker (eye (Real.cos α) 0 (Real.sin α)) (u, v) =
      2 * Real.sin α / ((u - Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by
    intro u
    set d := (u - Real.cos α) ^ 2 + (Real.sin α) ^ 2
    have hd : 0 < d := by positivity
    have hEq : (fun v => ker (eye (Real.cos α) 0 (Real.sin α)) (u, v)) =
        fun v => Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3 := by
      ext v; unfold ker; simp [eye_apply_0, eye_apply_1, eye_apply_2, abs_of_pos hsin, d]
      congr 3; ring
    rw [hEq]
    let F : ℝ → ℝ := fun v => Real.sin α * ((v - 0) / Real.sqrt ((v - 0) ^ 2 + d)) / d
    have hderiv : ∀ v, HasDerivAt F (Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3) v :=
      fun v => sliceDeriv 0 d (Real.sin α) v hd
    have hlim_top : Tendsto F atTop (nhds (Real.sin α / d)) := by
      have hratio : Tendsto (fun v : ℝ => v / Real.sqrt (v ^ 2 + d)) atTop (nhds 1) := by
        have h1 : Tendsto (fun v : ℝ => (1 : ℝ) / Real.sqrt (1 + d / v ^ 2)) atTop (nhds 1) := by
          have hp2 : Tendsto (fun v : ℝ => v ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
          have ht : Tendsto (fun v : ℝ => 1 + d / v ^ 2) atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hp2)
          have hs : Tendsto (fun v : ℝ => Real.sqrt (1 + d / v ^ 2)) atTop (nhds 1) := by
            simpa using ht.sqrt
          have hd1 : Tendsto (fun v : ℝ => (1 : ℝ) / Real.sqrt (1 + d / v ^ 2)) atTop (nhds (1 / 1)) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div hs one_ne_zero
          simpa using hd1
        refine h1.congr' (eventually_atTop.mpr ⟨1, fun v hv => ?_⟩)
        dsimp only
        have hv0 : 0 < v := by linarith
        have hsq : v ^ 2 + d = v ^ 2 * (1 + d / v ^ 2) := by field_simp [hv0.ne']
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hv0.le]
        field_simp [hv0.ne']
      simpa [F] using (hratio.const_mul (Real.sin α)).div_const d
    have hlim_bot : Tendsto F atBot (nhds (-Real.sin α / d)) := by
      have hodd : ∀ v, F (-v) = -F v := by intro v; simp [F]; ring
      have hneg := (hlim_top.neg).comp tendsto_neg_atBot_atTop
      rw [neg_div]
      refine hneg.congr fun v => ?_
      simp [Function.comp, hodd]
    have hint : Integrable (fun v => Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3) volume := by
      have h1 : IntegrableOn (fun v => Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3) (Ioi 0) volume :=
        integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by
          unfold F
          apply Continuous.div (Continuous.mul continuous_const (Continuous.div (by fun_prop) (by fun_prop) (fun v => by positivity))) continuous_const (fun _ => hd.ne')))
          (fun v _ => hderiv v) (fun v _ => by positivity) hlim_top
      have h2 : IntegrableOn (fun v => Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3) (Iic 0) volume := by
        have hcomp : IntegrableOn (fun v => Real.sin α / (Real.sqrt (((-v) - 0) ^ 2 + d)) ^ 3) (Ici 0) volume := by
          have : (fun v => Real.sin α / (Real.sqrt (((-v) - 0) ^ 2 + d)) ^ 3) =
              (fun v => Real.sin α / (Real.sqrt ((v - 0) ^ 2 + d)) ^ 3) := by ext v; simp
          rw [this]
          exact h1.congr_set_ae Ioi_ae_eq_Ici.symm
        have hneg := hcomp.comp_neg
        have hpre : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext x; simp
        simpa [hpre] using hneg
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact h2.union h1
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top]
    ring
  simp_rw [Measure.restrict_univ, hinner]
  let G : ℝ → ℝ := fun u => 2 * Real.arctan ((u - Real.cos α) / Real.sin α)
  have hG_deriv : ∀ u, HasDerivAt G (2 * Real.sin α / ((u - Real.cos α) ^ 2 + (Real.sin α) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t => (t - Real.cos α) / Real.sin α) (1 / Real.sin α) u :=
      ((hasDerivAt_id' u).sub_const (Real.cos α)).div_const (Real.sin α)
    have h2 := h1.arctan.const_mul 2
    refine h2.congr_deriv ?_
    have hd : (u - Real.cos α) ^ 2 + (Real.sin α) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + ((u - Real.cos α) / Real.sin α) ^ 2 ≠ 0 := by positivity
    field_simp [hsin.ne', hd, hd2]
    ring
  have hG_lim : Tendsto G atBot (nhds (-Real.pi)) := by
    have hlin : Tendsto (fun u => (u - Real.cos α) / Real.sin α) atBot atBot :=
      (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hsin
    have harc := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin).const_mul 2
    have hval : 2 * -(Real.pi / 2) = -Real.pi := by ring
    rwa [hval] at harc
  have hG_int : IntegrableOn (fun u => 2 * Real.sin α / ((u - Real.cos α) ^ 2 + (Real.sin α) ^ 2)) (Iic 0) volume := by
    have hcont : ContinuousWithinAt (fun u => -G (-u)) (Ici 0) 0 := by
      apply Continuous.continuousWithinAt; unfold G; fun_prop
    have hderiv' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -G (-t))
        (2 * Real.sin α / ((-u - Real.cos α) ^ 2 + (Real.sin α) ^ 2)) u := by
      intro u _
      have h1 := ((hG_deriv (-u)).comp u (hasDerivAt_neg u)).neg
      refine h1.congr_deriv ?_
      ring
    have hlim' : Tendsto (fun t => -G (-t)) atTop (nhds Real.pi) := by
      have := (hG_lim.comp tendsto_neg_atTop_atBot).neg
      simpa using this
    have hIoi := integrableOn_Ioi_deriv_of_nonneg hcont hderiv' (fun u _ => by positivity) hlim'
    have hIci := hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg := hIci.comp_neg
    have hpre : (Neg.neg ⁻¹' Ici (0 : ℝ)) = Iic 0 := by ext x; simp
    simpa [hpre] using hneg
  rw [integral_Iic_of_hasDerivAt_of_tendsto (Continuous.continuousWithinAt (by unfold G; fun_prop))
      (fun u _ => hG_deriv u) hG_int hG_lim]
  have hG0 : G 0 = 2 * α - Real.pi := by
    unfold G
    have htan : (0 - Real.cos α) / Real.sin α = Real.tan (α - Real.pi / 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
      ring
    rw [htan, Real.arctan_tan (by linarith) (by linarith)]
    ring
  rw [hG0]; ring

lemma solidAngle_disk_rim_tendsto {R α : ℝ} (hR : 0 < R) (hα0 : 0 < α) (hαpi : α < Real.pi) :
    Tendsto (fun ε : ℝ => solidAngle (disk R) (eye (R + ε * Real.cos α) 0 (ε * Real.sin α)))
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * α)) := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  let p₀ := eye (Real.cos α) 0 (Real.sin α)
  have hp₀ : p₀ 2 ≠ 0 := hsin.ne'
  have hchange : ∀ ε > 0,
      solidAngle (disk R) (eye (R + ε * Real.cos α) 0 (ε * Real.sin α)) =
        ∫ q, Set.indicator {q : ℝ × ℝ | (R + ε * q.1) ^ 2 + (ε * q.2) ^ 2 ≤ R ^ 2} (ker p₀) q := by
    intro ε hε
    have hpε : eye (R + ε * Real.cos α) 0 (ε * Real.sin α) 2 ≠ 0 := mul_ne_zero hε.ne' hsin.ne'
    rw [solidAngle_eq_setIntegral hpε, ← integral_indicator (measurableSet_disk R)]
    have hshift : ∫ q, Set.indicator (disk R) (ker (eye (R + ε * Real.cos α) 0 (ε * Real.sin α))) q =
        ∫ q, Set.indicator (disk R) (ker (eye (R + ε * Real.cos α) 0 (ε * Real.sin α))) (q + (R, 0)) :=
      (integral_add_right_eq_self _ (R, 0)).symm
    rw [hshift]
    have hcomp := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ)))
      (fun q => Set.indicator (disk R) (ker (eye (R + ε * Real.cos α) 0 (ε * Real.sin α))) (q + (R, 0))) ε
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hfin, abs_of_pos (by positivity : 0 < (ε ^ 2)⁻¹), smul_eq_mul] at hcomp
    have hEq : ∀ q : ℝ × ℝ,
        Set.indicator (disk R) (ker (eye (R + ε * Real.cos α) 0 (ε * Real.sin α))) (ε • q + (R, 0)) =
          (ε ^ 2)⁻¹ * Set.indicator {q : ℝ × ℝ | (R + ε * q.1) ^ 2 + (ε * q.2) ^ 2 ≤ R ^ 2} (ker p₀) q := by
      intro ⟨u, v⟩
      simp only [Set.indicator, disk, Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_zero]
      have hcond : (ε * u + R) ^ 2 + (ε * v) ^ 2 ≤ R ^ 2 ↔ (R + ε * u) ^ 2 + (ε * v) ^ 2 ≤ R ^ 2 := by
        constructor <;> intro h <;> linarith
      by_cases hc : (R + ε * u) ^ 2 + (ε * v) ^ 2 ≤ R ^ 2
      · rw [if_pos (hcond.mpr hc), if_pos hc]
        unfold ker p₀
        simp only [eye_apply_0, eye_apply_1, eye_apply_2, sub_zero, abs_mul, abs_of_pos hε, abs_of_pos hsin]
        have hsq : (ε * u + R - (R + ε * Real.cos α)) ^ 2 + (ε * v) ^ 2 + (ε * Real.sin α) ^ 2 =
            ε ^ 2 * ((u - Real.cos α) ^ 2 + v ^ 2 + (Real.sin α) ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le, mul_pow]
        have hd : 0 < (Real.sqrt ((u - Real.cos α) ^ 2 + v ^ 2 + (Real.sin α) ^ 2)) ^ 3 := by
          have : 0 < (u - Real.cos α) ^ 2 + v ^ 2 + (Real.sin α) ^ 2 := by positivity
          positivity
        field_simp [hε.ne', hd.ne']
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring
    simp_rw [hEq, integral_const_mul] at hcomp
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hε.ne')) hcomp.symm
  have hchange' : (fun ε : ℝ => solidAngle (disk R) (eye (R + ε * Real.cos α) 0 (ε * Real.sin α))) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε : ℝ => ∫ q, Set.indicator {q : ℝ × ℝ | (R + ε * q.1) ^ 2 + (ε * q.2) ^ 2 ≤ R ^ 2} (ker p₀) q :=
    eventually_nhdsWithin_of_forall hchange
  rw [← solidAngle_halfPlane_eq hα0 hαpi, ← integral_indicator (isClosed_le continuous_fst continuous_const).measurableSet]
  rw [tendsto_congr' hchange']
  apply tendsto_integral_filter_of_dominated_convergence (ker p₀)
  · refine eventually_nhdsWithin_of_forall fun ε _ => ?_
    exact (continuous_ker hp₀).aestronglyMeasurable.indicator
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  · refine eventually_nhdsWithin_of_forall fun ε _ => ae_of_all _ fun q => ?_
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => ker_nonneg p₀ _) q)]
    exact Set.indicator_le_self' (fun _ _ => ker_nonneg p₀ _) q
  · exact ker_integrable_univ hp₀
  · have hne0 : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ 0 := by
      have hmeas : volume {q : ℝ × ℝ | q.1 = 0} = 0 := by
        have hEq : {q : ℝ × ℝ | q.1 = 0} = ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) := by ext ⟨u, v⟩; simp
        rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      rwa [ae_iff, show {q : ℝ × ℝ | ¬ q.1 ≠ 0} = {q : ℝ × ℝ | q.1 = 0} by ext; simp]
    filter_upwards [hne0] with ⟨u, v⟩ hu
    rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
    · have hcont : ContinuousAt (fun ε : ℝ => 2 * R * u + ε * (u ^ 2 + v ^ 2)) 0 := by fun_prop
      have hlim : Tendsto (fun ε : ℝ => 2 * R * u + ε * (u ^ 2 + v ^ 2))
          (nhdsWithin 0 (Ioi 0)) (nhds (2 * R * u)) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev := hlim.eventually (Iio_mem_nhds (show 2 * R * u < 0 by nlinarith))
      refine tendsto_const_nhds.congr' ((hev.and self_mem_nhdsWithin).mono fun ε ⟨hε1, hε2⟩ => ?_)
      dsimp only
      have hmem : (R + ε * u) ^ 2 + (ε * v) ^ 2 ≤ R ^ 2 := by
        have : (R + ε * u) ^ 2 + (ε * v) ^ 2 - R ^ 2 = ε * (2 * R * u + ε * (u ^ 2 + v ^ 2)) := by ring
        have hprod : ε * (2 * R * u + ε * (u ^ 2 + v ^ 2)) < 0 := mul_neg_of_pos_of_neg hε2 hε1
        linarith
      rw [Set.indicator_of_mem (show (u, v) ∈ {q : ℝ × ℝ | (R + ε * q.1) ^ 2 + (ε * q.2) ^ 2 ≤ R ^ 2} from hmem),
          Set.indicator_of_mem (show (u, v) ∈ {q : ℝ × ℝ | q.1 ≤ 0} from hu_neg.le)]
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε => ?_)
      dsimp only
      have hnmem : ¬ ((R + ε * u) ^ 2 + (ε * v) ^ 2 ≤ R ^ 2) := by
        push_neg
        have hε' : 0 < ε := hε
        have : (R + ε * u) ^ 2 + (ε * v) ^ 2 - R ^ 2 = ε * (2 * R * u + ε * (u ^ 2 + v ^ 2)) := by ring
        have h1 : 0 < 2 * R * u + ε * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg u, sq_nonneg v]
        have hpos : 0 < ε * (2 * R * u + ε * (u ^ 2 + v ^ 2)) := mul_pos hε' h1
        linarith
      rw [Set.indicator_of_notMem (show (u, v) ∉ {q : ℝ × ℝ | (R + ε * q.1) ^ 2 + (ε * q.2) ^ 2 ≤ R ^ 2} from hnmem),
          Set.indicator_of_notMem (show (u, v) ∉ {q : ℝ × ℝ | q.1 ≤ 0} from by simp; linarith)]

/-! Section 4: Paxton's exact elliptic-integral formula for the disk -/

noncomputable def paxS2 (R ρ t : ℝ) : ℝ := (R + ρ) ^ 2 - 4 * R * ρ * (Real.sin t) ^ 2
noncomputable def paxS (R ρ t : ℝ) : ℝ := Real.sqrt (paxS2 R ρ t)
noncomputable def paxPhi (R ρ t : ℝ) : ℝ :=
  Real.pi - ∫ τ in (0 : ℝ)..t, (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ τ)

lemma paxS2_eq_cos (R ρ t : ℝ) :
    paxS2 R ρ t = R ^ 2 + ρ ^ 2 + 2 * R * ρ * Real.cos (2 * t) := by
  unfold paxS2
  have hcos : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith

lemma paxS2_eq_sum_sq (R ρ t : ℝ) :
    paxS2 R ρ t = (-R * Real.cos (2 * t) - ρ) ^ 2 + (R * Real.sin (2 * t)) ^ 2 := by
  rw [paxS2_eq_cos]
  have h1 := Real.cos_sq_add_sin_sq (2 * t)
  nlinarith

lemma paxS2_ge_sq_sub {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (t : ℝ) :
    (R - ρ) ^ 2 ≤ paxS2 R ρ t := by
  unfold paxS2
  have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hmul : 0 ≤ R * ρ := mul_nonneg hR hρ
  nlinarith

lemma paxS2_pos {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) (t : ℝ) :
    0 < paxS2 R ρ t := by
  have hge := paxS2_ge_sq_sub hR hρ t
  have hpos : 0 < (R - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  linarith

lemma paxS_pos {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) (t : ℝ) :
    0 < paxS R ρ t :=
  Real.sqrt_pos.mpr (paxS2_pos hR hρ hne t)

lemma continuous_paxS2 (R ρ : ℝ) : Continuous (paxS2 R ρ) := by
  unfold paxS2; fun_prop

lemma continuous_paxPhi_deriv {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) :
    Continuous (fun τ => 1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ τ) := by
  apply Continuous.add continuous_const
  apply Continuous.div continuous_const (continuous_paxS2 R ρ)
  intro τ; exact (paxS2_pos hR hρ hne τ).ne'

lemma hasDerivAt_paxPhi {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) (t : ℝ) :
    HasDerivAt (paxPhi R ρ) (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) t := by
  have hc := continuous_paxPhi_deriv hR hρ hne
  have hi : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ τ))
      (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact ((hasDerivAt_const t Real.pi).sub hi).congr_deriv (by ring)

lemma paxPhi_cos_sin {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hne : ρ ≠ R) (t : ℝ) :
    Real.cos (paxPhi R ρ t) = (-R * Real.cos (2 * t) - ρ) / paxS R ρ t ∧
    Real.sin (paxPhi R ρ t) = R * Real.sin (2 * t) / paxS R ρ t := by
  let u : ℝ → ℝ := fun τ => (-R * Real.cos (2 * τ) - ρ) / paxS R ρ τ
  let v : ℝ → ℝ := fun τ => R * Real.sin (2 * τ) / paxS R ρ τ
  have huv_sq : ∀ τ, u τ ^ 2 + v τ ^ 2 = 1 := by
    intro τ
    have hsq : paxS R ρ τ ^ 2 = paxS2 R ρ τ := Real.sq_sqrt (paxS2_pos hR.le hρ.le hne τ).le
    unfold u v
    rw [div_pow, div_pow, ← add_div, hsq, ← paxS2_eq_sum_sq, div_self (paxS2_pos hR.le hρ.le hne τ).ne']
  have hF_deriv : ∀ τ, HasDerivAt (fun s => u s * Real.cos (paxPhi R ρ s) + v s * Real.sin (paxPhi R ρ s)) 0 τ := by
    intro τ
    have hs2 := paxS2_pos hR.le hρ.le hne τ
    have hs := paxS_pos hR.le hρ.le hne τ
    have hsq : paxS R ρ τ ^ 2 = paxS2 R ρ τ := Real.sq_sqrt hs2.le
    have h2t : HasDerivAt (fun s : ℝ => 2 * s) 2 τ := by simpa using (hasDerivAt_id' τ).const_mul 2
    have hcos2 : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * τ) * 2) τ :=
      (Real.hasDerivAt_cos (2 * τ)).comp τ h2t
    have hsin2 : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * τ) * 2) τ :=
      (Real.hasDerivAt_sin (2 * τ)).comp τ h2t
    have hX : HasDerivAt (fun s => -R * Real.cos (2 * s) - ρ) (2 * R * Real.sin (2 * τ)) τ :=
      ((hcos2.const_mul (-R)).sub_const ρ).congr_deriv (by ring)
    have hY : HasDerivAt (fun s => R * Real.sin (2 * s)) (2 * R * Real.cos (2 * τ)) τ :=
      (hsin2.const_mul R).congr_deriv (by ring)
    have hs2_d : HasDerivAt (paxS2 R ρ) (-4 * R * ρ * Real.sin (2 * τ)) τ := by
      have hEq : paxS2 R ρ = fun s => R ^ 2 + ρ ^ 2 + 2 * R * ρ * Real.cos (2 * s) := funext (paxS2_eq_cos R ρ)
      rw [hEq]
      exact ((hcos2.const_mul (2 * R * ρ)).const_add (R ^ 2 + ρ ^ 2)).congr_deriv (by ring)
    have hs_d : HasDerivAt (paxS R ρ) (-2 * R * ρ * Real.sin (2 * τ) / paxS R ρ τ) τ :=
      (hs2_d.sqrt hs2.ne').congr_deriv (by
        rw [show Real.sqrt (paxS2 R ρ τ) = paxS R ρ τ from rfl]
        field_simp [hs.ne']; ring)
    have hu_d : HasDerivAt u (((2 * R * Real.sin (2 * τ)) * paxS R ρ τ -
        (-R * Real.cos (2 * τ) - ρ) * (-2 * R * ρ * Real.sin (2 * τ) / paxS R ρ τ)) / paxS R ρ τ ^ 2) τ :=
      hX.div hs_d hs.ne'
    have hv_d : HasDerivAt v (((2 * R * Real.cos (2 * τ)) * paxS R ρ τ -
        (R * Real.sin (2 * τ)) * (-2 * R * ρ * Real.sin (2 * τ) / paxS R ρ τ)) / paxS R ρ τ ^ 2) τ :=
      hY.div hs_d hs.ne'
    have hΦ_d := hasDerivAt_paxPhi hR.le hρ.le hne τ
    have hcosΦ := (Real.hasDerivAt_cos (paxPhi R ρ τ)).comp τ hΦ_d
    have hsinΦ := (Real.hasDerivAt_sin (paxPhi R ρ τ)).comp τ hΦ_d
    have htot := (hu_d.mul hcosΦ).add (hv_d.mul hsinΦ)
    refine htot.congr_deriv ?_
    have htrig : Real.cos (2 * τ) ^ 2 + Real.sin (2 * τ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * τ)
    have hdef : paxS2 R ρ τ = R ^ 2 + ρ ^ 2 + 2 * R * ρ * Real.cos (2 * τ) := paxS2_eq_cos R ρ τ
    have hmul_s : paxS R ρ τ * paxS R ρ τ = paxS2 R ρ τ := by rw [← sq, hsq]
    have hc_zero :
        ((2 * R * Real.sin (2 * τ)) * paxS R ρ τ -
          (-R * Real.cos (2 * τ) - ρ) * (-2 * R * ρ * Real.sin (2 * τ) / paxS R ρ τ)) / paxS R ρ τ ^ 2 +
        v τ * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ τ)) = 0 := by
      unfold v
      field_simp [hs.ne', hs2.ne']
      rw [hsq, hdef]
      ring
    have hs_zero :
        ((2 * R * Real.cos (2 * τ)) * paxS R ρ τ -
          (R * Real.sin (2 * τ)) * (-2 * R * ρ * Real.sin (2 * τ) / paxS R ρ τ)) / paxS R ρ τ ^ 2 -
        u τ * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ τ)) = 0 := by
      unfold u
      rw [← hsq]
      field_simp [hs.ne']
      rw [hsq, hdef]
      linear_combination 2 * R ^ 2 * ρ * htrig
    dsimp only [Function.comp]
    linear_combination Real.cos (paxPhi R ρ τ) * hc_zero + Real.sin (paxPhi R ρ τ) * hs_zero
  have hF_const := is_const_of_deriv_eq_zero
    (fun τ => (hF_deriv τ).differentiableAt)
    (fun τ => (hF_deriv τ).deriv) t 0
  have hF0 : u 0 * Real.cos (paxPhi R ρ 0) + v 0 * Real.sin (paxPhi R ρ 0) = 1 := by
    have hs0 : paxS R ρ 0 = R + ρ := by
      unfold paxS paxS2; simp [Real.sqrt_sq (by linarith : 0 ≤ R + ρ)]
    have hΦ0 : paxPhi R ρ 0 = Real.pi := by unfold paxPhi; simp
    unfold u v
    rw [hs0, hΦ0, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
    have hRp : R + ρ ≠ 0 := by linarith
    field_simp [hRp]; ring
  have hFt : u t * Real.cos (paxPhi R ρ t) + v t * Real.sin (paxPhi R ρ t) = 1 := hF_const.trans hF0
  have hsum0 : (Real.cos (paxPhi R ρ t) - u t) ^ 2 + (Real.sin (paxPhi R ρ t) - v t) ^ 2 = 0 := by
    have h1 := Real.cos_sq_add_sin_sq (paxPhi R ρ t)
    have h2 := huv_sq t
    linarith [show (Real.cos (paxPhi R ρ t) - u t) ^ 2 + (Real.sin (paxPhi R ρ t) - v t) ^ 2 =
      (Real.cos (paxPhi R ρ t) ^ 2 + Real.sin (paxPhi R ρ t) ^ 2) + (u t ^ 2 + v t ^ 2)
      - 2 * (u t * Real.cos (paxPhi R ρ t) + v t * Real.sin (paxPhi R ρ t)) by ring]
  exact ⟨by nlinarith [sq_nonneg (Real.sin (paxPhi R ρ t) - v t)],
         by nlinarith [sq_nonneg (Real.cos (paxPhi R ρ t) - u t)]⟩

lemma solidAngle_disk_polar_shifted {R ρ h : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hh : 0 < h) :
    solidAngle (disk R) (eye ρ 0 h) =
      2 * ∫ φ in (0 : ℝ)..Real.pi,
        ∫ s in Ioi (0 : ℝ),
          Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
            (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) s := by
  rw [solidAngle_eq_setIntegral (show eye ρ 0 h 2 ≠ 0 from hh.ne')]
  rw [← integral_indicator (measurableSet_disk R)]
  have hshift : ∫ q, Set.indicator (disk R) (ker (eye ρ 0 h)) q =
      ∫ q, Set.indicator (disk R) (ker (eye ρ 0 h)) (q + (ρ, 0)) :=
    (integral_add_right_eq_self _ (ρ, 0)).symm
  rw [hshift, ← integral_comp_polarCoord_symm, polarCoord_target]
  let F : ℝ × ℝ → ℝ := fun x =>
    Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos x.2 * s + ρ ^ 2 ≤ R ^ 2}
      (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) x.1
  have hEq : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • Set.indicator (disk R) (ker (eye ρ 0 h)) (polarCoord.symm x + (ρ, 0)) = F x := by
    intro ⟨s, φ⟩ hx
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hsq1 : (s * Real.cos φ + ρ) ^ 2 + (s * Real.sin φ + 0) ^ 2 =
        s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 := by nlinarith
    have hsq2 : (s * Real.cos φ + ρ - ρ) ^ 2 + (s * Real.sin φ + 0 - 0) ^ 2 + h ^ 2 =
        s ^ 2 + h ^ 2 := by nlinarith
    simp only [polarCoord_symm_apply, Prod.mk_add_mk, smul_eq_mul, Set.indicator, disk,
      Set.mem_setOf_eq, F, hsq1]
    by_cases hc : s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2
    · rw [if_pos hc, if_pos hc]
      unfold ker
      simp only [eye_apply_0, eye_apply_1, eye_apply_2, abs_of_pos hh, hsq2]
      ring
    · rw [if_neg hc, if_neg hc]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [Measure.volume_eq_prod]
  have hF_int : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hdom : IntegrableOn (fun x : ℝ × ℝ => h * x.1 / (Real.sqrt (x.1 ^ 2 + h ^ 2)) ^ 3)
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      have h1 := integrableOn_radial_Ioi hh
      have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const measure_Ioo_lt_top.ne
      have h3 := h1.mul_prod h2
      rw [IntegrableOn, ← Measure.prod_restrict]
      simpa [mul_one] using h3
    refine hdom.mono' ?_ ?_
    · have hm : MeasurableSet {x : ℝ × ℝ | x.1 ^ 2 + 2 * ρ * Real.cos x.2 * x.1 + ρ ^ 2 ≤ R ^ 2} :=
        (isClosed_le (by fun_prop) continuous_const).measurableSet
      have hF_eq : F = Set.indicator {x : ℝ × ℝ | x.1 ^ 2 + 2 * ρ * Real.cos x.2 * x.1 + ρ ^ 2 ≤ R ^ 2}
          (fun x : ℝ × ℝ => h * x.1 / (Real.sqrt (x.1 ^ 2 + h ^ 2)) ^ 3) := by
        ext ⟨s, φ⟩; simp [F, Set.indicator]
      rw [hF_eq]
      exact (Continuous.aestronglyMeasurable (by
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro x; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')).indicator hm
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with ⟨s, φ⟩ hx
      have hs0 : 0 < s := hx.1
      have hpos_val : 0 ≤ h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3 := by positivity
      have hnn : 0 ≤ F (s, φ) := by
        dsimp only [F]; by_cases hc : s ∈ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
        · rw [Set.indicator_of_mem hc]; exact hpos_val
        · rw [Set.indicator_of_notMem hc]
      rw [Real.norm_of_nonneg hnn]
      dsimp only [F]
      by_cases hc : s ∈ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
      · rw [Set.indicator_of_mem hc]
      · rw [Set.indicator_of_notMem hc]; exact hpos_val
  rw [setIntegral_prod F hF_int]
  have hF_prod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict]
  rw [integral_integral_swap hF_prod]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  let g : ℝ → ℝ := fun φ => ∫ s in Ioi (0 : ℝ), F (s, φ)
  have hg_even : ∀ φ, g (-φ) = g φ := by
    intro φ; simp [g, F, Real.cos_neg]
  have hg_int : IntegrableOn g (Ioo (-Real.pi) Real.pi) volume := hF_prod.swap.integral_prod_left
  have hg_ii1 : IntervalIntegrable g volume (-Real.pi) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    exact hg_int.mono_set (Ioo_subset_Ioo le_rfl (by linarith [Real.pi_pos]))
  have hg_ii2 : IntervalIntegrable g volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact hg_int.mono_set (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
  change ∫ φ in (-Real.pi)..Real.pi, g φ = 2 * ∫ φ in (0 : ℝ)..Real.pi, g φ
  rw [← intervalIntegral.integral_add_adjacent_intervals hg_ii1 hg_ii2]
  have hneg : ∫ φ in (-Real.pi)..0, g φ = ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    have := intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)
    simp_rw [hg_even, neg_zero] at this
    exact this.symm
  linarith

lemma paxton_integrand_split {R ρ h : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hne : ρ ≠ R) (hh : 0 < h) :
    let L := Real.sqrt ((R + ρ) ^ 2 + h ^ 2)
    let m := 4 * R * ρ / ((R + ρ) ^ 2 + h ^ 2)
    let n := 4 * R * ρ / (R + ρ) ^ 2
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2) =
    (1 / L) * (ellipK m + ((R - ρ) / (R + ρ)) * ellipPi n m) := by
  intro L m n
  have hL2 : 0 < (R + ρ) ^ 2 + h ^ 2 := by positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hL2
  have hRp : 0 < R + ρ := by linarith
  have hsplit : ∀ t,
      (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2) =
      (1 / L) * (1 / Real.sqrt (1 - m * Real.sin t ^ 2)) +
      ((1 / L) * ((R - ρ) / (R + ρ))) *
        (1 / ((1 - n * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2))) := by
    intro t
    have hs2 := paxS2_pos hR.le hρ hne t
    have hm_id : paxS2 R ρ t + h ^ 2 = ((R + ρ) ^ 2 + h ^ 2) * (1 - m * Real.sin t ^ 2) := by
      unfold paxS2 m; field_simp [hL2.ne']; ring
    have hn_id : paxS2 R ρ t = (R + ρ) ^ 2 * (1 - n * Real.sin t ^ 2) := by
      unfold paxS2 n; field_simp [hRp.ne']
    have h1m : 0 < 1 - m * Real.sin t ^ 2 := by
      have hpos : 0 < paxS2 R ρ t + h ^ 2 := by linarith [hs2, sq_pos_of_pos hh]
      rw [hm_id] at hpos; exact pos_of_mul_pos_right hpos hL2.le
    have h1n : 0 < 1 - n * Real.sin t ^ 2 := by
      rw [hn_id] at hs2; exact pos_of_mul_pos_right hs2 (by positivity)
    have hrt : Real.sqrt (paxS2 R ρ t + h ^ 2) = L * Real.sqrt (1 - m * Real.sin t ^ 2) := by
      rw [hm_id, Real.sqrt_mul hL2.le]
    rw [hrt, hn_id]
    have hsq1m : Real.sqrt (1 - m * Real.sin t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
    field_simp [hL.ne', hRp.ne', h1n.ne', hsq1m]
    ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun t => (1 / L) * (1 / Real.sqrt (1 - m * Real.sin t ^ 2))) := by
    apply Continuous.mul continuous_const
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    have h1m : 0 < 1 - m * Real.sin t ^ 2 := by
      have : 0 < paxS2 R ρ t + h ^ 2 := by linarith [paxS2_pos hR.le hρ hne t, sq_pos_of_pos hh]
      have hm_id : paxS2 R ρ t + h ^ 2 = ((R + ρ) ^ 2 + h ^ 2) * (1 - m * Real.sin t ^ 2) := by
        unfold paxS2 m; field_simp [hL2.ne']; ring
      rw [hm_id] at this; exact pos_of_mul_pos_right this hL2.le
    exact (Real.sqrt_pos.mpr h1m).ne'
  have hc2 : Continuous (fun t => ((1 / L) * ((R - ρ) / (R + ρ))) *
      (1 / ((1 - n * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2)))) := by
    apply Continuous.mul continuous_const
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    have h1m : 0 < 1 - m * Real.sin t ^ 2 := by
      have : 0 < paxS2 R ρ t + h ^ 2 := by linarith [paxS2_pos hR.le hρ hne t, sq_pos_of_pos hh]
      have hm_id : paxS2 R ρ t + h ^ 2 = ((R + ρ) ^ 2 + h ^ 2) * (1 - m * Real.sin t ^ 2) := by
        unfold paxS2 m; field_simp [hL2.ne']; ring
      rw [hm_id] at this; exact pos_of_mul_pos_right this hL2.le
    have h1n : 0 < 1 - n * Real.sin t ^ 2 := by
      have hs2 := paxS2_pos hR.le hρ hne t
      have hn_id : paxS2 R ρ t = (R + ρ) ^ 2 * (1 - n * Real.sin t ^ 2) := by
        unfold paxS2 n; field_simp [hRp.ne']
      rw [hn_id] at hs2; exact pos_of_mul_pos_right hs2 (by positivity)
    exact mul_ne_zero h1n.ne' (Real.sqrt_pos.mpr h1m).ne'
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold ellipK ellipPi
  ring

lemma solidAngle_disk_paxton_gt {R ρ h : ℝ} (hR : 0 < R) (hρpos : 0 < ρ) (hh : 0 < h) (hgt : R < ρ) :
    2 * (∫ φ in (0 : ℝ)..Real.pi,
      ∫ s in Ioi (0 : ℝ), Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
        (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) s) =
      diskPaxton R ρ h := by
  have hne : ρ ≠ R := hgt.ne'
  let φ₀ := Real.arcsin (R / ρ)
  have hRρ_pos : 0 < R / ρ := div_pos hR hρpos
  have hRρ_lt1 : R / ρ < 1 := (div_lt_one hρpos).mpr hgt
  have hφ₀_pos : 0 < φ₀ := Real.arcsin_pos.mpr hRρ_pos
  have hφ₀_lt : φ₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hRρ_lt1
  let sPlus : ℝ → ℝ := fun φ => -ρ * Real.cos φ + Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2)
  let sMinus : ℝ → ℝ := fun φ => -ρ * Real.cos φ - Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2)
  have hinner : ∀ φ ∈ Ioo (0 : ℝ) Real.pi,
      (∫ s in Ioi (0 : ℝ), Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
        (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) s) =
      if φ ≤ Real.pi - φ₀ then 0
      else h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2) := by
    intro φ hφ
    by_cases hle : φ ≤ Real.pi - φ₀
    · rw [if_pos hle]
      have hsub_empty : (Ioi (0 : ℝ) ∩ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}).Subsingleton := by
        intro s₁ hs₁ s₂ hs₂
        by_cases hc : 0 ≤ Real.cos φ
        · exfalso
          have hs1_pos : 0 < s₁ := hs₁.1
          have hs1_le : s₁ ^ 2 + 2 * ρ * Real.cos φ * s₁ + ρ ^ 2 ≤ R ^ 2 := hs₁.2
          have hprod : 0 ≤ 2 * ρ * Real.cos φ * s₁ := by positivity
          have hsq_gt : R ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith) hgt
          linarith [sq_nonneg s₁]
        · push_neg at hc
          have hφ_gt : Real.pi / 2 < φ := by
            by_contra hle2; push_neg at hle2
            linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hle2⟩]
          have hsin_ge : R / ρ ≤ Real.sin φ := by
            rw [← Real.sin_pi_sub φ, ← Real.sin_arcsin (by linarith) hRρ_lt1.le]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
          have hsin_sq : R ^ 2 ≤ ρ ^ 2 * Real.sin φ ^ 2 := by
            have h1 : R ≤ Real.sin φ * ρ := (div_le_iff₀ hρpos).mp hsin_ge
            have h2 := pow_le_pow_left₀ hR.le h1 2
            linarith [show (Real.sin φ * ρ) ^ 2 = ρ ^ 2 * Real.sin φ ^ 2 by ring]
          have hcs := Real.cos_sq_add_sin_sq φ
          have h1 : (s₁ + ρ * Real.cos φ) ^ 2 ≤ 0 := by
            have hs1_le : s₁ ^ 2 + 2 * ρ * Real.cos φ * s₁ + ρ ^ 2 ≤ R ^ 2 := hs₁.2
            have hq : (s₁ + ρ * Real.cos φ) ^ 2 = s₁ ^ 2 + 2 * ρ * Real.cos φ * s₁ + ρ ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by
              linear_combination ρ ^ 2 * hcs
            linarith
          have h2 : (s₂ + ρ * Real.cos φ) ^ 2 ≤ 0 := by
            have hs2_le : s₂ ^ 2 + 2 * ρ * Real.cos φ * s₂ + ρ ^ 2 ≤ R ^ 2 := hs₂.2
            have hq : (s₂ + ρ * Real.cos φ) ^ 2 = s₂ ^ 2 + 2 * ρ * Real.cos φ * s₂ + ρ ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by
              linear_combination ρ ^ 2 * hcs
            linarith
          have h1' : s₁ + ρ * Real.cos φ = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
          have h2' : s₂ + ρ * Real.cos φ = 0 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
          linarith
      rw [setIntegral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet]
      rw [Measure.restrict_eq_zero.mpr (hsub_empty.measure_zero volume), integral_zero_measure]
    · rw [if_neg hle]
      push_neg at hle
      have hcos : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hφ.2])
      have hsin_lt : Real.sin φ < R / ρ := by
        rw [← Real.sin_pi_sub φ, ← Real.sin_arcsin (by linarith) hRρ_lt1.le]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hφ.2]) (by linarith) (by linarith)
      have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2.le⟩
      have hrad_pos : 0 < R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by
        have h1 : Real.sin φ * ρ < R := (lt_div_iff₀ hρpos).mp hsin_lt
        have h2 : 0 ≤ Real.sin φ * ρ := mul_nonneg hsin_nn hρpos.le
        have h3 := sq_lt_sq' (by linarith) h1
        linarith [show (Real.sin φ * ρ) ^ 2 = ρ ^ 2 * Real.sin φ ^ 2 by ring]
      have hsMinus_pos : 0 < sMinus φ := by
        have hcs := Real.cos_sq_add_sin_sq φ
        have h1 : R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 < (-ρ * Real.cos φ) ^ 2 := by
          have hgt2 : R ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith) hgt
          have heq2 : (-ρ * Real.cos φ) ^ 2 = ρ ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by linear_combination ρ ^ 2 * hcs
          linarith
        have hnn_rc : 0 ≤ -ρ * Real.cos φ := by
          rw [neg_mul, ← mul_neg]; exact mul_nonneg hρpos.le (neg_nonneg.mpr hcos.le)
        have h2 : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) < -ρ * Real.cos φ := by
          rw [← Real.sqrt_sq hnn_rc]
          exact Real.sqrt_lt_sqrt hrad_pos.le h1
        dsimp only [sMinus]; linarith
      have hset : Ioi (0 : ℝ) ∩ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2} =
          Icc (sMinus φ) (sPlus φ) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_Icc]
        have hsq : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 = R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 :=
          Real.sq_sqrt hrad_pos.le
        have hcs := Real.cos_sq_add_sin_sq φ
        have hquad : s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 - R ^ 2 =
            (s + ρ * Real.cos φ) ^ 2 - Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 := by
          linear_combination hsq - ρ ^ 2 * hcs
        constructor
        · rintro ⟨_, hq⟩
          have h1 : (s + ρ * Real.cos φ) ^ 2 ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 := by linarith
          have h2 := abs_le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
          rw [abs_le] at h2
          dsimp only [sMinus, sPlus]; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          dsimp only [sMinus, sPlus] at h1 h2
          refine ⟨lt_of_lt_of_le hsMinus_pos h1, ?_⟩
          have hab : |s + ρ * Real.cos φ| ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hsq_le : (s + ρ * Real.cos φ) ^ 2 ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 := by
            rw [← sq_abs (s + ρ * Real.cos φ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hab 2
          linarith
      rw [setIntegral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet, hset]
      exact integral_radial_Icc hh (by dsimp only [sMinus, sPlus]; linarith [Real.sqrt_nonneg (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2)])
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcont_m : Continuous (fun φ => 1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro φ; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_p : Continuous (fun φ => 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro φ; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_diff : Continuous (fun φ => h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
    have hEq : (fun φ => h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
        fun φ => h * (1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2)) - h * (1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
      ext φ; ring
    rw [hEq]; exact (hcont_m.const_mul h).sub (hcont_p.const_mul h)
  have hi1 : IntervalIntegrable (fun φ => if φ ≤ Real.pi - φ₀ then (0 : ℝ) else
      h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) volume 0 (Real.pi - φ₀) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (C := (0 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
      (fun φ hφ => (if_pos hφ.2).symm) measurableSet_Ioc
  have hi2 : IntervalIntegrable (fun φ => if φ ≤ Real.pi - φ₀ then (0 : ℝ) else
      h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) volume (Real.pi - φ₀) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hcont_diff.integrableOn_Ioc.congr_fun (fun φ hφ => (if_neg (not_le.mpr hφ.1)).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hzero : ∫ φ in (0 : ℝ)..(Real.pi - φ₀),
      (if φ ≤ Real.pi - φ₀ then (0 : ℝ) else h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun φ hφ => if_pos hφ.2)]
    simp
  have hpos_int : ∫ φ in (Real.pi - φ₀)..Real.pi,
      (if φ ≤ Real.pi - φ₀ then (0 : ℝ) else h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
      h * ((∫ φ in (Real.pi - φ₀)..Real.pi, 1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2)) -
           (∫ φ in (Real.pi - φ₀)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2))) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun φ hφ => if_neg (not_le.mpr hφ.1))]
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hEq : (fun φ => h / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
        fun φ => h * (1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2) - 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
      ext φ; ring
    rw [hEq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hcont_m.intervalIntegrable _ _) (hcont_p.intervalIntegrable _ _)]
  rw [hzero, zero_add, hpos_int]
  let t₀ := Real.arccos (-R / ρ) / 2
  have hcos2t₀ : Real.cos (2 * t₀) = -R / ρ := by
    have h1 : 2 * t₀ = Real.arccos (-R / ρ) := by dsimp [t₀]; ring
    rw [h1, Real.cos_arccos (by rw [neg_div]; linarith) (by rw [neg_div]; linarith)]
  have ht₀_gt0 : 0 < t₀ := by
    have : Real.pi / 2 < Real.arccos (-R / ρ) := by
      by_contra hle; push_neg at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg (-R / ρ), Real.pi_pos], hle⟩
      rw [Real.cos_arccos (by rw [neg_div]; linarith) (by rw [neg_div]; linarith), neg_div] at hnn
      linarith
    dsimp [t₀]; linarith [Real.pi_pos]
  have ht₀_lt : t₀ < Real.pi / 2 := by
    have : Real.arccos (-R / ρ) < Real.pi :=
      Real.arccos_lt_pi.mpr (by rw [neg_div]; linarith)
    dsimp [t₀]; linarith
  have hΦ_range : ∀ t, paxPhi R ρ t ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
    have hcos_neg : ∀ t, Real.cos (paxPhi R ρ t) < 0 := by
      intro t
      rw [(paxPhi_cos_sin hR hρpos hne t).1]
      have hc := Real.neg_one_le_cos (2 * t)
      have hnum : -R * Real.cos (2 * t) - ρ < 0 := by
        have : -R ≤ R * Real.cos (2 * t) := by
          have := mul_le_mul_of_nonneg_left hc hR.le
          linarith
        linarith
      exact div_neg_of_neg_of_pos hnum (paxS_pos hR.le hρpos.le hne t)
    have hcont_Φ : Continuous (paxPhi R ρ) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_paxPhi hR.le hρpos.le hne t).differentiableAt.continuousAt
    have hPhi0 : paxPhi R ρ 0 = Real.pi := by unfold paxPhi; simp
    intro t
    have hnot1 : paxPhi R ρ t > Real.pi / 2 := by
      by_contra hle; push_neg at hle
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hcont_Φ.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, by rw [hPhi0]; linarith [Real.pi_pos]⟩))
      have := hcos_neg s; rw [hs, Real.cos_pi_div_two] at this; linarith
    have hnot2 : paxPhi R ρ t < 3 * Real.pi / 2 := by
      by_contra hge; push_neg at hge
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hcont_Φ.continuousOn
        (Set.mem_uIcc.mpr (Or.inr ⟨by rw [hPhi0]; linarith [Real.pi_pos], hge⟩))
      have := hcos_neg s
      have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rw [hs, hc3] at this; linarith
    exact ⟨hnot1, hnot2⟩
  have hPhi0 : paxPhi R ρ 0 = Real.pi := by unfold paxPhi; simp
  have hPhi_half : paxPhi R ρ (Real.pi / 2) = Real.pi := by
    have hsin0 : Real.sin (paxPhi R ρ (Real.pi / 2)) = 0 := by
      rw [(paxPhi_cos_sin hR hρpos hne (Real.pi / 2)).2, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
      simp
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hr := hΦ_range (Real.pi / 2)
    have h1 : (1 : ℝ) / 2 < (k : ℝ) := by nlinarith [Real.pi_pos, hk, hr.1]
    have h2 : (k : ℝ) < 3 / 2 := by nlinarith [Real.pi_pos, hk, hr.2]
    have hk1 : k = 1 := by
      have : (0 : ℤ) < k := by
        by_contra hc; push_neg at hc
        have : (k : ℝ) ≤ 0 := by exact_mod_cast hc
        linarith
      have : k < 2 := by
        by_contra hc; push_neg at hc
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
        linarith
      omega
    rw [← hk, hk1]; simp
  have hPhi_t₀ : paxPhi R ρ t₀ = Real.pi - φ₀ := by
    have hs_t₀ : paxS R ρ t₀ = Real.sqrt (ρ ^ 2 - R ^ 2) := by
      unfold paxS; rw [paxS2_eq_cos, hcos2t₀]
      congr 1; field_simp [hρpos.ne']; ring
    have hsin2t₀ : Real.sin (2 * t₀) = Real.sqrt (ρ ^ 2 - R ^ 2) / ρ := by
      have h1 : 2 * t₀ = Real.arccos (-R / ρ) := by dsimp [t₀]; ring
      rw [h1, Real.sin_arccos]
      have hsq : 1 - (-R / ρ) ^ 2 = (ρ ^ 2 - R ^ 2) / ρ ^ 2 := by field_simp [hρpos.ne']
      have hpos_d : 0 ≤ ρ ^ 2 - R ^ 2 := le_of_lt (sub_pos.mpr (sq_lt_sq' (by linarith) hgt))
      rw [hsq, Real.sqrt_div hpos_d, Real.sqrt_sq hρpos.le]
    have hsin_eq : Real.sin (paxPhi R ρ t₀) = R / ρ := by
      rw [(paxPhi_cos_sin hR hρpos hne t₀).2, hs_t₀, hsin2t₀]
      have hspos : Real.sqrt (ρ ^ 2 - R ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq' (by linarith) hgt))).ne'
      field_simp [hspos, hρpos.ne']
    have hr := hΦ_range t₀
    have hlt_pi : paxPhi R ρ t₀ < Real.pi := by
      by_contra hge; push_neg at hge
      have hsin_le : Real.sin (paxPhi R ρ t₀) ≤ 0 := by
        have hnn := Real.sin_nonneg_of_mem_Icc
          ⟨(by linarith : (0 : ℝ) ≤ paxPhi R ρ t₀ - Real.pi), by linarith [hr.2, Real.pi_pos]⟩
        rw [Real.sin_sub_pi] at hnn; linarith
      linarith [hRρ_pos]
    have hdiff_mem : Real.pi - paxPhi R ρ t₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith [hr.1]⟩
    have hsin_sub : Real.sin (Real.pi - paxPhi R ρ t₀) = R / ρ := by
      rw [Real.sin_pi_sub, hsin_eq]
    have heq_sub : Real.pi - paxPhi R ρ t₀ = φ₀ := by
      dsimp [φ₀]; rw [← hsin_sub, Real.arcsin_sin hdiff_mem.1 hdiff_mem.2]
    linarith
  have hs_quad : ∀ t, paxS R ρ t ^ 2 + 2 * ρ * Real.cos (paxPhi R ρ t) * paxS R ρ t + ρ ^ 2 = R ^ 2 := by
    intro t
    have hs := paxS_pos hR.le hρpos.le hne t
    have hsq : paxS R ρ t ^ 2 = paxS2 R ρ t := Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le
    rw [(paxPhi_cos_sin hR hρpos hne t).1, hsq, paxS2_eq_cos]
    field_simp [hs.ne']; ring
  have hsum_sign : ∀ t, paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) =
      R * (R + ρ * Real.cos (2 * t)) / paxS R ρ t := by
    intro t
    have hs := paxS_pos hR.le hρpos.le hne t
    have hsq : paxS R ρ t ^ 2 = paxS2 R ρ t := Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le
    rw [(paxPhi_cos_sin hR hρpos hne t).1]
    field_simp [hs.ne']; rw [hsq, paxS2_eq_cos]; ring
  have hsPlus_on : ∀ t ∈ Icc 0 t₀, sPlus (paxPhi R ρ t) = paxS R ρ t := by
    intro t ht
    have hcos_ge : -R / ρ ≤ Real.cos (2 * t) := by
      rw [← hcos2t₀]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [ht.1], by linarith [ht.2, ht₀_lt]⟩
        ⟨by linarith [ht₀_gt0], by linarith [ht₀_lt]⟩ (by linarith [ht.2])
    have hnn : 0 ≤ paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) := by
      rw [hsum_sign]
      have h1 : 0 ≤ R + ρ * Real.cos (2 * t) := by
        have := (div_le_iff₀ hρpos).mp hcos_ge; linarith
      exact div_nonneg (mul_nonneg hR.le h1) (paxS_pos hR.le hρpos.le hne t).le
    have h1 : (paxS R ρ t + ρ * Real.cos (paxPhi R ρ t)) ^ 2 = R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (paxPhi R ρ t)
      linear_combination hs_quad t + ρ ^ 2 * hcs
    have hrt : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2) =
        paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) := by rw [← h1, Real.sqrt_sq hnn]
    dsimp only [sPlus]; linarith
  have hsMinus_on : ∀ t ∈ Icc t₀ (Real.pi / 2), sMinus (paxPhi R ρ t) = paxS R ρ t := by
    intro t ht
    have hcos_le : Real.cos (2 * t) ≤ -R / ρ := by
      rw [← hcos2t₀]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [ht₀_gt0], by linarith [ht₀_lt]⟩
        ⟨by linarith [ht.1, ht₀_gt0], by linarith [ht.2]⟩ (by linarith [ht.1])
    have hnp : paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) ≤ 0 := by
      rw [hsum_sign]
      have h1 : R + ρ * Real.cos (2 * t) ≤ 0 := by
        have := (le_div_iff₀ hρpos).mp hcos_le; linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hR.le h1)
        (paxS_pos hR.le hρpos.le hne t).le
    have h1 : (-(paxS R ρ t + ρ * Real.cos (paxPhi R ρ t))) ^ 2 = R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (paxPhi R ρ t)
      linear_combination hs_quad t + ρ ^ 2 * hcs
    have hrt : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2) =
        -(paxS R ρ t + ρ * Real.cos (paxPhi R ρ t)) := by rw [← h1, Real.sqrt_sq (by linarith)]
    dsimp only [sMinus]; linarith
  have hsub1 := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := t₀)
    (f := paxPhi R ρ) (f' := fun t => -(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t))
    (g := fun φ => 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2))
    (fun t _ => hasDerivAt_paxPhi hR.le hρpos.le hne t)
    (continuous_paxPhi_deriv hR.le hρpos.le hne).neg.continuousOn hcont_p
  have hsub2 := intervalIntegral.integral_comp_mul_deriv
    (a := t₀) (b := Real.pi / 2)
    (f := paxPhi R ρ) (f' := fun t => -(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t))
    (g := fun φ => 1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2))
    (fun t _ => hasDerivAt_paxPhi hR.le hρpos.le hne t)
    (continuous_paxPhi_deriv hR.le hρpos.le hne).neg.continuousOn hcont_m
  rw [hPhi0, hPhi_t₀] at hsub1
  have hsub1' : ∫ t in (0 : ℝ)..t₀,
      (1 / Real.sqrt (sPlus (paxPhi R ρ t) ^ 2 + h ^ 2)) * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) =
      -(∫ φ in (Real.pi - φ₀)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
    dsimp only [Function.comp] at hsub1
    rw [hsub1, intervalIntegral.integral_symm]
  rw [hPhi_t₀, hPhi_half] at hsub2
  have hcongr1 : ∫ t in (0 : ℝ)..t₀,
      (1 / Real.sqrt (sPlus (paxPhi R ρ t) ^ 2 + h ^ 2)) * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) =
      ∫ t in (0 : ℝ)..t₀, -((1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ht₀_gt0.le] at ht
    dsimp only
    rw [hsPlus_on t ht, paxS, Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le]; ring
  have hcongr2 : ∫ t in t₀..(Real.pi / 2),
      (1 / Real.sqrt (sMinus (paxPhi R ρ t) ^ 2 + h ^ 2)) * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) =
      ∫ t in t₀..(Real.pi / 2), -((1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ht₀_lt.le] at ht
    dsimp only
    rw [hsMinus_on t ht, paxS, Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le]; ring
  have hcont_pax : Continuous (fun t => -((1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2))) := by
    apply Continuous.neg
    apply Continuous.div (continuous_paxPhi_deriv hR.le hρpos.le hne)
      (Continuous.sqrt ((continuous_paxS2 R ρ).add continuous_const))
    intro t; exact (Real.sqrt_pos.mpr (add_pos (paxS2_pos hR.le hρpos.le hne t) (sq_pos_of_pos hh))).ne'
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont_pax.intervalIntegrable (μ := volume) 0 t₀)
    (hcont_pax.intervalIntegrable (μ := volume) t₀ (Real.pi / 2))
  have htot : (∫ φ in (Real.pi - φ₀)..Real.pi, 1 / Real.sqrt (sMinus φ ^ 2 + h ^ 2)) -
      (∫ φ in (Real.pi - φ₀)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
      -(∫ t in (0 : ℝ)..(Real.pi / 2),
        (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    dsimp only [Function.comp] at hsub2
    linarith [hsub1', hsub2, hcongr1, hcongr2, hadd]
  rw [htot, paxton_integrand_split hR hρpos.le hne hh]
  unfold diskPaxton
  rw [if_neg (not_lt.mpr hgt.le), if_neg hne]
  ring

lemma solidAngle_disk_paxton {R ρ h : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hh : 0 < h) :
    solidAngle (disk R) (eye ρ 0 h) = diskPaxton R ρ h := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rw [solidAngle_disk_axis hR.le hh]
    unfold diskPaxton ellipK ellipPi
    rw [if_pos hR]
    simp only [mul_zero, zero_div, zero_mul, sub_zero, add_zero, Real.sqrt_one, one_mul, div_one,
      div_self hR.ne', intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    rw [solidAngle_disk_polar_shifted hR hρpos hh]
    rcases lt_trichotomy ρ R with hlt | heq | hgt
    · -- Case 0 < ρ < R
      have hne : ρ ≠ R := hlt.ne
      let sPlus : ℝ → ℝ := fun φ => -ρ * Real.cos φ + Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2)
      have hsPlus_pos : ∀ φ, 0 < sPlus φ := by
        intro φ
        have hrad : ρ ^ 2 * Real.cos φ ^ 2 < R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by
          have := Real.cos_sq_add_sin_sq φ; nlinarith
        have hrt : |ρ * Real.cos φ| < Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [show (ρ * Real.cos φ) ^ 2 = ρ ^ 2 * Real.cos φ ^ 2 by ring])
        linarith [le_abs_self (ρ * Real.cos φ)]
      have hinner : ∀ φ,
          (∫ s in Ioi (0 : ℝ), Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2}
            (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) s) =
          1 - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2) := by
        intro φ
        have hset : Ioi (0 : ℝ) ∩ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ R ^ 2} =
            Ioc 0 (sPlus φ) := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_Ioc]
          have hrad_nn : 0 ≤ R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by
            have := Real.sin_sq_le_one φ; nlinarith
          have hsq : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 = R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 :=
            Real.sq_sqrt hrad_nn
          have hcs := Real.cos_sq_add_sin_sq φ
          have hquad : s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 - R ^ 2 =
              (s + ρ * Real.cos φ) ^ 2 - (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) := by nlinarith
          constructor
          · rintro ⟨hs0, hle⟩
            refine ⟨hs0, ?_⟩
            have h1 : (s + ρ * Real.cos φ) ^ 2 ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 := by linarith
            have h2 := le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
            dsimp only [sPlus]; linarith
          · rintro ⟨hs0, hle⟩
            refine ⟨hs0, ?_⟩
            have hlow : -Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ≤ s + ρ * Real.cos φ := by
              have hrad : ρ ^ 2 * Real.cos φ ^ 2 < R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2 := by nlinarith
              have hrt : |ρ * Real.cos φ| ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) := by
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
              linarith [neg_abs_le (ρ * Real.cos φ)]
            have hhigh : s + ρ * Real.cos φ ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) := by
              dsimp only [sPlus] at hle; linarith
            have hsq_le : (s + ρ * Real.cos φ) ^ 2 ≤ Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin φ ^ 2) ^ 2 := by nlinarith
            linarith
        rw [setIntegral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet, hset]
        exact integral_radial_Ioc hh (hsPlus_pos φ).le
      simp_rw [hinner]
      have hcont_g : Continuous (fun φ => 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
        apply Continuous.div continuous_const (by fun_prop)
        intro φ; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsub : ∫ φ in (0 : ℝ)..Real.pi, (1 - h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
          Real.pi - h * ∫ φ in (0 : ℝ)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2) := by
        have hEq : (fun φ => h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) =
            fun φ => h * (1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by ext φ; ring
        have hc_h : Continuous (fun φ => h / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
          rw [hEq]; exact hcont_g.const_mul h
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hc_h.intervalIntegrable _ _)]
        rw [hEq, intervalIntegral.integral_const_mul]
        simp
      rw [hsub]
      -- Substitute φ = paxPhi R ρ t on [0, π/2]
      have hPhi0 : paxPhi R ρ 0 = Real.pi := by unfold paxPhi; simp
      have hPhi_diff : Differentiable ℝ (paxPhi R ρ) := fun t => (hasDerivAt_paxPhi hR.le hρpos.le hne t).differentiableAt
      have hPhi_anti : StrictAnti (paxPhi R ρ) := by
        apply strictAnti_of_deriv_neg
        intro t
        rw [(hasDerivAt_paxPhi hR.le hρpos.le hne t).deriv]
        have hs2 := paxS2_pos hR.le hρpos.le hne t
        have hnum : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
        have : 0 < (R ^ 2 - ρ ^ 2) / paxS2 R ρ t := div_pos hnum hs2
        linarith
      have hPhi_half : paxPhi R ρ (Real.pi / 2) = 0 := by
        have hcs := paxPhi_cos_sin hR hρpos hne (Real.pi / 2)
        have hcos1 : Real.cos (paxPhi R ρ (Real.pi / 2)) = 1 := by
          rw [hcs.1]
          have hs : paxS R ρ (Real.pi / 2) = R - ρ := by
            unfold paxS paxS2
            rw [Real.sin_pi_div_two]
            have : (R + ρ) ^ 2 - 4 * R * ρ * 1 ^ 2 = (R - ρ) ^ 2 := by ring
            rw [this, Real.sqrt_sq (by linarith)]
          rw [hs, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
          have hne' : R - ρ ≠ 0 := by linarith
          field_simp [hne']
        have hlt_pi : paxPhi R ρ (Real.pi / 2) < Real.pi := by
          rw [← hPhi0]; exact hPhi_anti (by linarith [Real.pi_pos])
        have hgt_neg : -Real.pi < paxPhi R ρ (Real.pi / 2) := by
          by_contra hle; push_neg at hle
          have hcont_Φ : ContinuousOn (paxPhi R ρ) (Icc 0 (Real.pi / 2)) := hPhi_diff.continuous.continuousOn
          have h0mem : (0 : ℝ) ∈ Icc (paxPhi R ρ (Real.pi / 2)) (paxPhi R ρ 0) :=
            ⟨by linarith [Real.pi_pos], by rw [hPhi0]; exact Real.pi_pos.le⟩
          obtain ⟨t, ht, hΦt⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont_Φ h0mem
          have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => by subst h; linarith [hPhi0, Real.pi_pos])
          have ht1 : t < Real.pi / 2 := lt_of_le_of_ne ht.2 (fun h => by subst h; linarith [Real.pi_pos])
          have hsin_pos : 0 < Real.sin (paxPhi R ρ t) := by
            rw [(paxPhi_cos_sin hR hρpos hne t).2]
            have hsin2 : 0 < Real.sin (2 * t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            exact div_pos (mul_pos hR hsin2) (paxS_pos hR.le hρpos.le hne t)
          rw [hΦt, Real.sin_zero] at hsin_pos
          linarith
        rcases le_total 0 (paxPhi R ρ (Real.pi / 2)) with hnn | hnp
        · exact Real.injOn_cos ⟨hnn, hlt_pi.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by rw [hcos1, Real.cos_zero])
        · have hneg : -paxPhi R ρ (Real.pi / 2) = 0 :=
            Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
              (by rw [Real.cos_neg, hcos1, Real.cos_zero])
          linarith
      have hsPlus_comp : ∀ t, sPlus (paxPhi R ρ t) = paxS R ρ t := by
        intro t
        have hcs := paxPhi_cos_sin hR hρpos hne t
        have hs := paxS_pos hR.le hρpos.le hne t
        have hsq : paxS R ρ t ^ 2 = paxS2 R ρ t := Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le
        have hquad : paxS R ρ t ^ 2 + 2 * ρ * Real.cos (paxPhi R ρ t) * paxS R ρ t + ρ ^ 2 = R ^ 2 := by
          rw [hcs.1, hsq, paxS2_eq_cos]
          field_simp [hs.ne']; ring
        have h1 : (paxS R ρ t + ρ * Real.cos (paxPhi R ρ t)) ^ 2 = R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2 := by
          have := Real.cos_sq_add_sin_sq (paxPhi R ρ t); nlinarith
        have hpos_sum : 0 ≤ paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) := by
          rw [hcs.1]
          have : paxS R ρ t + ρ * ((-R * Real.cos (2 * t) - ρ) / paxS R ρ t) =
              (R ^ 2 + R * ρ * Real.cos (2 * t)) / paxS R ρ t := by
            field_simp [hs.ne']; rw [hsq, paxS2_eq_cos]; ring
          rw [this]
          have hc := Real.neg_one_le_cos (2 * t)
          have hnum : 0 ≤ R ^ 2 + R * ρ * Real.cos (2 * t) := by
            have h1 : -(R * ρ) ≤ R * ρ * Real.cos (2 * t) := by
              have := mul_le_mul_of_nonneg_left hc (mul_pos hR hρpos).le
              linarith
            have h2 : R * ρ ≤ R ^ 2 := by nlinarith
            linarith
          exact div_nonneg hnum hs.le
        have hrt : Real.sqrt (R ^ 2 - ρ ^ 2 * Real.sin (paxPhi R ρ t) ^ 2) =
            paxS R ρ t + ρ * Real.cos (paxPhi R ρ t) := by
          rw [← h1, Real.sqrt_sq hpos_sum]
        dsimp only [sPlus]; linarith
      have hsubst := intervalIntegral.integral_comp_mul_deriv
        (a := 0) (b := Real.pi / 2)
        (f := paxPhi R ρ) (f' := fun t => -(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t))
        (g := fun φ => 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2))
        (fun t _ => hasDerivAt_paxPhi hR.le hρpos.le hne t)
        (continuous_paxPhi_deriv hR.le hρpos.le hne).neg.continuousOn hcont_g
      rw [hPhi0, hPhi_half] at hsubst
      have hsubst' : ∫ t in (0 : ℝ)..(Real.pi / 2),
          (1 / Real.sqrt (sPlus (paxPhi R ρ t) ^ 2 + h ^ 2)) * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) =
          -(∫ φ in (0 : ℝ)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2)) := by
        dsimp only [Function.comp] at hsubst
        rw [hsubst, intervalIntegral.integral_symm]
      have hEqInt : ∫ φ in (0 : ℝ)..Real.pi, 1 / Real.sqrt (sPlus φ ^ 2 + h ^ 2) =
          ∫ t in (0 : ℝ)..(Real.pi / 2),
            (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2) := by
        have h1 : ∫ t in (0 : ℝ)..(Real.pi / 2),
            (1 / Real.sqrt (sPlus (paxPhi R ρ t) ^ 2 + h ^ 2)) * (-(1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t)) =
            -(∫ t in (0 : ℝ)..(Real.pi / 2),
              (1 + (R ^ 2 - ρ ^ 2) / paxS2 R ρ t) / Real.sqrt (paxS2 R ρ t + h ^ 2)) := by
          rw [← intervalIntegral.integral_neg]
          congr 1; ext t
          rw [hsPlus_comp t, paxS, Real.sq_sqrt (paxS2_pos hR.le hρpos.le hne t).le]
          ring
        linarith [hsubst', h1]
      rw [hEqInt, paxton_integrand_split hR hρpos.le hne hh]
      unfold diskPaxton; rw [if_pos hlt]
      ring
    · -- Case ρ = R
      subst heq
      have hinner : ∀ φ ∈ Ioo (0 : ℝ) Real.pi,
          (∫ s in Ioi (0 : ℝ), Set.indicator {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ ρ ^ 2}
            (fun s => h * s / (Real.sqrt (s ^ 2 + h ^ 2)) ^ 3) s) =
          if φ ≤ Real.pi / 2 then 0 else 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2) := by
        intro φ hφ
        by_cases hle : φ ≤ Real.pi / 2
        · rw [if_pos hle]
          have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hle⟩
          have hemp : Ioi (0 : ℝ) ∩ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ ρ ^ 2} = ∅ := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hs0; push_neg
            have h1 : 0 ≤ 2 * ρ * Real.cos φ * s := by positivity
            have h2 : 0 < s ^ 2 := sq_pos_of_pos hs0
            linarith
          rw [setIntegral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet, hemp, setIntegral_empty]
        · rw [if_neg hle]
          push_neg at hle
          have hcos : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hle (by linarith [hφ.2])
          have hset : Ioi (0 : ℝ) ∩ {s : ℝ | s ^ 2 + 2 * ρ * Real.cos φ * s + ρ ^ 2 ≤ ρ ^ 2} =
              Ioc 0 (-2 * ρ * Real.cos φ) := by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_setOf_eq, Set.mem_Ioc]
            constructor
            · rintro ⟨hs0, hq⟩; exact ⟨hs0, by nlinarith⟩
            · rintro ⟨hs0, hq⟩; exact ⟨hs0, by nlinarith⟩
          rw [setIntegral_indicator (isClosed_le (by fun_prop) continuous_const).measurableSet, hset]
          have hnn : 0 ≤ -2 * ρ * Real.cos φ := by
            rw [show -2 * ρ * Real.cos φ = 2 * ρ * (-Real.cos φ) by ring]
            exact mul_nonneg (by positivity) (neg_nonneg.mpr hcos.le)
          rw [integral_radial_Ioc hh hnn]
          rw [show (-2 * ρ * Real.cos φ) ^ 2 = (2 * ρ * Real.cos φ) ^ 2 by ring]
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hcont_c : Continuous (fun φ => 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) := by
        apply Continuous.sub continuous_const
        apply Continuous.div continuous_const (by fun_prop)
        intro φ; exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hi1 : IntervalIntegrable (fun φ => if φ ≤ Real.pi / 2 then (0 : ℝ) else 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) volume 0 (Real.pi / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        exact (integrableOn_const (C := (0 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
          (fun φ hφ => (if_pos hφ.2).symm) measurableSet_Ioc
      have hi2 : IntervalIntegrable (fun φ => if φ ≤ Real.pi / 2 then (0 : ℝ) else 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) volume (Real.pi / 2) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        exact hcont_c.integrableOn_Ioc.congr_fun (fun φ hφ => (if_neg (not_le.mpr hφ.1)).symm) measurableSet_Ioc
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hzero : ∫ φ in (0 : ℝ)..(Real.pi / 2),
          (if φ ≤ Real.pi / 2 then (0 : ℝ) else 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        rw [setIntegral_congr_fun measurableSet_Ioc (fun φ hφ => if_pos hφ.2)]
        simp
      have hpos_int : ∫ φ in (Real.pi / 2)..Real.pi,
          (if φ ≤ Real.pi / 2 then (0 : ℝ) else 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) =
          ∫ φ in (Real.pi / 2)..Real.pi, (1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        exact setIntegral_congr_fun measurableSet_Ioc (fun φ hφ => if_neg (not_le.mpr hφ.1))
      rw [hzero, zero_add, hpos_int]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun φ => 1 - h / Real.sqrt ((2 * ρ * Real.cos φ) ^ 2 + h ^ 2)) Real.pi (a := 0) (b := Real.pi / 2)
      have hlim1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hlim2 : Real.pi - 0 = Real.pi := by ring
      rw [hlim1, hlim2] at hsub
      rw [← hsub]
      set L := Real.sqrt ((ρ + ρ) ^ 2 + h ^ 2)
      set m := 4 * ρ * ρ / ((ρ + ρ) ^ 2 + h ^ 2)
      have hL2 : 0 < (ρ + ρ) ^ 2 + h ^ 2 := by positivity
      have hL : 0 < L := Real.sqrt_pos.mpr hL2
      have hEq2 : ∀ t, 1 - h / Real.sqrt ((2 * ρ * Real.cos (Real.pi - t)) ^ 2 + h ^ 2) =
          1 - (h / L) * (1 / Real.sqrt (1 - m * Real.sin t ^ 2)) := by
        intro t
        rw [Real.cos_pi_sub]
        have hcs := Real.cos_sq_add_sin_sq t
        have hrad : (2 * ρ * -Real.cos t) ^ 2 + h ^ 2 = ((ρ + ρ) ^ 2 + h ^ 2) * (1 - m * Real.sin t ^ 2) := by
          dsimp [m]; field_simp [hL2.ne']; nlinarith
        rw [hrad, Real.sqrt_mul hL2.le, show Real.sqrt ((ρ + ρ) ^ 2 + h ^ 2) = L from rfl]
        ring
      simp_rw [hEq2]
      have hck : Continuous (fun t => 1 / Real.sqrt (1 - m * Real.sin t ^ 2)) := by
        apply Continuous.div continuous_const (by fun_prop)
        intro t
        have h1m : 0 < 1 - m * Real.sin t ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq t
          have hrad : (2 * ρ * -Real.cos t) ^ 2 + h ^ 2 = ((ρ + ρ) ^ 2 + h ^ 2) * (1 - m * Real.sin t ^ 2) := by
            dsimp [m]; field_simp [hL2.ne']; nlinarith
          have hpos : 0 < (2 * ρ * -Real.cos t) ^ 2 + h ^ 2 := by positivity
          rw [hrad] at hpos; exact pos_of_mul_pos_right hpos hL2.le
        exact (Real.sqrt_pos.mpr h1m).ne'
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((hck.const_mul (h / L)).intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const_mul]
      unfold diskPaxton ellipK
      rw [if_neg (lt_irrefl ρ), if_pos rfl]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
      ring
    · -- Case ρ > R
      exact solidAngle_disk_paxton_gt hR hρpos hh hgt

/-! Section 5: Pure algebraic fourth-order expansion and refutation of all quadrics -/

noncomputable def taylorP4 (u : ℝ) : ℝ :=
  1 - (3 / 2 : ℝ) * u + (15 / 8 : ℝ) * u ^ 2 - (35 / 16 : ℝ) * u ^ 3 + (315 / 128 : ℝ) * u ^ 4

lemma inv_sqrt_cube_taylor4 {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u| ≤ 100 * |u| ^ 5 := by
  have hu1 : -(1 / 4 : ℝ) ≤ u ∧ u ≤ 1 / 4 := abs_le.mp hu
  have h1u : 3 / 4 ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hs : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr h1u_pos
  have hP_pos : 1 / 2 ≤ taylorP4 u := by
    unfold taylorP4
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have h3 : |u ^ 3| ≤ 1 / 64 := by
      rw [abs_pow]
      calc |u| ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
        _ = 1 / 64 := by norm_num
    have h3' := (abs_le.mp h3).2
    nlinarith
  have hpoly : (1 + u) ^ 3 * taylorP4 u ^ 2 - 1 =
      u ^ 5 * (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4 +
        3465 / 16384 * u ^ 3 - 495 / 1024 * u ^ 2 + 1155 / 512 * u + 693 / 128) := by
    unfold taylorP4; ring
  have hQ_bound : |99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4 +
        3465 / 16384 * u ^ 3 - 495 / 1024 * u ^ 2 + 1155 / 512 * u + 693 / 128| ≤ 10 := by
    have hp2 : |u| ^ 2 ≤ 1 / 16 := by
      calc |u| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
        _ = 1 / 16 := by norm_num
    have hp3 : |u| ^ 3 ≤ 1 / 64 := by
      calc |u| ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
        _ = 1 / 64 := by norm_num
    have hp4 : |u| ^ 4 ≤ 1 / 256 := by
      calc |u| ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg u) hu 4
        _ = 1 / 256 := by norm_num
    have hp5 : |u| ^ 5 ≤ 1 / 1024 := by
      calc |u| ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg u) hu 5
        _ = 1 / 1024 := by norm_num
    have hp6 : |u| ^ 6 ≤ 1 / 4096 := by
      calc |u| ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg u) hu 6
        _ = 1 / 4096 := by norm_num
    have habs_le : ∀ a b : ℝ, |a + b| ≤ |a| + |b| := abs_add_le
    have hsub_le : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := abs_sub
    have ht1 : |99225 / 16384 * u ^ 6| ≤ 99225 / 16384 * (1 / 4096) := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; exact mul_le_mul_of_nonneg_left hp6 (by norm_num)
    have ht2 : |121275 / 16384 * u ^ 5| ≤ 121275 / 16384 * (1 / 1024) := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; exact mul_le_mul_of_nonneg_left hp5 (by norm_num)
    have ht3 : |1925 / 16384 * u ^ 4| ≤ 1925 / 16384 * (1 / 256) := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; exact mul_le_mul_of_nonneg_left hp4 (by norm_num)
    have ht4 : |3465 / 16384 * u ^ 3| ≤ 3465 / 16384 * (1 / 64) := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; exact mul_le_mul_of_nonneg_left hp3 (by norm_num)
    have ht5 : |495 / 1024 * u ^ 2| ≤ 495 / 1024 * (1 / 16) := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow]; exact mul_le_mul_of_nonneg_left hp2 (by norm_num)
    have ht6 : |1155 / 512 * u| ≤ 1155 / 512 * (1 / 4) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left hu (by norm_num)
    have ht7 : |(693 / 128 : ℝ)| = 693 / 128 := abs_of_pos (by norm_num)
    linarith [habs_le (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4 +
        3465 / 16384 * u ^ 3 - 495 / 1024 * u ^ 2 + 1155 / 512 * u) (693 / 128),
      habs_le (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4 +
        3465 / 16384 * u ^ 3 - 495 / 1024 * u ^ 2) (1155 / 512 * u),
      hsub_le (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4 +
        3465 / 16384 * u ^ 3) (495 / 1024 * u ^ 2),
      habs_le (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5 - 1925 / 16384 * u ^ 4) (3465 / 16384 * u ^ 3),
      hsub_le (99225 / 16384 * u ^ 6 + 121275 / 16384 * u ^ 5) (1925 / 16384 * u ^ 4),
      habs_le (99225 / 16384 * u ^ 6) (121275 / 16384 * u ^ 5)]
  have hsq3 : (Real.sqrt (1 + u) ^ 3) ^ 2 = (1 + u) ^ 3 := by
    calc (Real.sqrt (1 + u) ^ 3) ^ 2 = (Real.sqrt (1 + u) ^ 2) ^ 3 := by ring
      _ = (1 + u) ^ 3 := by rw [Real.sq_sqrt h1u_pos.le]
  have hdiff_id : (1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u) * (1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u) =
      (1 - (1 + u) ^ 3 * taylorP4 u ^ 2) / (1 + u) ^ 3 := by
    have hs3 : Real.sqrt (1 + u) ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
    have h1u3 : (1 + u) ^ 3 ≠ 0 := pow_ne_zero 3 h1u_pos.ne'
    have hsub_sq : (1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u) * (1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u) =
        1 / (Real.sqrt (1 + u) ^ 3) ^ 2 - taylorP4 u ^ 2 := by ring
    rw [hsub_sq, hsq3]
    field_simp [h1u3]
  have hsum_pos : 1 / 2 ≤ 1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u := by
    have : 0 < 1 / Real.sqrt (1 + u) ^ 3 := by positivity
    linarith
  have hnum : |1 - (1 + u) ^ 3 * taylorP4 u ^ 2| ≤ 10 * |u| ^ 5 := by
    rw [abs_sub_comm, hpoly, abs_mul, abs_pow, mul_comm (10 : ℝ)]
    exact mul_le_mul_of_nonneg_left hQ_bound (pow_nonneg (abs_nonneg u) 5)
  have hden : (27 / 64 : ℝ) ≤ (1 + u) ^ 3 := by
    calc (27 / 64 : ℝ) = (3 / 4) ^ 3 := by norm_num
      _ ≤ (1 + u) ^ 3 := pow_le_pow_left₀ (by norm_num) h1u 3
  have hprod : |1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u| * (1 / 2) ≤ (10 * |u| ^ 5) / (27 / 64) := by
    have hsum_gt0 : 0 < 1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u := lt_of_lt_of_le (by norm_num) hsum_pos
    calc |1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u| * (1 / 2)
        ≤ |1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u| * |1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u| := by
          rw [abs_of_pos hsum_gt0]
          exact mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)
      _ = |(1 / Real.sqrt (1 + u) ^ 3 - taylorP4 u) * (1 / Real.sqrt (1 + u) ^ 3 + taylorP4 u)| :=
          (abs_mul _ _).symm
      _ = |(1 - (1 + u) ^ 3 * taylorP4 u ^ 2) / (1 + u) ^ 3| := by rw [hdiff_id]
      _ = |1 - (1 + u) ^ 3 * taylorP4 u ^ 2| / (1 + u) ^ 3 := by
          rw [abs_div, abs_of_pos (pow_pos h1u_pos 3)]
      _ ≤ (10 * |u| ^ 5) / (27 / 64) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
  linarith [show (10 * |u| ^ 5) / (27 / 64) * 2 ≤ 100 * |u| ^ 5 by nlinarith [pow_nonneg (abs_nonneg u) 5]]

lemma integral_cos_pow_neg_pi_pi :
    (∫ θ in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi ∧
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ) = 0 ∧
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2) = Real.pi ∧
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 3) = 0 ∧
    (∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 4) = 3 * Real.pi / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp; ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.sin)]
    · simp
    · intro θ _; exact Real.hasDerivAt_sin θ
    · exact Real.continuous_cos.intervalIntegrable _ _
  · have h2 : ∀ θ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
      have := Real.cos_two_mul θ; linarith
    simp_rw [h2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => θ / 2 + Real.sin (2 * θ) / 4)]
    · simp [show 2 * (-Real.pi) = -(2 * Real.pi) by ring]; ring
    · intro θ _
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id' θ).div_const 2
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by simpa using (hasDerivAt_id' θ).const_mul 2
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ h2t).div_const 4
      exact (h1.add h3).congr_deriv (by ring)
    · exact (by fun_prop : Continuous fun θ => (1 + Real.cos (2 * θ)) / 2).intervalIntegrable _ _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => Real.sin θ - Real.sin θ ^ 3 / 3)]
    · simp
    · intro θ _
      have h1 := Real.hasDerivAt_sin θ
      have h2 := ((h1.pow 3).div_const 3)
      refine (h1.sub h2).congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq θ
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
      rw [show (3 : ℕ) - 1 = 2 by rfl]
      push_cast
      rw [hsin2]; ring
    · exact (by fun_prop : Continuous fun θ => Real.cos θ ^ 3).intervalIntegrable _ _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => 3 * θ / 8 + Real.sin (2 * θ) / 4 + Real.sin (4 * θ) / 32)]
    · have h4pi : Real.sin (4 * Real.pi) = 0 := by
        rw [show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
      have h4neg : Real.sin (4 * (-Real.pi)) = 0 := by
        rw [show (4 : ℝ) * (-Real.pi) = -(4 * Real.pi) by ring, Real.sin_neg, h4pi, neg_zero]
      have h2neg : Real.sin (2 * (-Real.pi)) = 0 := by
        rw [show (2 : ℝ) * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
      rw [h4pi, h4neg, h2neg, Real.sin_two_pi]; ring
    · intro θ _
      have h1 : HasDerivAt (fun t : ℝ => 3 * t / 8) (3 / 8) θ := by
        simpa using ((hasDerivAt_id' θ).const_mul 3).div_const 8
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by simpa using (hasDerivAt_id' θ).const_mul 2
      have h4t : HasDerivAt (fun t : ℝ => 4 * t) 4 θ := by simpa using (hasDerivAt_id' θ).const_mul 4
      have h2 := ((Real.hasDerivAt_sin (2 * θ)).comp θ h2t).div_const 4
      have h4 := ((Real.hasDerivAt_sin (4 * θ)).comp θ h4t).div_const 32
      refine ((h1.add h2).add h4).congr_deriv ?_
      have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring]; exact Real.cos_two_mul (2 * θ)
      rw [hc4, hc2]; ring
    · exact (by fun_prop : Continuous fun θ => Real.cos θ ^ 4).intervalIntegrable _ _

lemma radial_taylor2_integral {R z : ℝ} (hR : 0 ≤ R) (hz : 0 < z) :
    ∫ r in (0 : ℝ)..R, r * (Real.pi * z * (9 / 2 * (r ^ 2 + z ^ 2) - 15 / 2 * z ^ 2) /
        (Real.sqrt (r ^ 2 + z ^ 2)) ^ 7) =
      -(3 * Real.pi * R ^ 2 * z) / (2 * (Real.sqrt (R ^ 2 + z ^ 2)) ^ 5) := by
  let F : ℝ → ℝ := fun r => -(3 * Real.pi * z * r ^ 2) / (2 * (Real.sqrt (r ^ 2 + z ^ 2)) ^ 5)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F]; ring
  · intro r _
    have hd : 0 < r ^ 2 + z ^ 2 := by positivity
    set s := Real.sqrt (r ^ 2 + z ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hd
    have hsq : s ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt hd.le
    have h1 : HasDerivAt (fun t : ℝ => -(3 * Real.pi * z * t ^ 2)) (-(6 * Real.pi * z * r)) r :=
      (((hasDerivAt_pow 2 r).const_mul (3 * Real.pi * z)).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + z ^ 2)) (r / s) r := by
      have hi : HasDerivAt (fun t : ℝ => t ^ 2 + z ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (z ^ 2)
      exact (hi.sqrt hd.ne').congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => 2 * (Real.sqrt (t ^ 2 + z ^ 2)) ^ 5) (10 * r * s ^ 3) r := by
      refine ((h2.pow 5).const_mul 2).congr_deriv ?_
      rw [show (5 : ℕ) - 1 = 4 by rfl]; push_cast
      field_simp [hs.ne']; ring
    have hq := h1.div h3 (by positivity)
    refine hq.congr_deriv ?_
    change (-(6 * Real.pi * z * r) * (2 * s ^ 5) - -(3 * Real.pi * z * r ^ 2) * (10 * r * s ^ 3)) / (2 * s ^ 5) ^ 2 =
      r * (Real.pi * z * (9 / 2 * (r ^ 2 + z ^ 2) - 15 / 2 * z ^ 2) / s ^ 7)
    field_simp [hs.ne']
    rw [hsq]
    ring
  · apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_id
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; exact pow_ne_zero 7 (Real.sqrt_pos.mpr (by positivity)).ne'

lemma radial_taylor4_integral {R z : ℝ} (hR : 0 ≤ R) (hz : 0 < z) :
    ∫ r in (0 : ℝ)..R, r * (Real.pi * z *
        (225 / 32 * (r ^ 2 + z ^ 2) ^ 2 - 525 / 16 * z ^ 2 * (r ^ 2 + z ^ 2) + 945 / 32 * z ^ 4) /
        (Real.sqrt (r ^ 2 + z ^ 2)) ^ 11) =
      15 * Real.pi * R ^ 2 * z * (4 * z ^ 2 - 3 * R ^ 2) / (32 * (Real.sqrt (R ^ 2 + z ^ 2)) ^ 9) := by
  let F : ℝ → ℝ := fun r => 15 * Real.pi * z * r ^ 2 * (4 * z ^ 2 - 3 * r ^ 2) /
      (32 * (Real.sqrt (r ^ 2 + z ^ 2)) ^ 9)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F]; ring
  · intro r _
    have hd : 0 < r ^ 2 + z ^ 2 := by positivity
    set s := Real.sqrt (r ^ 2 + z ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr hd
    have hsq : s ^ 2 = r ^ 2 + z ^ 2 := Real.sq_sqrt hd.le
    have h1 : HasDerivAt (fun t : ℝ => 15 * Real.pi * z * t ^ 2 * (4 * z ^ 2 - 3 * t ^ 2))
        (15 * Real.pi * z * (8 * z ^ 2 * r - 12 * r ^ 3)) r := by
      have ha : HasDerivAt (fun t : ℝ => 15 * Real.pi * z * t ^ 2) (30 * Real.pi * z * r) r :=
        ((hasDerivAt_pow 2 r).const_mul (15 * Real.pi * z)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => 4 * z ^ 2 - 3 * t ^ 2) (-(6 * r)) r :=
        ((hasDerivAt_const r (4 * z ^ 2)).sub ((hasDerivAt_pow 2 r).const_mul 3)).congr_deriv (by ring)
      exact (ha.mul hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + z ^ 2)) (r / s) r := by
      have hi : HasDerivAt (fun t : ℝ => t ^ 2 + z ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (z ^ 2)
      exact (hi.sqrt hd.ne').congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => 32 * (Real.sqrt (t ^ 2 + z ^ 2)) ^ 9) (288 * r * s ^ 7) r := by
      refine ((h2.pow 9).const_mul 32).congr_deriv ?_
      rw [show (9 : ℕ) - 1 = 8 by rfl]; push_cast
      field_simp [hs.ne']; ring
    have hq := h1.div h3 (by positivity)
    refine hq.congr_deriv ?_
    change (15 * Real.pi * z * (8 * z ^ 2 * r - 12 * r ^ 3) * (32 * s ^ 9) -
        15 * Real.pi * z * r ^ 2 * (4 * z ^ 2 - 3 * r ^ 2) * (288 * r * s ^ 7)) / (32 * s ^ 9) ^ 2 =
      r * (Real.pi * z *
        (225 / 32 * (r ^ 2 + z ^ 2) ^ 2 - 525 / 16 * z ^ 2 * (r ^ 2 + z ^ 2) + 945 / 32 * z ^ 4) /
        s ^ 11)
    field_simp [hs.ne']
    rw [hsq]
    ring
  · apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_id
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; exact pow_ne_zero 11 (Real.sqrt_pos.mpr (by positivity)).ne'

noncomputable def diskF0 (R z : ℝ) : ℝ := 2 * Real.pi * (1 - z / Real.sqrt (R ^ 2 + z ^ 2))
noncomputable def diskI2 (R z : ℝ) : ℝ := -(3 * Real.pi * R ^ 2 * z) / (2 * (Real.sqrt (R ^ 2 + z ^ 2)) ^ 5)
noncomputable def diskI4 (R z : ℝ) : ℝ :=
  15 * Real.pi * R ^ 2 * z * (4 * z ^ 2 - 3 * R ^ 2) / (32 * (Real.sqrt (R ^ 2 + z ^ 2)) ^ 9)

noncomputable def diskPolyC0 (_ _ _ : ℝ) : ℝ := 1
noncomputable def diskPolyC1 (r c A : ℝ) : ℝ := 3 * r * c / A
noncomputable def diskPolyC2 (r c A : ℝ) : ℝ := -(3 / 2) / A + (15 / 2) * r ^ 2 * c ^ 2 / A ^ 2
noncomputable def diskPolyC3 (r c A : ℝ) : ℝ := -(15 / 2) * r * c / A ^ 2 + (35 / 2) * r ^ 3 * c ^ 3 / A ^ 3
noncomputable def diskPolyC4 (r c A : ℝ) : ℝ :=
  (15 / 8) / A ^ 2 - (105 / 4) * r ^ 2 * c ^ 2 / A ^ 3 + (315 / 8) * r ^ 4 * c ^ 4 / A ^ 4

noncomputable def diskPolySum (r c A ρ : ℝ) : ℝ :=
  diskPolyC0 r c A + diskPolyC1 r c A * ρ + diskPolyC2 r c A * ρ ^ 2 +
  diskPolyC3 r c A * ρ ^ 3 + diskPolyC4 r c A * ρ ^ 4

noncomputable def diskRemP (r c A ρ : ℝ) : ℝ :=
  -(35 / 16) * (ρ / A ^ 3 - 6 * r * c / A ^ 3) +
  (315 / 128) * (ρ ^ 3 / A ^ 4 - 8 * r * c * ρ ^ 2 / A ^ 4 + 24 * r ^ 2 * c ^ 2 * ρ / A ^ 4 -
    32 * r ^ 3 * c ^ 3 / A ^ 4)

lemma disk_taylor4_poly_split (r c A ρ : ℝ) (hA : A ≠ 0) :
    taylorP4 ((ρ ^ 2 - 2 * r * ρ * c) / A) = diskPolySum r c A ρ + ρ ^ 5 * diskRemP r c A ρ := by
  unfold taylorP4 diskPolySum diskPolyC0 diskPolyC1 diskPolyC2 diskPolyC3 diskPolyC4 diskRemP
  field_simp [hA]
  ring

lemma disk_taylor4_main_int {R z ρ : ℝ} (hR : 0 < R) (hz_pos : 0 < z) :
    (∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
      r * (z / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3) * diskPolySum r (Real.cos θ) (r ^ 2 + z ^ 2) ρ) =
    diskF0 R z + diskI2 R z * ρ ^ 2 + diskI4 R z * ρ ^ 4 := by
  have hlow_eval : ∀ r ∈ Icc (0 : ℝ) R,
      (∫ θ in (-Real.pi)..Real.pi,
        r * (z / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3) * diskPolySum r (Real.cos θ) (r ^ 2 + z ^ 2) ρ) =
      2 * Real.pi * (z * r / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3) +
      (r * (Real.pi * z * (9 / 2 * (r ^ 2 + z ^ 2) - 15 / 2 * z ^ 2) / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 7)) * ρ ^ 2 +
      (r * (Real.pi * z * (225 / 32 * (r ^ 2 + z ^ 2) ^ 2 - 525 / 16 * z ^ 2 * (r ^ 2 + z ^ 2) + 945 / 32 * z ^ 4) /
          (Real.sqrt (r ^ 2 + z ^ 2)) ^ 11)) * ρ ^ 4 := by
    intro r _
    set A := r ^ 2 + z ^ 2
    have hA : 0 < A := by positivity
    set s := Real.sqrt A
    have hs : 0 < s := Real.sqrt_pos.mpr hA
    have hsq : s ^ 2 = A := Real.sq_sqrt hA.le
    rw [intervalIntegral.integral_const_mul]
    obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := integral_cos_pow_neg_pi_pi
    have hpoly_θ : ∀ θ,
        diskPolySum r (Real.cos θ) A ρ =
        (1 - 3 / 2 / A * ρ ^ 2 + 15 / 8 / A ^ 2 * ρ ^ 4) * (1 : ℝ) +
        (3 * r / A * ρ - 15 / 2 * r / A ^ 2 * ρ ^ 3) * Real.cos θ +
        (15 / 2 * r ^ 2 / A ^ 2 * ρ ^ 2 - 105 / 4 * r ^ 2 / A ^ 3 * ρ ^ 4) * Real.cos θ ^ 2 +
        (35 / 2 * r ^ 3 / A ^ 3 * ρ ^ 3) * Real.cos θ ^ 3 +
        (315 / 8 * r ^ 4 / A ^ 4 * ρ ^ 4) * Real.cos θ ^ 4 := by
      intro θ; unfold diskPolySum diskPolyC0 diskPolyC1 diskPolyC2 diskPolyC3 diskPolyC4; ring
    simp_rw [hpoly_θ]
    have hci : ∀ (k : ℝ) (n : ℕ), IntervalIntegrable (fun θ => k * Real.cos θ ^ n) volume (-Real.pi) Real.pi :=
      fun k n => ((Real.continuous_cos.pow n).const_mul k).intervalIntegrable _ _
    have hci0 : IntervalIntegrable (fun _ : ℝ => (1 - 3 / 2 / A * ρ ^ 2 + 15 / 8 / A ^ 2 * ρ ^ 4) * (1 : ℝ)) volume (-Real.pi) Real.pi :=
      continuous_const.intervalIntegrable _ _
    have hci1 : IntervalIntegrable (fun θ => (3 * r / A * ρ - 15 / 2 * r / A ^ 2 * ρ ^ 3) * Real.cos θ) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.const_mul _).intervalIntegrable _ _
    have hci2 := hci (15 / 2 * r ^ 2 / A ^ 2 * ρ ^ 2 - 105 / 4 * r ^ 2 / A ^ 3 * ρ ^ 4) 2
    have hci3 := hci (35 / 2 * r ^ 3 / A ^ 3 * ρ ^ 3) 3
    have hci4 := hci (315 / 8 * r ^ 4 / A ^ 4 * ρ ^ 4) 4
    rw [intervalIntegral.integral_add (((hci0.add hci1).add hci2).add hci3) hci4]
    rw [intervalIntegral.integral_add ((hci0.add hci1).add hci2) hci3]
    rw [intervalIntegral.integral_add (hci0.add hci1) hci2]
    rw [intervalIntegral.integral_add hci0 hci1]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [hI0, hI1, hI2, hI3, hI4]
    rw [show s ^ 7 = s ^ 3 * (s ^ 2) ^ 2 by ring,
        show s ^ 11 = s ^ 3 * (s ^ 2) ^ 4 by ring, hsq]
    field_simp [hs.ne', hA.ne']
    dsimp only [A]
    ring
  rw [intervalIntegral.integral_congr (fun r hr => hlow_eval r (uIcc_of_le hR.le ▸ hr))]
  have hc0 : Continuous (fun r : ℝ => 2 * Real.pi * (z * r / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3)) := by
    apply Continuous.mul continuous_const
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc2 : Continuous (fun r : ℝ => (r * (Real.pi * z * (9 / 2 * (r ^ 2 + z ^ 2) - 15 / 2 * z ^ 2) /
      (Real.sqrt (r ^ 2 + z ^ 2)) ^ 7)) * ρ ^ 2) := by
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_id
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; exact pow_ne_zero 7 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc4 : Continuous (fun r : ℝ => (r * (Real.pi * z *
      (225 / 32 * (r ^ 2 + z ^ 2) ^ 2 - 525 / 16 * z ^ 2 * (r ^ 2 + z ^ 2) + 945 / 32 * z ^ 4) /
      (Real.sqrt (r ^ 2 + z ^ 2)) ^ 11)) * ρ ^ 4) := by
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_id
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro r; exact pow_ne_zero 11 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hi0 : IntervalIntegrable _ volume 0 R := hc0.intervalIntegrable 0 R
  have hi2 : IntervalIntegrable _ volume 0 R := hc2.intervalIntegrable 0 R
  have hi4 : IntervalIntegrable _ volume 0 R := hc4.intervalIntegrable 0 R
  rw [intervalIntegral.integral_add (hi0.add hi2) hi4]
  rw [intervalIntegral.integral_add hi0 hi2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_of_le hR.le, integral_radial_Ioc hz_pos hR.le]
  rw [radial_taylor2_integral hR.le hz_pos, radial_taylor4_integral hR.le hz_pos]
  rfl

lemma disk_taylor4_rem_bound {R A₀ r c A ρ : ℝ} (hR : 0 < R) (hA₀ : 0 < A₀)
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hcos1 : |c| ≤ 1) (hA_ge : A₀ ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |diskRemP r c A ρ| ≤
      (35 / 16) * (1 / A₀ ^ 3 + 6 * R / A₀ ^ 3) +
      (315 / 128) * (1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 + 24 * R ^ 2 / A₀ ^ 4 + 32 * R ^ 3 / A₀ ^ 4) := by
  unfold diskRemP
  have hA_pos : 0 < A := lt_of_lt_of_le hA₀ hA_ge
  have hA3 : A₀ ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hA₀.le hA_ge 3
  have hA4 : A₀ ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ hA₀.le hA_ge 4
  have h1 : |ρ / A ^ 3| ≤ 1 / A₀ ^ 3 := by
    rw [abs_div, abs_of_nonneg hρ0, abs_of_pos (pow_pos hA_pos 3)]
    exact div_le_div₀ zero_le_one hρ1 (pow_pos hA₀ 3) hA3
  have h2 : |6 * r * c / A ^ 3| ≤ 6 * R / A₀ ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hA_pos 3)]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hA₀ 3) hA3
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hr0]
    calc 6 * r * |c| ≤ 6 * R * 1 := mul_le_mul (by linarith) hcos1 (abs_nonneg _) (by positivity)
      _ = 6 * R := mul_one _
  have h3 : |ρ ^ 3 / A ^ 4| ≤ 1 / A₀ ^ 4 := by
    rw [abs_div, abs_of_nonneg (pow_nonneg hρ0 3), abs_of_pos (pow_pos hA_pos 4)]
    exact div_le_div₀ zero_le_one (pow_le_one₀ hρ0 hρ1) (pow_pos hA₀ 4) hA4
  have h4 : |8 * r * c * ρ ^ 2 / A ^ 4| ≤ 8 * R / A₀ ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos hA_pos 4)]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hA₀ 4) hA4
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hr0,
        abs_of_nonneg (sq_nonneg ρ)]
    have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have h8r : 8 * r * |c| ≤ 8 * R := by
      calc 8 * r * |c| ≤ 8 * R * 1 := mul_le_mul (by linarith) hcos1 (abs_nonneg _) (by positivity)
        _ = 8 * R := mul_one _
    calc 8 * r * |c| * ρ ^ 2 ≤ (8 * R) * 1 := mul_le_mul h8r hρ2 (sq_nonneg ρ) (by positivity)
      _ = 8 * R := mul_one _
  have h5 : |24 * r ^ 2 * c ^ 2 * ρ / A ^ 4| ≤ 24 * R ^ 2 / A₀ ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos hA_pos 4)]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hA₀ 4) hA4
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg c), abs_of_nonneg hρ0]
    have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg c) hcos1
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hrR 2
    have h24 : 24 * r ^ 2 * c ^ 2 ≤ 24 * R ^ 2 := by
      calc 24 * r ^ 2 * c ^ 2 ≤ 24 * R ^ 2 * 1 :=
            mul_le_mul (by linarith) hc2 (sq_nonneg c) (by positivity)
        _ = 24 * R ^ 2 := mul_one _
    calc 24 * r ^ 2 * c ^ 2 * ρ ≤ 24 * R ^ 2 * 1 := mul_le_mul h24 hρ1 hρ0 (by positivity)
      _ = 24 * R ^ 2 := mul_one _
  have h6 : |32 * r ^ 3 * c ^ 3 / A ^ 4| ≤ 32 * R ^ 3 / A₀ ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos hA_pos 4)]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hA₀ 4) hA4
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32),
        abs_of_nonneg (pow_nonneg hr0 3), abs_pow]
    have hc3 : |c| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg c) hcos1
    have hr3 : r ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hr0 hrR 3
    calc 32 * r ^ 3 * |c| ^ 3 ≤ 32 * R ^ 3 * 1 :=
          mul_le_mul (by linarith) hc3 (pow_nonneg (abs_nonneg c) 3) (by positivity)
      _ = 32 * R ^ 3 := mul_one _
  have hpA : |-(35 / 16 : ℝ) * (ρ / A ^ 3 - 6 * r * c / A ^ 3)| ≤
      35 / 16 * (1 / A₀ ^ 3 + 6 * R / A₀ ^ 3) := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add h1 h2)) (by norm_num)
  have h12 : |ρ ^ 3 / A ^ 4 - 8 * r * c * ρ ^ 2 / A ^ 4| ≤ 1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 :=
    le_trans (abs_sub _ _) (add_le_add h3 h4)
  have h123 : |ρ ^ 3 / A ^ 4 - 8 * r * c * ρ ^ 2 / A ^ 4 + 24 * r ^ 2 * c ^ 2 * ρ / A ^ 4| ≤
      1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 + 24 * R ^ 2 / A₀ ^ 4 :=
    le_trans (abs_add_le _ _) (add_le_add h12 h5)
  have h1234 : |ρ ^ 3 / A ^ 4 - 8 * r * c * ρ ^ 2 / A ^ 4 + 24 * r ^ 2 * c ^ 2 * ρ / A ^ 4 -
      32 * r ^ 3 * c ^ 3 / A ^ 4| ≤
      1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 + 24 * R ^ 2 / A₀ ^ 4 + 32 * R ^ 3 / A₀ ^ 4 :=
    le_trans (abs_sub _ _) (add_le_add h123 h6)
  have hpB : |(315 / 128 : ℝ) * (ρ ^ 3 / A ^ 4 - 8 * r * c * ρ ^ 2 / A ^ 4 +
      24 * r ^ 2 * c ^ 2 * ρ / A ^ 4 - 32 * r ^ 3 * c ^ 3 / A ^ 4)| ≤
      315 / 128 * (1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 + 24 * R ^ 2 / A₀ ^ 4 + 32 * R ^ 3 / A₀ ^ 4) := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left h1234 (by norm_num)
  exact le_trans (abs_add_le _ _) (add_le_add hpA hpB)

lemma disk_taylor4_bound {R z₀ : ℝ} (hR : 0 < R) (hz₀ : 0 < z₀) :
    ∃ K > 0, ∃ δ > 0, ∀ z ρ : ℝ,
      z₀ / 2 ≤ z → z ≤ 2 * z₀ → 0 ≤ ρ → ρ ≤ δ →
      |solidAngle (disk R) (eye ρ 0 z) - (diskF0 R z + diskI2 R z * ρ ^ 2 + diskI4 R z * ρ ^ 4)| ≤
        K * ρ ^ 5 := by
  let A₀ := (z₀ / 2) ^ 2
  have hA₀ : 0 < A₀ := by positivity
  let M_u := (2 * R + 1) / A₀
  have hMu : 0 < M_u := by positivity
  let δ := min 1 (1 / (4 * M_u))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  let B_hi : ℝ := (35 / 16) * (1 / A₀ ^ 3 + 6 * R / A₀ ^ 3) +
      (315 / 128) * (1 / A₀ ^ 4 + 8 * R / A₀ ^ 4 + 24 * R ^ 2 / A₀ ^ 4 + 32 * R ^ 3 / A₀ ^ 4)
  have hBhi_pos : 0 < B_hi := by positivity
  let K : ℝ := (2 * Real.pi * R ^ 2 * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) + 1
  refine ⟨K, by positivity, δ, hδ, ?_⟩
  intro z ρ hz1 hz2 hρ0 hρδ
  have hz_pos : 0 < z := by linarith
  have hρ1 : ρ ≤ 1 := le_trans hρδ hδ1
  rw [solidAngle_disk_polar_origin hR.le hz_pos.ne', ← disk_taylor4_main_int hR hz_pos (ρ := ρ)]
  have hker_cont : Continuous (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi, r * ker (eye ρ 0 z) (r * Real.cos θ, r * Real.sin θ)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hkc := continuous_ker (show eye ρ 0 z 2 ≠ 0 from hz_pos.ne')
    fun_prop
  have hlow_cont : Continuous (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi,
      r * (z / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3) * diskPolySum r (Real.cos θ) (r ^ 2 + z ^ 2) ρ) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold diskPolySum diskPolyC0 diskPolyC1 diskPolyC2 diskPolyC3 diskPolyC4
    have h1 : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + z ^ 2)) := by fun_prop
    have hneA : ∀ p : ℝ × ℝ, p.1 ^ 2 + z ^ 2 ≠ 0 := fun p => by positivity
    have hneS : ∀ p : ℝ × ℝ, (Real.sqrt (p.1 ^ 2 + z ^ 2)) ^ 3 ≠ 0 := fun p =>
      pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    apply Continuous.mul
    · exact Continuous.mul continuous_fst (Continuous.div continuous_const (h1.pow 3) hneS)
    · apply Continuous.add; apply Continuous.add; apply Continuous.add; apply Continuous.add
      · exact continuous_const
      · exact Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) hneA) continuous_const
      · exact Continuous.mul (Continuous.add (Continuous.div continuous_const (by fun_prop) hneA)
          (Continuous.div (by fun_prop) (by fun_prop) (fun p => pow_ne_zero 2 (hneA p)))) continuous_const
      · exact Continuous.mul (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) (fun p => pow_ne_zero 2 (hneA p)))
          (Continuous.div (by fun_prop) (by fun_prop) (fun p => pow_ne_zero 3 (hneA p)))) continuous_const
      · exact Continuous.mul (Continuous.add (Continuous.sub
          (Continuous.div continuous_const (by fun_prop) (fun p => pow_ne_zero 2 (hneA p)))
          (Continuous.div (by fun_prop) (by fun_prop) (fun p => pow_ne_zero 3 (hneA p))))
          (Continuous.div (by fun_prop) (by fun_prop) (fun p => pow_ne_zero 4 (hneA p)))) continuous_const
  rw [← intervalIntegral.integral_sub (hker_cont.intervalIntegrable _ _) (hlow_cont.intervalIntegrable _ _)]
  have hpt : ∀ r ∈ Ioc (0 : ℝ) R,
      ‖(∫ θ in (-Real.pi)..Real.pi, r * ker (eye ρ 0 z) (r * Real.cos θ, r * Real.sin θ)) -
       (∫ θ in (-Real.pi)..Real.pi,
          r * (z / (Real.sqrt (r ^ 2 + z ^ 2)) ^ 3) * diskPolySum r (Real.cos θ) (r ^ 2 + z ^ 2) ρ)‖ ≤
      (2 * Real.pi * R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hrR : r ≤ R := hr.2
    set A := r ^ 2 + z ^ 2
    have hA_ge : A₀ ≤ A := by dsimp [A, A₀]; nlinarith [sq_nonneg r]
    have hA_pos : 0 < A := lt_of_lt_of_le hA₀ hA_ge
    have hs_ge : z₀ / 2 ≤ Real.sqrt A := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ z₀ / 2)]
      exact Real.sqrt_le_sqrt (by dsimp [A]; nlinarith [sq_nonneg r])
    have hs3_ge : (z₀ / 2) ^ 3 ≤ (Real.sqrt A) ^ 3 := pow_le_pow_left₀ (by linarith) hs_ge 3
    have hkc : Continuous (fun θ => r * ker (eye ρ 0 z) (r * Real.cos θ, r * Real.sin θ)) := by
      have := continuous_ker (show eye ρ 0 z 2 ≠ 0 from hz_pos.ne'); fun_prop
    have hlc : Continuous (fun θ => r * (z / (Real.sqrt A) ^ 3) * diskPolySum r (Real.cos θ) A ρ) := by
      unfold diskPolySum diskPolyC0 diskPolyC1 diskPolyC2 diskPolyC3 diskPolyC4; fun_prop
    rw [← intervalIntegral.integral_sub (hkc.intervalIntegrable _ _) (hlc.intervalIntegrable _ _)]
    have hθ_bound : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
        ‖r * ker (eye ρ 0 z) (r * Real.cos θ, r * Real.sin θ) -
         r * (z / (Real.sqrt A) ^ 3) * diskPolySum r (Real.cos θ) A ρ‖ ≤
        (R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by
      intro θ _
      set u := (ρ ^ 2 - 2 * r * ρ * Real.cos θ) / A
      have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hu_le : |u| ≤ M_u * ρ := by
        dsimp [u, M_u]
        rw [abs_div, abs_of_pos hA_pos]
        have hnum : |ρ ^ 2 - 2 * r * ρ * Real.cos θ| ≤ (2 * R + 1) * ρ := by
          have : ρ ^ 2 - 2 * r * ρ * Real.cos θ = ρ * (ρ - 2 * r * Real.cos θ) := by ring
          rw [this, abs_mul, abs_of_nonneg hρ0]
          have h1 : |ρ - 2 * r * Real.cos θ| ≤ 2 * R + 1 := by
            calc |ρ - 2 * r * Real.cos θ| ≤ |ρ| + |2 * r * Real.cos θ| := abs_sub _ _
              _ = ρ + 2 * r * |Real.cos θ| := by rw [abs_of_nonneg hρ0, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hr0]
              _ ≤ 1 + 2 * R * 1 := add_le_add hρ1 (mul_le_mul (by linarith) hcos1 (abs_nonneg _) (by positivity))
              _ = 2 * R + 1 := by ring
          calc ρ * |ρ - 2 * r * Real.cos θ| ≤ ρ * (2 * R + 1) := mul_le_mul_of_nonneg_left h1 hρ0
            _ = (2 * R + 1) * ρ := mul_comm _ _
        calc |ρ ^ 2 - 2 * r * ρ * Real.cos θ| / A ≤ ((2 * R + 1) * ρ) / A₀ :=
              div_le_div₀ (by positivity) hnum hA₀ hA_ge
          _ = (2 * R + 1) / A₀ * ρ := by ring
      have hu4 : |u| ≤ 1 / 4 := by
        have hδ2 : δ ≤ 1 / (4 * M_u) := min_le_right _ _
        calc |u| ≤ M_u * ρ := hu_le
          _ ≤ M_u * (1 / (4 * M_u)) := mul_le_mul_of_nonneg_left (le_trans hρδ hδ2) hMu.le
          _ = 1 / 4 := by field_simp [hMu.ne']
      have hker_eq : ker (eye ρ 0 z) (r * Real.cos θ, r * Real.sin θ) =
          (z / (Real.sqrt A) ^ 3) * (1 / (Real.sqrt (1 + u)) ^ 3) := by
        unfold ker
        simp only [eye_apply_0, eye_apply_1, eye_apply_2, sub_zero, abs_of_pos hz_pos]
        have hsq_eq : (r * Real.cos θ - ρ) ^ 2 + (r * Real.sin θ) ^ 2 + z ^ 2 = A * (1 + u) := by
          have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
          dsimp only [u]
          rw [mul_add, mul_one, mul_div_cancel₀ _ hA_pos.ne']
          dsimp only [A]
          linear_combination hcs
        rw [hsq_eq, Real.sqrt_mul hA_pos.le, mul_pow]
        ring
      have hrem_bound : |diskRemP r (Real.cos θ) A ρ| ≤ B_hi :=
        disk_taylor4_rem_bound hR hA₀ hr0 hrR hcos1 hA_ge hρ0 hρ1
      rw [hker_eq, Real.norm_eq_abs]
      have hfactor : r * ((z / (Real.sqrt A) ^ 3) * (1 / (Real.sqrt (1 + u)) ^ 3)) -
          r * (z / (Real.sqrt A) ^ 3) * diskPolySum r (Real.cos θ) A ρ =
          (r * (z / (Real.sqrt A) ^ 3)) *
            ((1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u) + ρ ^ 5 * diskRemP r (Real.cos θ) A ρ) := by
        have hsp := disk_taylor4_poly_split r (Real.cos θ) A ρ hA_pos.ne'
        dsimp only [u]
        linear_combination (r * (z / (Real.sqrt A) ^ 3)) * hsp
      rw [hfactor, abs_mul]
      have hpref : |r * (z / (Real.sqrt A) ^ 3)| ≤ R * (2 * z₀) / (z₀ / 2) ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        calc r * (z / (Real.sqrt A) ^ 3) = (r * z) / (Real.sqrt A) ^ 3 := by ring
          _ ≤ (R * (2 * z₀)) / (z₀ / 2) ^ 3 :=
              div_le_div₀ (by positivity) (mul_le_mul hrR hz2 hz_pos.le hR.le) (by positivity) hs3_ge
      have herr : |(1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u) + ρ ^ 5 * diskRemP r (Real.cos θ) A ρ| ≤
          (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by
        have ht4 := inv_sqrt_cube_taylor4 hu4
        have hu5 : |u| ^ 5 ≤ M_u ^ 5 * ρ ^ 5 := by
          calc |u| ^ 5 ≤ (M_u * ρ) ^ 5 := pow_le_pow_left₀ (abs_nonneg u) hu_le 5
            _ = M_u ^ 5 * ρ ^ 5 := mul_pow M_u ρ 5
        calc |(1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u) + ρ ^ 5 * diskRemP r (Real.cos θ) A ρ|
            ≤ |1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u| + |ρ ^ 5 * diskRemP r (Real.cos θ) A ρ| := abs_add_le _ _
          _ ≤ 100 * |u| ^ 5 + ρ ^ 5 * B_hi := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 5)]
              exact add_le_add ht4 (mul_le_mul_of_nonneg_left hrem_bound (pow_nonneg hρ0 5))
          _ ≤ 100 * (M_u ^ 5 * ρ ^ 5) + ρ ^ 5 * B_hi :=
              add_le_add (mul_le_mul_of_nonneg_left hu5 (by norm_num)) le_rfl
          _ = (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by ring
      calc |r * (z / (Real.sqrt A) ^ 3)| * |(1 / (Real.sqrt (1 + u)) ^ 3 - taylorP4 u) + ρ ^ 5 * diskRemP r (Real.cos θ) A ρ|
          ≤ (R * (2 * z₀) / (z₀ / 2) ^ 3) * ((100 * M_u ^ 5 + B_hi) * ρ ^ 5) :=
            mul_le_mul hpref herr (abs_nonneg _) (by positivity)
        _ = (R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := (R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5)
      (fun θ hθ => by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact hθ_bound θ hθ)
    calc ‖_‖ ≤ (R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 * |Real.pi - -Real.pi| := hnorm
      _ = (2 * Real.pi * R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by
          rw [abs_of_pos (by linarith [Real.pi_pos])]; ring
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
    (C := (2 * Real.pi * R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5)
    (fun r hr => by rw [uIoc_of_le hR.le] at hr; exact hpt r hr)
  rw [Real.norm_eq_abs] at houter
  calc |∫ r in (0 : ℝ)..R, _|
      ≤ (2 * Real.pi * R * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 * |R - 0| := houter
    _ = (2 * Real.pi * R ^ 2 * (2 * z₀) / (z₀ / 2) ^ 3) * (100 * M_u ^ 5 + B_hi) * ρ ^ 5 := by
        rw [sub_zero, abs_of_pos hR]; ring
    _ ≤ K * ρ ^ 5 := by dsimp [K]; linarith [pow_nonneg hρ0 5]

lemma hasDerivAt_diskF0 {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    HasDerivAt (diskF0 R) (-(2 * Real.pi * R ^ 2) / (Real.sqrt (R ^ 2 + z ^ 2)) ^ 3) z := by
  unfold diskF0
  have hd : 0 < R ^ 2 + z ^ 2 := by positivity
  set s := Real.sqrt (R ^ 2 + z ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hsq : s ^ 2 = R ^ 2 + z ^ 2 := Real.sq_sqrt hd.le
  have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 + t ^ 2)) (z / s) z := by
    have hi : HasDerivAt (fun t : ℝ => R ^ 2 + t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add (R ^ 2)
    exact (hi.sqrt hd.ne').congr_deriv (by ring)
  have h2 := ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).div h1 hs.ne')).const_mul (2 * Real.pi)
  refine h2.congr_deriv ?_
  rw [show s ^ 3 = s ^ 2 * s by ring, hsq]
  field_simp [hs.ne', hd.ne']
  rw [show Real.sqrt (R ^ 2 + z ^ 2) = s from rfl, ← sq, hsq]; ring

lemma hasDerivAt_diskF0_deriv {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    HasDerivAt (fun t => -(2 * Real.pi * R ^ 2) / (Real.sqrt (R ^ 2 + t ^ 2)) ^ 3)
      (6 * Real.pi * R ^ 2 * z / (Real.sqrt (R ^ 2 + z ^ 2)) ^ 5) z := by
  have hd : 0 < R ^ 2 + z ^ 2 := by positivity
  set s := Real.sqrt (R ^ 2 + z ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hsq : s ^ 2 = R ^ 2 + z ^ 2 := Real.sq_sqrt hd.le
  have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 + t ^ 2)) (z / s) z := by
    have hi : HasDerivAt (fun t : ℝ => R ^ 2 + t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add (R ^ 2)
    exact (hi.sqrt hd.ne').congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt (R ^ 2 + t ^ 2)) ^ 3) (3 * z * s) z := by
    refine (h1.pow 3).congr_deriv ?_
    rw [show (3 : ℕ) - 1 = 2 by rfl]; push_cast
    field_simp [hs.ne']; ring
  have h3 := (hasDerivAt_const z (-(2 * Real.pi * R ^ 2))).div h2 (by positivity)
  refine h3.congr_deriv ?_
  rw [show Real.sqrt (R ^ 2 + z ^ 2) = s from rfl]
  field_simp [hs.ne']; ring

lemma hasDerivAt_diskI2 {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    HasDerivAt (diskI2 R)
      (-(3 * Real.pi * R ^ 2 * (R ^ 2 - 4 * z ^ 2)) / (2 * (Real.sqrt (R ^ 2 + z ^ 2)) ^ 7)) z := by
  unfold diskI2
  have hd : 0 < R ^ 2 + z ^ 2 := by positivity
  set s := Real.sqrt (R ^ 2 + z ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hsq : s ^ 2 = R ^ 2 + z ^ 2 := Real.sq_sqrt hd.le
  have h1 : HasDerivAt (fun t : ℝ => -(3 * Real.pi * R ^ 2 * t)) (-(3 * Real.pi * R ^ 2)) z :=
    (((hasDerivAt_id' z).const_mul (3 * Real.pi * R ^ 2)).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (R ^ 2 + t ^ 2)) (z / s) z := by
    have hi : HasDerivAt (fun t : ℝ => R ^ 2 + t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add (R ^ 2)
    exact (hi.sqrt hd.ne').congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => 2 * (Real.sqrt (R ^ 2 + t ^ 2)) ^ 5) (10 * z * s ^ 3) z := by
    refine ((h2.pow 5).const_mul 2).congr_deriv ?_
    rw [show (5 : ℕ) - 1 = 4 by rfl]; push_cast
    field_simp [hs.ne']; ring
  have h4 := h1.div h3 (by positivity)
  refine h4.congr_deriv ?_
  rw [show Real.sqrt (R ^ 2 + z ^ 2) = s from rfl]
  rw [show s ^ 7 = s ^ 3 * (s ^ 2) ^ 2 by ring, show s ^ 5 = s ^ 3 * s ^ 2 by ring, hsq]
  field_simp [hs.ne']
  ring

lemma diskF0_quad_approx {R z₀ : ℝ} (hR : 0 < R) (hz₀ : 0 < z₀) :
    Tendsto (fun Δ : ℝ =>
      (diskF0 R (z₀ + Δ) - diskF0 R z₀ -
        (-(2 * Real.pi * R ^ 2) / (Real.sqrt (R ^ 2 + z₀ ^ 2)) ^ 3) * Δ) / Δ ^ 2)
      (nhdsWithin 0 ({0}ᶜ))
      (nhds ((6 * Real.pi * R ^ 2 * z₀ / (Real.sqrt (R ^ 2 + z₀ ^ 2)) ^ 5) / 2)) := by
  -- By Cauchy mean value theorem / L'Hopital on num(Δ) / Δ^2!
  set f1 : ℝ → ℝ := fun z => -(2 * Real.pi * R ^ 2) / (Real.sqrt (R ^ 2 + z ^ 2)) ^ 3
  set f2 : ℝ := 6 * Real.pi * R ^ 2 * z₀ / (Real.sqrt (R ^ 2 + z₀ ^ 2)) ^ 5
  have hderiv_f1 : HasDerivAt f1 f2 z₀ := hasDerivAt_diskF0_deriv hR hz₀
  have hlim_slope : Tendsto (fun Δ : ℝ => (f1 (z₀ + Δ) - f1 z₀) / (2 * Δ))
      (nhdsWithin 0 ({0}ᶜ)) (nhds (f2 / 2)) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_f1
    have h2 : Tendsto (fun Δ : ℝ => ((f1 (z₀ + Δ) - f1 z₀) / Δ) / 2) (nhdsWithin 0 ({0}ᶜ)) (nhds (f2 / 2)) := by
      simpa [div_eq_inv_mul] using (h1.div_const 2)
    refine h2.congr' (eventually_nhdsWithin_of_forall fun Δ _ => by ring)
  -- Use integral form: diskF0(z₀ + Δ) - diskF0(z₀) - f1(z₀)*Δ = ∫ s in 0..Δ, (f1(z₀ + s) - f1(z₀))
  have hint_eq : ∀ᶠ Δ in nhdsWithin (0 : ℝ) ({0}ᶜ),
      diskF0 R (z₀ + Δ) - diskF0 R z₀ - f1 z₀ * Δ =
        ∫ s in (0 : ℝ)..Δ, (f1 (z₀ + s) - f1 z₀) := by
    have hball : ∀ᶠ Δ in nhds (0 : ℝ), |Δ| < z₀ / 2 :=
      Metric.eventually_nhds_iff.mpr ⟨z₀ / 2, by positivity, fun Δ hΔ => by simpa [Real.dist_eq] using hΔ⟩
    refine (hball.filter_mono nhdsWithin_le_nhds).mono fun Δ hΔ => ?_
    have hpos : ∀ s ∈ uIcc 0 Δ, 0 < z₀ + s := by
      intro s hs
      have h1 : |s| ≤ |Δ| := by
        rcases le_total 0 Δ with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      linarith [(abs_le.mp (le_trans h1 hΔ.le)).1]
    have hderiv : ∀ s ∈ uIcc 0 Δ,
        HasDerivAt (fun t => diskF0 R (z₀ + t) - diskF0 R z₀ - f1 z₀ * t) (f1 (z₀ + s) - f1 z₀) s := by
      intro s hs
      have hadd : HasDerivAt (fun t => z₀ + t) 1 s := (hasDerivAt_id' s).const_add z₀
      have hcomp := (hasDerivAt_diskF0 hR (hpos s hs)).comp s hadd
      have hlin : HasDerivAt (fun t => f1 z₀ * t) (f1 z₀) s := by simpa using (hasDerivAt_id' s).const_mul (f1 z₀)
      exact ((hcomp.sub_const (diskF0 R z₀)).sub hlin).congr_deriv (by ring)
    have hcont : ContinuousOn (fun s => f1 (z₀ + s) - f1 z₀) (uIcc 0 Δ) := by
      apply ContinuousOn.sub _ continuousOn_const
      apply ContinuousOn.div continuousOn_const
      · fun_prop
      · intro s _; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
    simp only [add_zero, sub_self, mul_zero, sub_zero] at hftc
    exact hftc.symm
  -- Direct ε-δ from hderiv_f1: |f1(z₀ + s) - f1(z₀) - f2 * s| ≤ ε * |s| for |s| < δ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_f1
  rw [Metric.tendsto_nhds] at hslope
  have hev := hslope (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hev
  let δ := min (z₀ / 2) δ₁
  have hδ : 0 < δ := lt_min (by positivity) hδ₁
  have hball : ∀ᶠ Δ in nhdsWithin (0 : ℝ) ({0}ᶜ), |Δ| < δ := by
    refine (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun Δ hΔ => by simpa [Real.dist_eq] using hΔ⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [hint_eq, hball, self_mem_nhdsWithin] with Δ hΔ_eq hΔ_lt hΔ_ne
  have hΔ0 : Δ ≠ 0 := hΔ_ne
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ0
  rw [hΔ_eq, Real.dist_eq]
  have hint_lin : ∫ s in (0 : ℝ)..Δ, f2 * s = (f2 / 2) * Δ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hdiff : (∫ s in (0 : ℝ)..Δ, (f1 (z₀ + s) - f1 z₀)) / Δ ^ 2 - f2 / 2 =
      (∫ s in (0 : ℝ)..Δ, (f1 (z₀ + s) - f1 z₀ - f2 * s)) / Δ ^ 2 := by
    have hc1 : Continuous (fun s => f1 (z₀ + s) - f1 z₀) := by
      apply Continuous.sub _ continuous_const
      apply Continuous.div continuous_const (by fun_prop)
      intro s; exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    have hc2 : Continuous (fun s => f2 * s) := by fun_prop
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), hint_lin]
    field_simp [hΔ2.ne']
  rw [hdiff, abs_div, abs_of_pos hΔ2]
  have hpt_err : ∀ s ∈ uIoc 0 Δ, ‖f1 (z₀ + s) - f1 z₀ - f2 * s‖ ≤ (ε / 2) * |Δ| := by
    intro s hs
    rw [Real.norm_eq_abs]
    by_cases hs0 : s = 0
    · rw [hs0]; simp; positivity
    · have hs_le : |s| ≤ |Δ| := by
        rcases le_total 0 Δ with h | h
        · rw [uIoc_of_le h] at hs; rw [abs_of_pos hs.1, abs_of_nonneg h]; exact hs.2
        · rw [uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      have hs_lt : |s| < δ₁ := lt_of_le_of_lt hs_le (lt_of_lt_of_le hΔ_lt (min_le_right _ _))
      have hsp := hδ₁_prop (by simpa [Real.dist_eq] using hs_lt) hs0
      rw [Real.dist_eq, smul_eq_mul] at hsp
      have h1 : |f1 (z₀ + s) - f1 z₀ - f2 * s| = |s| * |s⁻¹ * (f1 (z₀ + s) - f1 z₀) - f2| := by
        rw [← abs_mul]; congr 1; field_simp [hs0]
      rw [h1]
      calc |s| * |s⁻¹ * (f1 (z₀ + s) - f1 z₀) - f2|
          ≤ |s| * (ε / 2) := mul_le_mul_of_nonneg_left hsp.le (abs_nonneg s)
        _ ≤ |Δ| * (ε / 2) := mul_le_mul_of_nonneg_right hs_le (half_pos hε).le
        _ = (ε / 2) * |Δ| := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Δ)
    (C := (ε / 2) * |Δ|) hpt_err
  rw [Real.norm_eq_abs, sub_zero] at hnorm
  have hsq : |Δ| * |Δ| = Δ ^ 2 := by rw [← sq, sq_abs]
  calc |∫ s in (0 : ℝ)..Δ, (f1 (z₀ + s) - f1 z₀ - f2 * s)| / Δ ^ 2
      ≤ ((ε / 2) * |Δ| * |Δ|) / Δ ^ 2 := div_le_div_of_nonneg_right hnorm hΔ2.le
    _ = ε / 2 := by rw [mul_assoc, hsq]; field_simp [hΔ2.ne']
    _ < ε := half_lt_self hε

lemma disk_no_axisym_quadric {R q z₀ B C : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq2 : q < 2 * Real.pi)
    (hz₀ : 0 < z₀) (hz₀_mem : eye 0 0 z₀ ∈ levelSet (disk R) q)
    (r_fn : ℝ → ℝ) (hr_pos : ∀ t, 0 < r_fn t)
    (hr_mem : ∀ t, (r_fn t • eye t 0 z₀) ∈ levelSet (disk R) q)
    (hr_tendsto : Tendsto r_fn (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hBC_z₀ : B * z₀ ^ 2 + C * z₀ = R ^ 2)
    (hquad_eq : ∀ t : ℝ, 0 < t →
      (r_fn t * t) ^ 2 + B * (r_fn t * z₀) ^ 2 + C * (r_fn t * z₀) - R ^ 2 = 0) :
    False := by
  let ρ : ℝ → ℝ := fun t => r_fn t * t
  let Δ : ℝ → ℝ := fun t => r_fn t * z₀ - z₀
  have hρ_lim : Tendsto ρ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hr_tendsto.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hΔ_lim : Tendsto Δ (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using (hr_tendsto.mul_const z₀).sub_const z₀
  set M := 2 * B * z₀ + C
  have hΔ_alg : ∀ t > 0, M * Δ t + B * Δ t ^ 2 + ρ t ^ 2 = 0 := by
    intro t ht
    have h1 := hquad_eq t ht
    dsimp only [M, Δ, ρ]
    linear_combination h1 - hBC_z₀
  obtain ⟨K, hK, δ, hδ, htaylor⟩ := disk_taylor4_bound hR hz₀
  have hΩ_eq : ∀ t > 0, solidAngle (disk R) (eye (ρ t) 0 (z₀ + Δ t)) = diskF0 R z₀ := by
    intro t ht
    have hEq : eye (ρ t) 0 (z₀ + Δ t) = r_fn t • eye t 0 z₀ := by
      ext i; fin_cases i <;> simp [eye, ρ, Δ]
    rw [hEq, (hr_mem t).2, ← hz₀_mem.2, solidAngle_disk_axis hR.le hz₀]; rfl
  have hev_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      0 < t ∧ 0 < ρ t ∧ ρ t ≤ δ ∧ z₀ / 2 ≤ z₀ + Δ t ∧ z₀ + Δ t ≤ 2 * z₀ := by
    have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ρ t < δ := hρ_lim.eventually (Iio_mem_nhds hδ)
    have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), -(z₀ / 2) < Δ t := hΔ_lim.eventually (Ioi_mem_nhds (by linarith))
    have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), Δ t < z₀ := hΔ_lim.eventually (Iio_mem_nhds hz₀)
    filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with t ht h1' h2' h3'
    exact ⟨ht, mul_pos (hr_pos t) ht, h1'.le, by linarith, by linarith⟩
  have hΩ_err : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      |diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 +
        diskI4 R (z₀ + Δ t) * ρ t ^ 4| ≤ K * ρ t ^ 5 := by
    filter_upwards [hev_t] with t ⟨ht, hρp, hρle, hz1, hz2⟩
    have htb := htaylor (z₀ + Δ t) (ρ t) hz1 hz2 hρp.le hρle
    rw [hΩ_eq t ht, abs_sub_comm] at htb
    convert htb using 2; ring
  set S := R ^ 2 + z₀ ^ 2
  have hS : 0 < S := by positivity
  set s₀ := Real.sqrt S
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hS
  have hsq₀ : s₀ ^ 2 = S := Real.sq_sqrt hS.le
  set f₁ := -(2 * Real.pi * R ^ 2) / s₀ ^ 3
  set f₂ := 6 * Real.pi * R ^ 2 * z₀ / s₀ ^ 5
  set I2' := -(3 * Real.pi * R ^ 2 * (R ^ 2 - 4 * z₀ ^ 2)) / (2 * s₀ ^ 7)
  have hf₁_neg : f₁ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
  -- Step 1: Prove M ≠ 0
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hB_neg : B < 0 := by
      obtain ⟨t, ht, hρp, _, _, _⟩ := hev_t.exists
      have h1 := hΔ_alg t ht; rw [hM0, zero_mul, zero_add] at h1
      have hρ2 : 0 < ρ t ^ 2 := sq_pos_of_pos hρp
      have hΔ2 : 0 ≤ Δ t ^ 2 := sq_nonneg _
      nlinarith
    have hΔ_ne : ∀ t > 0, Δ t ≠ 0 := fun t ht h0 => by
      have h1 := hΔ_alg t ht; rw [hM0, h0] at h1
      have hρ2 : 0 < ρ t ^ 2 := sq_pos_of_pos (mul_pos (hr_pos t) ht)
      linarith
    have hratio : ∀ t > 0, |Δ t| = ρ t / Real.sqrt (-B) := by
      intro t ht
      have h1 := hΔ_alg t ht; rw [hM0, zero_mul, zero_add] at h1
      have h2 : (-B) * Δ t ^ 2 = ρ t ^ 2 := by linarith
      have h3 : (Real.sqrt (-B) * |Δ t|) ^ 2 = ρ t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs]; exact h2
      have h4 : Real.sqrt (-B) * |Δ t| = ρ t := by
        have hnn1 : 0 ≤ Real.sqrt (-B) * |Δ t| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
        have hnn2 : 0 ≤ ρ t := (mul_pos (hr_pos t) ht).le
        nlinarith
      exact (eq_div_iff (Real.sqrt_pos.mpr (show 0 < -B by linarith)).ne').mpr (by rw [mul_comm]; exact h4)
    have hΔ_tendsto_nhdsWithin : Tendsto Δ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hΔ_lim, eventually_nhdsWithin_of_forall fun t ht => hΔ_ne t ht⟩
    have hf1_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / Δ t)
        (nhdsWithin 0 (Ioi 0)) (nhds f₁) := by
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_diskF0 hR hz₀)).comp hΔ_tendsto_nhdsWithin
      refine h1.congr fun t => ?_; simp [Function.comp, div_eq_inv_mul]
    have hrem_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / Δ t)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcontI2 : ContinuousAt (diskI2 R) z₀ := (hasDerivAt_diskI2 hR hz₀).continuousAt
      have hcontI4 : ContinuousAt (diskI4 R) z₀ := by
        unfold diskI4
        apply ContinuousAt.div (by fun_prop) (by fun_prop)
        exact mul_ne_zero (by norm_num) (pow_ne_zero 9 hs₀.ne')
      have hI2_lim : Tendsto (fun t => diskI2 R (z₀ + Δ t) * (ρ t ^ 2 / Δ t)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hq : Tendsto (fun t => ρ t ^ 2 / Δ t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hEq : (fun t => ‖ρ t ^ 2 / Δ t‖) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun t => Real.sqrt (-B) * ρ t) := by
            refine eventually_nhdsWithin_of_forall fun t ht => ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (mul_pos (hr_pos t) ht)), hratio t ht]
            have hρp : ρ t ≠ 0 := (mul_pos (hr_pos t) ht).ne'
            have hsb : Real.sqrt (-B) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp [hρp, hsb]
            dsimp only [ρ]; ring
          rw [tendsto_congr' hEq]
          simpa using hρ_lim.const_mul (Real.sqrt (-B))
        simpa using (hcontI2.tendsto.comp (by simpa using hΔ_lim.const_add z₀)).mul hq
      have hI4_lim : Tendsto (fun t => diskI4 R (z₀ + Δ t) * (ρ t ^ 4 / Δ t)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hq : Tendsto (fun t => ρ t ^ 4 / Δ t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hEq : (fun t => ‖ρ t ^ 4 / Δ t‖) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun t => Real.sqrt (-B) * ρ t ^ 3) := by
            refine eventually_nhdsWithin_of_forall fun t ht => ?_
            dsimp only
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (mul_pos (hr_pos t) ht) 4), hratio t ht]
            have hρp : ρ t ≠ 0 := (mul_pos (hr_pos t) ht).ne'
            have hsb : Real.sqrt (-B) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp [hρp, hsb]
            dsimp only [ρ]; ring
          rw [tendsto_congr' hEq]
          simpa using (hρ_lim.pow 3).const_mul (Real.sqrt (-B))
        simpa using (hcontI4.tendsto.comp (by simpa using hΔ_lim.const_add z₀)).mul hq
      have herr_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀ +
          diskI2 R (z₀ + Δ t) * ρ t ^ 2 + diskI4 R (z₀ + Δ t) * ρ t ^ 4) / Δ t)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa using (hρ_lim.pow 4).const_mul (K * Real.sqrt (-B)))
        filter_upwards [hΩ_err, self_mem_nhdsWithin] with t ht_err ht
        rw [Real.norm_eq_abs, abs_div, hratio t ht]
        have hρp : 0 < ρ t := mul_pos (hr_pos t) ht
        have hsb : 0 < Real.sqrt (-B) := Real.sqrt_pos.mpr (by linarith)
        calc |diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 + diskI4 R (z₀ + Δ t) * ρ t ^ 4| /
              (ρ t / Real.sqrt (-B))
            ≤ (K * ρ t ^ 5) / (ρ t / Real.sqrt (-B)) := div_le_div_of_nonneg_right ht_err (by positivity)
          _ = K * Real.sqrt (-B) * ρ t ^ 4 := by field_simp [hρp.ne', hsb.ne']
      have hEq : (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / Δ t) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 +
            diskI4 R (z₀ + Δ t) * ρ t ^ 4) / Δ t -
            diskI2 R (z₀ + Δ t) * (ρ t ^ 2 / Δ t) - diskI4 R (z₀ + Δ t) * (ρ t ^ 4 / Δ t) := by
        refine eventually_nhdsWithin_of_forall fun t ht => ?_
        have hne := hΔ_ne t ht
        field_simp [hne]; ring
      rw [tendsto_congr' hEq]
      simpa using (herr_lim.sub hI2_lim).sub hI4_lim
    have : f₁ = 0 := tendsto_nhds_unique hf1_lim hrem_lim
    linarith
  -- Step 2: M ≠ 0, so Δ(t) / ρ(t)^2 → c₂ = -1 / M!
  set c₂ := -(1 / M)
  have hΔ_div_ρ2 : Tendsto (fun t => Δ t / ρ t ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds c₂) := by
    have hden_lim : Tendsto (fun t => M + B * Δ t) (nhdsWithin 0 (Ioi 0)) (nhds M) := by
      simpa using tendsto_const_nhds.add (hΔ_lim.const_mul B)
    have hne_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), M + B * Δ t ≠ 0 :=
      hden_lim.eventually (isOpen_ne.mem_nhds hM_ne)
    have hinv : Tendsto (fun t => -(1 / (M + B * Δ t))) (nhdsWithin 0 (Ioi 0)) (nhds c₂) :=
      (tendsto_const_nhds.div hden_lim hM_ne).neg
    refine hinv.congr' ?_
    filter_upwards [hev_t, hne_ev] with t ⟨ht, hρp, _, _, _⟩ hden
    have halg := hΔ_alg t ht
    have h1 : (M + B * Δ t) * Δ t = -(ρ t ^ 2) := by linarith
    have hρ2 : ρ t ^ 2 ≠ 0 := (sq_pos_of_pos hρp).ne'
    field_simp [hden, hρ2]; linarith
  have hc₂_ne : c₂ ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hM_ne)
  have hΔ_ne_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), Δ t ≠ 0 := by
    have h1 := hΔ_div_ρ2.eventually (isOpen_ne.mem_nhds hc₂_ne)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht1 _ h0
    rw [h0, zero_div] at ht1; exact ht1 rfl
  have hΔ_tendsto_nhdsWithin : Tendsto Δ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hΔ_lim, hΔ_ne_ev⟩
  -- Step 3: Order ρ^2 gives f₁ * c₂ + diskI2 R z₀ = 0!
  have hord2 : f₁ * c₂ + diskI2 R z₀ = 0 := by
    have hf1_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / ρ t ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (f₁ * c₂)) := by
      have hslope : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / Δ t)
          (nhdsWithin 0 (Ioi 0)) (nhds f₁) := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_diskF0 hR hz₀)).comp hΔ_tendsto_nhdsWithin
        refine h1.congr fun t => ?_; simp [Function.comp, div_eq_inv_mul]
      refine (hslope.mul hΔ_div_ρ2).congr' ?_
      filter_upwards [hΔ_ne_ev] with t hne
      field_simp [hne]
    have hcontI2 : ContinuousAt (diskI2 R) z₀ := (hasDerivAt_diskI2 hR hz₀).continuousAt
    have hcontI4 : ContinuousAt (diskI4 R) z₀ := by
      unfold diskI4
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact mul_ne_zero (by norm_num) (pow_ne_zero 9 hs₀.ne')
    have hI2_lim : Tendsto (fun t => diskI2 R (z₀ + Δ t)) (nhdsWithin 0 (Ioi 0)) (nhds (diskI2 R z₀)) :=
      hcontI2.tendsto.comp (by simpa using hΔ_lim.const_add z₀)
    have hI4_lim : Tendsto (fun t => diskI4 R (z₀ + Δ t) * ρ t ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (hcontI4.tendsto.comp (by simpa using hΔ_lim.const_add z₀)).mul (hρ_lim.pow 2)
    have hsum_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀ +
        diskI2 R (z₀ + Δ t) * ρ t ^ 2 + diskI4 R (z₀ + Δ t) * ρ t ^ 4) / ρ t ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (f₁ * c₂ + diskI2 R z₀)) := by
      have hEq : (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀) / ρ t ^ 2 + diskI2 R (z₀ + Δ t) +
          diskI4 R (z₀ + Δ t) * ρ t ^ 2) =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 +
            diskI4 R (z₀ + Δ t) * ρ t ^ 4) / ρ t ^ 2 := by
        filter_upwards [hev_t] with t ⟨_, hρp, _, _, _⟩
        have hρ2 : ρ t ^ 2 ≠ 0 := (sq_pos_of_pos hρp).ne'
        field_simp [hρ2]
      rw [← tendsto_congr' hEq]
      simpa using (hf1_lim.add hI2_lim).add hI4_lim
    have hzero_lim : Tendsto (fun t => (diskF0 R (z₀ + Δ t) - diskF0 R z₀ +
        diskI2 R (z₀ + Δ t) * ρ t ^ 2 + diskI4 R (z₀ + Δ t) * ρ t ^ 4) / ρ t ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (hρ_lim.pow 3).const_mul K)
      filter_upwards [hΩ_err, hev_t] with t ht_err ⟨_, hρp, _, _, _⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hρp)]
      calc _ ≤ (K * ρ t ^ 5) / ρ t ^ 2 := div_le_div_of_nonneg_right ht_err (sq_nonneg _)
        _ = K * ρ t ^ 3 := by field_simp [hρp.ne']
    exact tendsto_nhds_unique hsum_lim hzero_lim
  have hc₂_val : c₂ = -(3 * z₀) / (4 * S) := by
    have hf1_ne : f₁ ≠ 0 := hf₁_neg.ne
    have h1 : c₂ = -(diskI2 R z₀) / f₁ := eq_div_of_mul_eq hf1_ne (by linarith)
    rw [h1]; unfold diskI2; dsimp [f₁]
    rw [show s₀ ^ 5 = s₀ ^ 3 * s₀ ^ 2 by ring, hsq₀]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hR.ne', hpi, hs₀.ne', hS.ne']
    ring
  have hB_val : B = (R ^ 2 + 4 * z₀ ^ 2) / (3 * z₀ ^ 2) := by
    have hM_val : M = 4 * S / (3 * z₀) := by
      have h1 : -(1 / M) = -(3 * z₀) / (4 * S) := hc₂_val
      field_simp [hM_ne, hS.ne', hz₀.ne'] at h1 ⊢
      linarith
    have h1 : B * z₀ ^ 2 = M * z₀ - R ^ 2 := by dsimp [M]; linarith
    rw [hM_val] at h1
    dsimp [S] at h1
    field_simp [hz₀.ne'] at h1 ⊢
    linarith
  -- Step 4: Order ρ^4 gives f₁ * (B * c₂^3) + (f₂ / 2) * c₂^2 + I2' * c₂ + diskI4 R z₀ = 0!
  have hord4_lim : Tendsto (fun t => (Δ t - c₂ * ρ t ^ 2) / ρ t ^ 4)
      (nhdsWithin 0 (Ioi 0)) (nhds (B * c₂ ^ 3)) := by
    have hlim : Tendsto (fun t => B * c₂ * (Δ t / ρ t ^ 2) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (B * c₂ ^ 3)) := by
      have h1 := ((hΔ_div_ρ2.pow 2).const_mul (B * c₂))
      have hval : B * c₂ * c₂ ^ 2 = B * c₂ ^ 3 := by ring
      rwa [hval] at h1
    refine hlim.congr' ?_
    filter_upwards [hev_t] with t ⟨ht, hρp, _, _, _⟩
    have halg := hΔ_alg t ht
    have h1 : Δ t - c₂ * ρ t ^ 2 = B * c₂ * Δ t ^ 2 := by
      dsimp [c₂]; field_simp [hM_ne]; linarith
    rw [h1]
    have hρ4 : ρ t ^ 4 ≠ 0 := (pow_pos hρp 4).ne'
    field_simp [hρ4]
  have hord4 : f₁ * (B * c₂ ^ 3) + (f₂ / 2) * c₂ ^ 2 + I2' * c₂ + diskI4 R z₀ = 0 := by
    have hT1 : Tendsto (fun t => f₁ * ((Δ t - c₂ * ρ t ^ 2) / ρ t ^ 4))
        (nhdsWithin 0 (Ioi 0)) (nhds (f₁ * (B * c₂ ^ 3))) := hord4_lim.const_mul f₁
    have hT2 : Tendsto (fun t =>
        ((diskF0 R (z₀ + Δ t) - diskF0 R z₀ - f₁ * Δ t) / Δ t ^ 2) * (Δ t / ρ t ^ 2) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds ((f₂ / 2) * c₂ ^ 2)) :=
      ((diskF0_quad_approx hR hz₀).comp hΔ_tendsto_nhdsWithin).mul (hΔ_div_ρ2.pow 2)
    have hT3 : Tendsto (fun t =>
        ((diskI2 R (z₀ + Δ t) - diskI2 R z₀) / Δ t) * (Δ t / ρ t ^ 2))
        (nhdsWithin 0 (Ioi 0)) (nhds (I2' * c₂)) := by
      have hslope : Tendsto (fun t => (diskI2 R (z₀ + Δ t) - diskI2 R z₀) / Δ t)
          (nhdsWithin 0 (Ioi 0)) (nhds I2') := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_diskI2 hR hz₀)).comp hΔ_tendsto_nhdsWithin
        refine h1.congr fun t => ?_; simp [Function.comp, div_eq_inv_mul]
      exact hslope.mul hΔ_div_ρ2
    have hcontI4 : ContinuousAt (diskI4 R) z₀ := by
      unfold diskI4
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      exact mul_ne_zero (by norm_num) (pow_ne_zero 9 hs₀.ne')
    have hT4 : Tendsto (fun t => diskI4 R (z₀ + Δ t)) (nhdsWithin 0 (Ioi 0)) (nhds (diskI4 R z₀)) :=
      hcontI4.tendsto.comp (by simpa using hΔ_lim.const_add z₀)
    have hsum_lim : Tendsto (fun t =>
        (diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 +
          diskI4 R (z₀ + Δ t) * ρ t ^ 4) / ρ t ^ 4)
        (nhdsWithin 0 (Ioi 0)) (nhds (f₁ * (B * c₂ ^ 3) + (f₂ / 2) * c₂ ^ 2 + I2' * c₂ + diskI4 R z₀)) := by
      refine (((hT1.add hT2).add hT3).add hT4).congr' ?_
      filter_upwards [hev_t, hΔ_ne_ev] with t ⟨_, hρp, _, _, _⟩ hΔne
      have hρ4 : ρ t ^ 4 ≠ 0 := (pow_pos hρp 4).ne'
      have hΔ2 : Δ t ^ 2 ≠ 0 := pow_ne_zero 2 hΔne
      field_simp [hρ4, hΔne, hΔ2]
      linear_combination -ρ t ^ 2 * hord2
    have hzero_lim : Tendsto (fun t =>
        (diskF0 R (z₀ + Δ t) - diskF0 R z₀ + diskI2 R (z₀ + Δ t) * ρ t ^ 2 +
          diskI4 R (z₀ + Δ t) * ρ t ^ 4) / ρ t ^ 4)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using hρ_lim.const_mul K)
      filter_upwards [hΩ_err, hev_t] with t ht_err ⟨_, hρp, _, _, _⟩
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρp 4)]
      calc _ ≤ (K * ρ t ^ 5) / ρ t ^ 4 := div_le_div_of_nonneg_right ht_err (pow_nonneg hρp.le 4)
        _ = K * ρ t := by field_simp [hρp.ne']
    exact tendsto_nhds_unique hsum_lim hzero_lim
  have hlhs_pos : 0 < f₁ * (B * c₂ ^ 3) + (f₂ / 2) * c₂ ^ 2 + I2' * c₂ + diskI4 R z₀ := by
    have hval : f₁ * (B * c₂ ^ 3) + (f₂ / 2) * c₂ ^ 2 + I2' * c₂ + diskI4 R z₀ =
        3 * Real.pi * R ^ 2 * z₀ ^ 3 / (16 * s₀ ^ 9) := by
      rw [hc₂_val, hB_val]
      unfold diskI4
      rw [show Real.sqrt (R ^ 2 + z₀ ^ 2) = s₀ from rfl]
      dsimp only [f₁, f₂, I2']
      rw [show s₀ ^ 9 = s₀ ^ 3 * (s₀ ^ 2) ^ 3 by ring,
          show s₀ ^ 7 = s₀ ^ 3 * (s₀ ^ 2) ^ 2 by ring,
          show s₀ ^ 5 = s₀ ^ 3 * s₀ ^ 2 by ring, hsq₀]
      field_simp [hs₀.ne', hS.ne', hz₀.ne']
      ring
    rw [hval]
    positivity
  linarith

lemma disk_no_quadric {R q : ℝ} (hR : 0 < R) (hq0 : 0 < q) (hq2 : q < 2 * Real.pi)
    (a00 a11 a22 a01 a02 a12 b0 b1 b2 d : ℝ)
    (hQ : ∀ p ∈ levelSet (disk R) q, 0 < p 2 →
      a00 * p 0 ^ 2 + a11 * p 1 ^ 2 + a22 * p 2 ^ 2 +
      a01 * p 0 * p 1 + a02 * p 0 * p 2 + a12 * p 1 * p 2 +
      b0 * p 0 + b1 * p 1 + b2 * p 2 + d = 0) :
    a00 = 0 ∧ a11 = 0 ∧ a22 = 0 ∧ a01 = 0 ∧ a02 = 0 ∧
    a12 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ d = 0 := by
  let Q : Eye → ℝ := fun p =>
    a00 * p 0 ^ 2 + a11 * p 1 ^ 2 + a22 * p 2 ^ 2 +
    a01 * p 0 * p 1 + a02 * p 0 * p 2 + a12 * p 1 * p 2 +
    b0 * p 0 + b1 * p 1 + b2 * p 2 + d
  have hQ_cont : Continuous Q := by
    have h0 : Continuous (fun p : Eye => p 0) := (EuclideanSpace.proj 0).continuous
    have h1 : Continuous (fun p : Eye => p 1) := (EuclideanSpace.proj 1).continuous
    have h2 : Continuous (fun p : Eye => p 2) := (EuclideanSpace.proj 2).continuous
    unfold Q; fun_prop
  -- Exact axial intercept z₀ > 0
  let z₀ := R * (2 * Real.pi - q) / Real.sqrt (q * (4 * Real.pi - q))
  have hq4 : 0 < q * (4 * Real.pi - q) := mul_pos hq0 (by linarith)
  have hz₀ : 0 < z₀ := div_pos (mul_pos hR (by linarith)) (Real.sqrt_pos.mpr hq4)
  have hz₀_mem : eye 0 0 z₀ ∈ levelSet (disk R) q := (disk_axis_iff hR hq0 hq2 hz₀).mpr rfl
  -- Helper: from any (ρ, 0, z) ∈ levelSet with z > 0, get all rotations in levelSet
  have hrot_mem : ∀ ρ z θ : ℝ, 0 < z → eye ρ 0 z ∈ levelSet (disk R) q →
      eye (ρ * Real.cos θ) (ρ * Real.sin θ) z ∈ levelSet (disk R) q := by
    intro ρ z θ hz hmem
    refine ⟨fun h0 => absurd h0 hz.ne', ?_⟩
    rw [solidAngle_disk_rot hR.le (show eye (ρ * Real.cos θ) (ρ * Real.sin θ) z 2 ≠ 0 from hz.ne')]
    have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    rw [eye_apply_0, eye_apply_1, eye_apply_2, hsq, abs_of_pos hz]
    have hmem2 := hmem.2
    rw [solidAngle_disk_rot hR.le (show eye ρ 0 z 2 ≠ 0 from hz.ne'),
        eye_apply_0, eye_apply_1, eye_apply_2, zero_pow two_ne_zero, add_zero, abs_of_pos hz] at hmem2
    exact hmem2
  -- Ray points for every t > 0: u(t) = eye t 0 z₀
  have hray : ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧ (r • eye t 0 z₀) ∈ levelSet (disk R) q := fun t =>
    (disk_ray_unique hR hq0 hq2 (show eye t 0 z₀ 2 ≠ 0 from hz₀.ne')).exists
  choose r_fn hr_pos hr_mem using hray
  -- Prove r_fn t → 1 as t → 0
  have hr_tendsto : Tendsto r_fn (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' := min (1 / 2 : ℝ) (ε / 2)
    have hε' : 0 < ε' := lt_min (by norm_num) (by linarith)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hanti := disk_ray_strictAnti hR (show eye 0 0 z₀ 2 ≠ 0 from hz₀.ne')
    have hlt_up : solidAngle (disk R) ((1 + ε') • eye 0 0 z₀) < q := by
      have h1 : solidAngle (disk R) ((1 : ℝ) • eye 0 0 z₀) = q := by simpa using hz₀_mem.2
      rw [← h1]
      exact hanti (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
    have hgt_lo : q < solidAngle (disk R) ((1 - ε') • eye 0 0 z₀) := by
      have h1 : solidAngle (disk R) ((1 : ℝ) • eye 0 0 z₀) = q := by simpa using hz₀_mem.2
      rw [← h1]
      exact hanti (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr one_pos) (by linarith)
    have hcont_up : ContinuousAt (fun t : ℝ => solidAngle (disk R) ((1 + ε') • eye t 0 z₀)) 0 := by
      have h1 := continuousOn_solidAngle_of_bounded (measurableSet_disk R) (volume_disk_ne_top R)
      have h2 : Continuous (fun t : ℝ => (1 + ε') • eye t 0 z₀) :=
        (continuous_eye_of continuous_id continuous_const continuous_const).const_smul (1 + ε')
      exact (h1.comp h2.continuousOn (fun t _ => by
        show ((1 + ε') • eye t 0 z₀) 2 ≠ 0
        rw [PiLp.smul_apply, smul_eq_mul, eye_apply_2]
        exact mul_ne_zero (by linarith) hz₀.ne')).continuousAt Filter.univ_mem
    have hcont_lo : ContinuousAt (fun t : ℝ => solidAngle (disk R) ((1 - ε') • eye t 0 z₀)) 0 := by
      have h1 := continuousOn_solidAngle_of_bounded (measurableSet_disk R) (volume_disk_ne_top R)
      have h2 : Continuous (fun t : ℝ => (1 - ε') • eye t 0 z₀) :=
        (continuous_eye_of continuous_id continuous_const continuous_const).const_smul (1 - ε')
      exact (h1.comp h2.continuousOn (fun t _ => by
        show ((1 - ε') • eye t 0 z₀) 2 ≠ 0
        rw [PiLp.smul_apply, smul_eq_mul, eye_apply_2]
        exact mul_ne_zero (by linarith) hz₀.ne')).continuousAt Filter.univ_mem
    have hev1 := (hcont_up.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually (Iio_mem_nhds hlt_up)
    have hev2 := (hcont_lo.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually (Ioi_mem_nhds hgt_lo)
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hanti_t := disk_ray_strictAnti hR (show eye t 0 z₀ 2 ≠ 0 from hz₀.ne')
    have hrt_eq : solidAngle (disk R) (r_fn t • eye t 0 z₀) = q := (hr_mem t).2
    have hlt1 : r_fn t < 1 + ε' := by
      by_contra hge; push_neg at hge
      have hle := hanti_t.antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (hr_pos t)) hge
      linarith
    have hgt1 : 1 - ε' < r_fn t := by
      by_contra hle; push_neg at hle
      have hle' := hanti_t.antitoneOn (Set.mem_Ioi.mpr (hr_pos t)) (Set.mem_Ioi.mpr (by linarith)) hle
      linarith
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  -- Step A: Get two points (ρ₁, 0, z₁) and (ρ₂, 0, z₂) in levelSet with ρ₁, ρ₂ > 0, z₁, z₂ > 0, z₁ ≠ z₂
  have hrim_cl : eye R 0 0 ∈ closure (levelSet (disk R) q) := by
    rw [mem_closure_levelSet_iff_frontier (measurableSet_disk R) (volume_disk_ne_top R)
      (frontier_disk_sub hR) hq0 hq2 rfl, frontier_disk_eq hR]
    simp [eye_apply_0, eye_apply_1]
  -- Pick a point near (R, 0, 0) in levelSet with 0 < |p 2| < z₀ / 2 and ρ > R / 2
  obtain ⟨p_near, hp_near_mem, hp_near_dist⟩ := Metric.mem_closure_iff.mp hrim_cl (min (R / 2) (z₀ / 2)) (lt_min (by linarith) (by linarith))
  have hp_near_z : p_near 2 ≠ 0 := by
    intro h0; have := hp_near_mem.2; unfold solidAngle at this; rw [if_pos h0] at this; linarith
  let ρ₂ := Real.sqrt (p_near 0 ^ 2 + p_near 1 ^ 2)
  let z₂ := |p_near 2|
  have hz₂_pos : 0 < z₂ := abs_pos.mpr hp_near_z
  have hz₂_lt : z₂ < z₀ / 2 := by
    calc z₂ = ‖(p_near - eye R 0 0) 2‖ := by simp [z₂, eye_apply_2, Real.norm_eq_abs]
      _ ≤ ‖p_near - eye R 0 0‖ := PiLp.norm_apply_le _ 2
      _ = dist p_near (eye R 0 0) := (dist_eq_norm _ _).symm
      _ < min (R / 2) (z₀ / 2) := by rwa [dist_comm]
      _ ≤ z₀ / 2 := min_le_right _ _
  have hρ₂_pos : 0 < ρ₂ := by
    have hd0 : |p_near 0 - R| < R / 2 := by
      calc |p_near 0 - R| = ‖(p_near - eye R 0 0) 0‖ := by simp [eye_apply_0, Real.norm_eq_abs]
        _ ≤ ‖p_near - eye R 0 0‖ := PiLp.norm_apply_le _ 0
        _ = dist p_near (eye R 0 0) := (dist_eq_norm _ _).symm
        _ < min (R / 2) (z₀ / 2) := by rwa [dist_comm]
        _ ≤ R / 2 := min_le_left _ _
    have hp0_pos : 0 < p_near 0 := by linarith [(abs_lt.mp hd0).1]
    exact Real.sqrt_pos.mpr (by positivity)
  have hp₂_mem : eye ρ₂ 0 z₂ ∈ levelSet (disk R) q := by
    refine ⟨fun h0 => absurd h0 hz₂_pos.ne', ?_⟩
    rw [← solidAngle_disk_rot hR.le hp_near_z]
    exact hp_near_mem.2
  -- Also pick a ray point near (0, 0, z₀) with z₁ > z₀ / 2 and ρ₁ > 0
  obtain ⟨η₀, hη₀, hη₀_prop⟩ := eventually_nhdsWithin_Ioi_zero (hr_tendsto.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let t₁ := η₀ / 2
  have ht₁ : 0 < t₁ := half_pos hη₀
  have hr₁_gt : 1 / 2 < r_fn t₁ := hη₀_prop t₁ ht₁ (half_lt_self hη₀)
  let ρ₁ := r_fn t₁ * t₁
  let z₁ := r_fn t₁ * z₀
  have hρ₁_pos : 0 < ρ₁ := mul_pos (hr_pos t₁) ht₁
  have hz₁_pos : 0 < z₁ := mul_pos (hr_pos t₁) hz₀
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by nlinarith
  have hp₁_mem : eye ρ₁ 0 z₁ ∈ levelSet (disk R) q := by
    have hEq : eye ρ₁ 0 z₁ = r_fn t₁ • eye t₁ 0 z₀ := by
      ext i; fin_cases i <;> simp [eye, ρ₁, z₁]
    rw [hEq]; exact hr_mem t₁
  -- Rotational vanishing gives 6 linear equations on Q's coefficients
  have hsym_pt : ∀ ρ z : ℝ, 0 < ρ → 0 < z → eye ρ 0 z ∈ levelSet (disk R) q →
      a00 = a11 ∧ a01 = 0 ∧ a02 * z + b0 = 0 ∧ a12 * z + b1 = 0 := by
    intro ρ z hρ hz hmem
    have h0 : Q (eye ρ 0 z) = 0 := hQ _ hmem hz
    have hpi : Q (eye (-ρ) 0 z) = 0 := by
      have := hrot_mem ρ z Real.pi hz hmem
      simp only [Real.cos_pi, Real.sin_pi, mul_neg, mul_one, mul_zero] at this
      exact hQ _ this hz
    have hhalf : Q (eye 0 ρ z) = 0 := by
      have := hrot_mem ρ z (Real.pi / 2) hz hmem
      simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one] at this
      exact hQ _ this hz
    have hneg_half : Q (eye 0 (-ρ) z) = 0 := by
      have := hrot_mem ρ z (-(Real.pi / 2)) hz hmem
      simp only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, mul_zero, mul_neg, mul_one] at this
      exact hQ _ this hz
    have hquarter : Q (eye (ρ * Real.cos (Real.pi / 4)) (ρ * Real.sin (Real.pi / 4)) z) = 0 :=
      hQ _ (hrot_mem ρ z (Real.pi / 4) hz hmem) hz
    simp only [Q, eye_apply_0, eye_apply_1, eye_apply_2] at h0 hpi hhalf hneg_half hquarter
    have h1 : a02 * z + b0 = 0 := by
      have : 2 * ρ * (a02 * z + b0) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h2 : a12 * z + b1 = 0 := by
      have : 2 * ρ * (a12 * z + b1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h3 : a00 = a11 := by
      have : ρ ^ 2 * (a00 - a11) = 0 := by linear_combination (h0 + hpi - hhalf - hneg_half) / 2
      have hsub := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hρ.ne')
      linarith
    have h4 : a01 = 0 := by
      have hcs : Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      have hsc : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
          _ = 2 / 4 := by rw [hsq2]
          _ = 1 / 2 := by norm_num
      have h5 : ρ ^ 2 * (a01 * (Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4))) = 0 := by
        linear_combination hquarter - h0 + ρ * (1 - Real.cos (Real.pi / 4)) * h1 -
          ρ * Real.sin (Real.pi / 4) * h2 + ρ ^ 2 * Real.sin (Real.pi / 4) ^ 2 * h3 -
          a00 * ρ ^ 2 * hcs
      rw [hsc] at h5
      have : (1 / 2 : ℝ) * ρ ^ 2 * a01 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact ⟨h3, h4, h1, h2⟩
  obtain ⟨ha00, ha01, hx1, hy1⟩ := hsym_pt ρ₁ z₁ hρ₁_pos hz₁_pos hp₁_mem
  obtain ⟨_, _, hx2, hy2⟩ := hsym_pt ρ₂ z₂ hρ₂_pos hz₂_pos hp₂_mem
  have ha02 : a02 = 0 := by
    have : a02 * (z₁ - z₂) = 0 := by linear_combination hx1 - hx2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz₁_ne_z₂)
  have hb0 : b0 = 0 := by linear_combination hx1 - z₁ * ha02
  have ha12 : a12 = 0 := by
    have : a12 * (z₁ - z₂) = 0 := by linear_combination hy1 - hy2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hz₁_ne_z₂)
  have hb1 : b1 = 0 := by linear_combination hy1 - z₁ * ha12
  -- Now Q(p) = a00 * (p 0 ^ 2 + p 1 ^ 2) + a22 * p 2 ^ 2 + b2 * p 2 + d = 0 on upper levelSet!
  -- By z-symmetry, Q also vanishes on the lower levelSet? No, Q(p) = a00*(p0^2+p1^2) + a22*p2^2 + b2*p2 + d
  -- vanishes on upper levelSet, whose closure contains (R, 0, 0)!
  have hQ_rim : a00 * R ^ 2 + d = 0 := by
    -- Every neighborhood of (R, 0, 0) contains a point of levelSet with p 2 > 0 (flip sign if p 2 < 0)
    have hcl_up : eye R 0 0 ∈ closure {p : Eye | p ∈ levelSet (disk R) q ∧ 0 < p 2} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨p', hp'L, hp'd⟩ := Metric.mem_closure_iff.mp hrim_cl ε hε
      have hp'2 : p' 2 ≠ 0 := by
        intro h0; have := hp'L.2; unfold solidAngle at this; rw [if_pos h0] at this; linarith
      refine ⟨eye (p' 0) (p' 1) |p' 2|, ⟨⟨fun h0 => absurd h0 (abs_ne_zero.mpr hp'2), ?_⟩, abs_pos.mpr hp'2⟩, ?_⟩
      · rw [solidAngle_disk_rot hR.le (abs_ne_zero.mpr hp'2), eye_apply_0, eye_apply_1, eye_apply_2, abs_abs]
        rw [← solidAngle_disk_rot hR.le hp'2]; exact hp'L.2
      · rw [dist_eq_norm] at hp'd ⊢
        have hnorm_eq : ‖eye R 0 0 - eye (p' 0) (p' 1) |p' 2|‖ = ‖eye R 0 0 - p'‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          congr 1; simp only [Fin.sum_univ_three, PiLp.sub_apply, eye_apply_0, eye_apply_1, eye_apply_2,
            Real.norm_eq_abs, zero_sub, abs_neg, abs_abs]
        rwa [hnorm_eq]
    have hzero_up : ∀ p ∈ {p : Eye | p ∈ levelSet (disk R) q ∧ 0 < p 2}, Q p = 0 :=
      fun p ⟨h1, h2⟩ => hQ p h1 h2
    have hcl_eq : Q (eye R 0 0) = 0 := by
      have hsub : {p : Eye | p ∈ levelSet (disk R) q ∧ 0 < p 2} ⊆ Q ⁻¹' {0} := hzero_up
      have hcl_sub := closure_minimal hsub (isClosed_singleton.preimage hQ_cont)
      exact hcl_sub hcl_up
    simpa [Q, eye_apply_0, eye_apply_1, eye_apply_2, hb0, hb1] using hcl_eq
  have hQ_z₀ : a22 * z₀ ^ 2 + b2 * z₀ + d = 0 := by
    have := hQ _ hz₀_mem hz₀
    simpa [Q, eye_apply_0, eye_apply_1, eye_apply_2] using this
  -- If a00 = 0, then d = 0, and a22 * z^2 + b2 * z = 0 for z₀ and z₂ (with z₂ < z₀/2), forcing a22 = b2 = 0!
  by_cases ha00_zero : a00 = 0
  · have hd : d = 0 := by linear_combination hQ_rim - R ^ 2 * ha00_zero
    have hQz₂ : a22 * z₂ ^ 2 + b2 * z₂ = 0 := by
      have htmp := hQ _ hp₂_mem hz₂_pos
      simp only [eye_apply_0, eye_apply_1, eye_apply_2, ha00_zero, ha01, ha02, ha12, hb0, hb1, hd,
        zero_pow two_ne_zero, zero_mul, mul_zero, add_zero, zero_add] at htmp
      exact htmp
    have hQz₀' : a22 * z₀ ^ 2 + b2 * z₀ = 0 := by linear_combination hQ_z₀ - hd
    have h1 : a22 * z₀ + b2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hQz₀' : z₀ * (a22 * z₀ + b2) = 0)).resolve_left hz₀.ne'
    have h2 : a22 * z₂ + b2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hQz₂ : z₂ * (a22 * z₂ + b2) = 0)).resolve_left hz₂_pos.ne'
    have ha22 : a22 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - h2 : a22 * (z₀ - z₂) = 0)).resolve_right (by linarith)
    have hb2 : b2 = 0 := by linear_combination h1 - z₀ * ha22
    exact ⟨ha00_zero, by linear_combination ha00_zero - ha00, ha22, ha01, ha02, ha12, hb0, hb1, hb2, hd⟩
  · exfalso
    set B := a22 / a00
    set C := b2 / a00
    have hBC_z₀ : B * z₀ ^ 2 + C * z₀ = R ^ 2 := by
      have h1 : a22 * z₀ ^ 2 + b2 * z₀ = a00 * R ^ 2 := by linear_combination hQ_z₀ - hQ_rim
      dsimp [B, C]; field_simp [ha00_zero]; linarith
    have hquad_eq : ∀ t : ℝ, 0 < t →
        (r_fn t * t) ^ 2 + B * (r_fn t * z₀) ^ 2 + C * (r_fn t * z₀) - R ^ 2 = 0 := by
      intro t ht
      have hmem := hr_mem t
      have hz_pos : 0 < (r_fn t • eye t 0 z₀) 2 := by simp [eye_apply_2, mul_pos (hr_pos t) hz₀]
      have h0 := hQ _ hmem hz_pos
      simp only [PiLp.smul_apply, smul_eq_mul, eye_apply_0, eye_apply_1, eye_apply_2,
        mul_zero, zero_pow two_ne_zero, zero_mul, add_zero, zero_add] at h0
      have h0' : a00 * (r_fn t * t) ^ 2 + a22 * (r_fn t * z₀) ^ 2 + b2 * (r_fn t * z₀) - a00 * R ^ 2 = 0 := by
        linear_combination h0 - hQ_rim - (r_fn t * t) * (r_fn t * z₀) * ha02 - (r_fn t * t) * hb0
      dsimp [B, C]; field_simp [ha00_zero]; linarith
    exact disk_no_axisym_quadric hR hq0 hq2 hz₀ hz₀_mem r_fn hr_pos hr_mem hr_tendsto hBC_z₀ hquad_eq

end OMA.P_mo_201374_c3

theorem OMA.solution : type_of% @OMA.S_mo_201374_c3.main := by
  open OMA.S_mo_201374_c3 OMA.P_mo_201374_c3 MeasureTheory Set Filter Topology in
  intro R b w g hR hb hw hg
  obtain ⟨q_crit, z_star, hqc0, hqc2, hzs_pos, hzs_eq, hmid_le, hlim0, hlimInf⟩ :=
    exists_twoRects_crit hb hw hg
  refine ⟨q_crit, z_star, hqc0, hqc2, hzs_pos, hzs_eq, hmid_le, ?_⟩
  intro q hq0
  have hdisk_lt_two_pi : ∀ p : Eye, solidAngle (disk R) p < 2 * Real.pi := by
    intro p
    by_cases hp2 : p 2 = 0
    · unfold solidAngle; rw [if_pos hp2]; positivity
    · exact solidAngle_lt_two_pi_of_compl_ball (measurableSet_disk R) hp2
        (x₀ := 2 * R) (y₀ := 0) (r := R / 2) (by linarith) (fun q hq hmem => by
          have hq1 : |q.1 - 2 * R| ≤ R / 2 := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt ((q.1 - 2 * R) ^ 2) ≤ Real.sqrt ((q.1 - 2 * R) ^ 2 + (q.2 - 0) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt ((R / 2) ^ 2) := Real.sqrt_le_sqrt hq
              _ = R / 2 := Real.sqrt_sq (by linarith)
          have h1 : 3 * R / 2 ≤ q.1 := by linarith [(abs_le.mp hq1).1]
          have h2 : q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 := hmem
          nlinarith [sq_nonneg q.2])
  have hrects_lt_two_pi : ∀ p : Eye, solidAngle (twoRects b w g) p < 2 * Real.pi := by
    intro p
    by_cases hp2 : p 2 = 0
    · unfold solidAngle; rw [if_pos hp2]; positivity
    · exact solidAngle_lt_two_pi_of_compl_ball (measurableSet_twoRects b w g) hp2
        (x₀ := 0) (y₀ := 0) (r := g / 2) (by linarith) (fun q hq hmem => by
          have hq1 : |q.1| ≤ g / 2 := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt (q.1 ^ 2) ≤ Real.sqrt ((q.1 - 0) ^ 2 + (q.2 - 0) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt ((g / 2) ^ 2) := Real.sqrt_le_sqrt hq
              _ = g / 2 := Real.sqrt_sq (by linarith)
          rcases hmem with ⟨⟨_, hx2⟩, _⟩ | ⟨⟨hx1, _⟩, _⟩
          · linarith [neg_abs_le q.1]
          · linarith [le_abs_self q.1])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Paxton exact equation for disk
    intro p
    constructor
    · intro ⟨_, hΩ⟩
      have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
      refine ⟨hp2, ?_⟩
      rw [← solidAngle_disk_paxton hR (Real.sqrt_nonneg _) (abs_pos.mpr hp2),
          ← solidAngle_disk_rot hR.le hp2, hΩ]
    · intro ⟨hp2, hpax⟩
      refine ⟨fun h0 => absurd h0 hp2, ?_⟩
      rw [solidAngle_disk_rot hR.le hp2, solidAngle_disk_paxton hR (Real.sqrt_nonneg _) (abs_pos.mpr hp2), hpax]
  · -- (1b) Disk empty for q ≥ 2π
    intro hqge
    ext p
    simp only [levelSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hΩ
    linarith [hdisk_lt_two_pi p]
  · -- (1c) Disk geometry for 0 < q < 2π
    intro hq2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Rotational and reflectional symmetry
      intro p p' hρ hz
      constructor
      · intro ⟨_, hΩ⟩
        have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
        have hp'2 : p' 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; exact hp2 (abs_eq_zero.mp hz)
        refine ⟨fun h0 => absurd h0 hp'2, ?_⟩
        rw [solidAngle_disk_rot hR.le hp'2, ← hρ, ← hz, ← solidAngle_disk_rot hR.le hp2, hΩ]
      · intro ⟨_, hΩ⟩
        have hp'2 : p' 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
        have hp2 : p 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; exact hp'2 (abs_eq_zero.mp hz.symm)
        refine ⟨fun h0 => absurd h0 hp2, ?_⟩
        rw [solidAngle_disk_rot hR.le hp2, hρ, hz, ← solidAngle_disk_rot hR.le hp'2, hΩ]
    · -- Star-shaped unique ray intersection
      intro u _ hu2
      exact disk_ray_unique hR hq0 hq2 hu2
    · -- Exact axial intercept
      intro z hz
      exact disk_axis_iff hR hq0 hq2 hz
    · -- Closure meets z = 0 in rim circle
      intro p hp2
      rw [mem_closure_levelSet_iff_frontier (measurableSet_disk R) (volume_disk_ne_top R)
        (frontier_disk_sub hR) hq0 hq2 hp2, frontier_disk_eq hR]
      rfl
    · -- Conical contact angle
      intro α hα0 hαpi
      exact solidAngle_disk_rim_tendsto hR hα0 hαpi
    · -- Refutation of all quadrics
      exact disk_no_quadric hR hq0 hq2
  · -- (2a) Exact 8-arctan closed-form equation for two rectangles
    intro p
    constructor
    · intro ⟨_, hΩ⟩
      have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
      exact ⟨hp2, by rw [← solidAngle_twoRects_eq_formula hb hw hg hp2, hΩ]⟩
    · intro ⟨hp2, hform⟩
      exact ⟨fun h0 => absurd h0 hp2, by rw [solidAngle_twoRects_eq_formula hb hw hg hp2, hform]⟩
  · -- (2b) Two rectangles empty for q ≥ 2π
    intro hqge
    ext p
    simp only [levelSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hΩ
    linarith [hrects_lt_two_pi p]
  · -- (2c) Two rectangles geometry and bifurcation for 0 < q < 2π
    intro hq2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Coordinate symmetries
      intro p p' hx hy hz
      constructor
      · intro ⟨_, hΩ⟩
        have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
        have hp'2 : p' 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; exact hp2 (abs_eq_zero.mp hz)
        refine ⟨fun h0 => absurd h0 hp'2, ?_⟩
        rw [solidAngle_twoRects_eq_formula hb hw hg hp'2, ← twoRectsFormula_symm hx hy hz,
            ← solidAngle_twoRects_eq_formula hb hw hg hp2, hΩ]
      · intro ⟨_, hΩ⟩
        have hp'2 : p' 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
        have hp2 : p 2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; exact hp'2 (abs_eq_zero.mp hz.symm)
        refine ⟨fun h0 => absurd h0 hp2, ?_⟩
        rw [solidAngle_twoRects_eq_formula hb hw hg hp2, twoRectsFormula_symm hx hy hz,
            ← solidAngle_twoRects_eq_formula hb hw hg hp'2, hΩ]
    · -- Closure meets z = 0 in frontier (twoRects b w g)
      intro p hp2
      exact mem_closure_levelSet_iff_frontier (measurableSet_twoRects b w g) (volume_twoRects_ne_top b w g)
        (frontier_twoRects_sub hb hw hg) hq0 hq2 hp2
    · -- Disconnected regime: q_crit < q
      intro hq_gt
      refine ⟨?_, ?_, ?_⟩
      · intro p ⟨_, hΩ⟩ hp0
        have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
        have hle := hmid_le p hp0 hp2
        rw [← solidAngle_twoRects_eq_formula hb hw hg hp2, hΩ] at hle
        linarith
      · -- Existence in {p 0 > 0, p 2 > 0} via IVT over center (g + w/2, 0, z)
        let f : ℝ → ℝ := fun z => solidAngle (twoRects b w g) (eye (g + w / 2) 0 z)
        have hf_cont : ContinuousOn f (Ioi 0) :=
          (continuousOn_solidAngle_of_bounded (measurableSet_twoRects b w g) (volume_twoRects_ne_top b w g)).comp
            (continuous_eye_of continuous_const continuous_const continuous_id).continuousOn
            (fun z hz => ne_of_gt hz)
        let rad := min (w / 4) (b / 4)
        have hrad : 0 < rad := lt_min (by linarith) (by linarith)
        have hB : {q : ℝ × ℝ | (q.1 - (g + w / 2)) ^ 2 + (q.2 - 0) ^ 2 ≤ rad ^ 2} ⊆ twoRects b w g := by
          intro x hx; right
          have hx' : (x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2 ≤ rad ^ 2 := hx
          have h1 : |x.1 - (g + w / 2)| ≤ rad := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt ((x.1 - (g + w / 2)) ^ 2) ≤ Real.sqrt ((x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hx'
              _ = rad := Real.sqrt_sq hrad.le
          have h2 : |x.2| ≤ rad := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt (x.2 ^ 2) ≤ Real.sqrt ((x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hx'
              _ = rad := Real.sqrt_sq hrad.le
          have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
          exact ⟨⟨by linarith [h1'.1, min_le_left (w / 4) (b / 4), hw],
                  by linarith [h1'.2, min_le_left (w / 4) (b / 4), hw]⟩,
                 ⟨by linarith [h2'.1, min_le_right (w / 4) (b / 4), hb],
                  by linarith [h2'.2, min_le_right (w / 4) (b / 4), hb]⟩⟩
        have hlim_hi : Tendsto (fun z : ℝ => 2 * Real.pi * (1 - z / Real.sqrt (rad ^ 2 + z ^ 2)))
            (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_div_sqrt_zero hrad)).const_mul (2 * Real.pi)
        obtain ⟨η, hη, hη_prop⟩ := eventually_nhdsWithin_Ioi_zero (hlim_hi.eventually (Ioi_mem_nhds hq2))
        let z₁ := η / 2
        have hz₁ : 0 < z₁ := half_pos hη
        have hf₁ : q < f z₁ := by
          have hge := solidAngle_mono (show eye (g + w / 2) 0 z₁ 2 ≠ 0 from hz₁.ne') hB
          rw [solidAngle_disk_centered hz₁.ne' hrad.le, abs_of_pos hz₁] at hge
          linarith [hη_prop z₁ hz₁ (half_lt_self hη)]
        have hvol_le : (volume (twoRects b w g)).toReal ≤ 4 * b * w := by
          unfold twoRects
          have h1 : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
          have h2 : volume (Icc g (g + w) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
          have hle : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b ∪ Icc g (g + w) ×ˢ Icc (-b) b) ≤ ENNReal.ofReal (4 * b * w) := by
            calc _ ≤ _ + _ := measure_union_le _ _
              _ = ENNReal.ofReal (2 * b * w) + ENNReal.ofReal (2 * b * w) := by rw [h1, h2]
              _ = ENNReal.ofReal (4 * b * w) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          calc (volume (twoRects b w g)).toReal ≤ (ENNReal.ofReal (4 * b * w)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = 4 * b * w := ENNReal.toReal_ofReal (by positivity)
        have hf_limInf : Tendsto f atTop (nhds 0) := by
          have htop : Tendsto (fun z : ℝ => (4 * b * w) / z ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
            (eventually_atTop.mpr ⟨1, fun z hz => by
              dsimp only [f]; rw [solidAngle_eq_setIntegral (show eye (g + w / 2) 0 z 2 ≠ 0 from by show z ≠ 0; linarith)]
              exact setIntegral_nonneg (measurableSet_twoRects b w g) (fun _ _ => ker_nonneg _ _)⟩)
            (eventually_atTop.mpr ⟨1, fun z hz => by
              have hz0 : eye (g + w / 2) 0 z 2 ≠ 0 := by show z ≠ 0; linarith
              dsimp only [f]; rw [solidAngle_eq_setIntegral hz0]
              calc ∫ x in twoRects b w g, ker (eye (g + w / 2) 0 z) x
                  ≤ ∫ _ in twoRects b w g, (1 / z ^ 2) :=
                    setIntegral_mono_on (ker_integrableOn hz0 _) (integrableOn_const (volume_twoRects_ne_top b w g))
                      (measurableSet_twoRects b w g) (fun x _ => ker_le_inv_sq hz0 x)
                _ = (volume (twoRects b w g)).toReal * (1 / z ^ 2) := by simp [Measure.real, setIntegral_const]
                _ ≤ (4 * b * w) * (1 / z ^ 2) := mul_le_mul_of_nonneg_right hvol_le (by positivity)
                _ = (4 * b * w) / z ^ 2 := by ring⟩)
        obtain ⟨M, hM_prop⟩ := eventually_atTop.mp (hf_limInf.eventually (Iio_mem_nhds hq0))
        let z₂ := max (z₁ + 1) M
        have hz₁₂ : z₁ ≤ z₂ := le_trans (by linarith) (le_max_left _ _)
        have hf₂ : f z₂ < q := hM_prop z₂ (le_max_right _ _)
        obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc' hz₁₂
          (hf_cont.mono fun x hx => lt_of_lt_of_le hz₁ hx.1) ⟨hf₂.le, hf₁.le⟩
        have hz_pos : 0 < z := lt_of_lt_of_le hz₁ hz_mem.1
        exact ⟨eye (g + w / 2) 0 z, ⟨fun h0 => absurd h0 hz_pos.ne', hfz⟩,
          by change 0 < g + w / 2; linarith, hz_pos⟩
      · -- Existence in {p 0 < 0, p 2 > 0} by x ↦ -x symmetry from the previous branch
        let f : ℝ → ℝ := fun z => solidAngle (twoRects b w g) (eye (-(g + w / 2)) 0 z)
        have hf_eq : ∀ z > 0, f z = solidAngle (twoRects b w g) (eye (g + w / 2) 0 z) := fun z hz => by
          dsimp only [f]
          rw [solidAngle_twoRects_eq_formula hb hw hg hz.ne', solidAngle_twoRects_eq_formula hb hw hg hz.ne']
          exact twoRectsFormula_symm (by change |-(g + w / 2)| = |g + w / 2|; exact abs_neg _) rfl rfl
        have hf_cont : ContinuousOn f (Ioi 0) :=
          (continuousOn_solidAngle_of_bounded (measurableSet_twoRects b w g) (volume_twoRects_ne_top b w g)).comp
            (continuous_eye_of continuous_const continuous_const continuous_id).continuousOn
            (fun z hz => ne_of_gt hz)
        let rad := min (w / 4) (b / 4)
        have hrad : 0 < rad := lt_min (by linarith) (by linarith)
        have hB : {q : ℝ × ℝ | (q.1 - (g + w / 2)) ^ 2 + (q.2 - 0) ^ 2 ≤ rad ^ 2} ⊆ twoRects b w g := by
          intro x hx; right
          have hx' : (x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2 ≤ rad ^ 2 := hx
          have h1 : |x.1 - (g + w / 2)| ≤ rad := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt ((x.1 - (g + w / 2)) ^ 2) ≤ Real.sqrt ((x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hx'
              _ = rad := Real.sqrt_sq hrad.le
          have h2 : |x.2| ≤ rad := by
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt (x.2 ^ 2) ≤ Real.sqrt ((x.1 - (g + w / 2)) ^ 2 + (x.2 - 0) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ ≤ Real.sqrt (rad ^ 2) := Real.sqrt_le_sqrt hx'
              _ = rad := Real.sqrt_sq hrad.le
          have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
          exact ⟨⟨by linarith [h1'.1, min_le_left (w / 4) (b / 4), hw],
                  by linarith [h1'.2, min_le_left (w / 4) (b / 4), hw]⟩,
                 ⟨by linarith [h2'.1, min_le_right (w / 4) (b / 4), hb],
                  by linarith [h2'.2, min_le_right (w / 4) (b / 4), hb]⟩⟩
        have hlim_hi : Tendsto (fun z : ℝ => 2 * Real.pi * (1 - z / Real.sqrt (rad ^ 2 + z ^ 2)))
            (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_div_sqrt_zero hrad)).const_mul (2 * Real.pi)
        obtain ⟨η, hη, hη_prop⟩ := eventually_nhdsWithin_Ioi_zero (hlim_hi.eventually (Ioi_mem_nhds hq2))
        let z₁ := η / 2
        have hz₁ : 0 < z₁ := half_pos hη
        have hf₁ : q < f z₁ := by
          rw [hf_eq z₁ hz₁]
          have hge := solidAngle_mono (show eye (g + w / 2) 0 z₁ 2 ≠ 0 from hz₁.ne') hB
          rw [solidAngle_disk_centered hz₁.ne' hrad.le, abs_of_pos hz₁] at hge
          linarith [hη_prop z₁ hz₁ (half_lt_self hη)]
        have hvol_le : (volume (twoRects b w g)).toReal ≤ 4 * b * w := by
          unfold twoRects
          have h1 : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
          have h2 : volume (Icc g (g + w) ×ˢ Icc (-b) b) = ENNReal.ofReal (2 * b * w) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
            congr 1; ring
          have hle : volume (Icc (-g - w) (-g) ×ˢ Icc (-b) b ∪ Icc g (g + w) ×ˢ Icc (-b) b) ≤ ENNReal.ofReal (4 * b * w) := by
            calc _ ≤ _ + _ := measure_union_le _ _
              _ = ENNReal.ofReal (2 * b * w) + ENNReal.ofReal (2 * b * w) := by rw [h1, h2]
              _ = ENNReal.ofReal (4 * b * w) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          calc (volume (twoRects b w g)).toReal ≤ (ENNReal.ofReal (4 * b * w)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = 4 * b * w := ENNReal.toReal_ofReal (by positivity)
        have hf_limInf : Tendsto f atTop (nhds 0) := by
          have htop : Tendsto (fun z : ℝ => (4 * b * w) / z ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
            (eventually_atTop.mpr ⟨1, fun z hz => by
              dsimp only [f]; rw [solidAngle_eq_setIntegral (show eye (-(g + w / 2)) 0 z 2 ≠ 0 from by show z ≠ 0; linarith)]
              exact setIntegral_nonneg (measurableSet_twoRects b w g) (fun _ _ => ker_nonneg _ _)⟩)
            (eventually_atTop.mpr ⟨1, fun z hz => by
              have hz0 : eye (-(g + w / 2)) 0 z 2 ≠ 0 := by show z ≠ 0; linarith
              dsimp only [f]; rw [solidAngle_eq_setIntegral hz0]
              calc ∫ x in twoRects b w g, ker (eye (-(g + w / 2)) 0 z) x
                  ≤ ∫ _ in twoRects b w g, (1 / z ^ 2) :=
                    setIntegral_mono_on (ker_integrableOn hz0 _) (integrableOn_const (volume_twoRects_ne_top b w g))
                      (measurableSet_twoRects b w g) (fun x _ => ker_le_inv_sq hz0 x)
                _ = (volume (twoRects b w g)).toReal * (1 / z ^ 2) := by simp [Measure.real, setIntegral_const]
                _ ≤ (4 * b * w) * (1 / z ^ 2) := mul_le_mul_of_nonneg_right hvol_le (by positivity)
                _ = (4 * b * w) / z ^ 2 := by ring⟩)
        obtain ⟨M, hM_prop⟩ := eventually_atTop.mp (hf_limInf.eventually (Iio_mem_nhds hq0))
        let z₂ := max (z₁ + 1) M
        have hz₁₂ : z₁ ≤ z₂ := le_trans (by linarith) (le_max_left _ _)
        have hf₂ : f z₂ < q := hM_prop z₂ (le_max_right _ _)
        obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc' hz₁₂
          (hf_cont.mono fun x hx => lt_of_lt_of_le hz₁ hx.1) ⟨hf₂.le, hf₁.le⟩
        have hz_pos : 0 < z := lt_of_lt_of_le hz₁ hz_mem.1
        exact ⟨eye (-(g + w / 2)) 0 z, ⟨fun h0 => absurd h0 hz_pos.ne', hfz⟩,
          by change -(g + w / 2) < 0; linarith, hz_pos⟩
    · -- Critical transition: q = q_crit
      intro hq_eq
      refine ⟨⟨eye 0 0 z_star, ⟨fun h0 => absurd h0 hzs_pos.ne', by
          rw [solidAngle_twoRects_eq_formula hb hw hg hzs_pos.ne', hzs_eq, hq_eq]⟩, rfl, hzs_pos⟩, ?_⟩
      intro p ⟨_, hΩ⟩ hp0
      have hp2 : p 2 ≠ 0 := by intro h0; unfold solidAngle at hΩ; rw [if_pos h0] at hΩ; linarith
      by_contra hp1
      have hp_eq : p = eye 0 (p 1) (p 2) := by
        ext i; fin_cases i
        · exact hp0
        · rfl
        · rfl
      have hlt := twoRects_midplane_lt hb hw hg hp2 hp1
      rw [← hp_eq, hΩ, hq_eq] at hlt
      have hle := hmid_le (eye 0 0 |p 2|) rfl (abs_ne_zero.mpr hp2)
      rw [← solidAngle_twoRects_eq_formula hb hw hg (abs_ne_zero.mpr hp2)] at hle
      linarith
    · -- Arch/merged regime: 0 < q < q_crit
      intro hq_lt
      let f : ℝ → ℝ := fun z => solidAngle (twoRects b w g) (eye 0 0 z)
      have hf_cont : ContinuousOn f (Ioi 0) :=
        (continuousOn_solidAngle_of_bounded (measurableSet_twoRects b w g) (volume_twoRects_ne_top b w g)).comp
          (continuous_eye_of continuous_const continuous_const continuous_id).continuousOn
          (fun z hz => ne_of_gt hz)
      have hf_zs : f z_star = q_crit := by
        dsimp only [f]; rw [solidAngle_twoRects_eq_formula hb hw hg hzs_pos.ne', hzs_eq]
      obtain ⟨δ, hδ, hδ_prop⟩ := eventually_nhdsWithin_Ioi_zero (hlim0.eventually (Iio_mem_nhds hq0))
      let z_lo := min (z_star / 2) (δ / 2)
      have hz_lo : 0 < z_lo := lt_min (by linarith) (by linarith)
      have hz_lo_lt : z_lo < z_star := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hf_lo : f z_lo < q := hδ_prop z_lo hz_lo (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      obtain ⟨z₁, hz₁_mem, hf₁⟩ := intermediate_value_Icc hz_lo_lt.le
        (hf_cont.mono fun x hx => lt_of_lt_of_le hz_lo hx.1) ⟨hf_lo.le, by linarith⟩
      have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hz_lo hz₁_mem.1
      have hz₁_lt : z₁ < z_star := lt_of_le_of_ne hz₁_mem.2 (fun h => by rw [h, hf_zs] at hf₁; linarith)
      obtain ⟨M, hM_prop⟩ := eventually_atTop.mp (hlimInf.eventually (Iio_mem_nhds hq0))
      let z_hi := max (z_star + 1) M
      have hz_hi_gt : z_star < z_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hf_hi : f z_hi < q := hM_prop z_hi (le_max_right _ _)
      obtain ⟨z₂, hz₂_mem, hf₂⟩ := intermediate_value_Icc' hz_hi_gt.le
        (hf_cont.mono fun x hx => lt_of_lt_of_le hzs_pos hx.1) ⟨hf_hi.le, by linarith⟩
      have hz₂_gt : z_star < z₂ := lt_of_le_of_ne hz₂_mem.1 (fun h => by rw [← h, hf_zs] at hf₂; linarith)
      exact ⟨z₁, z₂, hz₁_pos, hz₁_lt, hz₂_gt, ⟨fun h0 => absurd h0 hz₁_pos.ne', hf₁⟩,
             ⟨fun h0 => absurd (show z₂ = 0 from h0) (by linarith), hf₂⟩⟩
