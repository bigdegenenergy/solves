import OMAStatements.S_mo_185665_c3

/-!
Proof of OMA.S_mo_185665_c3.main: complete solution, explicit elementary parametrization,
classification, and global uniqueness for the exterior ODE
  W''(r) - W'(r) / r = (C / W(r)^2) * W'(r)
with W(r) / r^2 → 1 as r → ∞.

The local inverse differentiation step for the parametric branch follows the pattern of
mo-185665-c2, generalized here from a = 0 to the full one-parameter family a ∈ ℝ and
combined with two exact first integrals and a backwards Gronwall uniqueness argument.
-/

open Filter
open scoped Topology
open OMA.S_mo_185665_c3

namespace OMA.P_mo_185665_c3
noncomputable section

/-- Slope of the parametric radial coordinate `paramR C a`. -/
def paramRSlope (C a t : ℝ) : ℝ :=
  1 + C * paramF a t + C / (2 * t * (t ^ 2 + a))

lemma paramW_eq_mul_slope (C a t : ℝ) (ht : t ≠ 0) (hta : t ^ 2 + a ≠ 0) :
    paramW C a t = (t ^ 2 + a) * paramRSlope C a t := by
  unfold paramW paramRSlope
  field_simp

/-- A function with zero derivative on `(R, ∞)` is constant on `(R, ∞)`. -/
lemma eq_of_hasDerivAt_zero_Ioi {R : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x > R, HasDerivAt f 0 x) {x y : ℝ} (hx : R < x) (hy : R < y) :
    f x = f y := by
  have hcont : ContinuousOn f (Set.Ioi R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ioi R)) := by
    rw [interior_Ioi]
    exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ioi R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi R) hcont hdiff ?_
    intro z hz
    rw [interior_Ioi] at hz
    rw [(hf z hz).deriv]
  have hanti : AntitoneOn f (Set.Ioi R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi R) hcont hdiff ?_
    intro z hz
    rw [interior_Ioi] at hz
    rw [(hf z hz).deriv]
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

/-- A continuous nonvanishing function on `(R, ∞)` that is positive at one point is positive everywhere. -/
lemma pos_of_continuousOn_ne_zero_Ioi {R : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi R)) (hne : ∀ x > R, f x ≠ 0)
    {x₀ : ℝ} (hx₀ : R < x₀) (hpos : 0 < f x₀) :
    ∀ x > R, 0 < f x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hlt : f x < 0 := lt_of_le_of_ne hle (hne x hx)
  rcases le_total x x₀ with hxx₀ | hx₀x
  · have hsub : Set.Icc x x₀ ⊆ Set.Ioi R := fun z hz => lt_of_lt_of_le hx hz.1
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hxx₀ (hcont.mono hsub) ⟨hlt.le, hpos.le⟩
    exact hne c (hsub hc) hfc
  · have hsub : Set.Icc x₀ x ⊆ Set.Ioi R := fun z hz => lt_of_lt_of_le hx₀ hz.1
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx₀x (hcont.mono hsub) ⟨hlt.le, hpos.le⟩
    exact hne c (hsub hc) hfc

/-- Derivative of `paramF a` on its natural domain `t > 0, t^2 + a > 0`. -/
lemma paramF_hasDerivAt (a t : ℝ) (ht : 0 < t) (hta : 0 < t ^ 2 + a) :
    HasDerivAt (paramF a) (1 / (2 * t ^ 2 * (t ^ 2 + a))) t := by
  by_cases ha1 : 0 < a
  · have hfun : paramF a = fun s =>
        (Real.arctan (Real.sqrt a / s) / Real.sqrt a - 1 / s) / (2 * a) := by
      ext s
      simp only [paramF, if_pos ha1]
    rw [hfun]
    set m := Real.sqrt a
    have hm : 0 < m := Real.sqrt_pos.mpr ha1
    have hmsq : m ^ 2 = a := Real.sq_sqrt ha1.le
    have hd1 : HasDerivAt (fun s : ℝ => m / s) (-m / t ^ 2) t :=
      ((hasDerivAt_const t m).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ => Real.arctan (m / s))
        (1 / (1 + (m / t) ^ 2) * (-m / t ^ 2)) t :=
      (Real.hasDerivAt_arctan (m / t)).comp t hd1
    have hd3 : HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)
    have hd4 : HasDerivAt (fun s => (Real.arctan (m / s) / m - 1 / s) / (2 * a))
        ((1 / (1 + (m / t) ^ 2) * (-m / t ^ 2) / m - -1 / t ^ 2) / (2 * a)) t :=
      ((hd2.div_const m).sub hd3).div_const (2 * a)
    refine hd4.congr_deriv ?_
    have hden : 1 + (m / t) ^ 2 ≠ 0 := by positivity
    field_simp [ha1.ne', hm.ne', ht.ne', hta.ne', hden]
    rw [← hmsq]
    ring
  · by_cases ha2 : a < 0
    · have hfun : paramF a = fun s =>
          (Real.log ((s + Real.sqrt (-a)) / (s - Real.sqrt (-a))) / (2 * Real.sqrt (-a)) - 1 / s) /
            (2 * a) := by
        ext s
        simp only [paramF, if_neg ha1, if_pos ha2]
      rw [hfun]
      set m := Real.sqrt (-a)
      have hm : 0 < m := Real.sqrt_pos.mpr (neg_pos.mpr ha2)
      have hmsq : m ^ 2 = -a := Real.sq_sqrt (neg_pos.mpr ha2).le
      have hmt : m < t := by nlinarith
      have hsub : 0 < t - m := sub_pos.mpr hmt
      have hadd : 0 < t + m := by linarith
      have hqpos : 0 < (t + m) / (t - m) := div_pos hadd hsub
      have hd1 : HasDerivAt (fun s : ℝ => (s + m) / (s - m))
          ((1 * (t - m) - (t + m) * 1) / (t - m) ^ 2) t :=
        ((hasDerivAt_id' t).add_const m).div ((hasDerivAt_id' t).sub_const m) hsub.ne'
      have hd2 : HasDerivAt (fun s : ℝ => Real.log ((s + m) / (s - m)))
          (((1 * (t - m) - (t + m) * 1) / (t - m) ^ 2) / ((t + m) / (t - m))) t :=
        hd1.log hqpos.ne'
      have hd3 : HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)
      have hd4 : HasDerivAt (fun s => (Real.log ((s + m) / (s - m)) / (2 * m) - 1 / s) / (2 * a))
          (((((1 * (t - m) - (t + m) * 1) / (t - m) ^ 2) / ((t + m) / (t - m))) / (2 * m) -
            -1 / t ^ 2) / (2 * a)) t :=
        ((hd2.div_const (2 * m)).sub hd3).div_const (2 * a)
      refine hd4.congr_deriv ?_
      field_simp [ha2.ne, hm.ne', ht.ne', hta.ne', hsub.ne', hadd.ne']
      rw [show a = -m ^ 2 by linarith [hmsq]]
      ring
    · have ha0 : a = 0 := by linarith
      have hfun : paramF a = fun s => -1 / (6 * s ^ 3) := by
        ext s
        simp only [paramF, if_neg ha1, if_neg ha2]
      rw [hfun, ha0]
      have hden : HasDerivAt (fun s : ℝ => 6 * s ^ 3) (6 * (3 * t ^ 2)) t :=
        (((hasDerivAt_id' t).pow 3).const_mul (6 : ℝ)).congr_deriv (by simp)
      have hd : HasDerivAt (fun s : ℝ => (-1 : ℝ) / (6 * s ^ 3))
          ((0 * (6 * t ^ 3) - (-1) * (6 * (3 * t ^ 2))) / (6 * t ^ 3) ^ 2) t :=
        (hasDerivAt_const t (-1 : ℝ)).div hden (by positivity)
      refine hd.congr_deriv ?_
      field_simp [ht.ne']
      ring

/-- `paramF a t → 0` as `t → ∞`. -/
lemma paramF_tendsto_zero (a : ℝ) : Tendsto (paramF a) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  by_cases ha1 : 0 < a
  · have hfun : paramF a = fun s =>
        (Real.arctan (Real.sqrt a / s) / Real.sqrt a - 1 / s) / (2 * a) := by
      ext s; simp only [paramF, if_pos ha1]
    rw [hfun]
    have h1 : Tendsto (fun s : ℝ => Real.sqrt a / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt a)).mul tendsto_inv_atTop_zero
    have h2 : Tendsto (fun s : ℝ => Real.arctan (Real.sqrt a / s)) atTop (𝓝 0) := by
      have hc := (Real.continuous_arctan.continuousAt.tendsto).comp h1
      rwa [Real.arctan_zero] at hc
    have hres := ((h2.div_const (Real.sqrt a)).sub hinv).div_const (2 * a)
    rwa [zero_div, sub_zero, zero_div] at hres
  · by_cases ha2 : a < 0
    · have hfun : paramF a = fun s =>
          (Real.log ((s + Real.sqrt (-a)) / (s - Real.sqrt (-a))) / (2 * Real.sqrt (-a)) - 1 / s) /
            (2 * a) := by
        ext s; simp only [paramF, if_neg ha1, if_pos ha2]
      rw [hfun]
      set m := Real.sqrt (-a)
      have hms : Tendsto (fun s : ℝ => m / s) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := m)).mul tendsto_inv_atTop_zero
      have hq : Tendsto (fun s : ℝ => (s + m) / (s - m)) atTop (𝓝 1) := by
        have hq' : Tendsto (fun s : ℝ => (1 + m / s) / (1 - m / s)) atTop (𝓝 1) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hms).div
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hms) (by norm_num)
          rwa [add_zero, sub_zero, div_one] at h
        refine hq'.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 m)] with s hs
        have hs0 : 0 < s := lt_of_le_of_lt (le_max_left 0 m) hs
        have hsm : 0 < s - m := sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 m) hs)
        field_simp [hs0.ne', hsm.ne']
      have hlog : Tendsto (fun s : ℝ => Real.log ((s + m) / (s - m))) atTop (𝓝 0) := by
        have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
        rwa [Real.log_one] at hc
      have hres := ((hlog.div_const (2 * m)).sub hinv).div_const (2 * a)
      rwa [zero_div, sub_zero, zero_div] at hres
    · have hfun : paramF a = fun s => -1 / (6 * s ^ 3) := by
        ext s; simp only [paramF, if_neg ha1, if_neg ha2]
      rw [hfun]
      have h3 : Tendsto (fun s : ℝ => (-1 / 6 : ℝ) * s⁻¹ ^ 3) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (-1 / 6 : ℝ))).mul (tendsto_inv_atTop_zero.pow 3)
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [hs.ne']

/-- Uniform asymptotic error bound `|paramF a t + 1 / (6 t^3)| ≤ |a| / (5 t^5)`. -/
lemma paramF_asymptotic_bound (a : ℝ) :
    ∀ t, max 1 (Real.sqrt (2 * |a|)) < t →
      |paramF a t + 1 / (6 * t ^ 3)| ≤ |a| / (5 * t ^ 5) := by
  set T := max 1 (Real.sqrt (2 * |a|))
  have hT_pos : ∀ s ≥ T, 0 < s := fun s hs =>
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hs)
  have hT_quad : ∀ s ≥ T, s ^ 2 / 2 ≤ s ^ 2 + a := by
    intro s hs
    have h1 : Real.sqrt (2 * |a|) ≤ s := (le_max_right 1 _).trans hs
    have h2 : 2 * |a| ≤ s ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have h3 : -|a| ≤ a := neg_abs_le a
    linarith
  let g : ℝ → ℝ := fun s => paramF a s + 1 / (6 * s ^ 3)
  have hg_deriv : ∀ s ≥ T, HasDerivAt g (-a / (2 * s ^ 4 * (s ^ 2 + a))) s := by
    intro s hs
    have hs0 : 0 < s := hT_pos s hs
    have hsq : 0 < s ^ 2 + a := by linarith [hT_quad s hs, sq_pos_of_pos hs0]
    have h1 := paramF_hasDerivAt a s hs0 hsq
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (6 * x ^ 3)) (-1 / (2 * s ^ 4)) s := by
      have hden : HasDerivAt (fun x : ℝ => 6 * x ^ 3) (6 * (3 * s ^ 2)) s :=
        (((hasDerivAt_id' s).pow 3).const_mul (6 : ℝ)).congr_deriv (by simp)
      refine ((hasDerivAt_const s (1 : ℝ)).div hden (by positivity)).congr_deriv ?_
      field_simp [hs0.ne']
      ring
    refine (h1.add h2).congr_deriv ?_
    field_simp [hs0.ne', hsq.ne']
    ring
  have hg_abs : ∀ s ≥ T, |-a / (2 * s ^ 4 * (s ^ 2 + a))| ≤ |a| / s ^ 6 := by
    intro s hs
    have hs0 : 0 < s := hT_pos s hs
    have hq := hT_quad s hs
    have hsq : 0 < s ^ 2 + a := by linarith [sq_pos_of_pos hs0]
    rw [abs_div, abs_neg, abs_of_pos (show 0 < 2 * s ^ 4 * (s ^ 2 + a) by positivity)]
    have hle : s ^ 6 ≤ 2 * s ^ 4 * (s ^ 2 + a) := by
      have : s ^ 4 * s ^ 2 ≤ s ^ 4 * (2 * (s ^ 2 + a)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact div_le_div_of_nonneg_left (abs_nonneg a) (by positivity) hle
  have h5_deriv : ∀ s ≥ T, HasDerivAt (fun x : ℝ => |a| / (5 * x ^ 5)) (-|a| / s ^ 6) s := by
    intro s hs
    have hs0 : 0 < s := hT_pos s hs
    have hden : HasDerivAt (fun x : ℝ => 5 * x ^ 5) (5 * (5 * s ^ 4)) s :=
      (((hasDerivAt_id' s).pow 5).const_mul (5 : ℝ)).congr_deriv (by simp)
    refine ((hasDerivAt_const s |a|).div hden (by positivity)).congr_deriv ?_
    field_simp [hs0.ne']
    ring
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ => (1 / 6 : ℝ) * s⁻¹ ^ 3) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 6 : ℝ))).mul (tendsto_inv_atTop_zero.pow 3)
    have h3' : Tendsto (fun s : ℝ => (1 : ℝ) / (6 * s ^ 3)) atTop (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [hs.ne']
    simpa [g] using (paramF_tendsto_zero a).add h3'
  have h5_lim : Tendsto (fun s : ℝ => |a| / (5 * s ^ 5)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun s : ℝ => (|a| / 5 : ℝ) * s⁻¹ ^ 5) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (|a| / 5 : ℝ))).mul (tendsto_inv_atTop_zero.pow 5)
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp [hs.ne']
  let h1 : ℝ → ℝ := fun s => g s + |a| / (5 * s ^ 5)
  let h2 : ℝ → ℝ := fun s => g s - |a| / (5 * s ^ 5)
  have hh1_anti : AntitoneOn h1 (Set.Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun s hs => ((hg_deriv s hs).add (h5_deriv s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hg_deriv s (interior_subset hs)).add
        (h5_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hsT : T ≤ s := interior_subset hs
    have hd : HasDerivAt h1 (-a / (2 * s ^ 4 * (s ^ 2 + a)) + -|a| / s ^ 6) s :=
      (hg_deriv s hsT).add (h5_deriv s hsT)
    rw [hd.deriv]
    have hb := (abs_le.mp (hg_abs s hsT)).2
    simp only [neg_div] at hb ⊢
    linarith
  have hh2_mono : MonotoneOn h2 (Set.Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun s hs => ((hg_deriv s hs).sub (h5_deriv s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hg_deriv s (interior_subset hs)).sub
        (h5_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hsT : T ≤ s := interior_subset hs
    have hd : HasDerivAt h2 (-a / (2 * s ^ 4 * (s ^ 2 + a)) - -|a| / s ^ 6) s :=
      (hg_deriv s hsT).sub (h5_deriv s hsT)
    rw [hd.deriv]
    have hb := (abs_le.mp (hg_abs s hsT)).1
    simp only [neg_div] at hb ⊢
    linarith
  intro t ht
  have htT : T ≤ t := ht.le
  have h1_nonneg : 0 ≤ h1 t := by
    have hlim : Tendsto h1 atTop (𝓝 0) := by simpa [h1] using hg_lim.add h5_lim
    exact le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hh1_anti htT (htT.trans hs) hs)
  have h2_nonpos : h2 t ≤ 0 := by
    have hlim : Tendsto h2 atTop (𝓝 0) := by simpa [h2] using hg_lim.sub h5_lim
    exact ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop t] with s hs
      exact hh2_mono htT (htT.trans hs) hs)
  exact abs_le.mpr ⟨by linarith [h1_nonneg], by linarith [h2_nonpos]⟩

lemma tendsto_mul_cube_paramF (a : ℝ) :
    Tendsto (fun t => t ^ 3 * paramF a t) atTop (𝓝 (-1 / 6)) := by
  have h0 : Tendsto (fun t : ℝ => (|a| / 5 : ℝ) * t⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (|a| / 5 : ℝ))).mul (tendsto_inv_atTop_zero.pow 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨max (max 1 (Real.sqrt (2 * |a|)) + 1) N, fun t ht => ?_⟩
  have htT : max 1 (Real.sqrt (2 * |a|)) < t := by
    linarith [le_max_left (max 1 (Real.sqrt (2 * |a|)) + 1) N]
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans htT.le)
  have htN : N ≤ t := (le_max_right _ N).trans ht
  have hbound := paramF_asymptotic_bound a t htT
  have hdist : dist (t ^ 3 * paramF a t) (-1 / 6) = t ^ 3 * |paramF a t + 1 / (6 * t ^ 3)| := by
    rw [Real.dist_eq]
    have h1 : t ^ 3 * paramF a t - (-1 / 6) = t ^ 3 * (paramF a t + 1 / (6 * t ^ 3)) := by
      field_simp [ht0.ne']
      ring
    rw [h1, abs_mul, abs_of_pos (pow_pos ht0 3)]
  rw [hdist]
  have hle : t ^ 3 * |paramF a t + 1 / (6 * t ^ 3)| ≤ (|a| / 5) * t⁻¹ ^ 2 := by
    calc t ^ 3 * |paramF a t + 1 / (6 * t ^ 3)|
        ≤ t ^ 3 * (|a| / (5 * t ^ 5)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (|a| / 5) * t⁻¹ ^ 2 := by field_simp [ht0.ne']
  have hlt := hN t htN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact lt_of_le_of_lt hle hlt

lemma tendsto_mul_paramF (a : ℝ) : Tendsto (fun t => t * paramF a t) atTop (𝓝 0) := by
  have h : Tendsto (fun t => (t ^ 3 * paramF a t) * t⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_mul_cube_paramF a).mul (tendsto_inv_atTop_zero.pow 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']

lemma paramR_hasDerivAt (C a t : ℝ) (ht : 0 < t) (hta : 0 < t ^ 2 + a) :
    HasDerivAt (paramR C a) (paramRSlope C a t) t := by
  have hF := paramF_hasDerivAt a t ht hta
  have hd : HasDerivAt (paramR C a)
      (1 * (1 + C * paramF a t) + t * (C * (1 / (2 * t ^ 2 * (t ^ 2 + a))))) t :=
    (hasDerivAt_id' t).mul ((hF.const_mul C).const_add 1)
  refine hd.congr_deriv ?_
  unfold paramRSlope
  field_simp [ht.ne', hta.ne']

lemma paramRSlope_hasDerivAt (C a t : ℝ) (ht : 0 < t) (hta : 0 < t ^ 2 + a) :
    HasDerivAt (paramRSlope C a) (-C / (t ^ 2 + a) ^ 2) t := by
  have hF := paramF_hasDerivAt a t ht hta
  have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * t) t :=
    (((hasDerivAt_id' t).pow 2).add_const a).congr_deriv (by simp [pow_one])
  have hden_deriv : HasDerivAt (fun s : ℝ => 2 * s * (s ^ 2 + a))
      (2 * (t ^ 2 + a) + 2 * t * (2 * t)) t := h1.mul h2
  have hq : HasDerivAt (fun s : ℝ => C / (2 * s * (s ^ 2 + a)))
      ((0 * (2 * t * (t ^ 2 + a)) - C * (2 * (t ^ 2 + a) + 2 * t * (2 * t))) /
        (2 * t * (t ^ 2 + a)) ^ 2) t :=
    (hasDerivAt_const t C).div hden_deriv (by positivity)
  have hd : HasDerivAt (paramRSlope C a)
      (C * (1 / (2 * t ^ 2 * (t ^ 2 + a))) +
        (0 * (2 * t * (t ^ 2 + a)) - C * (2 * (t ^ 2 + a) + 2 * t * (2 * t))) /
          (2 * t * (t ^ 2 + a)) ^ 2) t :=
    ((hF.const_mul C).const_add 1).add hq
  refine hd.congr_deriv ?_
  field_simp [ht.ne', hta.ne']
  ring

lemma paramW_hasDerivAt (C a t : ℝ) (ht : 0 < t) (hta : 0 < t ^ 2 + a) :
    HasDerivAt (paramW C a) (2 * paramR C a t) t := by
  have hF := paramF_hasDerivAt a t ht hta
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * t) t :=
    (((hasDerivAt_id' t).pow 2).add_const a).congr_deriv (by simp [pow_one])
  have h2den : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => C / (2 * s))
      ((0 * (2 * t) - C * 2) / (2 * t) ^ 2) t :=
    (hasDerivAt_const t C).div h2den (by positivity)
  have hd : HasDerivAt (paramW C a)
      ((2 * t * (1 + C * paramF a t) +
        (t ^ 2 + a) * (C * (1 / (2 * t ^ 2 * (t ^ 2 + a))))) +
        (0 * (2 * t) - C * 2) / (2 * t) ^ 2) t :=
    (h1.mul ((hF.const_mul C).const_add 1)).add h2
  refine hd.congr_deriv ?_
  unfold paramR
  field_simp [ht.ne', hta.ne']
  ring

lemma tendsto_paramR_div_id (C a : ℝ) :
    Tendsto (fun t => paramR C a t / t) atTop (𝓝 1) := by
  have h : Tendsto (fun t => 1 + C * paramF a t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := C)).mul (paramF_tendsto_zero a))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold paramR
  field_simp [ht.ne']

lemma tendsto_paramR (C a : ℝ) : Tendsto (paramR C a) atTop atTop := by
  have h : Tendsto (fun t => t * (1 + C * paramF a t)) atTop atTop := by
    have h1 : Tendsto (fun t => 1 + C * paramF a t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := C)).mul (paramF_tendsto_zero a))
    exact tendsto_id.atTop_mul_pos zero_lt_one h1
  exact h

lemma tendsto_paramRSlope (C a : ℝ) : Tendsto (paramRSlope C a) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t => 1 + C * paramF a t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := C)).mul (paramF_tendsto_zero a))
  have h2 : Tendsto (fun t => C / (2 * t * (t ^ 2 + a))) atTop (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ => 2 * t * (t ^ 2 + a)) atTop atTop := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2 + a) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
      exact (tendsto_const_mul_atTop_of_pos zero_lt_two |>.mpr tendsto_id).atTop_mul_atTop₀ hsq
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hden)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum

lemma tendsto_id_mul_paramW_sub (C a : ℝ) :
    Tendsto (fun t => t * (paramW C a t - paramR C a t ^ 2 - a)) atTop (𝓝 (2 * C / 3)) := by
  have h1 : Tendsto (fun t => -C * (t ^ 3 * paramF a t) + C / 2 -
      C ^ 2 * (t ^ 3 * paramF a t) * paramF a t + a * C * (t * paramF a t))
      atTop (𝓝 (2 * C / 3)) := by
    have hl := ((((tendsto_const_nhds (x := -C)).mul (tendsto_mul_cube_paramF a)).add
      (tendsto_const_nhds (x := C / 2))).sub
      (((tendsto_const_nhds (x := C ^ 2)).mul (tendsto_mul_cube_paramF a)).mul
        (paramF_tendsto_zero a))).add
      ((tendsto_const_nhds (x := a * C)).mul (tendsto_mul_paramF a))
    have hval : -C * (-1 / 6) + C / 2 - C ^ 2 * (-1 / 6) * 0 + a * C * 0 = 2 * C / 3 := by ring
    rwa [hval] at hl
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold paramW paramR
  field_simp [ht.ne']
  ring

lemma tendsto_paramR_mul_paramW_sub (C a : ℝ) :
    Tendsto (fun t => paramR C a t * (paramW C a t - paramR C a t ^ 2 - a))
      atTop (𝓝 (2 * C / 3)) := by
  have h := (tendsto_paramR_div_id C a).mul (tendsto_id_mul_paramW_sub C a)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']

lemma tendsto_paramW_sub_sq (C a : ℝ) :
    Tendsto (fun t => paramW C a t - paramR C a t ^ 2) atTop (𝓝 a) := by
  have h : Tendsto (fun t => t⁻¹ * (t * (paramW C a t - paramR C a t ^ 2 - a)) + a)
      atTop (𝓝 a) := by
    simpa using (tendsto_inv_atTop_zero.mul (tendsto_id_mul_paramW_sub C a)).add
      (tendsto_const_nhds (x := a))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  field_simp [ht.ne']
  ring

lemma tendsto_paramW_div_sq (C a : ℝ) :
    Tendsto (fun t => paramW C a t / paramR C a t ^ 2) atTop (𝓝 1) := by
  have hsq : Tendsto (fun t => paramR C a t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_paramR C a)
  have h : Tendsto (fun t => 1 + (paramW C a t - paramR C a t ^ 2) / paramR C a t ^ 2)
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun t => (paramW C a t - paramR C a t ^ 2) * (paramR C a t ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_paramW_sub_sq C a).mul (tendsto_inv_atTop_zero.comp hsq)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  refine h.congr' ?_
  filter_upwards [(tendsto_paramR C a).eventually (eventually_gt_atTop 0)] with t ht
  field_simp [ht.ne']
  ring

/-- Existence of a strictly increasing exterior parametric branch. -/
lemma exists_param_branch (C a : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      (∀ u ≥ T₀, 0 < u ∧ 0 < u ^ 2 + a ∧ 0 < paramR C a u ∧ 0 < paramRSlope C a u) ∧
      StrictMonoOn (paramR C a) (Set.Ici T₀) := by
  have hev : ∀ᶠ u in atTop,
      0 < u ∧ 0 < u ^ 2 + a ∧ 0 < paramR C a u ∧ 0 < paramRSlope C a u := by
    have hquad : ∀ᶠ u : ℝ in atTop, 0 < u ^ 2 + a := by
      filter_upwards [eventually_gt_atTop (Real.sqrt (max 0 (-a)))] with u hu
      have h1 : max 0 (-a) < u ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (max 0 (-a)) := Real.sqrt_nonneg _
        have := mul_self_lt_mul_self h0 hu
        rwa [Real.mul_self_sqrt (le_max_left 0 (-a)), ← sq] at this
      linarith [le_max_right 0 (-a)]
    filter_upwards [eventually_gt_atTop (0 : ℝ), hquad,
      (tendsto_paramR C a).eventually (eventually_gt_atTop 0),
      (tendsto_paramRSlope C a).eventually (lt_mem_nhds zero_lt_one)] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨B, hB⟩ := eventually_atTop.1 hev
  let T₀ := max 1 B
  have hT₀ : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hgood : ∀ u ≥ T₀, 0 < u ∧ 0 < u ^ 2 + a ∧ 0 < paramR C a u ∧ 0 < paramRSlope C a u :=
    fun u hu => hB u ((le_max_right 1 B).trans hu)
  have hmono : StrictMonoOn (paramR C a) (Set.Ici T₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici T₀)
      (fun u hu => (paramR_hasDerivAt C a u (hgood u hu).1 (hgood u hu).2.1).continuousAt.continuousWithinAt) ?_
    intro u hu
    have hu' : T₀ ≤ u := interior_subset hu
    rw [(paramR_hasDerivAt C a u (hgood u hu').1 (hgood u hu').2.1).deriv]
    exact (hgood u hu').2.2.2
  exact ⟨T₀, hT₀, hgood, hmono⟩

/-- Part 1: Existence of the full one-parameter family with explicit elementary parametrization. -/
lemma exists_family (C a : ℝ) :
    ∃ (R : ℝ) (W t : ℝ → ℝ),
      0 < R ∧ IsExteriorSolution C R W ∧ Tendsto t atTop atTop ∧
      (∀ r > R, 0 < W r ∧ 0 < t r ∧ 0 < t r ^ 2 + a ∧
        r = paramR C a (t r) ∧ W r = paramW C a (t r)) ∧
      Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) ∧
      Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) := by
  obtain ⟨T₀, hT₀, hgood, hmono⟩ := exists_param_branch C a
  have hcontR : ContinuousOn (paramR C a) (Set.Ici T₀) :=
    fun u hu => (paramR_hasDerivAt C a u (hgood u hu).1 (hgood u hu).2.1).continuousAt.continuousWithinAt
  have hsurj : ∀ r ≥ paramR C a T₀, ∃ u ≥ T₀, paramR C a u = r := by
    intro r hr
    obtain ⟨U, hU⟩ := eventually_atTop.1 ((tendsto_paramR C a).eventually (eventually_ge_atTop r))
    let U' := max T₀ U
    have hT₀U' : T₀ ≤ U' := le_max_left T₀ U
    have hrU' : r ≤ paramR C a U' := hU U' (le_max_right T₀ U)
    have hsub : Set.Icc T₀ U' ⊆ Set.Ici T₀ := fun z hz => hz.1
    obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hT₀U' (hcontR.mono hsub) ⟨hr, hrU'⟩
    exact ⟨u, hu.1, heq⟩
  let t : ℝ → ℝ := fun r => if h : paramR C a T₀ ≤ r then Classical.choose (hsurj r h) else T₀
  have ht_spec : ∀ r ≥ paramR C a T₀, T₀ ≤ t r ∧ paramR C a (t r) = r := by
    intro r hr
    simp only [t, dif_pos hr]
    exact Classical.choose_spec (hsurj r hr)
  let R := max 1 (paramR C a T₀)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have ht_gt : ∀ r > R, T₀ < t r := by
    intro r hr
    have hr1 : paramR C a T₀ < r := lt_of_le_of_lt (le_max_right 1 _) hr
    obtain ⟨htge, hteq⟩ := ht_spec r hr1.le
    rcases eq_or_lt_of_le htge with hEq | hLt
    · exfalso; rw [← hEq] at hteq; linarith
    · exact hLt
  have ht_tendsto : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    let M' := max T₀ M
    refine ⟨paramR C a M', fun r hr => ?_⟩
    have hr0 : paramR C a T₀ ≤ r := (hmono.monotoneOn (le_refl T₀) (le_max_left T₀ M) (le_max_left T₀ M)).trans hr
    obtain ⟨htge, hteq⟩ := ht_spec r hr0
    have hM'le : M' ≤ t r := by
      by_contra hlt
      push Not at hlt
      have := hmono htge (le_max_left T₀ M) hlt
      linarith
    exact (le_max_right T₀ M).trans hM'le
  have ht_cont : ∀ r > R, ContinuousAt t r := by
    intro r hr
    have hr1 : paramR C a T₀ < r := lt_of_le_of_lt (le_max_right 1 _) hr
    have hu_gt : T₀ < t r := ht_gt r hr
    have hu_eq : paramR C a (t r) = r := (ht_spec r hr1.le).2
    rw [Metric.continuousAt_iff]
    intro ε hε
    let d := min (ε / 2) ((t r - T₀) / 2)
    have hd : 0 < d := lt_min (half_pos hε) (half_pos (sub_pos.mpr hu_gt))
    have hlo_ge : T₀ ≤ t r - d := by linarith [min_le_right (ε / 2) ((t r - T₀) / 2)]
    have hlo_lt : paramR C a (t r - d) < r :=
      calc paramR C a (t r - d)
          < paramR C a (t r) := hmono hlo_ge hu_gt.le (by linarith)
        _ = r := hu_eq
    have hhi_gt : r < paramR C a (t r + d) :=
      calc r
          = paramR C a (t r) := hu_eq.symm
        _ < paramR C a (t r + d) :=
            hmono hu_gt.le (show T₀ ≤ t r + d by linarith) (by linarith)
    let δ := min (r - paramR C a (t r - d)) (paramR C a (t r + d) - r)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hlo_lt) (sub_pos.mpr hhi_gt)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy_lo : paramR C a (t r - d) < y := by
      have := (abs_lt.mp hy).1
      linarith [min_le_left (r - paramR C a (t r - d)) (paramR C a (t r + d) - r)]
    have hy_hi : y < paramR C a (t r + d) := by
      have := (abs_lt.mp hy).2
      linarith [min_le_right (r - paramR C a (t r - d)) (paramR C a (t r + d) - r)]
    have hy_ge : paramR C a T₀ ≤ y :=
      (hmono.monotoneOn (le_refl T₀) hlo_ge hlo_ge).trans hy_lo.le
    obtain ⟨hty_ge, hty_eq⟩ := ht_spec y hy_ge
    have h1 : t r - d < t y := by
      by_contra hle; push Not at hle
      have := hmono.monotoneOn hty_ge hlo_ge hle
      linarith
    have h2 : t y < t r + d := by
      by_contra hle; push Not at hle
      have := hmono.monotoneOn (by linarith : T₀ ≤ t r + d) hty_ge hle
      linarith
    have hd_lt : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let W : ℝ → ℝ := fun r => paramW C a (t r)
  have hfirst : ∀ r > R,
      HasDerivAt t (paramRSlope C a (t r))⁻¹ r ∧
      HasDerivAt W (2 * r / paramRSlope C a (t r)) r := by
    intro r hr
    have hr1 : paramR C a T₀ < r := lt_of_le_of_lt (le_max_right 1 _) hr
    obtain ⟨htge, hteq⟩ := ht_spec r hr1.le
    obtain ⟨hu0, hua, _, hsl⟩ := hgood (t r) htge
    have dt := HasDerivAt.of_local_left_inverse (ht_cont r hr)
      (paramR_hasDerivAt C a (t r) hu0 hua) hsl.ne'
      (by
        filter_upwards [lt_mem_nhds hr] with y hy
        exact (ht_spec y (lt_of_le_of_lt (le_max_right 1 _) hy).le).2)
    refine ⟨dt, ?_⟩
    have dw := (paramW_hasDerivAt C a (t r) hu0 hua).comp r dt
    rw [hteq] at dw
    rw [div_eq_mul_inv]
    exact dw
  have hpt : ∀ r > R,
      0 < W r ∧ 0 < t r ∧ 0 < t r ^ 2 + a ∧
      r = paramR C a (t r) ∧ W r = paramW C a (t r) ∧
      DifferentiableAt ℝ W r ∧ DifferentiableAt ℝ (deriv W) r ∧
      deriv (deriv W) r - deriv W r / r = C / W r ^ 2 * deriv W r := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    have hr1 : paramR C a T₀ < r := lt_of_le_of_lt (le_max_right 1 _) hr
    obtain ⟨htge, hteq⟩ := ht_spec r hr1.le
    obtain ⟨hu0, hua, _, hsl⟩ := hgood (t r) htge
    obtain ⟨dt, dw⟩ := hfirst r hr
    have hWfac : W r = (t r ^ 2 + a) * paramRSlope C a (t r) :=
      paramW_eq_mul_slope C a (t r) hu0.ne' hua.ne'
    have hWpos : 0 < W r := by rw [hWfac]; positivity
    have heq : deriv W =ᶠ[𝓝 r] fun y => 2 * y / paramRSlope C a (t y) := by
      filter_upwards [lt_mem_nhds hr] with y hy using (hfirst y hy).2.deriv
    have d2 := (((hasDerivAt_id' r).const_mul 2).div
      ((paramRSlope_hasDerivAt C a (t r) hu0 hua).comp r dt) hsl.ne').congr_of_eventuallyEq heq
    refine ⟨hWpos, hu0, hua, hteq.symm, rfl, dw.differentiableAt, d2.differentiableAt, ?_⟩
    rw [d2.deriv, dw.deriv, hWfac]
    simp only [Function.comp_apply]
    field_simp [hr0.ne', hua.ne', hsl.ne']
    ring
  have hW_div : Tendsto (fun r => W r / r ^ 2) atTop (𝓝 1) := by
    refine ((tendsto_paramW_div_sq C a).comp ht_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    have hteq := (hpt r hr).2.2.2.1
    simp only [Function.comp_apply, W, ← hteq]
  have hW_sub : Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) := by
    refine ((tendsto_paramW_sub_sq C a).comp ht_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    have hteq := (hpt r hr).2.2.2.1
    simp only [Function.comp_apply, W, ← hteq]
  have hW_next : Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) := by
    refine ((tendsto_paramR_mul_paramW_sub C a).comp ht_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    have hteq := (hpt r hr).2.2.2.1
    simp only [Function.comp_apply, W, ← hteq]
  refine ⟨R, W, t, hR, ⟨hR.le, ?_, hW_div⟩, ht_tendsto, ?_, hW_sub, hW_next⟩
  · intro r hr
    obtain ⟨hWpos, _, _, _, _, hd1, hd2, hode⟩ := hpt r hr
    exact ⟨hWpos.ne', hd1, hd2, hode⟩
  · intro r hr
    obtain ⟨hWpos, hu0, hua, hteq, hWeq, _, _, _⟩ := hpt r hr
    exact ⟨hWpos, hu0, hua, hteq, hWeq⟩

/-- Classification core: extracts `a`, first integral, positivity, `T → ∞`, asymptotics, and parametrization. -/
lemma classify_core (C R : ℝ) (W : ℝ → ℝ) (hW : IsExteriorSolution C R W) :
    ∃ a : ℝ,
      (∀ r > R, 0 < W r ∧
        W r * deriv W r / (2 * r) - ((deriv W r + C / W r) / 2) ^ 2 = a) ∧
      Tendsto (fun r => (deriv W r + C / W r) / 2) atTop atTop ∧
      Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) ∧
      Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) ∧
      ∃ R₁ ≥ R, ∀ r > R₁,
        let t := (deriv W r + C / W r) / 2
        0 < t ∧ 0 < t ^ 2 + a ∧ r = paramR C a t ∧ W r = paramW C a t := by
  obtain ⟨hR0, hode, hlim⟩ := hW
  have hW_cont : ContinuousOn W (Set.Ioi R) :=
    fun r hr => (hode r hr).2.1.continuousAt.continuousWithinAt
  have hW_pos_ev : ∀ᶠ r in atTop, 0 < W r := by
    filter_upwards [eventually_gt_atTop (max R 0), hlim.eventually (lt_mem_nhds zero_lt_one)] with r hr h1
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right R 0) hr
    have h2 : 0 < W r / r ^ 2 := h1
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hr0)).mp h2
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hW_pos_ev.and (eventually_gt_atTop R))
  have hW_pos : ∀ r > R, 0 < W r :=
    pos_of_continuousOn_ne_zero_Ioi hW_cont (fun r hr => (hode r hr).1) (hr₀ r₀ le_rfl).2 (hr₀ r₀ le_rfl).1
  let T : ℝ → ℝ := fun r => (deriv W r + C / W r) / 2
  let Q : ℝ → ℝ := fun r => W r * deriv W r / (2 * r)
  have hT_deriv : ∀ r > R, HasDerivAt T (deriv W r / (2 * r)) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hr
    obtain ⟨hWne, hd1, hd2, heq⟩ := hode r hr
    have h1 : HasDerivAt (fun s => C / W s) ((0 * W r - C * deriv W r) / W r ^ 2) r :=
      (hasDerivAt_const r C).div hd1.hasDerivAt hWne
    have h2 : HasDerivAt T ((deriv (deriv W) r + (0 * W r - C * deriv W r) / W r ^ 2) / 2) r :=
      (hd2.hasDerivAt.add h1).div_const 2
    refine h2.congr_deriv ?_
    have heq' : deriv (deriv W) r = deriv W r / r + C / W r ^ 2 * deriv W r := by linarith
    rw [heq']
    field_simp [hr0.ne', hWne]
    ring
  have hQ_deriv : ∀ r > R, HasDerivAt Q (2 * T r * (deriv W r / (2 * r))) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hr
    obtain ⟨hWne, hd1, hd2, heq⟩ := hode r hr
    have hnum := hd1.hasDerivAt.mul hd2.hasDerivAt
    have hden : HasDerivAt (fun s : ℝ => 2 * s) 2 r := by
      simpa using (hasDerivAt_id' r).const_mul (2 : ℝ)
    have hq : HasDerivAt Q
        (((deriv W r * deriv W r + W r * deriv (deriv W) r) * (2 * r) -
          W r * deriv W r * 2) / (2 * r) ^ 2) r :=
      hnum.div hden (by positivity)
    refine hq.congr_deriv ?_
    have heq' : deriv (deriv W) r = deriv W r / r + C / W r ^ 2 * deriv W r := by linarith
    simp only [T]
    rw [heq']
    field_simp [hr0.ne', hWne]
    ring
  have hI_deriv : ∀ r > R, HasDerivAt (fun s => Q s - T s ^ 2) 0 r := by
    intro r hr
    have h1 := hQ_deriv r hr
    have h2 : HasDerivAt (fun s => T s ^ 2) (2 * T r * (deriv W r / (2 * r))) r :=
      ((hT_deriv r hr).pow 2).congr_deriv (by simp [pow_one])
    exact (h1.sub h2).congr_deriv (by ring)
  let a : ℝ := Q (R + 1) - T (R + 1) ^ 2
  have hfirst_int : ∀ r > R, Q r - T r ^ 2 = a :=
    fun r hr => eq_of_hasDerivAt_zero_Ioi hI_deriv hr (by linarith)
  have hquad : ∀ r > R, T r * (W r / r - T r) = a + C / (2 * r) := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hr
    have hWne : W r ≠ 0 := (hode r hr).1
    have hfi := hfirst_int r hr
    simp only [Q, T] at hfi ⊢
    field_simp [hr0.ne', hWne] at hfi ⊢
    linarith
  have hp_tendsto : Tendsto (fun r => W r / r) atTop atTop := by
    have h : Tendsto (fun r => r * (W r / r ^ 2)) atTop atTop :=
      tendsto_id.atTop_mul_pos zero_lt_one hlim
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne']
  have hq_tendsto : Tendsto (fun r => a + C / (2 * r)) atTop (𝓝 a) := by
    have h0 : Tendsto (fun r : ℝ => (C / 2 : ℝ) * r⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (C / 2 : ℝ))).mul tendsto_inv_atTop_zero
    have h0' : Tendsto (fun r : ℝ => C / (2 * r)) atTop (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne']
    simpa using (tendsto_const_nhds (x := a)).add h0'
  have hsep_ev : ∀ᶠ r in atTop,
      R < r ∧ 0 < r ∧ 4 < W r / r ∧ |a + C / (2 * r)| < (W r / r) ^ 2 / 4 := by
    have hq_bd : ∀ᶠ r in atTop, |a + C / (2 * r)| < |a| + 1 := by
      filter_upwards [hq_tendsto.eventually (Metric.ball_mem_nhds a zero_lt_one)] with r hr
      rw [Real.dist_eq] at hr
      have := abs_sub_abs_le_abs_sub (a + C / (2 * r)) a
      linarith
    have hp_big : ∀ᶠ r in atTop, 4 * (|a| + 1) < (W r / r) ^ 2 :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_tendsto).eventually
        (eventually_gt_atTop (4 * (|a| + 1)))
    filter_upwards [eventually_gt_atTop R, eventually_gt_atTop (0 : ℝ),
      hp_tendsto.eventually (eventually_gt_atTop 4), hq_bd, hp_big] with r h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, by linarith⟩
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hsep_ev
  have hR₁_ge : R ≤ R₁ := by
    have := (hR₁ (max R₁ (R + 1)) (le_max_left _ _)).1
    have h1 := (hR₁ R₁ le_rfl).1
    exact h1.le
  have hT_ne_half : ∀ r > R₁, T r - (W r / r) / 2 ≠ 0 := by
    intro r hr heq
    have hTr : T r = (W r / r) / 2 := sub_eq_zero.mp heq
    have hq := hquad r (lt_of_le_of_lt hR₁_ge hr)
    rw [hTr] at hq
    have hsep := (hR₁ r hr.le).2.2.2
    have h1 : (W r / r) ^ 2 / 4 = a + C / (2 * r) := by linarith
    have h2 : a + C / (2 * r) ≤ |a + C / (2 * r)| := le_abs_self _
    linarith
  have hdiff_cont : ContinuousOn (fun r => T r - (W r / r) / 2) (Set.Ioi R₁) := by
    intro r hr
    have hrR : R < r := lt_of_le_of_lt hR₁_ge hr
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hrR
    exact ((hT_deriv r hrR).continuousAt.sub
      (((hode r hrR).2.1.continuousAt.div continuousAt_id hr0.ne').div_const 2)).continuousWithinAt
  have hT_big : ∀ r > R₁, (W r / r) / 2 < T r := by
    by_cases hpos : 0 < T (R₁ + 1) - (W (R₁ + 1) / (R₁ + 1)) / 2
    · intro r hr
      exact sub_pos.mp (pos_of_continuousOn_ne_zero_Ioi hdiff_cont hT_ne_half (by linarith) hpos r hr)
    · exfalso
      have hneg0 : 0 < (W (R₁ + 1) / (R₁ + 1)) / 2 - T (R₁ + 1) := by
        have hne := hT_ne_half (R₁ + 1) (by linarith)
        linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
      have hneg : ∀ r > R₁, T r < (W r / r) / 2 := by
        intro r hr
        have h1 := pos_of_continuousOn_ne_zero_Ioi hdiff_cont.neg
          (fun s hs => neg_ne_zero.mpr (hT_ne_half s hs)) (x₀ := R₁ + 1) (by linarith)
          (by simp only [Pi.neg_apply]; linarith) r hr
        simp only [Pi.neg_apply] at h1
        linarith
      have hT_zero : Tendsto T atTop (𝓝 0) := by
        have hbd : Tendsto (fun r => 2 * (|a| + 1) / (W r / r)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := 2 * (|a| + 1))).mul (tendsto_inv_atTop_zero.comp hp_tendsto)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) ε hε
        have hq_bd : ∀ᶠ r in atTop, |a + C / (2 * r)| ≤ |a| + 1 := by
          filter_upwards [hq_tendsto.eventually (Metric.ball_mem_nhds a zero_lt_one)] with r hr
          rw [Real.dist_eq] at hr
          have := abs_sub_abs_le_abs_sub (a + C / (2 * r)) a
          linarith
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hq_bd
        refine ⟨max (R₁ + 1) (max N N₂), fun r hr => ?_⟩
        have hr1 : R₁ < r := by linarith [le_max_left (R₁ + 1) (max N N₂)]
        have hrN : N ≤ r := (le_max_left N N₂).trans ((le_max_right _ _).trans hr)
        have hrN₂ : N₂ ≤ r := (le_max_right N N₂).trans ((le_max_right _ _).trans hr)
        have hppos : 0 < W r / r := by linarith [(hR₁ r hr1.le).2.2.1]
        have hsub_pos : (W r / r) / 2 < W r / r - T r := by linarith [hneg r hr1]
        have hq := hquad r (lt_of_le_of_lt hR₁_ge hr1)
        have hTabs : |T r| * (W r / r - T r) = |a + C / (2 * r)| := by
          rw [← abs_of_pos (by linarith : 0 < W r / r - T r), ← abs_mul, hq]
        have hle : |T r| ≤ 2 * (|a| + 1) / (W r / r) := by
          have h1 : |T r| * ((W r / r) / 2) ≤ |a| + 1 := by
            calc |T r| * ((W r / r) / 2)
                ≤ |T r| * (W r / r - T r) := mul_le_mul_of_nonneg_left hsub_pos.le (abs_nonneg _)
              _ = |a + C / (2 * r)| := hTabs
              _ ≤ |a| + 1 := hN₂ r hrN₂
          rw [le_div_iff₀ hppos]
          linarith
        have hlt := hN r hrN
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hle hlt
      have hW_inf : Tendsto W atTop atTop := by
        have h : Tendsto (fun r => r ^ 2 * (W r / r ^ 2)) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_pos zero_lt_one hlim
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        field_simp [hr.ne']
      have hdW_zero : Tendsto (deriv W) atTop (𝓝 0) := by
        have hcW : Tendsto (fun r => C / W r) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hW_inf)
        have h : Tendsto (fun r => 2 * T r - C / W r) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hT_zero).sub hcW
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop R] with r hr
        simp only [T]
        ring
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
        ((hdW_zero.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and (eventually_gt_atTop (max R 1)))
      have hW_lin : ∀ r > R₂, |W r - W R₂| ≤ r - R₂ := by
        intro r hr
        have hR₂R : R < R₂ := lt_of_le_of_lt (le_max_left R 1) (hR₂ R₂ le_rfl).2
        have hsub : Set.Icc R₂ r ⊆ Set.Ioi R := fun s hs => lt_of_lt_of_le hR₂R hs.1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) hr
          (hW_cont.mono hsub) (fun s hs => (hode s (hsub ⟨hs.1.le, hs.2.le⟩)).2.1.hasDerivAt)
        have hc_bd := (hR₂ c hc.1.le).1
        rw [Real.dist_eq, sub_zero] at hc_bd
        have h1 : |W r - W R₂| = |deriv W c| * (r - R₂) := by
          rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hr)]
          field_simp [(sub_pos.mpr hr).ne']
        rw [h1]
        nlinarith
      have hW_div_zero : Tendsto (fun r => W r / r ^ 2) atTop (𝓝 0) := by
        have hbd : Tendsto (fun r : ℝ => (|W R₂| + r) / r ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ => |W R₂| * r⁻¹ ^ 2 + r⁻¹) atTop (𝓝 0) := by
            simpa using ((tendsto_const_nhds (x := |W R₂|)).mul (tendsto_inv_atTop_zero.pow 2)).add
              tendsto_inv_atTop_zero
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          field_simp [hr.ne']
        refine squeeze_zero' ?_ ?_ hbd
        · filter_upwards [eventually_gt_atTop (max R 0)] with r hr
          have hrR : R < r := lt_of_le_of_lt (le_max_left R 0) hr
          exact div_nonneg (hW_pos r hrR).le (sq_nonneg r)
        · filter_upwards [eventually_gt_atTop (max R₂ 0)] with r hr
          have hr2 : R₂ < r := lt_of_le_of_lt (le_max_left R₂ 0) hr
          have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans (hR₂ R₂ le_rfl).2.le)
          have hle := (abs_le.mp (hW_lin r hr2)).2
          have hWle : W r ≤ |W R₂| + r := by linarith [le_abs_self (W R₂)]
          exact div_le_div_of_nonneg_right hWle (sq_nonneg r)
      have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim hW_div_zero
      norm_num at h01
  have hT_tendsto : Tendsto T atTop atTop := by
    have hhalf : Tendsto (fun r => (W r / r) / 2) atTop atTop := by
      have h1 := (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hp_tendsto
      refine h1.congr fun r => by ring
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_gt_atTop R₁] with r hr
    exact (hT_big r hr).le
  have hT_div_r : Tendsto (fun r => T r / r) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun r => (a + C / (2 * r)) / (r * T r)) atTop (𝓝 0) := by
      have hden : Tendsto (fun r => r * T r) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ hT_tendsto
      simpa [div_eq_mul_inv] using hq_tendsto.mul (tendsto_inv_atTop_zero.comp hden)
    have h : Tendsto (fun r => W r / r ^ 2 - (a + C / (2 * r)) / (r * T r)) atTop (𝓝 1) := by
      simpa using hlim.sub hdiff
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop R₁, hT_tendsto.eventually (eventually_gt_atTop 0)] with r hr hTr
    have hrR : R < r := lt_of_le_of_lt hR₁_ge hr
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hrR
    have hq := hquad r hrR
    field_simp [hr0.ne', hTr.ne'] at hq ⊢
    linarith
  have hr_div_T : Tendsto (fun r => r / T r) atTop (𝓝 1) := by
    have h := hT_div_r.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hT_tendsto.eventually (eventually_gt_atTop 0)] with r hr hTr
    field_simp [hr.ne', hTr.ne']
  have hdom_ev : ∀ᶠ r in atTop, R < r ∧ 0 < T r ∧ 0 < T r ^ 2 + a := by
    have hquad_T : ∀ᶠ r in atTop, 0 < T r ^ 2 + a := by
      filter_upwards [hT_tendsto.eventually (eventually_gt_atTop (Real.sqrt (max 0 (-a))))] with r hr
      have h1 : max 0 (-a) < T r ^ 2 := by
        have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hr
        rwa [Real.mul_self_sqrt (le_max_left 0 (-a)), ← sq] at this
      linarith [le_max_right 0 (-a)]
    filter_upwards [eventually_gt_atTop R, hT_tendsto.eventually (eventually_gt_atTop 0), hquad_T]
      with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hdom_ev
  let R₃ := max R R₂
  have hR₃_ge : R ≤ R₃ := le_max_left R R₂
  have hJ_deriv : ∀ r > R₃, HasDerivAt (fun s => s / T s - C * paramF a (T s)) 0 r := by
    intro r hr
    have hr₂ : R₂ ≤ r := (le_max_right R R₂).trans hr.le
    obtain ⟨hrR, hTr, hTra⟩ := hR₂ r hr₂
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hrR
    have hWne : W r ≠ 0 := (hode r hrR).1
    have h1 : HasDerivAt (fun s => s / T s)
        ((1 * T r - r * (deriv W r / (2 * r))) / T r ^ 2) r :=
      (hasDerivAt_id' r).div (hT_deriv r hrR) hTr.ne'
    have h2 : HasDerivAt (fun s => C * paramF a (T s))
        (C * ((1 / (2 * T r ^ 2 * (T r ^ 2 + a))) * (deriv W r / (2 * r)))) r :=
      ((paramF_hasDerivAt a (T r) hTr hTra).comp r (hT_deriv r hrR)).const_mul C
    refine (h1.sub h2).congr_deriv ?_
    have hfi := hfirst_int r hrR
    have hnum1 : 1 * T r - r * (deriv W r / (2 * r)) = C / (2 * W r) := by
      simp only [T]
      field_simp [hr0.ne', hWne]
      ring
    have hnum2 : deriv W r / (2 * r) = (T r ^ 2 + a) / W r := by
      simp only [Q] at hfi
      rw [eq_div_iff hWne]
      linarith [show W r * deriv W r / (2 * r) = deriv W r / (2 * r) * W r by ring]
    rw [hnum1, hnum2]
    field_simp [hTr.ne', hTra.ne', hWne]
    ring
  have hJ_lim : Tendsto (fun r => r / T r - C * paramF a (T r)) atTop (𝓝 1) := by
    simpa using hr_div_T.sub
      ((tendsto_const_nhds (x := C)).mul ((paramF_tendsto_zero a).comp hT_tendsto))
  have hJ_eq_one : ∀ r > R₃, r / T r - C * paramF a (T r) = 1 := by
    intro r hr
    have hconst : ∀ s > R₃, s / T s - C * paramF a (T s) = r / T r - C * paramF a (T r) :=
      fun s hs => eq_of_hasDerivAt_zero_Ioi hJ_deriv hs hr
    have hlim_const : Tendsto (fun s => s / T s - C * paramF a (T s))
        atTop (𝓝 (r / T r - C * paramF a (T r))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R₃] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique hlim_const hJ_lim
  have hparam_eq : ∀ r > R₃, 0 < T r ∧ 0 < T r ^ 2 + a ∧
      r = paramR C a (T r) ∧ W r = paramW C a (T r) := by
    intro r hr
    have hr₂ : R₂ ≤ r := (le_max_right R R₂).trans hr.le
    obtain ⟨hrR, hTr, hTra⟩ := hR₂ r hr₂
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hrR
    have hJ := hJ_eq_one r hr
    have hr_eq : r = paramR C a (T r) := by
      unfold paramR
      have : r / T r = 1 + C * paramF a (T r) := by linarith
      rw [← this]
      field_simp [hTr.ne']
    have hW_eq : W r = paramW C a (T r) := by
      have hq := hquad r hrR
      unfold paramW
      have h1 : 1 + C * paramF a (T r) = r / T r := by linarith
      rw [h1]
      field_simp [hr0.ne', hTr.ne'] at hq ⊢
      linarith
    exact ⟨hTr, hTra, hr_eq, hW_eq⟩
  have hW_sub : Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) := by
    refine ((tendsto_paramW_sub_sq C a).comp hT_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop R₃] with r hr
    obtain ⟨_, _, hreq, hWeq⟩ := hparam_eq r hr
    simp only [Function.comp_apply, ← hreq, ← hWeq]
  have hW_next : Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) := by
    refine ((tendsto_paramR_mul_paramW_sub C a).comp hT_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop R₃] with r hr
    obtain ⟨_, _, hreq, hWeq⟩ := hparam_eq r hr
    simp only [Function.comp_apply, ← hreq, ← hWeq]
  refine ⟨a, ?_, hT_tendsto, hW_sub, hW_next, R₃, hR₃_ge, hparam_eq⟩
  intro r hr
  exact ⟨hW_pos r hr, hfirst_int r hr⟩

/-- Part 2: Complete classification of all exterior solutions. -/
lemma classify_all (C R : ℝ) (W : ℝ → ℝ) (hW : IsExteriorSolution C R W) :
    ∃! a : ℝ,
      (∀ r > R, 0 < W r ∧
        W r * deriv W r / (2 * r) - ((deriv W r + C / W r) / 2) ^ 2 = a) ∧
      Tendsto (fun r => W r - r ^ 2) atTop (𝓝 a) ∧
      Tendsto (fun r => r * (W r - r ^ 2 - a)) atTop (𝓝 (2 * C / 3)) ∧
      ∃ R₁ ≥ R, ∀ r > R₁,
        let t := (deriv W r + C / W r) / 2
        0 < t ∧ 0 < t ^ 2 + a ∧ r = paramR C a t ∧ W r = paramW C a t := by
  obtain ⟨a, hfi, _, hsub, hnext, R₁, hR₁, hpar⟩ := classify_core C R W hW
  refine ⟨a, ⟨hfi, hsub, hnext, R₁, hR₁, hpar⟩, ?_⟩
  intro a' ha'
  exact tendsto_nhds_unique ha'.2.1 hsub

/-- Backwards Gronwall uniqueness on a compact subinterval `[r₀, B] ⊆ (R, ∞)`. -/
lemma gronwall_backwards_ode (C R r₀ B : ℝ) (W₁ W₂ : ℝ → ℝ)
    (h₁ : IsExteriorSolution C R W₁) (h₂ : IsExteriorSolution C R W₂)
    (hpos₁ : ∀ r > R, 0 < W₁ r) (hpos₂ : ∀ r > R, 0 < W₂ r)
    (hr₀ : R < r₀) (hr₀B : r₀ < B)
    (hB_eq : W₁ B = W₂ B) (hB_deriv : deriv W₁ B = deriv W₂ B) :
    W₁ r₀ = W₂ r₀ := by
  have hsub : Set.Icc r₀ B ⊆ Set.Ioi R := fun x hx => lt_of_lt_of_le hr₀ hx.1
  have hne_Icc : (Set.Icc r₀ B).Nonempty := ⟨r₀, Set.left_mem_Icc.mpr hr₀B.le⟩
  have hcW₁ : ContinuousOn W₁ (Set.Icc r₀ B) :=
    fun x hx => (h₁.2.1 x (hsub hx)).2.1.continuousAt.continuousWithinAt
  have hcW₂ : ContinuousOn W₂ (Set.Icc r₀ B) :=
    fun x hx => (h₂.2.1 x (hsub hx)).2.1.continuousAt.continuousWithinAt
  have hcdW₂ : ContinuousOn (deriv W₂) (Set.Icc r₀ B) :=
    fun x hx => (h₂.2.1 x (hsub hx)).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨x₁, hx₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcW₁
  obtain ⟨x₂, hx₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne_Icc hcW₂
  obtain ⟨y₁, hy₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcW₁.abs
  obtain ⟨y₂, hy₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcW₂.abs
  obtain ⟨y₃, hy₃, hmax₃⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcdW₂.abs
  set m := min (W₁ x₁) (W₂ x₂)
  have hm : 0 < m := lt_min (hpos₁ x₁ (hsub hx₁)) (hpos₂ x₂ (hsub hx₂))
  set M := max (max |W₁ y₁| |W₂ y₂|) |deriv W₂ y₃|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt h₁.1 hr₀
  set K := 1 + 1 / r₀ + |C| / m ^ 2 + |C| * M * (2 * M / m ^ 4)
  have hK : 1 ≤ K := by
    have : 0 ≤ 1 / r₀ + |C| / m ^ 2 + |C| * M * (2 * M / m ^ 4) := by positivity
    linarith
  set L := 3 * K + 1
  let u : ℝ → ℝ := fun x => W₁ x - W₂ x
  let v : ℝ → ℝ := fun x => deriv W₁ x - deriv W₂ x
  let E : ℝ → ℝ := fun x => u x ^ 2 + v x ^ 2
  have hE_deriv : ∀ x ∈ Set.Icc r₀ B,
      HasDerivAt E (2 * u x * v x + 2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)) x := by
    intro x hx
    have hxR := hsub hx
    have hu : HasDerivAt u (v x) x := (h₁.2.1 x hxR).2.1.hasDerivAt.sub (h₂.2.1 x hxR).2.1.hasDerivAt
    have hv : HasDerivAt v (deriv (deriv W₁) x - deriv (deriv W₂) x) x :=
      (h₁.2.1 x hxR).2.2.1.hasDerivAt.sub (h₂.2.1 x hxR).2.2.1.hasDerivAt
    have h1 : HasDerivAt (fun s => u s ^ 2) (2 * u x * v x) x :=
      (hu.pow 2).congr_deriv (by simp [pow_one])
    have h2 : HasDerivAt (fun s => v s ^ 2)
        (2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)) x :=
      (hv.pow 2).congr_deriv (by simp [pow_one])
    exact h1.add h2
  have hE_bound : ∀ x ∈ Set.Icc r₀ B,
      |2 * u x * v x + 2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)| ≤ L * E x := by
    intro x hx
    have hxR := hsub hx
    have hx_pos : 0 < x := lt_of_lt_of_le hr₀_pos hx.1
    have hW₁_ge : m ≤ W₁ x := (min_le_left _ _).trans (hmin₁ hx)
    have hW₂_ge : m ≤ W₂ x := (min_le_right _ _).trans (hmin₂ hx)
    have hW₁_pos : 0 < W₁ x := lt_of_lt_of_le hm hW₁_ge
    have hW₂_pos : 0 < W₂ x := lt_of_lt_of_le hm hW₂_ge
    have hW₁_le : |W₁ x| ≤ M := (hmax₁ hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hW₂_le : |W₂ x| ≤ M := (hmax₂ hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hdW₂_le : |deriv W₂ x| ≤ M := (hmax₃ hx).trans (le_max_right _ _)
    have hode1 : deriv (deriv W₁) x = (1 / x + C / W₁ x ^ 2) * deriv W₁ x := by
      have := (h₁.2.1 x hxR).2.2.2; field_simp [hx_pos.ne', hW₁_pos.ne'] at this ⊢; linarith
    have hode2 : deriv (deriv W₂) x = (1 / x + C / W₂ x ^ 2) * deriv W₂ x := by
      have := (h₂.2.1 x hxR).2.2.2; field_simp [hx_pos.ne', hW₂_pos.ne'] at this ⊢; linarith
    have hdv_eq : deriv (deriv W₁) x - deriv (deriv W₂) x =
        (1 / x + C / W₁ x ^ 2) * v x +
        C * deriv W₂ x * (-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2)) := by
      rw [hode1, hode2]
      simp only [u, v]
      field_simp [hx_pos.ne', hW₁_pos.ne', hW₂_pos.ne']
      ring
    have hA : |1 / x + C / W₁ x ^ 2| ≤ 1 / r₀ + |C| / m ^ 2 := by
      calc |1 / x + C / W₁ x ^ 2|
          ≤ |1 / x| + |C / W₁ x ^ 2| := abs_add_le _ _
        _ = 1 / x + |C| / W₁ x ^ 2 := by
              rw [abs_of_pos (by positivity), abs_div, abs_of_pos (sq_pos_of_pos hW₁_pos)]
        _ ≤ 1 / r₀ + |C| / m ^ 2 := add_le_add
              (one_div_le_one_div_of_le hr₀_pos hx.1)
              (div_le_div_of_nonneg_left (abs_nonneg C) (sq_pos_of_pos hm)
                (pow_le_pow_left₀ hm.le hW₁_ge 2))
    have hB_term : |C * deriv W₂ x * (-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2))| ≤
        (|C| * M * (2 * M / m ^ 4)) * |u x| := by
      have hsum : |W₁ x + W₂ x| ≤ 2 * M := by
        calc |W₁ x + W₂ x| ≤ |W₁ x| + |W₂ x| := abs_add_le _ _
          _ ≤ M + M := add_le_add hW₁_le hW₂_le
          _ = 2 * M := by ring
      have hden : m ^ 4 ≤ W₁ x ^ 2 * W₂ x ^ 2 := by
        have h1 : m ^ 2 ≤ W₁ x ^ 2 := pow_le_pow_left₀ hm.le hW₁_ge 2
        have h2 : m ^ 2 ≤ W₂ x ^ 2 := pow_le_pow_left₀ hm.le hW₂_ge 2
        have h3 : m ^ 2 * m ^ 2 ≤ W₁ x ^ 2 * W₂ x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have hfrac : |-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2)| ≤ (2 * M / m ^ 4) * |u x| := by
        rw [abs_div, abs_mul, abs_neg,
          abs_of_pos (mul_pos (sq_pos_of_pos hW₁_pos) (sq_pos_of_pos hW₂_pos))]
        calc |W₁ x + W₂ x| * |u x| / (W₁ x ^ 2 * W₂ x ^ 2)
            ≤ (2 * M) * |u x| / m ^ 4 := div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)) (by positivity) hden
          _ = (2 * M / m ^ 4) * |u x| := by ring
      rw [abs_mul, abs_mul]
      calc |C| * |deriv W₂ x| * |-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2)|
          ≤ |C| * M * ((2 * M / m ^ 4) * |u x|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdW₂_le (abs_nonneg C)) hfrac
              (abs_nonneg _) (by positivity)
        _ = (|C| * M * (2 * M / m ^ 4)) * |u x| := by ring
    have hdv_abs : |deriv (deriv W₁) x - deriv (deriv W₂) x| ≤ K * (|u x| + |v x|) := by
      rw [hdv_eq]
      have h1 : |1 / x + C / W₁ x ^ 2| ≤ K := by
        have : 0 ≤ 1 + |C| * M * (2 * M / m ^ 4) := by positivity
        linarith [hA]
      have h2 : |C| * M * (2 * M / m ^ 4) ≤ K := by
        have : 0 ≤ 1 + 1 / r₀ + |C| / m ^ 2 := by positivity
        linarith
      calc |(1 / x + C / W₁ x ^ 2) * v x +
            C * deriv W₂ x * (-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2))|
          ≤ |(1 / x + C / W₁ x ^ 2) * v x| +
            |C * deriv W₂ x * (-(W₁ x + W₂ x) * u x / (W₁ x ^ 2 * W₂ x ^ 2))| := abs_add_le _ _
        _ ≤ K * |v x| + K * |u x| := by
            rw [abs_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (hB_term.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
        _ = K * (|u x| + |v x|) := by ring
    have h2uv : 2 * |u x| * |v x| ≤ u x ^ 2 + v x ^ 2 := by
      nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
    calc |2 * u x * v x + 2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)|
        ≤ |2 * u x * v x| + |2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)| := abs_add_le _ _
      _ = 2 * |u x| * |v x| + 2 * |v x| * |deriv (deriv W₁) x - deriv (deriv W₂) x| := by
          simp only [abs_mul, Nat.abs_ofNat]
      _ ≤ (u x ^ 2 + v x ^ 2) + 2 * |v x| * (K * (|u x| + |v x|)) := by
          exact add_le_add h2uv (mul_le_mul_of_nonneg_left hdv_abs (by positivity))
      _ = (u x ^ 2 + v x ^ 2) + K * (2 * |u x| * |v x| + 2 * |v x| ^ 2) := by ring
      _ ≤ (u x ^ 2 + v x ^ 2) + K * ((u x ^ 2 + v x ^ 2) + 2 * (u x ^ 2 + v x ^ 2)) := by
          have hK0 : 0 ≤ K := by linarith
          have hv2 : |v x| ^ 2 ≤ u x ^ 2 + v x ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (u x)]
          have hinner : 2 * |u x| * |v x| + 2 * |v x| ^ 2 ≤
              (u x ^ 2 + v x ^ 2) + 2 * (u x ^ 2 + v x ^ 2) := by linarith
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinner hK0)
      _ = L * E x := by simp only [L, E]; ring
  let h : ℝ → ℝ := fun x => Real.exp (L * x) * E x
  have hh_deriv : ∀ x ∈ Set.Icc r₀ B,
      HasDerivAt h (Real.exp (L * x) *
        (L * E x + (2 * u x * v x + 2 * v x * (deriv (deriv W₁) x - deriv (deriv W₂) x)))) x := by
    intro x hx
    have hLx : HasDerivAt (fun s : ℝ => L * s) L x :=
      ((hasDerivAt_id' x).const_mul L).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (L * s)) (Real.exp (L * x) * L) x :=
      (Real.hasDerivAt_exp (L * x)).comp x hLx
    exact (hexp.mul (hE_deriv x hx)).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Set.Icc r₀ B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r₀ B)
      (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxI := interior_subset hx
    rw [(hh_deriv x hxI).deriv]
    have hbd := (abs_le.mp (hE_bound x hxI)).1
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hh_le : h r₀ ≤ h B :=
    hh_mono (Set.left_mem_Icc.mpr hr₀B.le) (Set.right_mem_Icc.mpr hr₀B.le) hr₀B.le
  have hEB : E B = 0 := by simp [E, u, v, hB_eq, hB_deriv]
  have hhB : h B = 0 := by simp [h, hEB]
  have hEr₀ : E r₀ ≤ 0 := by
    have hmul : Real.exp (L * r₀) * E r₀ ≤ 0 := by simpa [h, hhB] using hh_le
    exact nonpos_of_mul_nonpos_right hmul (Real.exp_pos _)
  have hu0 : u r₀ = 0 := by
    have hsum : u r₀ ^ 2 + v r₀ ^ 2 ≤ 0 := hEr₀
    nlinarith [sq_nonneg (u r₀), sq_nonneg (v r₀)]
  exact sub_eq_zero.mp hu0

/-- Part 3: Global uniqueness on any common exterior interval `(R, ∞)` via backwards Gronwall. -/
lemma unique_exterior (C R a : ℝ) (W₁ W₂ : ℝ → ℝ)
    (h₁ : IsExteriorSolution C R W₁) (h₂ : IsExteriorSolution C R W₂)
    (ha₁ : Tendsto (fun r => W₁ r - r ^ 2) atTop (𝓝 a))
    (ha₂ : Tendsto (fun r => W₂ r - r ^ 2) atTop (𝓝 a)) :
    ∀ r > R, W₁ r = W₂ r := by
  obtain ⟨a₁, hpos₁, hT₁_inf, hsub₁, _, R₁, hR₁, hpar₁⟩ := classify_core C R W₁ h₁
  obtain ⟨a₂, hpos₂, hT₂_inf, hsub₂, _, R₂, hR₂, hpar₂⟩ := classify_core C R W₂ h₂
  have ha1 : a₁ = a := tendsto_nhds_unique hsub₁ ha₁
  have ha2 : a₂ = a := tendsto_nhds_unique hsub₂ ha₂
  rw [ha1] at hpos₁ hpar₁
  rw [ha2] at hpos₂ hpar₂
  obtain ⟨T₀, _, _, hmono⟩ := exists_param_branch C a
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1
    ((hT₁_inf.eventually (eventually_ge_atTop T₀)).and
      (hT₂_inf.eventually (eventually_ge_atTop T₀)))
  let R₄ := max (max R₁ R₂) R₃
  have htail : ∀ r > R₄, W₁ r = W₂ r := by
    intro r hr
    have hr1 : R₁ < r := lt_of_le_of_lt ((le_max_left R₁ R₂).trans (le_max_left _ R₃)) hr
    have hr2 : R₂ < r := lt_of_le_of_lt ((le_max_right R₁ R₂).trans (le_max_left _ R₃)) hr
    have hr3 : R₃ ≤ r := (le_max_right _ R₃).trans hr.le
    obtain ⟨_, _, hreq₁, hWeq₁⟩ := hpar₁ r hr1
    obtain ⟨_, _, hreq₂, hWeq₂⟩ := hpar₂ r hr2
    obtain ⟨hT₁_ge, hT₂_ge⟩ := hR₃ r hr3
    have hTeq : (deriv W₁ r + C / W₁ r) / 2 = (deriv W₂ r + C / W₂ r) / 2 :=
      hmono.injOn hT₁_ge hT₂_ge (hreq₁.symm.trans hreq₂)
    rw [hWeq₁, hWeq₂, hTeq]
  let B := R₄ + 1
  have hB_gt : R₄ < B := by linarith
  have hB_eq : W₁ B = W₂ B := htail B hB_gt
  have hB_deriv : deriv W₁ B = deriv W₂ B := by
    have hev : W₁ =ᶠ[𝓝 B] W₂ := by
      filter_upwards [lt_mem_nhds hB_gt] with y hy using htail y hy
    exact hev.deriv_eq
  intro r₀ hr₀
  by_cases hcase : R₄ < r₀
  · exact htail r₀ hcase
  · exact gronwall_backwards_ode C R r₀ B W₁ W₂ h₁ h₂
      (fun r hr => (hpos₁ r hr).1) (fun r hr => (hpos₂ r hr).1)
      hr₀ (by linarith) hB_eq hB_deriv

end
end OMA.P_mo_185665_c3

theorem OMA.solution : type_of% @OMA.S_mo_185665_c3.main := by
  intro C
  exact ⟨OMA.P_mo_185665_c3.exists_family C,
    OMA.P_mo_185665_c3.classify_all C,
    OMA.P_mo_185665_c3.unique_exterior C⟩
