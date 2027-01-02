import OMAStatements.S_mo_234984_c3

/-!
Global existence, uniqueness, Picard approximation, and complete classification
of differentiable solutions `f : ℝ → ℝ` to `f'(x) = f(f(x))`.

The local Picard contraction framework in Section C adapts the Picard iteration
method from `mo-234984-c2` to negative fixed points `a ∈ (-1/2, 0)` on `[2a, 0]`,
and extends each local solution globally to all of `ℝ` via three explicit
separable-ODE integral inverses.
-/

open Set Filter Topology MeasureTheory

namespace OMA.P_mo_234984_c3

open OMA.S_mo_234984_c3

/-! Section A: 1D calculus, gluing, and inverse-function helpers -/

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d x : ℝ}
    (hl : HasDerivWithinAt f d (Iic x) x) (hr : HasDerivWithinAt f d (Ici x) x) :
    HasDerivAt f d x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact hl.union hr

private lemma hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {d u v : ℝ} (huv : u < v)
    (h : HasDerivWithinAt f d (Icc u v) u) :
    HasDerivWithinAt f d (Ici u) u := by
  refine h.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds huv)] with t ht1 ht2
  exact ⟨ht1, ht2.le⟩

private lemma hasDerivWithinAt_Iic_of_Icc {f : ℝ → ℝ} {d u v : ℝ} (huv : u < v)
    (h : HasDerivWithinAt f d (Icc u v) v) :
    HasDerivWithinAt f d (Iic v) v := by
  refine h.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds huv)] with t ht1 ht2
  exact ⟨ht2.le, ht1⟩

private lemma hasDerivAt_of_Icc {f : ℝ → ℝ} {d u v x : ℝ} (hx : x ∈ Ioo u v)
    (h : HasDerivWithinAt f d (Icc u v) x) :
    HasDerivAt f d x :=
  h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma hasDerivWithinAt_integral_of_continuousOn
    {φ : ℝ → ℝ} {s : Set ℝ} {y₀ y c : ℝ}
    (hs : s.OrdConnected) (hφ : ContinuousOn φ s) (hy₀ : y₀ ∈ s) (hy : y ∈ s) :
    HasDerivWithinAt (fun u => c + ∫ t in y₀..u, φ t) (φ y) s y := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hc := Metric.continuousWithinAt_iff.mp (hφ y hy) (ε / 2) (half_pos hε)
  rcases hc with ⟨δ, hδ, hδ_prop⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(s \ {y}) ∩ Metric.ball y δ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds y hδ), ?_⟩
  intro u ⟨⟨hu_s, hu_ne⟩, hu_ball⟩
  have hsub : uIcc y u ⊆ s := hs.uIcc_subset hy hu_s
  have hint_y₀_y : IntervalIntegrable φ volume y₀ y :=
    (hφ.mono (hs.uIcc_subset hy₀ hy)).intervalIntegrable
  have hint_y₀_u : IntervalIntegrable φ volume y₀ u :=
    (hφ.mono (hs.uIcc_subset hy₀ hu_s)).intervalIntegrable
  have hint_y_u : IntervalIntegrable φ volume y u :=
    (hφ.mono hsub).intervalIntegrable
  have hdiff : (c + ∫ t in y₀..u, φ t) - (c + ∫ t in y₀..y, φ t) = ∫ t in y..u, φ t := by
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hint_y₀_u hint_y₀_y]
  have hsub_const : (∫ t in y..u, φ t) - (u - y) * φ y = ∫ t in y..u, (φ t - φ y) := by
    rw [intervalIntegral.integral_sub hint_y_u intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hbound : |∫ t in y..u, (φ t - φ y)| ≤ (ε / 2) * |u - y| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht_icc : t ∈ uIcc y u := uIoc_subset_uIcc ht
    have ht_s : t ∈ s := hsub ht_icc
    have ht_dist : dist t y < δ := by
      have h1 : |t - y| ≤ |u - y| := by
        rcases le_total y u with hle | hle
        · rw [uIcc_of_le hle] at ht_icc
          rw [abs_of_nonneg (sub_nonneg.mpr ht_icc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [ht_icc.2]
        · rw [uIcc_of_ge hle] at ht_icc
          rw [abs_of_nonpos (sub_nonpos.mpr ht_icc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht_icc.1]
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h1 (by simpa [Real.dist_eq] using hu_ball)
    have hlt := hδ_prop ht_s ht_dist
    rw [Real.dist_eq] at hlt
    simpa [Real.norm_eq_abs] using hlt.le
  have hne : u - y ≠ 0 := sub_ne_zero.mpr hu_ne
  have hslope : slope (fun u => c + ∫ t in y₀..u, φ t) y u - φ y =
      (∫ t in y..u, (φ t - φ y)) / (u - y) := by
    rw [slope_def_field, hdiff, ← hsub_const, sub_div, mul_div_cancel_left₀ _ hne]
  rw [Real.dist_eq, hslope, abs_div]
  have hpos : 0 < |u - y| := abs_pos.mpr hne
  have hle : |∫ t in y..u, (φ t - φ y)| / |u - y| ≤ ε / 2 := by
    rw [div_le_iff₀ hpos]
    exact hbound
  linarith

private lemma strictAntiOn_integral_neg
    {φ : ℝ → ℝ} {s : Set ℝ} {y₀ c : ℝ}
    (hs : s.OrdConnected) (hφ : ContinuousOn φ s) (hy₀ : y₀ ∈ s)
    (hneg : ∀ t ∈ s, φ t < 0) :
    StrictAntiOn (fun u => c + ∫ t in y₀..u, φ t) s := by
  intro u hu v hv huv
  have hint_y₀_u : IntervalIntegrable φ volume y₀ u :=
    (hφ.mono (hs.uIcc_subset hy₀ hu)).intervalIntegrable
  have hint_y₀_v : IntervalIntegrable φ volume y₀ v :=
    (hφ.mono (hs.uIcc_subset hy₀ hv)).intervalIntegrable
  have hdiff : (c + ∫ t in y₀..v, φ t) - (c + ∫ t in y₀..u, φ t) = ∫ t in u..v, φ t := by
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hint_y₀_v hint_y₀_u]
  have hpos : 0 < ∫ t in u..v, (-φ t) := by
    apply intervalIntegral.integral_pos huv
    · exact (hφ.mono (hs.out hu hv)).neg
    · intro t ht
      exact neg_nonneg.mpr (hneg t (hs.out hu hv (Ioc_subset_Icc_self ht))).le
    · exact ⟨u, left_mem_Icc.mpr huv.le, neg_pos.mpr (hneg u hu)⟩
  rw [intervalIntegral.integral_neg] at hpos
  linarith

private lemma continuousOn_inv_of_strictAntiOn
    {s t : Set ℝ} {H g : ℝ → ℝ}
    (hs : s.OrdConnected) (hH : StrictAntiOn H s)
    (hg_maps : MapsTo g t s) (hg_inv : ∀ u ∈ t, H (g u) = u) :
    ContinuousOn g t := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set y := g u with hy_def
  have hy_s : y ∈ s := hg_maps hu
  have hupper : ∃ δ₁ > 0, ∀ v ∈ t, u - δ₁ < v → g v < y + ε := by
    by_cases h : ∃ y₂ ∈ s, y < y₂
    · rcases h with ⟨y₂, hy₂_s, hy_lt⟩
      set y₂' := min y₂ (y + ε / 2)
      have hy₂'_s : y₂' ∈ s := hs.out hy_s hy₂_s ⟨le_min hy_lt.le (by linarith), min_le_left _ _⟩
      have hy_lt' : y < y₂' := lt_min hy_lt (by linarith)
      have hH_lt : H y₂' < u := by
        rw [← hg_inv u hu]
        exact hH hy_s hy₂'_s hy_lt'
      refine ⟨u - H y₂', by linarith, ?_⟩
      intro v hv hv_gt
      have hgv_lt : g v < y₂' := by
        by_contra hge
        push Not at hge
        have hle : H (g v) ≤ H y₂' := hH.antitoneOn hy₂'_s (hg_maps hv) hge
        rw [hg_inv v hv] at hle
        linarith
      exact lt_of_lt_of_le hgv_lt (min_le_right _ _) |>.trans (by linarith)
    · push Not at h
      refine ⟨1, one_pos, ?_⟩
      intro v hv _
      have hle : g v ≤ y := h (g v) (hg_maps hv)
      linarith
  have hlower : ∃ δ₂ > 0, ∀ v ∈ t, v < u + δ₂ → y - ε < g v := by
    by_cases h : ∃ y₁ ∈ s, y₁ < y
    · rcases h with ⟨y₁, hy₁_s, hy_gt⟩
      set y₁' := max y₁ (y - ε / 2)
      have hy₁'_s : y₁' ∈ s := hs.out hy₁_s hy_s ⟨le_max_left _ _, max_le hy_gt.le (by linarith)⟩
      have hy_gt' : y₁' < y := max_lt hy_gt (by linarith)
      have hH_gt : u < H y₁' := by
        rw [← hg_inv u hu]
        exact hH hy₁'_s hy_s hy_gt'
      refine ⟨H y₁' - u, by linarith, ?_⟩
      intro v hv hv_lt
      have hgv_gt : y₁' < g v := by
        by_contra hle
        push Not at hle
        have hge : H y₁' ≤ H (g v) := hH.antitoneOn (hg_maps hv) hy₁'_s hle
        rw [hg_inv v hv] at hge
        linarith
      have h1 : y - ε / 2 ≤ y₁' := le_max_right _ _
      linarith
    · push Not at h
      refine ⟨1, one_pos, ?_⟩
      intro v hv _
      have hge : y ≤ g v := h (g v) (hg_maps hv)
      linarith
  rcases hupper with ⟨δ₁, hδ₁, hup⟩
  rcases hlower with ⟨δ₂, hδ₂, hlo⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro v hv hdist
  rw [Real.dist_eq, abs_lt] at hdist
  have h1 : u - δ₁ < v := by linarith [min_le_left δ₁ δ₂]
  have h2 : v < u + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlo v hv h2], by linarith [hup v hv h1]⟩

private lemma hasDerivWithinAt_inv_of_left_inv
    {s t : Set ℝ} {H g : ℝ → ℝ} {x y d : ℝ}
    (hH : HasDerivWithinAt H d s y) (hd : d ≠ 0)
    (hg_cont : ContinuousWithinAt g t x)
    (hg_maps : MapsTo g t s)
    (hg_inv : ∀ u ∈ t, H (g u) = u)
    (hx : x ∈ t) (hy : g x = y) :
    HasDerivWithinAt g d⁻¹ t x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_H : Tendsto (slope H y) (𝓝[s \ {y}] y) (𝓝 d) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hH
  have hg_tend : Tendsto g (𝓝[t \ {x}] x) (𝓝[s \ {y}] y) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto g (𝓝[t] x) (𝓝 y) := by
        simpa [hy] using hg_cont.tendsto
      exact h1.mono_left (nhdsWithin_mono x sdiff_subset)
    · filter_upwards [self_mem_nhdsWithin] with u ⟨hu_t, hu_ne⟩
      refine ⟨hg_maps hu_t, ?_⟩
      intro heq
      have h1 : u = x := by
        calc u = H (g u) := (hg_inv u hu_t).symm
          _ = H y := by rw [heq]
          _ = H (g x) := by rw [hy]
          _ = x := hg_inv x hx
      exact hu_ne h1
  have hcomp : Tendsto (fun u => (slope H y (g u))⁻¹) (𝓝[t \ {x}] x) (𝓝 d⁻¹) :=
    (hslope_H.comp hg_tend).inv₀ hd
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu_t, hu_ne⟩
  have hgu_ne : g u ≠ y := by
    intro heq
    have h1 : u = x := by
      calc u = H (g u) := (hg_inv u hu_t).symm
        _ = H (g x) := by rw [heq, hy]
        _ = x := hg_inv x hx
    exact hu_ne h1
  rw [slope_def_field, slope_def_field, hg_inv u hu_t, ← hy, hg_inv x hx, inv_div]

/-! Section B: Classification of all global differentiable solutions on ℝ -/

private lemma hasDerivAt_second {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x) (x : ℝ) :
    HasDerivAt (deriv f) (f (f (f x)) * f (f x)) x := by
  have heq : deriv f = fun t => f (f t) := funext fun t => (hf t).deriv
  rw [heq]
  exact (hf (f x)).comp x (hf x)

private lemma eq_zero_of_zero_at_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x) (h0 : f 0 = 0) :
    ∀ x : ℝ, f x = 0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hcont_ff : Continuous (fun x => f (f x)) := hcont.comp hcont
  have hff0 : f (f 0) = 0 := by simp [h0]
  have hnhds := Metric.continuousAt_iff.mp (hcont_ff.continuousAt (x := 0)) (1 / 2 : ℝ) (by norm_num)
  rcases hnhds with ⟨δ₀, hδ₀, hδ₀_prop⟩
  set δ := min (δ₀ / 2) (1 / 4 : ℝ)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
  have hderiv_le : ∀ x ∈ Icc (-δ) δ, |f (f x)| ≤ 1 / 2 := by
    intro x hx
    have hdist : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := hδ₀_prop hdist
    rw [Real.dist_eq, hff0, sub_zero] at h1
    exact h1.le
  have hmaps : ∀ x ∈ Icc (-δ) δ, f x ∈ Icc (-δ) δ := by
    intro x hx
    have habs : |f x| ≤ (1 / 2 : ℝ) * |x| := by
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
          (hcont.continuousOn) (fun t _ => hf t)
        have hc_mem : c ∈ Icc (-δ) δ := ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩
        have hfx : f x = -(f (f c) * (0 - x)) := by
          have hne : (0 - x) ≠ 0 := by linarith
          have h1 : f 0 - f x = f (f c) * (0 - x) := ((eq_div_iff hne).mp hslope).symm
          linarith [h0]
        rw [hfx, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 0 - x),
          abs_of_neg hlt]
        nlinarith [hderiv_le c hc_mem]
      · simp [h0]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hgt
          (hcont.continuousOn) (fun t _ => hf t)
        have hc_mem : c ∈ Icc (-δ) δ := ⟨by linarith [hc.1], by linarith [hx.2, hc.2]⟩
        have hfx : f x = f (f c) * x := by
          have hne : x - 0 ≠ 0 := by linarith
          have h1 : f x - f 0 = f (f c) * (x - 0) := ((eq_div_iff hne).mp hslope).symm
          linarith [h0]
        rw [hfx, abs_mul, abs_of_pos hgt]
        nlinarith [hderiv_le c hc_mem]
    have hx_le : |x| ≤ δ := abs_le.mpr hx
    have hfx_le : |f x| ≤ δ := by nlinarith
    exact abs_le.mp hfx_le
  have hzero_loc : ∀ x ∈ Icc (-δ) δ, f x = 0 := by
    have hne : (Icc (-δ) δ).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.abs.continuousOn
    set M := |f x₀|
    have hM_nonneg : 0 ≤ M := abs_nonneg _
    have hle_M : ∀ t ∈ Icc (-δ) δ, |f t| ≤ M := fun t ht => hmax ht
    have hM_le : M ≤ M * δ := by
      rcases lt_trichotomy x₀ 0 with hlt | hx₀_eq | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
          (hcont.continuousOn) (fun t _ => hf t)
        have hc_mem : c ∈ Icc (-δ) δ := ⟨by linarith [hx₀.1, hc.1], by linarith [hc.2]⟩
        have hfx : f x₀ = -(f (f c) * (0 - x₀)) := by
          have hne' : (0 - x₀) ≠ 0 := by linarith
          have h1 : f 0 - f x₀ = f (f c) * (0 - x₀) := ((eq_div_iff hne').mp hslope).symm
          linarith [h0]
        have hfc : |f (f c)| ≤ M := hle_M (f c) (hmaps c hc_mem)
        have hx₀_abs : 0 - x₀ ≤ δ := by linarith [hx₀.1]
        have : M = |f (f c)| * (0 - x₀) := by
          show |f x₀| = _
          rw [hfx, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 0 - x₀)]
        nlinarith [abs_nonneg (f (f c))]
      · simp [M, hx₀_eq, h0]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hgt
          (hcont.continuousOn) (fun t _ => hf t)
        have hc_mem : c ∈ Icc (-δ) δ := ⟨by linarith [hc.1], by linarith [hx₀.2, hc.2]⟩
        have hfx : f x₀ = f (f c) * x₀ := by
          have hne' : x₀ - 0 ≠ 0 := by linarith
          have h1 : f x₀ - f 0 = f (f c) * (x₀ - 0) := ((eq_div_iff hne').mp hslope).symm
          linarith [h0]
        have hfc : |f (f c)| ≤ M := hle_M (f c) (hmaps c hc_mem)
        have hx₀_abs : x₀ ≤ δ := hx₀.2
        have : M = |f (f c)| * x₀ := by
          show |f x₀| = _
          rw [hfx, abs_mul, abs_of_pos hgt]
        nlinarith [abs_nonneg (f (f c))]
    have hM0 : M = 0 := by nlinarith
    intro x hx
    have : |f x| ≤ 0 := hM0 ▸ hle_M x hx
    exact abs_nonpos_iff.mp this
  have hzero_nonneg : ∀ x ≥ 0, f x = 0 := by
    by_contra h
    push Not at h
    set S := {x : ℝ | 0 ≤ x ∧ f x ≠ 0}
    have hS_ne : S.Nonempty := h
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
    set d := sInf S
    have hd_ge : δ ≤ d := by
      apply le_csInf hS_ne
      intro x hx
      by_contra hlt
      push Not at hlt
      exact hx.2 (hzero_loc x ⟨by linarith [hx.1], hlt.le⟩)
    have hd_zero : f d = 0 := by
      by_contra hne
      have hopen : IsOpen {x : ℝ | f x ≠ 0} := isOpen_ne.preimage hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen d hne
      set y := max 0 (d - ε / 2)
      have hy_lt : y < d := max_lt (by linarith) (by linarith)
      have hy_dist : dist y d < ε := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        have : d - ε / 2 ≤ y := le_max_right _ _
        linarith
      have hy_S : y ∈ S := ⟨le_max_left _ _, hball hy_dist⟩
      exact not_lt_of_ge (csInf_le hS_bdd hy_S) hy_lt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := d)) δ hδ_pos
    have hconst : ∀ x ∈ Icc d (d + ε / 2), f x = 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact hd_zero
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
          hcont.continuousOn (fun t _ => hf t)
        have hc_dist : dist c d < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
          linarith [hc.2, hx.2]
        have hfc_mem : f c ∈ Icc (-δ) δ := by
          have h1 := hball hc_dist
          rw [Real.dist_eq, hd_zero, sub_zero] at h1
          exact abs_le.mp h1.le
        have hffc : f (f c) = 0 := hzero_loc (f c) hfc_mem
        rw [hffc] at hslope
        have hne' : x - d ≠ 0 := by linarith
        have h1 : f x - f d = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne'
        linarith [hd_zero]
    have hd_ge' : d + ε / 2 ≤ d := by
      apply le_csInf hS_ne
      intro x hx
      by_contra hlt
      push Not at hlt
      rcases lt_or_ge x d with hx_lt | hx_ge
      · exact not_lt_of_ge (csInf_le hS_bdd hx) hx_lt
      · exact hx.2 (hconst x ⟨hx_ge, hlt.le⟩)
    linarith
  have hzero_nonpos : ∀ x ≤ 0, f x = 0 := by
    by_contra h
    push Not at h
    set S := {x : ℝ | x ≤ 0 ∧ f x ≠ 0}
    have hS_ne : S.Nonempty := h
    have hS_bdd : BddAbove S := ⟨0, fun x hx => hx.1⟩
    set c := sSup S
    have hc_le : c ≤ -δ := by
      apply csSup_le hS_ne
      intro x hx
      by_contra hgt
      push Not at hgt
      exact hx.2 (hzero_loc x ⟨hgt.le, by linarith [hx.1]⟩)
    have hc_zero : f c = 0 := by
      by_contra hne
      have hopen : IsOpen {x : ℝ | f x ≠ 0} := isOpen_ne.preimage hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen c hne
      set y := min 0 (c + ε / 2)
      have hy_gt : c < y := lt_min (by linarith) (by linarith)
      have hy_dist : dist y c < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
        have : y ≤ c + ε / 2 := min_le_right _ _
        linarith
      have hy_S : y ∈ S := ⟨min_le_left _ _, hball hy_dist⟩
      exact not_lt_of_ge (le_csSup hS_bdd hy_S) hy_gt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := c)) δ hδ_pos
    have hconst : ∀ x ∈ Icc (c - ε / 2) c, f x = 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hc_zero
      · obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => f (f u)) hlt
          hcont.continuousOn (fun u _ => hf u)
        have ht_dist : dist t c < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith [ht.1, hx.1]
        have hft_mem : f t ∈ Icc (-δ) δ := by
          have h1 := hball ht_dist
          rw [Real.dist_eq, hc_zero, sub_zero] at h1
          exact abs_le.mp h1.le
        have hfft : f (f t) = 0 := hzero_loc (f t) hft_mem
        rw [hfft] at hslope
        have hne' : c - x ≠ 0 := by linarith
        have h1 : f c - f x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne'
        linarith [hc_zero]
    have hc_le' : c ≤ c - ε / 2 := by
      apply csSup_le hS_ne
      intro x hx
      by_contra hgt
      push Not at hgt
      rcases lt_or_ge c x with hx_gt | hx_le
      · exact not_lt_of_ge (le_csSup hS_bdd hx) hx_gt
      · exact hx.2 (hconst x ⟨hgt.le, hx_le⟩)
    linarith
  intro x
  rcases le_total 0 x with h | h
  · exact hzero_nonneg x h
  · exact hzero_nonpos x h

private lemma not_pos_at_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x) :
    ¬ (0 < f 0) := by
  intro h0
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hpos_nonneg : ∀ x ≥ 0, 0 < f x := by
    by_contra h
    push Not at h
    set S := {x : ℝ | 0 ≤ x ∧ f x ≤ 0}
    have hS_ne : S.Nonempty := h
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
    set r := sInf S
    have hr_nonneg : 0 ≤ r := le_csInf hS_ne fun x hx => hx.1
    have hr_le : f r ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hopen : IsOpen {x : ℝ | 0 < f x} := isOpen_Ioi.preimage hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hgt
      have hr_ge : r + ε / 2 ≤ r := by
        apply le_csInf hS_ne
        intro x hx
        by_contra hlt
        push Not at hlt
        rcases lt_or_ge x r with hx_lt | hx_ge
        · exact not_lt_of_ge (csInf_le hS_bdd hx) hx_lt
        · have hdist : dist x r < ε := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_ge)]
            linarith
          have : 0 < f x := hball hdist
          linarith [hx.2]
      linarith
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_nonneg with heq | hlt
      · exfalso; rw [← heq] at hr_le; linarith
      · exact hlt
    have hlt_r_pos : ∀ x ∈ Ico 0 r, 0 < f x := by
      intro x hx
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hx.1, hle⟩) hx.2
    have hr_zero : f r = 0 := by
      apply le_antisymm hr_le
      have hlim : Tendsto f (𝓝[<] r) (𝓝 (f r)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hr_pos)] with t ht1 ht2
      exact (hlt_r_pos t ⟨ht2.le, ht1⟩).le
    have hderiv_r : HasDerivAt f (f 0) r := by
      simpa [hr_zero] using hf r
    have hslope : Tendsto (slope f r) (𝓝[<] r) (𝓝 (f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_r).mono_left
        (nhdsWithin_mono r fun t ht => ht.ne)
    have hneg_slope : ∀ᶠ t in 𝓝[<] r, slope f r t < 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hr_pos)] with t ht1 ht2
      rw [slope_def_field, hr_zero, sub_zero]
      exact div_neg_of_pos_of_neg (hlt_r_pos t ⟨ht2.le, ht1⟩) (sub_neg.mpr ht1)
    have hle0 : f 0 ≤ 0 := le_of_tendsto hslope (hneg_slope.mono fun _ h => h.le)
    linarith
  have hderiv_pos : ∀ x ≥ 0, 0 < f (f x) := fun x hx => hpos_nonneg (f x) (hpos_nonneg x hx).le
  have hderiv_mono : StrictMonoOn (deriv f) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_second hf x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_second hf x).deriv]
      exact mul_pos (hderiv_pos (f x) (hpos_nonneg x hx.le).le) (hderiv_pos x hx.le)
  have hf_ge_lin : ∀ x ≥ 0, f 0 + f (f 0) * x ≤ f x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
        hcont.continuousOn (fun t _ => hf t)
      have hc_gt : deriv f 0 < deriv f c := hderiv_mono self_mem_Ici hc.1.le hc.1
      rw [(hf 0).deriv, (hf c).deriv] at hc_gt
      have h1 : f x - f 0 = f (f c) * (x - 0) := ((eq_div_iff (by linarith : x - 0 ≠ 0)).mp hslope).symm
      nlinarith
  have hff0_pos : 0 < f (f 0) := hderiv_pos 0 le_rfl
  set M := max (0 : ℝ) ((2 - f 0) / (f (f 0)) ^ 2)
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hderiv_M : 2 ≤ f (f M) := by
    have h1 : f 0 + f (f 0) * M ≤ f M := hf_ge_lin M hM_nonneg
    have h2 : f 0 + f (f 0) * f M ≤ f (f M) := hf_ge_lin (f M) (hpos_nonneg M hM_nonneg).le
    have h3 : (2 - f 0) / (f (f 0)) ^ 2 ≤ M := le_max_right _ _
    have h4 : 2 - f 0 ≤ (f (f 0)) ^ 2 * M := by
      have hsq : 0 < (f (f 0)) ^ 2 := sq_pos_of_pos hff0_pos
      rwa [div_le_iff₀ hsq, mul_comm] at h3
    nlinarith
  set x := max M (2 * M - f M + 2)
  have hx_ge_M : M ≤ x := le_max_left _ _
  have hx_nonneg : 0 ≤ x := le_trans hM_nonneg hx_ge_M
  have hfx_ge : f M + 2 * (x - M) ≤ f x := by
    rcases eq_or_lt_of_le hx_ge_M with heq | hlt
    · simp [heq]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
        hcont.continuousOn (fun t _ => hf t)
      have hc_gt : deriv f M < deriv f c := hderiv_mono hM_nonneg (le_trans hM_nonneg hc.1.le) hc.1
      rw [(hf M).deriv, (hf c).deriv] at hc_gt
      have h1 : f x - f M = f (f c) * (x - M) := ((eq_div_iff (by linarith : x - M ≠ 0)).mp hslope).symm
      nlinarith
  have hfx_gt : x + 1 < f x := by
    have : 2 * M - f M + 2 ≤ x := le_max_right _ _
    linarith
  have hlt_x_fx : x < f x := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt_x_fx
    hcont.continuousOn (fun t _ => hf t)
  have hc_gt : deriv f x < deriv f c := hderiv_mono hx_nonneg (le_trans hx_nonneg hc.1.le) hc.1
  rw [(hf x).deriv, (hf c).deriv] at hc_gt
  have h1 : f (f x) - f x = f (f c) * (f x - x) := ((eq_div_iff (by linarith : f x - x ≠ 0)).mp hslope).symm
  have hfx_pos : 0 < f x := hpos_nonneg x hx_nonneg
  have hffx_pos : 0 < f (f x) := hderiv_pos x hx_nonneg
  nlinarith

private lemma classify_neg_at_zero {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x) (h0 : f 0 < 0) :
    StrictAnti f ∧ StrictConvexOn ℝ Set.univ f ∧
      ∃ z a : ℝ, z < -1 ∧ z < a ∧ a < 0 ∧ f z = 0 ∧ f a = a ∧
        (∀ x : ℝ, z < f x) ∧
        Filter.Tendsto f Filter.atTop (nhds z) ∧
        Filter.Tendsto f Filter.atBot Filter.atTop ∧
        (∀ x : ℝ, x = a + ∫ t in a..(f x), (f t)⁻¹) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  -- Step 1: f cannot be negative on all of (-∞, 0]
  have hex_nonneg_le0 : ∃ x ≤ 0, 0 ≤ f x := by
    by_contra hall
    push Not at hall
    have hderiv_neg : ∀ x ≤ 0, f (f x) < 0 := fun x hx => hall (f x) (hall x hx).le
    have hderiv_mono : StrictMonoOn (deriv f) (Iic 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic 0)
      · exact (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_second hf x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Iic] at hx
        rw [(hasDerivAt_second hf x).deriv]
        exact mul_pos_of_neg_of_neg (hderiv_neg (f x) (hall x hx.le).le) (hderiv_neg x hx.le)
    have hff0_neg : f (f 0) < 0 := hderiv_neg 0 le_rfl
    set x := -f 0 / f (f 0) - 1
    have hx_neg : x < 0 := by
      have hdiv : -f 0 / f (f 0) < 0 := div_neg_of_pos_of_neg (by linarith) hff0_neg
      linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hx_neg
      hcont.continuousOn (fun t _ => hf t)
    have hc_lt : deriv f c < deriv f 0 := hderiv_mono hc.2.le self_mem_Iic hc.2
    rw [(hf c).deriv, (hf 0).deriv] at hc_lt
    have h1 : f 0 - f x = f (f c) * (0 - x) := ((eq_div_iff (by linarith : 0 - x ≠ 0)).mp hslope).symm
    have h2 : f (f 0) * x = -f 0 - f (f 0) := by
      have hne : f (f 0) ≠ 0 := hff0_neg.ne
      simp only [x]
      field_simp [hne]
    have hfx_pos : 0 < f x := by nlinarith
    linarith [hall x hx_neg.le]
  -- Step 2: unique zero z < 0
  set S₀ := {x : ℝ | x ≤ 0 ∧ 0 ≤ f x}
  have hS₀_bdd : BddAbove S₀ := ⟨0, fun x hx => hx.1⟩
  set z := sSup S₀
  have hz_le0 : z ≤ 0 := csSup_le hex_nonneg_le0 fun x hx => hx.1
  have hz_ge : 0 ≤ f z := by
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {x : ℝ | f x < 0} := isOpen_Iio.preimage hcont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hlt
    have hz_le' : z ≤ z - ε / 2 := by
      apply csSup_le hex_nonneg_le0
      intro x hx
      by_contra hgt
      push Not at hgt
      rcases lt_or_ge z x with hx_gt | hx_le
      · exact not_lt_of_ge (le_csSup hS₀_bdd hx) hx_gt
      · have hdist : dist x z < ε := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]
          linarith
        have : f x < 0 := hball hdist
        linarith [hx.2]
    linarith
  have hz_neg : z < 0 := by
    rcases eq_or_lt_of_le hz_le0 with heq | hlt
    · exfalso; linarith [heq ▸ hz_ge]
    · exact hlt
  have hgt_z_le0_neg : ∀ x ∈ Ioc z 0, f x < 0 := by
    intro x hx
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (le_csSup hS₀_bdd ⟨hx.2, hge⟩) hx.1
  have hz_zero : f z = 0 := by
    apply le_antisymm _ hz_ge
    have hlim : Tendsto f (𝓝[>] z) (𝓝 (f z)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hz_neg)] with t ht1 ht2
    exact (hgt_z_le0_neg t ⟨ht1, ht2.le⟩).le
  have hgt_z_neg : ∀ x > z, f x < 0 := by
    intro x hx
    rcases le_or_gt x 0 with hx0 | hx0
    · exact hgt_z_le0_neg x ⟨hx, hx0⟩
    · by_contra hge
      push Not at hge
      set T := {t : ℝ | 0 ≤ t ∧ 0 ≤ f t}
      have hT_ne : T.Nonempty := ⟨x, hx0.le, hge⟩
      have hT_bdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
      set r := sInf T
      have hr_nonneg : 0 ≤ r := le_csInf hT_ne fun t ht => ht.1
      have hr_ge0 : 0 ≤ f r := by
        by_contra hlt
        push Not at hlt
        have hopen : IsOpen {t : ℝ | f t < 0} := isOpen_Iio.preimage hcont
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hlt
        have hr_ge' : r + ε / 2 ≤ r := by
          apply le_csInf hT_ne
          intro t ht
          by_contra hlt'
          push Not at hlt'
          rcases lt_or_ge t r with ht_lt | ht_ge
          · exact not_lt_of_ge (csInf_le hT_bdd ht) ht_lt
          · have hdist : dist t r < ε := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
              linarith
            have : f t < 0 := hball hdist
            linarith [ht.2]
        linarith
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr_nonneg with heq | hlt
        · exfalso; rw [← heq] at hr_ge0; linarith
        · exact hlt
      have hlt_r_neg : ∀ t ∈ Ico 0 r, f t < 0 := by
        intro t ht
        by_contra hge'
        push Not at hge'
        exact not_lt_of_ge (csInf_le hT_bdd ⟨ht.1, hge'⟩) ht.2
      have hr_zero : f r = 0 := by
        apply le_antisymm _ hr_ge0
        have hlim : Tendsto f (𝓝[<] r) (𝓝 (f r)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        apply le_of_tendsto hlim
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hr_pos)] with t ht1 ht2
        exact (hlt_r_neg t ⟨ht2.le, ht1⟩).le
      have hderiv_r : HasDerivAt f (f 0) r := by simpa [hr_zero] using hf r
      have hslope : Tendsto (slope f r) (𝓝[<] r) (𝓝 (f 0)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv_r).mono_left
          (nhdsWithin_mono r fun t ht => ht.ne)
      have hpos_slope : ∀ᶠ t in 𝓝[<] r, 0 < slope f r t := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hr_pos)] with t ht1 ht2
        rw [slope_def_field, hr_zero, sub_zero]
        exact div_pos_of_neg_of_neg (hlt_r_neg t ⟨ht2.le, ht1⟩) (sub_neg.mpr ht1)
      have hge0' : 0 ≤ f 0 := ge_of_tendsto hslope (hpos_slope.mono fun _ h => h.le)
      linarith
  have hlt_z_pos : ∀ x < z, 0 < f x := by
    by_contra h
    push Not at h
    have hderiv_z : HasDerivAt f (f 0) z := by simpa [hz_zero] using hf z
    have hslope_z : Tendsto (slope f z) (𝓝[<] z) (𝓝 (f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_z).mono_left
        (nhdsWithin_mono z fun t ht => ht.ne)
    have hev_neg := hslope_z.eventually (Iio_mem_nhds h0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
    rcases hev_neg with ⟨δz, hδz, hδz_prop⟩
    have hpos_near_z : ∀ t ∈ Ioo (z - δz) z, 0 < f t := by
      intro t ht
      have hdist : dist t z < δz := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
        linarith [ht.1]
      have hsl : slope f z t < 0 := hδz_prop hdist ht.2
      rw [slope_def_field, hz_zero, sub_zero] at hsl
      have ht_neg : t - z < 0 := sub_neg.mpr ht.2
      nlinarith [div_mul_cancel₀ (f t) ht_neg.ne]
    set U := {x : ℝ | x < z ∧ f x ≤ 0}
    have hU_ne : U.Nonempty := h
    have hU_bdd : BddAbove U := ⟨z - δz, fun x hx => by
      by_contra hgt
      push Not at hgt
      linarith [hpos_near_z x ⟨hgt, hx.1⟩, hx.2]⟩
    set l := sSup U
    have hl_lt_z : l < z := lt_of_le_of_lt (csSup_le hU_ne fun x hx => by
      by_contra hgt
      push Not at hgt
      linarith [hpos_near_z x ⟨hgt, hx.1⟩, hx.2]) (by linarith)
    have hl_le0 : f l ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hopen : IsOpen {x : ℝ | 0 < f x} := isOpen_Ioi.preimage hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen l hgt
      have hl_le' : l ≤ l - ε / 2 := by
        apply csSup_le hU_ne
        intro x hx
        by_contra hgt'
        push Not at hgt'
        rcases lt_or_ge l x with hx_gt | hx_le
        · exact not_lt_of_ge (le_csSup hU_bdd hx) hx_gt
        · have hdist : dist x l < ε := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]
            linarith
          have : 0 < f x := hball hdist
          linarith [hx.2]
      linarith
    have hgt_l_pos : ∀ x ∈ Ioo l z, 0 < f x := by
      intro x hx
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (le_csSup hU_bdd ⟨hx.2, hle⟩) hx.1
    have hl_zero : f l = 0 := by
      apply le_antisymm hl_le0
      have hlim : Tendsto f (𝓝[>] l) (𝓝 (f l)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hl_lt_z)] with t ht1 ht2
      exact (hgt_l_pos t ⟨ht1, ht2⟩).le
    have hderiv_l : HasDerivAt f (f 0) l := by simpa [hl_zero] using hf l
    have hslope_l : Tendsto (slope f l) (𝓝[>] l) (𝓝 (f 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_l).mono_left
        (nhdsWithin_mono l fun t ht => ht.ne')
    have hpos_slope : ∀ᶠ t in 𝓝[>] l, 0 < slope f l t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hl_lt_z)] with t ht1 ht2
      rw [slope_def_field, hl_zero, sub_zero]
      exact div_pos (hgt_l_pos t ⟨ht1, ht2⟩) (sub_pos.mpr ht1)
    have hge0' : 0 ≤ f 0 := ge_of_tendsto hslope_l (hpos_slope.mono fun _ h => h.le)
    linarith
  -- Step 3: ∀ x, z ≤ f x
  have hge_z : ∀ x : ℝ, z ≤ f x := by
    by_contra h
    push Not at h
    rcases h with ⟨x₂, hx₂⟩
    have hx₂_gt : z < x₂ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith [hz_zero]
      · linarith [hlt_z_pos x₂ hlt]
    set V := {t : ℝ | t ≤ x₂ ∧ z ≤ f t}
    have hV_ne : V.Nonempty := ⟨z, hx₂_gt.le, by linarith [hz_zero]⟩
    have hV_bdd : BddAbove V := ⟨x₂, fun t ht => ht.1⟩
    set u := sSup V
    have hu_le : u ≤ x₂ := csSup_le hV_ne fun t ht => ht.1
    have hu_ge : z ≤ f u := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {t : ℝ | f t < z} := isOpen_Iio.preimage hcont
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u hlt
      have hu_le' : u ≤ u - ε / 2 := by
        apply csSup_le hV_ne
        intro t ht
        by_contra hgt'
        push Not at hgt'
        rcases lt_or_ge u t with ht_gt | ht_le
        · exact not_lt_of_ge (le_csSup hV_bdd ht) ht_gt
        · have hdist : dist t u < ε := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]
            linarith
          have : f t < z := hball hdist
          linarith [ht.2]
      linarith
    have hu_lt : u < x₂ := by
      rcases eq_or_lt_of_le hu_le with heq | hlt
      · exfalso; linarith [heq ▸ hu_ge]
      · exact hlt
    have hlt_z_on : ∀ t ∈ Ioc u x₂, f t < z := by
      intro t ht
      by_contra hge'
      push Not at hge'
      exact not_lt_of_ge (le_csSup hV_bdd ⟨ht.2, hge'⟩) ht.1
    have hu_eq : f u = z := by
      apply le_antisymm _ hu_ge
      have hlim : Tendsto f (𝓝[>] u) (𝓝 (f u)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hu_lt)] with t ht1 ht2
      exact (hlt_z_on t ⟨ht1, ht2.le⟩).le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hu_lt
      hcont.continuousOn (fun t _ => hf t)
    have hfc_lt : f c < z := hlt_z_on c ⟨hc.1, hc.2.le⟩
    have hffc_pos : 0 < f (f c) := hlt_z_pos (f c) hfc_lt
    have hslope_neg : (f x₂ - f u) / (x₂ - u) < 0 :=
      div_neg_of_neg_of_pos (by linarith [hu_eq]) (by linarith)
    linarith
  have hanti : Antitone f := by
    apply antitone_of_deriv_nonpos (fun x => (hf x).differentiableAt)
    intro x
    rw [(hf x).deriv]
    rcases eq_or_lt_of_le (hge_z x) with heq | hlt
    · rw [← heq, hz_zero]
    · exact (hgt_z_neg (f x) hlt).le
  -- Step 4: ∀ x, z < f x (via exponential/Gronwall barrier on [z, x₁])
  have hgt_z_all : ∀ x : ℝ, z < f x := by
    by_contra h
    push Not at h
    rcases h with ⟨x₁, hx₁⟩
    have hx₁_eq : f x₁ = z := le_antisymm hx₁ (hge_z x₁)
    have hx₁_gt : z < x₁ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith [hz_zero]
      · linarith [hlt_z_pos x₁ hlt]
    have hcont_ff : Continuous (fun t => |f (f t)|) := (hcont.comp hcont).abs
    obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (⟨z, left_mem_Icc.mpr hz_neg.le⟩ : (Icc z 0).Nonempty)
      hcont_ff.continuousOn
    set M := |f (f t₀)| + 1
    have hM_pos : 0 < M := by positivity
    have hbound_ff : ∀ t ∈ Icc z 0, |f (f t)| ≤ M := fun t ht => by
      have : |f (f t)| ≤ |f (f t₀)| := ht₀_max ht
      linarith
    set g := fun t => Real.exp (M * t) * (f t - z)
    have hg_deriv : ∀ t ∈ Icc z x₁, HasDerivAt g (Real.exp (M * t) * (M * (f t - z) + f (f t))) t := by
      intro t _
      have h1 : HasDerivAt (fun u => Real.exp (M * u)) (Real.exp (M * t) * M) t := by
        simpa [mul_comm] using (hasDerivAt_id t |>.const_mul M).exp
      have h2 : HasDerivAt (fun u => f u - z) (f (f t)) t := (hf t).sub_const z
      have h3 : HasDerivAt g (Real.exp (M * t) * M * (f t - z) + Real.exp (M * t) * f (f t)) t :=
        h1.mul h2
      have hring : Real.exp (M * t) * M * (f t - z) + Real.exp (M * t) * f (f t) =
          Real.exp (M * t) * (M * (f t - z) + f (f t)) := by ring
      rwa [hring] at h3
    have hg_nonneg_deriv : ∀ t ∈ Icc z x₁, 0 ≤ Real.exp (M * t) * (M * (f t - z) + f (f t)) := by
      intro t ht
      apply mul_nonneg (Real.exp_pos _).le
      have hft_mem : f t ∈ Icc z 0 := ⟨hge_z t, by rw [← hz_zero]; exact hanti ht.1⟩
      rcases eq_or_lt_of_le hft_mem.1 with heq | hlt
      · rw [← heq, hz_zero]; linarith [hft_mem.1]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun u => f (f u)) hlt
          hcont.continuousOn (fun u _ => hf u)
        have hc_mem : c ∈ Icc z 0 := ⟨hc.1.le, le_trans hc.2.le hft_mem.2⟩
        have h1 : f (f t) = f (f c) * (f t - z) := by
          have h2 : f (f t) - f z = f (f c) * (f t - z) := ((eq_div_iff (by linarith : f t - z ≠ 0)).mp hslope).symm
          linarith [hz_zero]
        have hfc_le : |f (f c)| ≤ M := hbound_ff c hc_mem
        have hfc_ge : -M ≤ f (f c) := (abs_le.mp hfc_le).1
        nlinarith [hft_mem.1]
    have hg_mono : MonotoneOn g (Icc z x₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc z x₁)
      · exact (continuous_iff_continuousAt.mpr fun t =>
          ((hasDerivAt_id t |>.const_mul M).exp.mul ((hf t).sub_const z)).continuousAt).continuousOn
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg_nonneg_deriv t (interior_subset ht)
    have hle : g z ≤ g x₁ := hg_mono (left_mem_Icc.mpr hx₁_gt.le) (right_mem_Icc.mpr hx₁_gt.le) hx₁_gt.le
    have hgz_pos : 0 < g z := by
      simp only [g, hz_zero, zero_sub]
      exact mul_pos (Real.exp_pos _) (by linarith)
    have hgx₁_zero : g x₁ = 0 := by simp [g, hx₁_eq]
    linarith
  -- Step 5: StrictAnti, StrictConvexOn, z < -1, limits, fixed point a, integral equation
  have hderiv_neg_all : ∀ x : ℝ, f (f x) < 0 := fun x => hgt_z_neg (f x) (hgt_z_all x)
  have hstrictAnti : StrictAnti f := by
    apply strictAnti_of_deriv_neg
    intro x
    rw [(hf x).deriv]
    exact hderiv_neg_all x
  have hderiv_strictMono : StrictMono (deriv f) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hasDerivAt_second hf x).deriv]
    exact mul_pos_of_neg_of_neg (hderiv_neg_all (f x)) (hderiv_neg_all x)
  have hstrictConvex : StrictConvexOn ℝ Set.univ f :=
    (hderiv_strictMono.strictMonoOn _).strictConvexOn_of_deriv convex_univ hcont.continuousOn
  have hz_lt_neg1 : z < -1 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hz_neg
      hcont.continuousOn (fun t _ => hf t)
    have hc_gt : deriv f z < deriv f c := hderiv_strictMono hc.1
    rw [(hf z).deriv, (hf c).deriv, hz_zero] at hc_gt
    have h1 : f 0 = f (f c) * (0 - z) := by
      have h2 := ((eq_div_iff (by linarith : 0 - z ≠ 0)).mp hslope).symm
      linarith
    nlinarith
  have htend_top : Tendsto f atTop (𝓝 z) := by
    have hbdd : BddBelow (range f) := ⟨z, fun y ⟨x, hx⟩ => hx ▸ (hgt_z_all x).le⟩
    set L := ⨅ x : ℝ, f x
    have hlim : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    have hL_ge : z ≤ L := le_ciInf fun x => (hgt_z_all x).le
    have hL_eq : L = z := by
      by_contra hne
      have hL_gt : z < L := lt_of_le_of_ne hL_ge (Ne.symm hne)
      have hfL_neg : f L < 0 := hgt_z_neg L hL_gt
      have hle_lin : ∀ x ≥ 0, f x ≤ f 0 + f L * x := by
        intro x hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · simp
        · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
            hcont.continuousOn (fun t _ => hf t)
          have hL_le_fc : L ≤ f c := ciInf_le hbdd c
          have hffc_le : f (f c) ≤ f L := hanti hL_le_fc
          have h1 : f x - f 0 = f (f c) * (x - 0) := ((eq_div_iff (by linarith : x - 0 ≠ 0)).mp hslope).symm
          nlinarith
      set x := (z - f 0) / f L + 1
      have hx_pos : 0 < x := by
        have : 0 < (z - f 0) / f L := div_pos_of_neg_of_neg (by linarith [hgt_z_all 0]) hfL_neg
        linarith
      have h1 : f x ≤ f 0 + f L * x := hle_lin x hx_pos.le
      have h2 : f L * x = (z - f 0) + f L := by
        have hne' : f L ≠ 0 := hfL_neg.ne
        simp only [x]
        field_simp [hne']
      linarith [hgt_z_all x]
    rwa [← hL_eq]
  have htend_bot : Tendsto f atBot atTop := by
    have hge_lin : ∀ x ≤ z, f 0 * (x - z) ≤ f x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp [hz_zero]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
          hcont.continuousOn (fun t _ => hf t)
        have hc_lt : deriv f c < deriv f z := hderiv_strictMono hc.2
        rw [(hf c).deriv, (hf z).deriv, hz_zero] at hc_lt
        have h1 : f z - f x = f (f c) * (z - x) := ((eq_div_iff (by linarith : z - x ≠ 0)).mp hslope).symm
        nlinarith [hz_zero]
    rw [tendsto_atBot_atTop]
    intro B
    refine ⟨min z (z + B / f 0), ?_⟩
    intro x hx
    have hx_le_z : x ≤ z := le_trans hx (min_le_left _ _)
    have hx_le_B : x ≤ z + B / f 0 := le_trans hx (min_le_right _ _)
    have h1 : B ≤ f 0 * (x - z) := by
      have h2 : x - z ≤ B / f 0 := by linarith
      have h3 := mul_le_mul_of_nonpos_left h2 h0.le
      rwa [mul_div_cancel₀ _ h0.ne] at h3
    exact le_trans h1 (hge_lin x hx_le_z)
  -- Fixed point a ∈ (z, 0)
  have hex_fix : ∃ a ∈ Ioo z 0, f a = a := by
    have hcont_sub : ContinuousOn (fun x => f x - x) (Icc z 0) :=
      (hcont.sub continuous_id).continuousOn
    have h0_mem : (0 : ℝ) ∈ Icc (f 0 - 0) (f z - z) := by
      rw [hz_zero]; constructor <;> linarith
    obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc' hz_neg.le hcont_sub h0_mem
    have hfa : f a = a := sub_eq_zero.mp ha_eq
    have ha_gt : z < a := by
      rcases eq_or_lt_of_le ha_icc.1 with rfl | hlt
      · exfalso; linarith [hz_zero]
      · exact hlt
    have ha_lt : a < 0 := by
      rcases eq_or_lt_of_le ha_icc.2 with rfl | hlt
      · exfalso; linarith
      · exact hlt
    exact ⟨a, ⟨ha_gt, ha_lt⟩, hfa⟩
  rcases hex_fix with ⟨a, ⟨hz_lt_a, ha_lt_0⟩, hfa⟩
  -- Global integral equation x = a + ∫ t in a..(f x), (f t)⁻¹
  have hint_eq : ∀ x : ℝ, x = a + ∫ t in a..(f x), (f t)⁻¹ := by
    set F := fun x : ℝ => a + ∫ t in a..(f x), (f t)⁻¹
    have hcont_inv : ContinuousOn (fun t => (f t)⁻¹) (Ioi z) :=
      hcont.continuousOn.inv₀ fun t ht => (hgt_z_neg t ht).ne
    have hF_deriv : ∀ x : ℝ, HasDerivAt (fun u => F u - u) 0 x := by
      intro x
      have hG_within : HasDerivWithinAt (fun u => a + ∫ t in a..u, (f t)⁻¹) (f (f x))⁻¹ (Ioi z) (f x) :=
        hasDerivWithinAt_integral_of_continuousOn ordConnected_Ioi hcont_inv hz_lt_a (hgt_z_all x)
      have hG : HasDerivAt (fun u => a + ∫ t in a..u, (f t)⁻¹) (f (f x))⁻¹ (f x) :=
        hG_within.hasDerivAt (Ioi_mem_nhds (hgt_z_all x))
      have hcomp : HasDerivAt F ((f (f x))⁻¹ * f (f x)) x := hG.comp x (hf x)
      have hmul : (f (f x))⁻¹ * f (f x) = 1 := inv_mul_cancel₀ (hderiv_neg_all x).ne
      rw [hmul] at hcomp
      have hsub : HasDerivAt (fun u => F u - u) (1 - 1) x := hcomp.sub (hasDerivAt_id x)
      simpa using hsub
    have hconst := is_const_of_deriv_eq_zero
      (fun x => (hF_deriv x).differentiableAt)
      (fun x => (hF_deriv x).deriv)
    intro x
    have h1 := hconst x a
    have hFa : F a - a = 0 := by simp [F, hfa]
    linarith
  exact ⟨hstrictAnti, hstrictConvex, z, a, hz_lt_neg1, hz_lt_a, ha_lt_0, hz_zero, hfa,
    hgt_z_all, htend_top, htend_bot, hint_eq⟩

private lemma classify_all {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x) :
    (∀ x : ℝ, f x = 0) ∨
    (StrictAnti f ∧ StrictConvexOn ℝ Set.univ f ∧
      ∃ z a : ℝ, z < -1 ∧ z < a ∧ a < 0 ∧ f z = 0 ∧ f a = a ∧
        (∀ x : ℝ, z < f x) ∧
        Filter.Tendsto f Filter.atTop (nhds z) ∧
        Filter.Tendsto f Filter.atBot Filter.atTop ∧
        (∀ x : ℝ, x = a + ∫ t in a..(f x), (f t)⁻¹)) := by
  rcases lt_trichotomy (f 0) 0 with hneg | hzero | hpos
  · exact Or.inr (classify_neg_at_zero hf hneg)
  · exact Or.inl (eq_zero_of_zero_at_zero hf hzero)
  · exact absurd hpos (not_pos_at_zero hf)

/-! Section C: Existence and Picard approximation for a ∈ (-1/2, 0) -/

private def J (a : ℝ) : Set ℝ := Icc (2 * a) 0

private def q (a : ℝ) : ℝ := 2 * a ^ 2 - a

private def Good (a : ℝ) (f : ℝ → ℝ) : Prop :=
  f a = a ∧ MapsTo f (J a) (J a) ∧
  ∀ x ∈ J a, ∀ y ∈ J a, |f x - f y| ≤ (-2 * a) * |x - y|

private noncomputable def step (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  a + ∫ t in a..x, f (f t)

private lemma center_mem {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) : a ∈ J a :=
  ⟨by linarith [ha.2], ha.2.le⟩

private lemma radius_le {a x : ℝ} (hx : x ∈ J a) : |x - a| ≤ -a :=
  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma q_pos {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) : 0 < q a := by
  unfold q; nlinarith [ha.1, ha.2]

private lemma q_lt_one {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) : q a < 1 := by
  unfold q; nlinarith [ha.1, ha.2]

private lemma Good.cont {a : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (hf : Good a f) :
    ContinuousOn f (J a) := by
  have hl : LipschitzOnWith ⟨-2 * a, by linarith [ha.2]⟩ f (J a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq]
    exact hf.2.2 u hu v hv
  exact hl.continuousOn

private lemma Good.cont_comp {a : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (hf : Good a f) :
    ContinuousOn (fun t => f (f t)) (J a) :=
  (hf.cont ha).comp (hf.cont ha) hf.2.1

private lemma Good.intg {a x : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (hf : Good a f)
    (hx : x ∈ J a) :
    IntervalIntegrable (fun t => f (f t)) volume a x :=
  ((hf.cont_comp ha).mono (uIcc_subset_Icc (center_mem ha) hx)).intervalIntegrable

private lemma step_good {a : ℝ} {f : ℝ → ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (hf : Good a f) :
    Good a (step a f) := by
  have he : step a f a = a := by simp [step]
  have hl : ∀ u ∈ J a, ∀ v ∈ J a, |step a f u - step a f v| ≤ (-2 * a) * |u - v| := by
    intro u hu v hv
    unfold step
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hf.intg ha hu) (hf.intg ha hv), ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ J a := uIcc_subset_Icc hv hu (uIoc_subset_uIcc ht)
    have hb := hf.2.1 (hf.2.1 ht')
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2, ha.2]⟩
  refine ⟨he, ?_, hl⟩
  intro u hu
  have h := (hl u hu a (center_mem ha)).trans
    (mul_le_mul_of_nonneg_left (radius_le hu) (by linarith [ha.2]))
  rw [he, abs_le] at h
  have h1 : 2 * a ^ 2 < -a := by nlinarith [ha.1, ha.2]
  constructor <;> nlinarith [h.1, h.2]

private lemma contract {a x d : ℝ} {f g : ℝ → ℝ}
    (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (hf : Good a f) (hg : Good a g)
    (h : ∀ u ∈ J a, |f u - g u| ≤ d) (hx : x ∈ J a) :
    |step a f x - step a g x| ≤ d * q a := by
  have hd : 0 ≤ d := le_trans (abs_nonneg _) (h a (center_mem ha))
  unfold step
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hf.intg ha hx) (hg.intg ha hx),
    ← Real.norm_eq_abs]
  refine le_trans (b := ((-2 * a) * d + d) * |x - a|) ?_ ?_
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ J a := uIcc_subset_Icc (center_mem ha) hx (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (f (g t)) _).trans (add_le_add
      ((hf.2.2 _ (hf.2.1 ht') _ (hg.2.1 ht')).trans
        (mul_le_mul_of_nonneg_left (h _ ht') (by linarith [ha.2])))
      (h _ (hg.2.1 ht')))
  · have hr := radius_le hx
    have h1 : 0 ≤ (-2 * a) * d + d := by nlinarith [ha.2, hd]
    have h2 : ((-2 * a) * d + d) * |x - a| ≤ ((-2 * a) * d + d) * (-a) :=
      mul_le_mul_of_nonneg_left hr h1
    unfold q
    linarith

private lemma iter_good {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (n : ℕ) :
    Good a (picard a n) := by
  induction n with
  | zero =>
    rw [picard]
    exact ⟨rfl, fun _ _ => center_mem ha,
      fun _ _ _ _ => by simp only [sub_self, abs_zero]; exact mul_nonneg (by linarith [ha.2]) (abs_nonneg _)⟩
  | succ n ih =>
    rw [picard]
    exact step_good ha ih

private lemma tail_bound {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) (k n m : ℕ)
    (hn : k ≤ n) (hm : k ≤ m) {x : ℝ} (hx : x ∈ J a) :
    |picard a n x - picard a m x| ≤ (q a) ^ k := by
  induction k generalizing n m x with
  | zero =>
    have h := (iter_good ha n).2.1 hx
    have g := (iter_good ha m).2.1 hx
    rw [pow_zero, abs_le]
    constructor <;> linarith [h.1, h.2, g.1, g.2, ha.1]
  | succ k ih =>
    obtain _ | n := n
    · omega
    obtain _ | m := m
    · omega
    rw [picard, picard, pow_succ]
    exact contract ha (iter_good ha n) (iter_good ha m)
      (fun _ hu => ih n m (by omega) (by omega) hu) hx

private lemma exists_local_picard {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) :
    ∃ f₀ : ℝ → ℝ,
      Good a f₀ ∧
      (∀ x ∈ J a, 2 * a < f₀ x ∧ f₀ x < 0) ∧
      (∀ x ∈ J a, HasDerivWithinAt f₀ (f₀ (f₀ x)) (J a) x) ∧
      (∀ n : ℕ, ∀ x ∈ J a, |picard a n x - f₀ x| ≤ (q a) ^ n) := by
  have hz : Tendsto (fun n : ℕ => (q a) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos ha).le (q_lt_one ha)
  have lim : ∀ x ∈ J a, ∃ y, Tendsto (fun n => picard a n x) atTop (𝓝 y) := by
    intro x hx
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_tendsto_0 _ ?_ hz
    intro n m k hn hm
    rw [Real.dist_eq]
    exact tail_bound ha k n m hn hm hx
  choose! f₀ hf₀ using lim
  have hgood : Good a f₀ := by
    refine ⟨?_, ?_, ?_⟩
    · apply tendsto_nhds_unique (hf₀ a (center_mem ha))
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (iter_good ha n).1.symm)
    · intro x hx
      exact isClosed_Icc.mem_of_tendsto (hf₀ x hx)
        (Eventually.of_forall fun n => (iter_good ha n).2.1 hx)
    · intro x hx y hy
      exact le_of_tendsto ((hf₀ x hx).sub (hf₀ y hy)).abs
        (Eventually.of_forall fun n => (iter_good ha n).2.2 x hx y hy)
  have herr : ∀ n : ℕ, ∀ x ∈ J a, |picard a n x - f₀ x| ≤ (q a) ^ n := by
    intro n x hx
    refine le_of_tendsto (tendsto_const_nhds.sub (hf₀ x hx)).abs ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact tail_bound ha n n m le_rfl hm hx
  have hfixed : ∀ x ∈ J a, f₀ x = step a f₀ x := by
    intro x hx
    have h : |f₀ x - step a f₀ x| ≤ 0 * q a := by
      refine le_of_tendsto_of_tendsto
        (((hf₀ x hx).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).abs
        (hz.mul_const _) (Eventually.of_forall ?_)
      intro n
      change |picard a (n + 1) x - step a f₀ x| ≤ (q a) ^ n * q a
      rw [picard]
      exact contract ha (iter_good ha n) hgood (herr n) hx
    rw [zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  have hstrict : ∀ x ∈ J a, 2 * a < f₀ x ∧ f₀ x < 0 := by
    intro x hx
    have h1 := (step_good ha hgood).2.2 x hx a (center_mem ha)
    rw [← hfixed x hx, ← hfixed a (center_mem ha), hgood.1] at h1
    have h2 : |f₀ x - a| ≤ (-2 * a) * (-a) := h1.trans
      (mul_le_mul_of_nonneg_left (radius_le hx) (by linarith [ha.2]))
    rw [abs_le] at h2
    have h3 : 2 * a ^ 2 < -a := by nlinarith [ha.1, ha.2]
    exact ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have hderiv : ∀ x ∈ J a, HasDerivWithinAt f₀ (f₀ (f₀ x)) (J a) x := by
    intro x hx
    have hst := hasDerivWithinAt_integral_of_continuousOn ordConnected_Icc
      (hgood.cont_comp ha) (center_mem ha) hx (c := a)
    exact hst.congr (fun u hu => hfixed u hu) (hfixed x hx)
  exact ⟨f₀, hgood, hstrict, hderiv, herr⟩

private lemma exists_global_solution {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) :
    ∃ f : ℝ → ℝ,
      f a = a ∧
      (∀ x : ℝ, HasDerivAt f (f (f x)) x) ∧
      (∀ n : ℕ, ∀ x ∈ J a, |picard a n x - f x| ≤ (q a) ^ n) := by
  obtain ⟨f₀, hgood, hstrict, hderiv₀, herr⟩ := exists_local_picard ha
  set xL := 2 * a
  set yL := f₀ xL
  set y₀ := f₀ 0
  have hxL_mem : xL ∈ J a := ⟨le_rfl, by linarith [ha.2]⟩
  have h0_mem : (0 : ℝ) ∈ J a := ⟨by linarith [ha.2], le_rfl⟩
  have hyL_strict : xL < yL ∧ yL < 0 := hstrict xL hxL_mem
  have hy₀_strict : xL < y₀ ∧ y₀ < 0 := hstrict 0 h0_mem
  have hf₀_cont : ContinuousOn f₀ (J a) := hgood.cont ha
  -- Step 2: construct f₁ on [z, xL] as inverse of H₁ on [yL, 0]
  set H₁ := fun y : ℝ => xL + ∫ t in yL..y, (f₀ t)⁻¹
  have hinv₀_cont : ContinuousOn (fun t => (f₀ t)⁻¹) (Icc yL 0) :=
    (hf₀_cont.mono (Icc_subset_Icc_left hyL_strict.1.le)).inv₀ fun t ht =>
      (hstrict t ⟨le_trans hyL_strict.1.le ht.1, ht.2⟩).2.ne
  have hH₁_anti : StrictAntiOn H₁ (Icc yL 0) :=
    strictAntiOn_integral_neg ordConnected_Icc hinv₀_cont (left_mem_Icc.mpr hyL_strict.2.le)
      fun t ht => inv_neg''.mpr (hstrict t ⟨le_trans hyL_strict.1.le ht.1, ht.2⟩).2
  have hH₁_deriv : ∀ y ∈ Icc yL 0, HasDerivWithinAt H₁ (f₀ y)⁻¹ (Icc yL 0) y := fun y hy =>
    hasDerivWithinAt_integral_of_continuousOn ordConnected_Icc hinv₀_cont
      (left_mem_Icc.mpr hyL_strict.2.le) hy
  have hH₁_cont : ContinuousOn H₁ (Icc yL 0) := fun y hy => (hH₁_deriv y hy).continuousWithinAt
  set z := H₁ 0
  have hH₁_yL : H₁ yL = xL := by simp [H₁]
  have hz_lt_xL : z < xL := by
    rw [← hH₁_yL]
    exact hH₁_anti (left_mem_Icc.mpr hyL_strict.2.le) (right_mem_Icc.mpr hyL_strict.2.le) hyL_strict.2
  have hH₁_surj : ∀ x ∈ Icc z xL, ∃ y ∈ Icc yL 0, H₁ y = x := by
    intro x hx
    have hsub := intermediate_value_Icc' hyL_strict.2.le hH₁_cont
    rw [hH₁_yL] at hsub
    exact hsub hx
  choose! f₁ hf₁_mem hf₁_inv using hH₁_surj
  have hf₁_z : f₁ z = 0 := by
    apply hH₁_anti.injOn (hf₁_mem z (left_mem_Icc.mpr hz_lt_xL.le)) (right_mem_Icc.mpr hyL_strict.2.le)
    exact hf₁_inv z (left_mem_Icc.mpr hz_lt_xL.le)
  have hf₁_xL : f₁ xL = yL := by
    apply hH₁_anti.injOn (hf₁_mem xL (right_mem_Icc.mpr hz_lt_xL.le)) (left_mem_Icc.mpr hyL_strict.2.le)
    rw [hf₁_inv xL (right_mem_Icc.mpr hz_lt_xL.le), hH₁_yL]
  have hf₁_cont : ContinuousOn f₁ (Icc z xL) :=
    continuousOn_inv_of_strictAntiOn ordConnected_Icc hH₁_anti hf₁_mem hf₁_inv
  have hf₁_deriv : ∀ x ∈ Icc z xL, HasDerivWithinAt f₁ (f₀ (f₁ x)) (Icc z xL) x := by
    intro x hx
    have hy_mem := hf₁_mem x hx
    have hne : (f₀ (f₁ x))⁻¹ ≠ 0 := inv_ne_zero (hstrict (f₁ x) ⟨le_trans hyL_strict.1.le hy_mem.1, hy_mem.2⟩).2.ne
    simpa [inv_inv] using hasDerivWithinAt_inv_of_left_inv
      (hH₁_deriv (f₁ x) hy_mem) hne (hf₁_cont x hx) hf₁_mem hf₁_inv hx rfl
  have hf₁_strict : ∀ x ∈ Ioc z xL, f₁ x < 0 := by
    intro x hx
    have hmem := hf₁_mem x ⟨hx.1.le, hx.2⟩
    rcases eq_or_lt_of_le hmem.2 with heq | hlt
    · exfalso
      have h1 : x = z := by rw [← hf₁_inv x ⟨hx.1.le, hx.2⟩, heq]
      linarith [hx.1]
    · exact hlt
  -- Step 3: glue f₁ and f₀ into f_mid on [z, 0], then construct f₂ on [0, ∞)
  set f_mid := fun x : ℝ => if x ≤ xL then f₁ x else f₀ x
  have hf_mid_le : ∀ x ≤ xL, f_mid x = f₁ x := fun x hx => if_pos hx
  have hf_mid_ge : ∀ x ≥ xL, f_mid x = f₀ x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp [f_mid, hf₁_xL, yL]
    · simp [f_mid, not_le.mpr hlt]
  have hf_mid_z : f_mid z = 0 := by rw [hf_mid_le z hz_lt_xL.le, hf₁_z]
  have hf_mid_neg : ∀ x ∈ Ioc z 0, f_mid x < 0 := by
    intro x hx
    rcases le_or_gt x xL with hle | hgt
    · rw [hf_mid_le x hle]; exact hf₁_strict x ⟨hx.1, hle⟩
    · rw [hf_mid_ge x hgt.le]; exact (hstrict x ⟨hgt.le, hx.2⟩).2
  have hf_mid_gt_xL : ∀ x ∈ Icc z 0, xL < f_mid x := by
    intro x hx
    rcases le_or_gt x xL with hle | hgt
    · rw [hf_mid_le x hle]
      exact lt_of_lt_of_le hyL_strict.1 (hf₁_mem x ⟨hx.1, hle⟩).1
    · rw [hf_mid_ge x hgt.le]
      exact (hstrict x ⟨hgt.le, hx.2⟩).1
  have hf_mid_deriv : ∀ x ∈ Icc z 0, HasDerivWithinAt f_mid (f₀ (f_mid x)) (Icc z 0) x := by
    intro x hx
    have hxL_lt_0 : xL < 0 := by linarith [ha.2]
    rcases lt_trichotomy x xL with hlt | rfl | hgt
    · have h1 : HasDerivWithinAt f₁ (f₀ (f₁ x)) (Icc z xL) x := hf₁_deriv x ⟨hx.1, hlt.le⟩
      have h2 : HasDerivWithinAt f_mid (f₀ (f_mid x)) (Icc z xL) x := by
        rw [hf_mid_le x hlt.le]
        exact h1.congr (fun u hu => hf_mid_le u hu.2) (hf_mid_le x hlt.le)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht1 ht2
      exact ⟨ht1.1, ht2.le⟩
    · have hl : HasDerivWithinAt f_mid (f₀ (f_mid xL)) (Iic xL) xL := by
        have h2 : HasDerivWithinAt f_mid (f₀ (f_mid xL)) (Icc z xL) xL := by
          rw [hf_mid_le xL le_rfl]
          exact (hf₁_deriv xL (right_mem_Icc.mpr hz_lt_xL.le)).congr
            (fun u hu => hf_mid_le u hu.2) (hf_mid_le xL le_rfl)
        exact hasDerivWithinAt_Iic_of_Icc hz_lt_xL h2
      have hr : HasDerivWithinAt f_mid (f₀ (f_mid xL)) (Ici xL) xL := by
        have h2 : HasDerivWithinAt f_mid (f₀ (f_mid xL)) (J a) xL := by
          rw [hf_mid_ge xL le_rfl]
          exact (hderiv₀ xL hxL_mem).congr (fun u hu => hf_mid_ge u hu.1) (hf_mid_ge xL le_rfl)
        exact hasDerivWithinAt_Ici_of_Icc hxL_lt_0 h2
      exact (hasDerivAt_of_Iic_Ici hl hr).hasDerivWithinAt
    · have h1 : HasDerivWithinAt f₀ (f₀ (f₀ x)) (J a) x := hderiv₀ x ⟨hgt.le, hx.2⟩
      have h2 : HasDerivWithinAt f_mid (f₀ (f_mid x)) (J a) x := by
        rw [hf_mid_ge x hgt.le]
        exact h1.congr (fun u hu => hf_mid_ge u hu.1) (hf_mid_ge x hgt.le)
      refine h2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht1 ht2
      exact ⟨ht2.le, ht1.2⟩
  have hf_mid_cont : ContinuousOn f_mid (Icc z 0) := fun x hx => (hf_mid_deriv x hx).continuousWithinAt
  have hf_mid_lip : ∀ t ∈ Icc z 0, -(t - z) ≤ f_mid t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hf_mid_z]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f_mid (fun u => f₀ (f_mid u)) hlt
        (hf_mid_cont.mono (Icc_subset_Icc le_rfl ht.2))
        (fun u hu => (hf_mid_deriv u ⟨hu.1.le, le_trans hu.2.le ht.2⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 ht.2)))
      have hfc_mem : f_mid c ∈ J a := ⟨(hf_mid_gt_xL c ⟨hc.1.le, le_trans hc.2.le ht.2⟩).le,
        (hf_mid_neg c ⟨hc.1, le_trans hc.2.le ht.2⟩).le⟩
      have hffc_gt : -1 ≤ f₀ (f_mid c) := by
        have h1 := (hstrict (f_mid c) hfc_mem).1
        linarith [ha.1]
      have h1 : f_mid t - f_mid z = f₀ (f_mid c) * (t - z) := ((eq_div_iff (by linarith : t - z ≠ 0)).mp hslope).symm
      rw [hf_mid_z, sub_zero] at h1
      nlinarith
  -- Construct H₂ on Ioc z y₀
  have hz_lt_y₀ : z < y₀ := lt_trans hz_lt_xL hy₀_strict.1
  set H₂ := fun y : ℝ => ∫ t in y₀..y, (f_mid t)⁻¹
  have hinv_mid_cont : ContinuousOn (fun t => (f_mid t)⁻¹) (Ioc z y₀) :=
    (hf_mid_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hy₀_strict.2.le))).inv₀
      fun t ht => (hf_mid_neg t ⟨ht.1, le_trans ht.2 hy₀_strict.2.le⟩).ne
  have hH₂_anti : StrictAntiOn H₂ (Ioc z y₀) := by
    have h1 := strictAntiOn_integral_neg ordConnected_Ioc hinv_mid_cont
      (right_mem_Ioc.mpr hz_lt_y₀) (c := 0)
      fun t ht => inv_neg''.mpr (hf_mid_neg t ⟨ht.1, le_trans ht.2 hy₀_strict.2.le⟩)
    simpa [H₂] using h1
  have hH₂_deriv : ∀ y ∈ Ioc z y₀, HasDerivWithinAt H₂ (f_mid y)⁻¹ (Ioc z y₀) y := fun y hy => by
    have h1 := hasDerivWithinAt_integral_of_continuousOn ordConnected_Ioc hinv_mid_cont
      (right_mem_Ioc.mpr hz_lt_y₀) hy (c := 0)
    simpa [H₂] using h1
  have hH₂_cont : ContinuousOn H₂ (Ioc z y₀) := fun y hy => (hH₂_deriv y hy).continuousWithinAt
  have hH₂_y₀ : H₂ y₀ = 0 := by simp [H₂]
  have hH₂_tend : Tendsto H₂ (𝓝[>] z) atTop := by
    rw [tendsto_atTop]
    intro B
    set y₁ := z + (y₀ - z) * Real.exp (-max B 0 - 1)
    have hexp_pos : 0 < Real.exp (-max B 0 - 1) := Real.exp_pos _
    have hexp_lt : Real.exp (-max B 0 - 1) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [le_max_right B 0]
    have hy₁_gt : z < y₁ := by nlinarith
    have hy₁_lt : y₁ < y₀ := by nlinarith
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy₁_gt)] with y hy_gt hy_lt
    have hy_gt' : z < y := hy_gt
    have hy_lt' : y < y₁ := hy_lt
    have hy_lt_y₀ : y < y₀ := lt_trans hy_lt' hy₁_lt
    have hH₂_eq : H₂ y = ∫ t in y..y₀, -(f_mid t)⁻¹ := by
      simp only [H₂]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm]
    have hint1 : IntervalIntegrable (fun t => (t - z)⁻¹) volume y y₀ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy_lt_y₀.le]
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => by
        change t - z ≠ 0
        linarith [ht.1]
    have hint2 : IntervalIntegrable (fun t => -(f_mid t)⁻¹) volume y y₀ :=
      ((hinv_mid_cont.mono (by rw [uIcc_of_le hy_lt_y₀.le]; exact Icc_subset_Ioc_left hy_gt')).neg).intervalIntegrable
    have hmono_int : ∫ t in y..y₀, (t - z)⁻¹ ≤ ∫ t in y..y₀, -(f_mid t)⁻¹ := by
      apply intervalIntegral.integral_mono_on hy_lt_y₀.le hint1 hint2
      intro t ht
      have ht_mem : t ∈ Icc z 0 := ⟨by linarith [ht.1], le_trans ht.2 hy₀_strict.2.le⟩
      have hneg_t : 0 < -f_mid t := neg_pos.mpr (hf_mid_neg t ⟨by linarith [ht.1], ht_mem.2⟩)
      have hle_t : -f_mid t ≤ t - z := by linarith [hf_mid_lip t ht_mem]
      rw [← inv_neg]
      exact inv_anti₀ hneg_t hle_t
    have hlog : ∫ t in y..y₀, (t - z)⁻¹ = Real.log ((y₀ - z) / (y - z)) := by
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u⁻¹) z,
        integral_inv_of_pos (by linarith) (by linarith)]
    have hdiv_ge : Real.exp (max B 0 + 1) ≤ (y₀ - z) / (y - z) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : y - z < (y₀ - z) * Real.exp (-max B 0 - 1) := by linarith
      have h2 : Real.exp (max B 0 + 1) * Real.exp (-max B 0 - 1) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith [Real.exp_pos (max B 0 + 1)]
    have hlog_ge : max B 0 + 1 ≤ Real.log ((y₀ - z) / (y - z)) := by
      rw [← Real.log_exp (max B 0 + 1)]
      exact Real.log_le_log (Real.exp_pos _) hdiv_ge
    linarith [le_max_left B 0]
  have hH₂_surj : ∀ x ∈ Ici (0 : ℝ), ∃ y ∈ Ioc z y₀, H₂ y = x := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
    · exact ⟨y₀, right_mem_Ioc.mpr hz_lt_y₀, hH₂_y₀⟩
    · have hev := hH₂_tend.eventually (eventually_gt_atTop x)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hδ_prop⟩
      set y₁ := z + min (δ / 2) ((y₀ - z) / 2)
      have hy₁_gt : z < y₁ := by
        have : 0 < min (δ / 2) ((y₀ - z) / 2) := lt_min (half_pos hδ) (by linarith)
        linarith
      have hy₁_le : y₁ ≤ y₀ := by
        have : min (δ / 2) ((y₀ - z) / 2) ≤ (y₀ - z) / 2 := min_le_right _ _
        linarith
      have hy₁_dist : dist y₁ z < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁_gt)]
        have : min (δ / 2) ((y₀ - z) / 2) ≤ δ / 2 := min_le_left _ _
        linarith
      have hx_lt : x < H₂ y₁ := hδ_prop hy₁_dist hy₁_gt
      have hsub := intermediate_value_Icc' hy₁_le (hH₂_cont.mono (Icc_subset_Ioc_left hy₁_gt))
      rw [hH₂_y₀] at hsub
      obtain ⟨y, hy_icc, hy_eq⟩ := hsub ⟨hx, hx_lt.le⟩
      exact ⟨y, ⟨lt_of_lt_of_le hy₁_gt hy_icc.1, hy_icc.2⟩, hy_eq⟩
  choose! f₂ hf₂_mem hf₂_inv using hH₂_surj
  have hf₂_0 : f₂ 0 = y₀ := by
    apply hH₂_anti.injOn (hf₂_mem 0 self_mem_Ici) (right_mem_Ioc.mpr hz_lt_y₀)
    rw [hf₂_inv 0 self_mem_Ici, hH₂_y₀]
  have hf₂_cont : ContinuousOn f₂ (Ici 0) :=
    continuousOn_inv_of_strictAntiOn ordConnected_Ioc hH₂_anti hf₂_mem hf₂_inv
  have hf₂_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f₂ (f_mid (f₂ x)) (Ici 0) x := by
    intro x hx
    have hy_mem := hf₂_mem x hx
    have hne : (f_mid (f₂ x))⁻¹ ≠ 0 :=
      inv_ne_zero (hf_mid_neg (f₂ x) ⟨hy_mem.1, le_trans hy_mem.2 hy₀_strict.2.le⟩).ne
    simpa [inv_inv] using hasDerivWithinAt_inv_of_left_inv
      (hH₂_deriv (f₂ x) hy_mem) hne (hf₂_cont x hx) hf₂_mem hf₂_inv hx rfl
  -- Step 4: construct H₃ on Ici 0 and its inverse f₃ on Iic z
  set H₃ := fun y : ℝ => z + ∫ t in (0 : ℝ)..y, (f₂ t)⁻¹
  have hinv₂_cont : ContinuousOn (fun t => (f₂ t)⁻¹) (Ici 0) :=
    hf₂_cont.inv₀ fun t ht => (lt_of_le_of_lt (hf₂_mem t ht).2 hy₀_strict.2).ne
  have hH₃_anti : StrictAntiOn H₃ (Ici 0) :=
    strictAntiOn_integral_neg ordConnected_Ici hinv₂_cont self_mem_Ici
      fun t ht => inv_neg''.mpr (lt_of_le_of_lt (hf₂_mem t ht).2 hy₀_strict.2)
  have hH₃_deriv : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt H₃ (f₂ y)⁻¹ (Ici 0) y := fun y hy =>
    hasDerivWithinAt_integral_of_continuousOn ordConnected_Ici hinv₂_cont self_mem_Ici hy
  have hH₃_cont : ContinuousOn H₃ (Ici 0) := fun y hy => (hH₃_deriv y hy).continuousWithinAt
  have hH₃_0 : H₃ 0 = z := by simp [H₃]
  have hz_neg : z < 0 := lt_trans hz_lt_xL (by linarith [ha.2])
  have hH₃_le : ∀ y ≥ 0, H₃ y ≤ z + z⁻¹ * y := by
    intro y hy
    have hint1 : IntervalIntegrable (fun t => (f₂ t)⁻¹) volume 0 y :=
      (hinv₂_cont.mono (by rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hy hint1 intervalIntegrable_const
      (fun t ht => by
        have hmem := hf₂_mem t ht.1
        have h1 : 0 < -f₂ t := neg_pos.mpr (lt_of_le_of_lt hmem.2 hy₀_strict.2)
        have h2 : -f₂ t < -z := by linarith [hmem.1]
        have h3 : (-z)⁻¹ < (-f₂ t)⁻¹ := inv_strictAnti₀ h1 h2
        rw [inv_neg, inv_neg] at h3
        linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    simp only [H₃]
    linarith
  have hH₃_surj : ∀ x ∈ Iic z, ∃ y ∈ Ici (0 : ℝ), H₃ y = x := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Iic.mp hx) with rfl | hlt
    · exact ⟨0, self_mem_Ici, hH₃_0⟩
    · set y₁ := (x - z) * z + 1
      have hy₁_pos : 0 < y₁ := by nlinarith
      have hH₃_y₁ : H₃ y₁ ≤ x := by
        have h1 := hH₃_le y₁ hy₁_pos.le
        have h2 : z⁻¹ * y₁ = (x - z) + z⁻¹ := by
          simp only [y₁]
          field_simp [hz_neg.ne]
        have h3 : z⁻¹ < 0 := inv_neg''.mpr hz_neg
        linarith
      have hsub := intermediate_value_Icc' hy₁_pos.le (hH₃_cont.mono Icc_subset_Ici_self)
      rw [hH₃_0] at hsub
      obtain ⟨y, hy_icc, hy_eq⟩ := hsub ⟨hH₃_y₁, hx⟩
      exact ⟨y, hy_icc.1, hy_eq⟩
  choose! f₃ hf₃_mem hf₃_inv using hH₃_surj
  have hf₃_z : f₃ z = 0 := by
    apply hH₃_anti.injOn (hf₃_mem z self_mem_Iic) self_mem_Ici
    rw [hf₃_inv z self_mem_Iic, hH₃_0]
  have hf₃_cont : ContinuousOn f₃ (Iic z) :=
    continuousOn_inv_of_strictAntiOn ordConnected_Ici hH₃_anti hf₃_mem hf₃_inv
  have hf₃_deriv : ∀ x ∈ Iic z, HasDerivWithinAt f₃ (f₂ (f₃ x)) (Iic z) x := by
    intro x hx
    have hy_mem := hf₃_mem x hx
    have hne : (f₂ (f₃ x))⁻¹ ≠ 0 :=
      inv_ne_zero (lt_of_le_of_lt (hf₂_mem (f₃ x) hy_mem).2 hy₀_strict.2).ne
    simpa [inv_inv] using hasDerivWithinAt_inv_of_left_inv
      (hH₃_deriv (f₃ x) hy_mem) hne (hf₃_cont x hx) hf₃_mem hf₃_inv hx rfl
  -- Step 5: glue f₃, f₁, f₀, f₂ into global f : ℝ → ℝ
  set f := fun x : ℝ =>
    if x ≤ z then f₃ x
    else if x ≤ xL then f₁ x
    else if x ≤ 0 then f₀ x
    else f₂ x
  have hf_le_z : ∀ x ≤ z, f x = f₃ x := fun x hx => if_pos hx
  have hf_Icc_z_xL : ∀ x ∈ Icc z xL, f x = f₁ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · simp [f, hf₃_z, hf₁_z]
    · simp [f, not_le.mpr hgt, hx.2]
  have hf_J : ∀ x ∈ J a, f x = f₀ x := by
    intro x hx
    have hx' : xL ≤ x ∧ x ≤ 0 := hx
    have hgt_z : z < x := lt_of_lt_of_le hz_lt_xL hx'.1
    rcases eq_or_lt_of_le hx'.1 with rfl | hgt_xL
    · simp [f, not_le.mpr hz_lt_xL, hf₁_xL, yL]
    · simp [f, not_le.mpr hgt_z, not_le.mpr hgt_xL, hx'.2]
  have hf_Ici_0 : ∀ x ≥ 0, f x = f₂ x := by
    intro x hx
    have hgt_z : z < x := lt_of_lt_of_le hz_neg hx
    have hgt_xL : xL < x := lt_of_lt_of_le (by linarith [ha.2]) hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp [f, not_le.mpr hz_neg, not_le.mpr (show xL < 0 by linarith [ha.2]), hf₂_0, y₀]
    · simp [f, not_le.mpr hgt_z, not_le.mpr hgt_xL, not_le.mpr hpos]
  have hf_mid_eq : ∀ x ∈ Icc z 0, f x = f_mid x := by
    intro x hx
    rcases le_or_gt x xL with hle | hgt
    · rw [hf_Icc_z_xL x ⟨hx.1, hle⟩, hf_mid_le x hle]
    · rw [hf_J x ⟨hgt.le, hx.2⟩, hf_mid_ge x hgt.le]
  have hfa : f a = a := by rw [hf_J a (center_mem ha), hgood.1]
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f (f x)) x := by
    intro x
    have hxL_lt_0 : xL < 0 := by linarith [ha.2]
    rcases lt_trichotomy x z with hx_lt_z | rfl | hx_gt_z
    · have h1 : HasDerivWithinAt f (f₂ (f₃ x)) (Iic z) x :=
        (hf₃_deriv x hx_lt_z.le).congr (fun u hu => hf_le_z u hu) (hf_le_z x hx_lt_z.le)
      have h2 : HasDerivAt f (f₂ (f₃ x)) x := h1.hasDerivAt (Iic_mem_nhds hx_lt_z)
      have hf3_nonneg : 0 ≤ f₃ x := hf₃_mem x hx_lt_z.le
      have hff : f (f x) = f₂ (f₃ x) := by rw [hf_le_z x hx_lt_z.le, hf_Ici_0 _ hf3_nonneg]
      rwa [hff]
    · have hl : HasDerivWithinAt f y₀ (Iic z) z := by
        have h1 := (hf₃_deriv z self_mem_Iic).congr (fun u hu => hf_le_z u hu) (hf_le_z z le_rfl)
        rwa [hf₃_z, hf₂_0] at h1
      have hr : HasDerivWithinAt f y₀ (Ici z) z := by
        have h1 := (hf₁_deriv z (left_mem_Icc.mpr hz_lt_xL.le)).congr
          (fun u hu => hf_Icc_z_xL u hu) (hf_Icc_z_xL z (left_mem_Icc.mpr hz_lt_xL.le))
        rw [hf₁_z] at h1
        exact hasDerivWithinAt_Ici_of_Icc hz_lt_xL h1
      have hff : f (f z) = y₀ := by rw [hf_le_z z le_rfl, hf₃_z, hf_J 0 h0_mem]
      rw [hff]
      exact hasDerivAt_of_Iic_Ici hl hr
    · rcases lt_trichotomy x xL with hx_lt_xL | rfl | hx_gt_xL
      · have h1 : HasDerivWithinAt f (f₀ (f₁ x)) (Icc z xL) x :=
          (hf₁_deriv x ⟨hx_gt_z.le, hx_lt_xL.le⟩).congr
            (fun u hu => hf_Icc_z_xL u hu) (hf_Icc_z_xL x ⟨hx_gt_z.le, hx_lt_xL.le⟩)
        have h2 : HasDerivAt f (f₀ (f₁ x)) x := hasDerivAt_of_Icc ⟨hx_gt_z, hx_lt_xL⟩ h1
        have hf1_J : f₁ x ∈ J a := by
          have hm := hf₁_mem x ⟨hx_gt_z.le, hx_lt_xL.le⟩
          exact ⟨le_trans hyL_strict.1.le hm.1, hm.2⟩
        have hff : f (f x) = f₀ (f₁ x) := by
          rw [hf_Icc_z_xL x ⟨hx_gt_z.le, hx_lt_xL.le⟩, hf_J _ hf1_J]
        rwa [hff]
      · have hl : HasDerivWithinAt f (f₀ yL) (Iic xL) xL := by
          have h1 := (hf₁_deriv xL (right_mem_Icc.mpr hz_lt_xL.le)).congr
            (fun u hu => hf_Icc_z_xL u hu) (hf_Icc_z_xL xL (right_mem_Icc.mpr hz_lt_xL.le))
          rw [hf₁_xL] at h1
          exact hasDerivWithinAt_Iic_of_Icc hz_lt_xL h1
        have hr : HasDerivWithinAt f (f₀ yL) (Ici xL) xL := by
          have h1 := (hderiv₀ xL hxL_mem).congr (fun u hu => hf_J u hu) (hf_J xL hxL_mem)
          exact hasDerivWithinAt_Ici_of_Icc hxL_lt_0 h1
        have hff : f (f xL) = f₀ yL := by
          rw [hf_J xL hxL_mem, hf_J yL ⟨hyL_strict.1.le, hyL_strict.2.le⟩]
        rw [hff]
        exact hasDerivAt_of_Iic_Ici hl hr
      · rcases lt_trichotomy x 0 with hx_lt_0 | rfl | hx_gt_0
        · have h1 : HasDerivWithinAt f (f₀ (f₀ x)) (J a) x :=
            (hderiv₀ x ⟨hx_gt_xL.le, hx_lt_0.le⟩).congr
              (fun u hu => hf_J u hu) (hf_J x ⟨hx_gt_xL.le, hx_lt_0.le⟩)
          have h2 : HasDerivAt f (f₀ (f₀ x)) x := hasDerivAt_of_Icc ⟨hx_gt_xL, hx_lt_0⟩ h1
          have hff : f (f x) = f₀ (f₀ x) := by
            rw [hf_J x ⟨hx_gt_xL.le, hx_lt_0.le⟩, hf_J _ (hgood.2.1 ⟨hx_gt_xL.le, hx_lt_0.le⟩)]
          rwa [hff]
        · have hl : HasDerivWithinAt f (f₀ y₀) (Iic 0) 0 := by
            have h1 := (hderiv₀ 0 h0_mem).congr (fun u hu => hf_J u hu) (hf_J 0 h0_mem)
            exact hasDerivWithinAt_Iic_of_Icc hxL_lt_0 h1
          have hr : HasDerivWithinAt f (f₀ y₀) (Ici 0) 0 := by
            have h1 := (hf₂_deriv 0 self_mem_Ici).congr (fun u hu => hf_Ici_0 u hu) (hf_Ici_0 0 le_rfl)
            rw [hf₂_0, hf_mid_ge y₀ hy₀_strict.1.le] at h1
            exact h1
          have hff : f (f 0) = f₀ y₀ := by
            rw [hf_J 0 h0_mem, hf_J y₀ ⟨hy₀_strict.1.le, hy₀_strict.2.le⟩]
          rw [hff]
          exact hasDerivAt_of_Iic_Ici hl hr
        · have h1 : HasDerivWithinAt f (f_mid (f₂ x)) (Ici 0) x :=
            (hf₂_deriv x hx_gt_0.le).congr (fun u hu => hf_Ici_0 u hu) (hf_Ici_0 x hx_gt_0.le)
          have h2 : HasDerivAt f (f_mid (f₂ x)) x := h1.hasDerivAt (Ici_mem_nhds hx_gt_0)
          have hf2_mem' := hf₂_mem x hx_gt_0.le
          have hff : f (f x) = f_mid (f₂ x) := by
            rw [hf_Ici_0 x hx_gt_0.le, hf_mid_eq _ ⟨hf2_mem'.1.le, le_trans hf2_mem'.2 hy₀_strict.2.le⟩]
          rwa [hff]
  refine ⟨f, hfa, hf_deriv, ?_⟩
  intro n x hx
  rw [hf_J x hx]
  exact herr n x hx

/-! Section D: Global uniqueness for a ∈ (-1/2, 0) -/

private lemma eq_loc_of_fix_in_Ioo {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) {f g : ℝ → ℝ}
    (hfa : f a = a) (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x)
    (hga : g a = a) (hg : ∀ x : ℝ, HasDerivAt g (g (g x)) x) :
    ∃ δ > 0, ∀ x ∈ Icc (a - δ) (a + δ), f x = g x := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hff_a : f (f a) = a := by rw [hfa, hfa]
  have hgg_a : g (g a) = a := by rw [hga, hga]
  have hε_pos : (0 : ℝ) < 1 / 2 + a := by linarith [ha.1]
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.continuousAt_iff.mp ((hcf.comp hcf).continuousAt (x := a)) (1 / 2 + a) hε_pos
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.continuousAt_iff.mp ((hcg.comp hcg).continuousAt (x := a)) (1 / 2 + a) hε_pos
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) (1 / 4 : ℝ)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ₁)
  have hδ_lt2 : δ < δ₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ₂)
  have hf'_le : ∀ x ∈ Icc (a - δ) (a + δ), |f (f x)| ≤ 1 / 2 := by
    intro x hx
    have hd : dist x a < δ₁ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := hδ₁_prop hd
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hff_a, abs_lt] at h1
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2, ha.2]⟩
  have hg'_le : ∀ x ∈ Icc (a - δ) (a + δ), |g (g x)| ≤ 1 / 2 := by
    intro x hx
    have hd : dist x a < δ₂ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := hδ₂_prop hd
    rw [Real.dist_eq, Function.comp_apply, Function.comp_apply, hgg_a, abs_lt] at h1
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2, ha.2]⟩
  have hf_lip : ∀ x ∈ Icc (a - δ) (a + δ), ∀ y ∈ Icc (a - δ) (a + δ),
      |f x - f y| ≤ (1 / 2 : ℝ) * |x - y| := by
    intro x hx y hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hlt
        hcf.continuousOn (fun t _ => hf t)
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hx.1, hc.1], by linarith [hy.2, hc.2]⟩
      have h1 : f y - f x = f (f c) * (y - x) := ((eq_div_iff (by linarith : y - x ≠ 0)).mp hslope).symm
      rw [abs_sub_comm, h1, abs_mul, abs_sub_comm]
      nlinarith [hf'_le c hc_mem, abs_nonneg (x - y)]
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hgt
        hcf.continuousOn (fun t _ => hf t)
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hy.1, hc.1], by linarith [hx.2, hc.2]⟩
      have h1 : f x - f y = f (f c) * (x - y) := ((eq_div_iff (by linarith : x - y ≠ 0)).mp hslope).symm
      rw [h1, abs_mul]
      nlinarith [hf'_le c hc_mem, abs_nonneg (x - y)]
  have hf_maps : ∀ x ∈ Icc (a - δ) (a + δ), f x ∈ Icc (a - δ) (a + δ) := by
    intro x hx
    have h1 := hf_lip x hx a ⟨by linarith, by linarith⟩
    rw [hfa] at h1
    have h2 : |x - a| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 : |f x - a| ≤ δ := by linarith
    exact ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩
  have hg_maps : ∀ x ∈ Icc (a - δ) (a + δ), g x ∈ Icc (a - δ) (a + δ) := by
    intro x hx
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => g (g t)) hlt
        hcg.continuousOn (fun t _ => hg t)
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩
      have h1 : g a - g x = g (g c) * (a - x) := ((eq_div_iff (by linarith : a - x ≠ 0)).mp hslope).symm
      have h2 := hg'_le c hc_mem
      rw [abs_le] at h2
      constructor <;> nlinarith [hx.1, hga]
    · rw [hga]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => g (g t)) hgt
        hcg.continuousOn (fun t _ => hg t)
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hc.1], by linarith [hx.2, hc.2]⟩
      have h1 : g x - g a = g (g c) * (x - a) := ((eq_div_iff (by linarith : x - a ≠ 0)).mp hslope).symm
      have h2 := hg'_le c hc_mem
      rw [abs_le] at h2
      constructor <;> nlinarith [hx.2, hga]
  refine ⟨δ, hδ_pos, ?_⟩
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨a, by linarith, by linarith⟩ : (Icc (a - δ) (a + δ)).Nonempty) (hcf.sub hcg).abs.continuousOn
  set D := |f x₀ - g x₀|
  have hD_le : ∀ t ∈ Icc (a - δ) (a + δ), |f t - g t| ≤ D := fun t ht => hmax ht
  have hD_contract : D ≤ (3 / 2 : ℝ) * D * δ := by
    rcases lt_trichotomy x₀ a with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t)
        (fun t => f (f t) - g (g t)) hlt (hcf.sub hcg).continuousOn
        (fun t _ => (hf t).sub (hg t))
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hx₀.1, hc.1], by linarith [hc.2]⟩
      have h1 : -(f x₀ - g x₀) = (f (f c) - g (g c)) * (a - x₀) := by
        have h2 : (f a - g a) - (f x₀ - g x₀) = (f (f c) - g (g c)) * (a - x₀) :=
          ((eq_div_iff (by linarith : a - x₀ ≠ 0)).mp hslope).symm
        linarith [hfa, hga]
      have hff_gg : |f (f c) - g (g c)| ≤ (3 / 2 : ℝ) * D := by
        have h2 := abs_sub_le (f (f c)) (f (g c)) (g (g c))
        have h3 := hf_lip (f c) (hf_maps c hc_mem) (g c) (hg_maps c hc_mem)
        have h4 := hD_le c hc_mem
        have h5 := hD_le (g c) (hg_maps c hc_mem)
        linarith
      have hD_eq : D = |f (f c) - g (g c)| * (a - x₀) := by
        show |f x₀ - g x₀| = _
        rw [← abs_neg, h1, abs_mul, abs_of_pos (by linarith : 0 < a - x₀)]
      nlinarith [abs_nonneg (f (f c) - g (g c)), hx₀.1]
    · simp [D, hfa, hga]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t)
        (fun t => f (f t) - g (g t)) hgt (hcf.sub hcg).continuousOn
        (fun t _ => (hf t).sub (hg t))
      have hc_mem : c ∈ Icc (a - δ) (a + δ) := ⟨by linarith [hc.1], by linarith [hx₀.2, hc.2]⟩
      have h1 : f x₀ - g x₀ = (f (f c) - g (g c)) * (x₀ - a) := by
        have h2 : (f x₀ - g x₀) - (f a - g a) = (f (f c) - g (g c)) * (x₀ - a) :=
          ((eq_div_iff (by linarith : x₀ - a ≠ 0)).mp hslope).symm
        linarith [hfa, hga]
      have hff_gg : |f (f c) - g (g c)| ≤ (3 / 2 : ℝ) * D := by
        have h2 := abs_sub_le (f (f c)) (f (g c)) (g (g c))
        have h3 := hf_lip (f c) (hf_maps c hc_mem) (g c) (hg_maps c hc_mem)
        have h4 := hD_le c hc_mem
        have h5 := hD_le (g c) (hg_maps c hc_mem)
        linarith
      have hD_eq : D = |f (f c) - g (g c)| * (x₀ - a) := by
        show |f x₀ - g x₀| = _
        rw [h1, abs_mul, abs_of_pos (by linarith : 0 < x₀ - a)]
      nlinarith [abs_nonneg (f (f c) - g (g c)), hx₀.2]
  have hD0 : D = 0 := by nlinarith [abs_nonneg (f x₀ - g x₀)]
  intro x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hD0 ▸ hD_le x hx))

private lemma eq_of_fix_in_Ioo {a : ℝ} (ha : a ∈ Ioo (-1 / 2 : ℝ) 0) {f g : ℝ → ℝ}
    (hfa : f a = a) (hf : ∀ x : ℝ, HasDerivAt f (f (f x)) x)
    (hga : g a = a) (hg : ∀ x : ℝ, HasDerivAt g (g (g x)) x) :
    f = g := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  -- Use global classification on both f and g
  have hf_nz : ¬ ∀ x, f x = 0 := fun h => by linarith [h a, hfa, ha.2]
  have hg_nz : ¬ ∀ x, g x = 0 := fun h => by linarith [h a, hga, ha.2]
  obtain ⟨hf_anti, _, zf, af, hzf_lt, hzf_af, haf_lt, hfz, hfaf, hfz_all, _, _, hf_int⟩ :=
    (classify_all hf).resolve_left hf_nz
  obtain ⟨hg_anti, _, zg, ag, hzg_lt, hzg_ag, hag_lt, hgz, hgag, hgz_all, _, _, hg_int⟩ :=
    (classify_all hg).resolve_left hg_nz
  have haf_eq : af = a := by
    rcases lt_trichotomy af a with hlt | rfl | hgt
    · linarith [hf_anti hlt, hfaf, hfa]
    · rfl
    · linarith [hf_anti hgt, hfaf, hfa]
  have hag_eq : ag = a := by
    rcases lt_trichotomy ag a with hlt | rfl | hgt
    · linarith [hg_anti hlt, hgag, hga]
    · rfl
    · linarith [hg_anti hgt, hgag, hga]
  subst af; subst ag
  obtain ⟨δ, hδ_pos, hloc_eq⟩ := eq_loc_of_fix_in_Ioo ha hfa hf hga hg
  -- Helper: integral identity implies equality whenever f x, g x land in an interval where f = g
  have hinv_f_anti : StrictAntiOn (fun u => a + ∫ t in a..u, (f t)⁻¹) (Ioi zf) := by
    have hneg : ∀ t ∈ Ioi zf, f t < 0 := fun t ht => by rw [← hfz]; exact hf_anti ht
    have hcont_inv : ContinuousOn (fun t => (f t)⁻¹) (Ioi zf) :=
      hcf.continuousOn.inv₀ fun t ht => (hneg t ht).ne
    exact strictAntiOn_integral_neg ordConnected_Ioi hcont_inv hzf_af
      fun t ht => inv_neg''.mpr (hneg t ht)
  have heq_from_int : ∀ x : ℝ, (∀ t ∈ uIcc a (g x), f t = g t) → f x = g x := by
    intro x hfg
    have h1 : a + ∫ t in a..(f x), (f t)⁻¹ = a + ∫ t in a..(g x), (f t)⁻¹ := by
      have hcongr : ∫ t in a..(g x), (g t)⁻¹ = ∫ t in a..(g x), (f t)⁻¹ :=
        intervalIntegral.integral_congr fun t ht => by rw [hfg t ht]
      rw [← hcongr, ← hf_int x, ← hg_int x]
    have hgx_gt : zf < g x := by
      by_contra hle
      push Not at hle
      have hzf_mem : zf ∈ uIcc a (g x) := by
        rw [uIcc_of_ge (le_trans hle hzf_af.le)]
        exact ⟨hle, hzf_af.le⟩
      have hgzf : g zf = 0 := by rw [← hfg zf hzf_mem, hfz]
      have hzg_eq : zg = zf := by
        rcases lt_trichotomy zg zf with hlt | rfl | hgt
        · linarith [hg_anti hlt, hgz, hgzf]
        · rfl
        · linarith [hg_anti hgt, hgz, hgzf]
      linarith [hgz_all x]
    exact hinv_f_anti.injOn (hfz_all x) hgx_gt h1
  -- Step 2: extend globally using left/right maximal agreement sets
  set R := {v : ℝ | a ≤ v ∧ ∀ x ∈ Icc a v, f x = g x}
  set L := {u : ℝ | u ≤ a ∧ ∀ x ∈ Icc u a, f x = g x}
  have hR_ne : R.Nonempty := ⟨a + δ, by linarith, fun x hx => hloc_eq x ⟨by linarith [hx.1], hx.2⟩⟩
  have hL_ne : L.Nonempty := ⟨a - δ, by linarith, fun x hx => hloc_eq x ⟨hx.1, by linarith [hx.2]⟩⟩
  by_cases hR_bdd : BddAbove R
  · by_cases hL_bdd : BddBelow L
    · -- Both bounded: get finite c < a < d with f d ≤ c and f c ≥ d, then MVT contradiction!
      set d := sSup R
      set c := sInf L
      have hd_ge : a + δ ≤ d := le_csSup hR_bdd ⟨by linarith, fun x hx => hloc_eq x ⟨by linarith [hx.1], hx.2⟩⟩
      have hc_le : c ≤ a - δ := csInf_le hL_bdd ⟨by linarith, fun x hx => hloc_eq x ⟨hx.1, by linarith [hx.2]⟩⟩
      have heq_Ioo_R : ∀ x ∈ Ico a d, f x = g x := by
        intro x hx
        obtain ⟨v, hv_R, hv_gt⟩ := exists_lt_of_lt_csSup hR_ne hx.2
        exact hv_R.2 x ⟨hx.1, hv_gt.le⟩
      have heq_Ioc_L : ∀ x ∈ Ioc c a, f x = g x := by
        intro x hx
        obtain ⟨u, hu_L, hu_lt⟩ := exists_lt_of_csInf_lt hL_ne hx.1
        exact hu_L.2 x ⟨hu_lt.le, hx.2⟩
      have hfd_eq : f d = g d := by
        have hl : Tendsto (fun x => f x - g x) (𝓝[<] d) (𝓝 (f d - g d)) :=
          (hcf.sub hcg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h0 : f d - g d = 0 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : a < d))] with t ht1 ht2
          exact (sub_eq_zero.mpr (heq_Ioo_R t ⟨ht2.le, ht1⟩)).symm))
        linarith
      have hfc_eq : f c = g c := by
        have hl : Tendsto (fun x => f x - g x) (𝓝[>] c) (𝓝 (f c - g c)) :=
          (hcf.sub hcg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h0 : f c - g c = 0 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : c < a))] with t ht1 ht2
          exact (sub_eq_zero.mpr (heq_Ioc_L t ⟨ht1, ht2.le⟩)).symm))
        linarith
      have heq_cd : ∀ x ∈ Icc c d, f x = g x := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · exact hfc_eq
        · rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact hfd_eq
          · rcases le_or_gt x a with hle | hgt'
            · exact heq_Ioc_L x ⟨hgt, hle⟩
            · exact heq_Ioo_R x ⟨hgt'.le, hlt⟩
      have hfd_le_c : f d ≤ c := by
        by_contra hgt
        push Not at hgt
        have hopen : IsOpen {x : ℝ | c < g x} := isOpen_Ioi.preimage hcg
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen d (show c < g d by rw [← hfd_eq]; exact hgt)
        have hmem_R : d + ε / 2 ∈ R := by
          refine ⟨by linarith, fun x hx => ?_⟩
          rcases le_or_gt x d with hle | hgt'
          · exact heq_cd x ⟨by linarith [hx.1], hle⟩
          · apply heq_from_int x
            intro t ht
            have hdist : dist x d < ε := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt')]; linarith [hx.2]
            have hgx_gt : c < g x := hball hdist
            have hgx_lt : g x < a := by rw [← hga]; exact hg_anti (by linarith)
            rw [uIcc_of_ge hgx_lt.le] at ht
            exact heq_cd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [le_csSup hR_bdd hmem_R]
      have hfc_ge_d : d ≤ f c := by
        by_contra hlt
        push Not at hlt
        have hopen : IsOpen {x : ℝ | g x < d} := isOpen_Iio.preimage hcg
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen c (show g c < d by rw [← hfc_eq]; exact hlt)
        have hmem_L : c - ε / 2 ∈ L := by
          refine ⟨by linarith, fun x hx => ?_⟩
          rcases le_or_gt c x with hle | hlt'
          · exact heq_cd x ⟨hle, by linarith [hx.2]⟩
          · apply heq_from_int x
            intro t ht
            have hdist : dist x c < ε := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt')]; linarith [hx.1]
            have hgx_lt : g x < d := hball hdist
            have hgx_gt : a < g x := by rw [← hga]; exact hg_anti (by linarith)
            rw [uIcc_of_le hgx_gt.le] at ht
            exact heq_cd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [csInf_le hL_bdd hmem_L]
      -- MVT contradiction: (-f' ξ₁) * (-f' ξ₂) ≥ 1, yet < (3/2) * (1/2) < 1
      have hca : c < a := by linarith
      have had : a < d := by linarith
      obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hca
        hcf.continuousOn (fun t _ => hf t)
      obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) had
        hcf.continuousOn (fun t _ => hf t)
      have hprod_ge : 1 ≤ (-f (f ξ₁)) * (-f (f ξ₂)) := by
        have h1 : (d - a) / (a - c) ≤ -f (f ξ₁) := by
          rw [hslope₁, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [hfa]) (by linarith)
        have h2 : (a - c) / (d - a) ≤ -f (f ξ₂) := by
          rw [hslope₂, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [hfa]) (by linarith)
        have h3 : ((d - a) / (a - c)) * ((a - c) / (d - a)) = 1 := by
          field_simp [show a - c ≠ 0 by linarith, show d - a ≠ 0 by linarith]
        have hp1 : 0 ≤ (d - a) / (a - c) := div_nonneg (by linarith) (by linarith)
        have hp2 : 0 ≤ (a - c) / (d - a) := div_nonneg (by linarith) (by linarith)
        nlinarith [mul_le_mul h1 h2 hp2 (le_trans hp1 h1)]
      -- Bound -f (f ξ₂) < 1/2 using StrictMono (deriv f)
      have hderiv_mono : StrictMono (deriv f) := by
        apply strictMono_of_deriv_pos
        intro x
        rw [(hasDerivAt_second hf x).deriv]
        have hneg_all : ∀ u, f (f u) < 0 := fun u => by rw [← hfz]; exact hf_anti (hfz_all u)
        exact mul_pos_of_neg_of_neg (hneg_all (f x)) (hneg_all x)
      have hξ₂_bound : -f (f ξ₂) < 1 / 2 := by
        have h1 : deriv f a < deriv f ξ₂ := hderiv_mono hξ₂.1
        rw [(hf a).deriv, (hf ξ₂).deriv, hfa, hfa] at h1
        linarith [ha.1]
      -- Bound -f (f ξ₁) < 3/2 using zf > a - 1 > -3/2
      have hzf_gt : a - 1 < zf := by
        obtain ⟨c₀, hc₀, hslope₀⟩ := exists_hasDerivAt_eq_slope f (fun t => f (f t)) hzf_af
          hcf.continuousOn (fun t _ => hf t)
        have h1 : deriv f c₀ < deriv f a := hderiv_mono hc₀.2
        rw [(hf c₀).deriv, (hf a).deriv, hfa, hfa] at h1
        have h2 : a = f (f c₀) * (a - zf) := by
          have h3 := ((eq_div_iff (by linarith : a - zf ≠ 0)).mp hslope₀).symm
          linarith [hfa, hfz]
        nlinarith [ha.2]
      have hξ₁_bound : -f (f ξ₁) < 3 / 2 := by
        have h1 : zf < f (f ξ₁) := hfz_all (f ξ₁)
        linarith [ha.1]
      have hξ₁_pos : 0 < -f (f ξ₁) := by
        have : f (f ξ₁) < 0 := by rw [← hfz]; exact hf_anti (hfz_all ξ₁)
        linarith
      have hξ₂_pos : 0 < -f (f ξ₂) := by
        have : f (f ξ₂) < 0 := by rw [← hfz]; exact hf_anti (hfz_all ξ₂)
        linarith
      nlinarith
    · -- L not bounded below => f = g on (-∞, a], hence everywhere!
      have heq_le : ∀ x ≤ a, f x = g x := by
        intro x hx
        rw [not_bddBelow_iff] at hL_bdd
        obtain ⟨u, hu_L, hu_lt⟩ := hL_bdd x
        exact hu_L.2 x ⟨hu_lt.le, hx⟩
      funext x
      rcases le_or_gt x a with hle | hgt
      · exact heq_le x hle
      · apply heq_from_int x
        intro t ht
        have hgx_lt : g x < a := by rw [← hga]; exact hg_anti hgt
        rw [uIcc_of_ge hgx_lt.le] at ht
        exact heq_le t ht.2
  · -- R not bounded above => f = g on [a, ∞), hence everywhere!
    have heq_ge : ∀ x ≥ a, f x = g x := by
      intro x hx
      rw [not_bddAbove_iff] at hR_bdd
      obtain ⟨v, hv_R, hv_gt⟩ := hR_bdd x
      exact hv_R.2 x ⟨hx, hv_gt.le⟩
    funext x
    rcases le_or_gt a x with hge | hlt
    · exact heq_ge x hge
    · apply heq_from_int x
      intro t ht
      have hgx_gt : a < g x := by rw [← hga]; exact hg_anti hlt
      rw [uIcc_of_le hgx_gt.le] at ht
      exact heq_ge t ht.1

theorem main_proof :
    (∀ a ∈ Set.Ioo (-1 / 2 : ℝ) 0,
      ∃! f : ℝ → ℝ, f a = a ∧ ∀ x : ℝ, HasDerivAt f (f (f x)) x) ∧
    (∀ a ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ f : ℝ → ℝ,
      f a = a → (∀ x : ℝ, HasDerivAt f (f (f x)) x) →
        ∀ n : ℕ, ∀ x ∈ Set.Icc (2 * a) 0,
          |picard a n x - f x| ≤ (2 * a ^ 2 - a) ^ n) ∧
    (∀ f : ℝ → ℝ, (∀ x : ℝ, HasDerivAt f (f (f x)) x) →
      (∀ x : ℝ, f x = 0) ∨
      (StrictAnti f ∧ StrictConvexOn ℝ Set.univ f ∧
        ∃ z a : ℝ, z < -1 ∧ z < a ∧ a < 0 ∧ f z = 0 ∧ f a = a ∧
          (∀ x : ℝ, z < f x) ∧
          Filter.Tendsto f Filter.atTop (nhds z) ∧
          Filter.Tendsto f Filter.atBot Filter.atTop ∧
          (∀ x : ℝ, x = a + ∫ t in a..(f x), (f t)⁻¹))) := by
  refine ⟨?_, ?_, fun f hf => classify_all hf⟩
  · intro a ha
    obtain ⟨f, hfa, hf, _⟩ := exists_global_solution ha
    exact ⟨f, ⟨hfa, hf⟩, fun g ⟨hga, hg⟩ => (eq_of_fix_in_Ioo ha hfa hf hga hg).symm⟩
  · intro a ha f hfa hf
    obtain ⟨f₀, hf₀a, hf₀, herr⟩ := exists_global_solution ha
    have heq : f = f₀ := eq_of_fix_in_Ioo ha hfa hf hf₀a hf₀
    subst heq
    exact herr

end OMA.P_mo_234984_c3

theorem OMA.solution : type_of% @OMA.S_mo_234984_c3.main :=
  OMA.P_mo_234984_c3.main_proof
