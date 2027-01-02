import OMAStatements.S_mo_368321_c3

/-!
# Proof for `mo-368321-c3`

Proves `OMA.S_mo_368321_c3.main`, giving the complete answer to MathOverflow
368321 (where `SmoothBoundary` and the diagonal distributional trace follow
`mo-368321-c2`).

1. If `U` meets the diagonal `{(x, x) | x ∈ ℝ}`, any `C¹`-in-time, `C²`-in-space
   solution `φ` yields a positive heat-equation solution `v = exp φ` on a small
   rectangle `[a, b] × [c, d] ⊆ U`. Testing against the first Dirichlet
   eigenfunction `sin (π (x - a) / (b - a))` shows `t ↦ exp (λ t) ∫ v e₁` is
   monotone increasing, giving a uniform `L¹` bound on `exp φ` near `t = 0⁺`.
   Combining this with `s ≤ exp s / A + log A` on thin diagonal strips
   contradicts `lim_{t → 0⁺} φ = δ(x - y)`.
2. If `U` is nonempty and disjoint from the diagonal, we build two distinct
   `C^∞` solutions on `(0, ∞) × ℝ²` using the Cole-Hopf solution
   `log (1 + t^(-1/2) exp (-(x - x*)² / (4 t)))` (with smooth cutoffs and a
   1D heat-kernel trace along the diagonal when `closure U` is disjoint from
   the diagonal).
3. Parts 1 and 2 yield the exact characterization of uniqueness and a concrete
   disk counterexample refuting unconditional uniqueness.
-/

namespace OMA.P_mo_368321_c3

open Filter Set MeasureTheory
open scoped Topology ContDiff
open OMA.S_mo_368321_c3

/-! ### Part 1: Nonexistence when `U` meets the diagonal -/

private lemma sin_ge_half_of_mem_Icc {θ : ℝ}
    (h1 : Real.pi / 4 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.sin θ := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsin4 : (1 / 2 : ℝ) ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    linarith
  by_cases hle : θ ≤ Real.pi / 2
  · exact hsin4.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hle h1)
  · push Not at hle
    have hsym : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
    rw [hsym]
    exact hsin4.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith) (by linarith))

private lemma mul_le_exp_div_add_log {s c A : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hA : 1 ≤ A) :
    s * c ≤ Real.exp s / A + Real.log A := by
  have hApos : 0 < A := by linarith
  have hlog0 : 0 ≤ Real.log A := Real.log_nonneg hA
  by_cases hs : s ≤ 0
  · have h1 : s * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs hc0
    have h2 : 0 ≤ Real.exp s / A + Real.log A := by positivity
    linarith
  · push Not at hs
    have h1 : s * c ≤ s := by nlinarith
    have h2 : s - Real.log A + 1 ≤ Real.exp (s - Real.log A) := by
      linarith [Real.add_one_le_exp (s - Real.log A)]
    have h3 : Real.exp (s - Real.log A) = Real.exp s / A := by
      rw [Real.exp_sub, Real.exp_log hApos]
    linarith

private lemma no_solution_of_diag {U : Set (ℝ × ℝ)} {T : ℝ}
    (hU : IsOpen U) (hT : 0 < T) {x₀ : ℝ} (hx₀ : (x₀, x₀) ∈ U)
    {φ : ℝ → ℝ × ℝ → ℝ} (hφ : IsSolution U T φ) : False := by
  rcases hφ with ⟨hcont, hC1t, hcont_dt, hC2x, hpde, _hbdry, hdelta⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hU (x₀, x₀) hx₀
  set r : ℝ := ε₀ / 4
  have hr : 0 < r := by positivity
  set a : ℝ := x₀ - 2 * r
  set b : ℝ := x₀ + 2 * r
  set c : ℝ := x₀ - r
  set d : ℝ := x₀ + r
  have hab : a < b := by dsimp [a, b]; linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hrect : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, (x, y) ∈ U := by
    intro x hx y hy
    dsimp [a, b] at hx
    dsimp [c, d] at hy
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx' : |x - x₀| ≤ 2 * r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : |y - x₀| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hmax : max |x - x₀| |y - x₀| ≤ 2 * r := max_le hx' (by linarith)
    dsimp [r] at hmax ⊢
    linarith
  let v : ℝ → ℝ → ℝ → ℝ := fun t x y => Real.exp (φ t (x, y))
  let e1 : ℝ → ℝ := fun x => Real.sin (Real.pi * (x - a) / (b - a))
  let lam : ℝ := (Real.pi / (b - a)) ^ 2
  let I : ℝ → ℝ → ℝ := fun y t => ∫ x in a..b, v t x y * e1 x
  have he1_cont : Continuous e1 := by
    dsimp [e1]
    fun_prop
  have he1_nonneg : ∀ x ∈ Icc a b, 0 ≤ e1 x := by
    intro x hx
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx.1)) hba.le
    · rw [div_le_iff₀ hba]
      nlinarith [Real.pi_pos, hx.2]
  have he1_d1 : ∀ x : ℝ,
      HasDerivAt e1 ((Real.pi / (b - a)) * Real.cos (Real.pi * (x - a) / (b - a))) x := by
    intro x
    have hlin : HasDerivAt (fun z => Real.pi * (z - a) / (b - a)) (Real.pi / (b - a)) x := by
      have h1 : HasDerivAt (fun z => z - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 := (h1.const_mul Real.pi).div_const (b - a)
      simpa [mul_one] using h2
    exact hlin.sin.congr_deriv (by ring)
  have he1_d2 : ∀ x : ℝ,
      HasDerivAt (fun z => (Real.pi / (b - a)) * Real.cos (Real.pi * (z - a) / (b - a)))
        (-lam * e1 x) x := by
    intro x
    have hlin : HasDerivAt (fun z => Real.pi * (z - a) / (b - a)) (Real.pi / (b - a)) x := by
      have h1 : HasDerivAt (fun z => z - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 := (h1.const_mul Real.pi).div_const (b - a)
      simpa [mul_one] using h2
    exact (hlin.cos.const_mul (Real.pi / (b - a))).congr_deriv (by dsimp [lam, e1]; ring)
  -- FTC identity for each t ∈ (0, T) and y ∈ [c, d]
  have hFTC : ∀ t ∈ Ioo 0 T, ∀ y ∈ Icc c d,
      0 ≤ ∫ x in a..b, (v t x y * deriv (fun s => φ s (x, y)) t + lam * v t x y) * e1 x := by
    intro t ht y hy
    let F : ℝ → ℝ := fun x =>
      (v t x y * deriv (fun z => φ t (z, y)) x) * e1 x -
        v t x y * ((Real.pi / (b - a)) * Real.cos (Real.pi * (x - a) / (b - a)))
    have hF_deriv : ∀ x ∈ uIcc a b,
        HasDerivAt F ((v t x y * deriv (fun s => φ s (x, y)) t + lam * v t x y) * e1 x) x := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have hxyU : (x, y) ∈ U := hrect x hx y hy
      have hφ_at : ContDiffAt ℝ 2 (φ t) (x, y) :=
        (hC2x t ht).contDiffAt (hU.mem_nhds hxyU)
      have hfx : ContDiffAt ℝ 2 (fun z => φ t (z, y)) x :=
        hφ_at.comp x (contDiffAt_id.prodMk contDiffAt_const)
      have hf1 : HasDerivAt (fun z => φ t (z, y)) (deriv (fun z => φ t (z, y)) x) x :=
        (hfx.differentiableAt (by norm_num)).hasDerivAt
      have hf2 : HasDerivAt (deriv (fun z => φ t (z, y)))
          (deriv (deriv (fun z => φ t (z, y))) x) x :=
        ((hfx.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
      have hv1 : HasDerivAt (fun z => v t z y)
          (v t x y * deriv (fun z => φ t (z, y)) x) x := by
        simpa [v] using hf1.exp
      have hv2 : HasDerivAt (fun z => v t z y * deriv (fun u => φ t (u, y)) z)
          (v t x y * deriv (fun s => φ s (x, y)) t) x := by
        have hm := hv1.mul hf2
        have hp := hpde t ht (x, y) hxyU
        exact hm.congr_deriv (by dsimp only at hp ⊢; rw [hp]; ring)
      exact ((hv2.mul (he1_d1 x)).sub (hv1.mul (he1_d2 x))).congr_deriv (by ring)
    have hcont_x : ContinuousOn (fun x => v t x y) (Icc a b) := by
      refine Real.continuous_exp.comp_continuousOn ?_
      exact hcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun x hx => ⟨ht, hrect x hx y hy⟩)
    have hcont_dt_x : ContinuousOn (fun x => deriv (fun s => φ s (x, y)) t) (Icc a b) := by
      exact hcont_dt.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        (fun x hx => ⟨ht, hrect x hx y hy⟩)
    have hF'_int : IntervalIntegrable
        (fun x => (v t x y * deriv (fun s => φ s (x, y)) t + lam * v t x y) * e1 x)
        volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab.le]
      exact ((hcont_x.mul hcont_dt_x).add (continuousOn_const.mul hcont_x)).mul he1_cont.continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int]
    have hFb : F b = (Real.pi / (b - a)) * v t b y := by
      dsimp [F, e1]
      rw [mul_div_cancel_right₀ _ hba.ne', Real.sin_pi, Real.cos_pi]
      ring
    have hFa : F a = -(Real.pi / (b - a)) * v t a y := by
      dsimp [F, e1]
      rw [sub_self, mul_zero, zero_div, Real.sin_zero, Real.cos_zero]
      ring
    rw [hFb, hFa]
    have hv_b : 0 < v t b y := Real.exp_pos _
    have hv_a : 0 < v t a y := Real.exp_pos _
    have hpi : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hba
    nlinarith
  -- Differentiate I y with respect to t on (0, T)
  have hI_deriv : ∀ y ∈ Icc c d, ∀ t₀ ∈ Ioo 0 T,
      HasDerivAt (I y) (∫ x in a..b, v t₀ x y * deriv (fun s => φ s (x, y)) t₀ * e1 x) t₀ := by
    intro y hy t₀ ht₀
    set δ : ℝ := min (t₀ / 2) ((T - t₀) / 2)
    have hδ : 0 < δ := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
    set s : Set ℝ := Metric.closedBall t₀ δ
    have hs_mem : s ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ hδ
    have hs_sub : s ⊆ Ioo 0 T := by
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      have h1 : |t - t₀| ≤ t₀ / 2 := ht.trans (min_le_left _ _)
      have h2 : |t - t₀| ≤ (T - t₀) / 2 := ht.trans (min_le_right _ _)
      exact ⟨by linarith [(abs_le.mp h1).1, ht₀.1], by linarith [(abs_le.mp h2).2, ht₀.2]⟩
    let G : ℝ → ℝ → ℝ := fun t x => v t x y * e1 x
    let G' : ℝ → ℝ → ℝ := fun t x => v t x y * deriv (fun u => φ u (x, y)) t * e1 x
    have hG'_cont : ContinuousOn (fun q : ℝ × ℝ => ‖G' q.1 q.2‖) (s ×ˢ Icc a b) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ => v q.1 q.2 y) (s ×ˢ Icc a b) := by
        refine Real.continuous_exp.comp_continuousOn ?_
        exact hcont.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          (fun q hq => ⟨hs_sub hq.1, hrect q.2 hq.2 y hy⟩)
      have h2 : ContinuousOn (fun q : ℝ × ℝ => deriv (fun u => φ u (q.2, y)) q.1)
          (s ×ˢ Icc a b) :=
        hcont_dt.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          (fun q hq => ⟨hs_sub hq.1, hrect q.2 hq.2 y hy⟩)
      have h3 : ContinuousOn (fun q : ℝ × ℝ => e1 q.2) (s ×ˢ Icc a b) :=
        (he1_cont.comp continuous_snd).continuousOn
      exact ((h1.mul h2).mul h3).norm
    have hcomp : IsCompact (s ×ˢ Icc a b) := (isCompact_closedBall t₀ δ).prod isCompact_Icc
    have hne : (s ×ˢ Icc a b).Nonempty :=
      ⟨(t₀, a), Metric.mem_closedBall_self hδ.le, left_mem_Icc.mpr hab.le⟩
    obtain ⟨qmax, hqmax_mem, hqmax⟩ := hcomp.exists_isMaxOn hne hG'_cont
    set B : ℝ := ‖G' qmax.1 qmax.2‖
    have hmeas_G : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (G t) (volume.restrict (uIoc a b)) := by
      filter_upwards [hs_mem] with t ht
      have hGt_cont : ContinuousOn (G t) (Icc a b) := by
        have hv_c : ContinuousOn (fun x => v t x y) (Icc a b) :=
          Real.continuous_exp.comp_continuousOn <| hcont.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            (fun x hx => ⟨hs_sub ht, hrect x hx y hy⟩)
        exact hv_c.mul he1_cont.continuousOn
      exact (hGt_cont.mono (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    have hint_G : IntervalIntegrable (G t₀) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab.le]
      have hv_c : ContinuousOn (fun x => v t₀ x y) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn <| hcont.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨ht₀, hrect x hx y hy⟩)
      exact hv_c.mul he1_cont.continuousOn
    have hmeas_G' : AEStronglyMeasurable (G' t₀) (volume.restrict (uIoc a b)) := by
      have hv_c : ContinuousOn (fun x => v t₀ x y) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn <| hcont.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨ht₀, hrect x hx y hy⟩)
      have hdt_c : ContinuousOn (fun x => deriv (fun u => φ u (x, y)) t₀) (Icc a b) :=
        hcont_dt.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨ht₀, hrect x hx y hy⟩)
      have hG't_cont : ContinuousOn (G' t₀) (Icc a b) :=
        (hv_c.mul hdt_c).mul he1_cont.continuousOn
      exact (hG't_cont.mono (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    have hbound : ∀ᵐ x ∂volume, x ∈ uIoc a b → ∀ t ∈ s, ‖G' t x‖ ≤ B := by
      filter_upwards with x hx t ht
      rw [uIoc_of_le hab.le] at hx
      exact hqmax (a := (t, x)) ⟨ht, Ioc_subset_Icc_self hx⟩
    have hdiff : ∀ᵐ x ∂volume, x ∈ uIoc a b → ∀ t ∈ s, HasDerivAt (fun u => G u x) (G' t x) t := by
      filter_upwards with x hx t ht
      rw [uIoc_of_le hab.le] at hx
      have hxyU : (x, y) ∈ U := hrect x (Ioc_subset_Icc_self hx) y hy
      have hφ_t : HasDerivAt (fun u => φ u (x, y)) (deriv (fun u => φ u (x, y)) t) t :=
        (((hC1t (x, y) hxyU).contDiffAt (isOpen_Ioo.mem_nhds (hs_sub ht))).differentiableAt
          (by norm_num)).hasDerivAt
      simpa [G, G', v] using hφ_t.exp.mul_const (e1 x)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_mem hmeas_G hint_G hmeas_G' hbound intervalIntegrable_const hdiff).2
  -- Monotonicity of t ↦ exp (lam * t) * I y t on (0, T)
  have hI_mono : ∀ y ∈ Icc c d, ∀ t ∈ Ioc 0 (T / 2),
      I y t ≤ Real.exp (lam * (T / 2)) * I y (T / 2) := by
    intro y hy t ht
    let H : ℝ → ℝ := fun s => Real.exp (lam * s) * I y s
    have hH_deriv : ∀ s ∈ Ioo 0 T,
        HasDerivAt H (Real.exp (lam * s) *
          ∫ x in a..b, (v s x y * deriv (fun u => φ u (x, y)) s + lam * v s x y) * e1 x) s := by
      intro s hs
      have hexp : HasDerivAt (fun u => Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
        simpa [mul_one] using ((hasDerivAt_id s).const_mul lam).exp
      have hmul := hexp.mul (hI_deriv y hy s hs)
      have hv_c : ContinuousOn (fun x => v s x y) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn <| hcont.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨hs, hrect x hx y hy⟩)
      have hdt_c : ContinuousOn (fun x => deriv (fun u => φ u (x, y)) s) (Icc a b) :=
        hcont_dt.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨hs, hrect x hx y hy⟩)
      have hi1 : IntervalIntegrable
          (fun x => v s x y * deriv (fun u => φ u (x, y)) s * e1 x) volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab.le]
        exact (hv_c.mul hdt_c).mul he1_cont.continuousOn
      have hi2 : IntervalIntegrable (fun x => lam * v s x y * e1 x) volume a b := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab.le]
        exact (continuousOn_const.mul hv_c).mul he1_cont.continuousOn
      have hcombine :
          (∫ x in a..b, (v s x y * deriv (fun u => φ u (x, y)) s + lam * v s x y) * e1 x) =
          (∫ x in a..b, v s x y * deriv (fun u => φ u (x, y)) s * e1 x) +
          lam * (∫ x in a..b, v s x y * e1 x) := by
        have hrew : (fun x => (v s x y * deriv (fun u => φ u (x, y)) s + lam * v s x y) * e1 x) =
            (fun x => v s x y * deriv (fun u => φ u (x, y)) s * e1 x + lam * v s x y * e1 x) := by
          ext x; ring
        rw [hrew, intervalIntegral.integral_add hi1 hi2]
        congr 1
        have hrew2 : (fun x => lam * v s x y * e1 x) = (fun x => lam * (v s x y * e1 x)) := by
          ext x; ring
        rw [hrew2, intervalIntegral.integral_const_mul]
      exact hmul.congr_deriv (by dsimp [I]; rw [hcombine]; ring)
    have hH_mono : MonotoneOn H (Ioo 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 T)
      · exact fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt
      · rw [interior_Ioo]
        exact fun s hs => (hH_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo]
        intro s hs
        rw [(hH_deriv s hs).deriv]
        exact mul_nonneg (Real.exp_pos _).le (hFTC s hs y hy)
    have ht_mem : t ∈ Ioo 0 T := ⟨ht.1, by linarith [ht.2]⟩
    have hT2_mem : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hle : H t ≤ H (T / 2) := hH_mono ht_mem hT2_mem ht.2
    have hI_nonneg : 0 ≤ I y t := by
      apply intervalIntegral.integral_nonneg hab.le
      intro x hx
      exact mul_nonneg (Real.exp_pos _).le (he1_nonneg x hx)
    have hexp_ge : 1 ≤ Real.exp (lam * t) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg (sq_nonneg _) ht.1.le
    calc I y t = 1 * I y t := (one_mul _).symm
      _ ≤ Real.exp (lam * t) * I y t := mul_le_mul_of_nonneg_right hexp_ge hI_nonneg
      _ = H t := rfl
      _ ≤ H (T / 2) := hle
  -- Uniform bound on I y (T / 2) over y ∈ [c, d]
  have hvT2_cont : ContinuousOn (fun p : ℝ × ℝ => v (T / 2) p.1 p.2) (Icc a b ×ˢ Icc c d) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp => ⟨⟨by linarith, by linarith⟩, hrect p.1 hp.1 p.2 hp.2⟩)
  have hne_rect : (Icc a b ×ˢ Icc c d).Nonempty :=
    ⟨(a, c), left_mem_Icc.mpr hab.le, left_mem_Icc.mpr (by dsimp [c, d]; linarith)⟩
  obtain ⟨pmax, _, hpmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne_rect hvT2_cont
  set Vmax : ℝ := v (T / 2) pmax.1 pmax.2
  have hVmax_nonneg : 0 ≤ Vmax := (Real.exp_pos _).le
  set C₀ : ℝ := Real.exp (lam * (T / 2)) * ((b - a) * Vmax)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hI_unif : ∀ t ∈ Ioc 0 (T / 2), ∀ y ∈ Icc c d, I y t ≤ C₀ := by
    intro t ht y hy
    have hT2_bound : I y (T / 2) ≤ (b - a) * Vmax := by
      have h1 : I y (T / 2) ≤ ∫ _x in a..b, Vmax := by
        apply intervalIntegral.integral_mono_on hab.le
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hab.le]
          have hvc : ContinuousOn (fun x => v (T / 2) x y) (Icc a b) :=
            hvT2_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun x hx => ⟨hx, hy⟩)
          exact hvc.mul he1_cont.continuousOn
        · exact intervalIntegrable_const
        · intro x hx
          have hle_v : v (T / 2) x y ≤ Vmax := hpmax (a := (x, y)) ⟨hx, hy⟩
          have hle_e : e1 x ≤ 1 := Real.sin_le_one _
          have hv_pos : 0 ≤ v (T / 2) x y := (Real.exp_pos _).le
          nlinarith
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
    exact (hI_mono y hy t ht).trans (mul_le_mul_of_nonneg_left hT2_bound (Real.exp_pos _).le)
  -- Uniform L¹ bound on v on Q_in = [c, d] × [x₀ - r/2, x₀ + r/2]
  set yL : ℝ := x₀ - r / 2
  set yR : ℝ := x₀ + r / 2
  have hyLR : yL < yR := by dsimp [yL, yR]; linarith
  have hac : a ≤ c := by dsimp [a, c]; linarith
  have hdb : d ≤ b := by dsimp [d, b]; linarith
  have hcyL : c ≤ yL := by dsimp [c, yL]; linarith
  have hyRd : yR ≤ d := by dsimp [yR, d]; linarith
  set Q_in : Set (ℝ × ℝ) := Icc c d ×ˢ Icc yL yR
  have hQ_sub : Q_in ⊆ U := by
    intro p hp
    exact hrect p.1 ⟨hac.trans hp.1.1, hp.1.2.trans hdb⟩
      p.2 ⟨hcyL.trans hp.2.1, hp.2.2.trans hyRd⟩
  set M : ℝ := 2 * C₀ * r
  have hM_nonneg : 0 ≤ M := by positivity
  have hv_L1 : ∀ t ∈ Ioc 0 (T / 2), ∫ p in Q_in, v t p.1 p.2 ≤ M := by
    intro t ht
    have ht_open : t ∈ Ioo 0 T := ⟨ht.1, by linarith [ht.2]⟩
    have hv_cont_Q : ContinuousOn (fun p : ℝ × ℝ => v t p.1 p.2) Q_in :=
      Real.continuous_exp.comp_continuousOn <| hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨ht_open, hQ_sub hp⟩)
    have hv_int_Q : IntegrableOn (fun p : ℝ × ℝ => v t p.1 p.2) Q_in volume :=
      hv_cont_Q.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod_eq : ∫ p in Q_in, v t p.1 p.2 =
        ∫ y in Icc yL yR, ∫ x in Icc c d, v t x y := by
      rw [Measure.volume_eq_prod]
      dsimp [Q_in]
      rw [← Measure.prod_restrict]
      exact integral_prod_symm (fun p : ℝ × ℝ => v t p.1 p.2)
        (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hv_int_Q)
    rw [hprod_eq]
    have hinner : ∀ y ∈ Icc yL yR, ∫ x in Icc c d, v t x y ≤ 2 * C₀ := by
      intro y hy
      have hycd : y ∈ Icc c d := ⟨hcyL.trans hy.1, hy.2.trans hyRd⟩
      have hcd_le : c ≤ d := by dsimp [c, d]; linarith
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd_le]
      have hv_cx : ContinuousOn (fun x => v t x y) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn <| hcont.comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          (fun x hx => ⟨ht_open, hrect x hx y hycd⟩)
      have hcd_sub_ab : Icc c d ⊆ Icc a b := fun x hx => ⟨hac.trans hx.1, hx.2.trans hdb⟩
      have hstep1 : ∫ x in c..d, v t x y ≤ ∫ x in c..d, 2 * (v t x y * e1 x) := by
        apply intervalIntegral.integral_mono_on hcd_le
        · exact (hv_cx.mono hcd_sub_ab).intervalIntegrable_of_Icc hcd_le
        · exact (continuousOn_const.mul ((hv_cx.mono hcd_sub_ab).mul he1_cont.continuousOn)).intervalIntegrable_of_Icc hcd_le
        · intro x hx
          have hθ1 : Real.pi / 4 ≤ Real.pi * (x - a) / (b - a) := by
            rw [div_le_div_iff₀ (by norm_num) hba]
            dsimp [a, b, c] at hx ⊢
            nlinarith [Real.pi_pos, hx.1]
          have hθ2 : Real.pi * (x - a) / (b - a) ≤ 3 * Real.pi / 4 := by
            rw [div_le_div_iff₀ hba (by norm_num)]
            dsimp [a, b, d] at hx ⊢
            nlinarith [Real.pi_pos, hx.2]
          have hsin := sin_ge_half_of_mem_Icc hθ1 hθ2
          have hvpos : 0 ≤ v t x y := (Real.exp_pos _).le
          nlinarith
      have hstep2 : ∫ x in c..d, v t x y * e1 x ≤ I y t := by
        dsimp [I]
        rw [intervalIntegral.integral_of_le hcd_le, intervalIntegral.integral_of_le hab.le]
        apply setIntegral_mono_set
        · exact (hv_cx.mul he1_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact mul_nonneg (Real.exp_pos _).le (he1_nonneg x (Ioc_subset_Icc_self hx))
        · exact Eventually.of_forall (fun x hx => ⟨hac.trans_lt hx.1, hx.2.trans hdb⟩)
      rw [intervalIntegral.integral_const_mul] at hstep1
      have hIy := hI_unif t ht y hycd
      linarith
    have houter_int : IntegrableOn (fun y => ∫ x in Icc c d, v t x y) (Icc yL yR) volume := by
      have h1 : Integrable (fun p : ℝ × ℝ => v t p.1 p.2)
          ((volume.restrict (Icc c d)).prod (volume.restrict (Icc yL yR))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hv_int_Q
      exact h1.integral_prod_right
    have houter_le : ∫ y in Icc yL yR, (∫ x in Icc c d, v t x y) ≤
        ∫ _y in Icc yL yR, (2 * C₀) :=
      setIntegral_mono_on houter_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc hinner
    calc ∫ y in Icc yL yR, ∫ x in Icc c d, v t x y
        ≤ ∫ _y in Icc yL yR, (2 * C₀) := houter_le
      _ = (volume.real (Icc yL yR)) * (2 * C₀) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = M := by
          rw [Real.volume_real_Icc_of_le hyLR.le]
          dsimp [yL, yR, M]
          ring
  -- Build smooth bump test function f(x, y) = ψ(y) * ρ(x - y)
  let ψ : ContDiffBump x₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hψ_int_pos : 0 < ∫ y : ℝ, ψ y := by
    have hge : ∫ y in Icc (x₀ - r / 4) (x₀ + r / 4), (1 : ℝ) ≤ ∫ y : ℝ, ψ y := by
      have h1 : ∫ y in Icc (x₀ - r / 4) (x₀ + r / 4), (1 : ℝ) ≤
          ∫ y in Icc (x₀ - r / 4) (x₀ + r / 4), ψ y := by
        apply setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (ψ.continuous.integrableOn_Icc) measurableSet_Icc
        intro y hy
        have hmem : y ∈ Metric.closedBall x₀ ψ.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          dsimp [ψ]
          exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [ψ.one_of_mem_closedBall hmem]
      have h2 : ∫ y in Icc (x₀ - r / 4) (x₀ + r / 4), ψ y ≤ ∫ y : ℝ, ψ y := by
        apply setIntegral_le_integral
        · exact ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
        · exact Eventually.of_forall (fun y => ψ.nonneg)
      exact h1.trans h2
    have hval : ∫ _y in Icc (x₀ - r / 4) (x₀ + r / 4), (1 : ℝ) = r / 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
      ring
    linarith
  set J : ℝ := ∫ y : ℝ, ψ y
  set A : ℝ := max 1 (4 * M / J + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  have hMA : M / A ≤ J / 4 := by
    have hA2 : 4 * M / J ≤ A := by
      have := le_max_right (1 : ℝ) (4 * M / J + 1)
      linarith
    rw [div_le_div_iff₀ hApos (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_right hA2 hψ_int_pos.le
    rw [div_mul_cancel₀ _ hψ_int_pos.ne'] at hmul
    linarith
  have hlogA_nonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  set ε : ℝ := min (r / 4) (J / (8 * r * (Real.log A + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < r / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hε_log : 2 * r * ε * Real.log A ≤ J / 4 := by
    have hε2 : ε ≤ J / (8 * r * (Real.log A + 1)) := min_le_right _ _
    have hden : 0 < 8 * r * (Real.log A + 1) := by positivity
    have h1 : ε * (8 * r * (Real.log A + 1)) ≤ J := (le_div_iff₀ hden).mp hε2
    nlinarith
  let ρ : ContDiffBump (0 : ℝ) :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let f : ℝ × ℝ → ℝ := fun p => ψ p.2 * ρ (p.1 - p.2)
  have hf_smooth : ContDiff ℝ ∞ f :=
    (ψ.contDiff.comp contDiff_snd).mul (ρ.contDiff.comp (contDiff_fst.sub contDiff_snd))
  let S_ε : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Icc yL yR ∧ |p.1 - p.2| ≤ ε}
  have hS_sub_Q : S_ε ⊆ Q_in := by
    intro p hp
    rcases hp with ⟨⟨hy1, hy2⟩, hxy⟩
    have hxy' := abs_le.mp hxy
    refine ⟨⟨?_, ?_⟩, ⟨hy1, hy2⟩⟩
    · dsimp [c, yL] at hy1 ⊢; linarith [hxy'.1]
    · dsimp [d, yR] at hy2 ⊢; linarith [hxy'.2]
  have hf_zero_outside : ∀ p : ℝ × ℝ, p ∉ S_ε → f p = 0 := by
    intro p hp
    dsimp [S_ε] at hp
    by_cases hy : p.2 ∈ Icc yL yR
    · have hx : ε < |p.1 - p.2| := by
        by_contra hle
        push Not at hle
        exact hp ⟨hy, hle⟩
      have hρ0 : ρ (p.1 - p.2) = 0 := by
        apply ρ.zero_of_le_dist
        simpa [Real.dist_eq] using hx.le
      simp [f, hρ0]
    · have hψ0 : ψ p.2 = 0 := by
        apply ψ.zero_of_le_dist
        rw [Real.dist_eq]
        dsimp [ψ, yL, yR] at hy ⊢
        by_contra hlt
        push Not at hlt
        exact hy ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      simp [f, hψ0]
  have hS_closed : IsClosed S_ε :=
    (isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
  have htsupp_sub_S : tsupport f ⊆ S_ε := by
    apply closure_minimal _ hS_closed
    intro p hp
    by_contra hnot
    exact hp (hf_zero_outside p hnot)
  have hf_compact : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (subset_closure.trans (htsupp_sub_S.trans hS_sub_Q))
  have htsupp_sub_U : tsupport f ⊆ U := htsupp_sub_S.trans (hS_sub_Q.trans hQ_sub)
  have hf_diag : ∫ y : ℝ, f (y, y) = J := by
    have hρ0 : ρ 0 = 1 := ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [f, hρ0, J]
  have hS_meas : MeasurableSet S_ε := hS_closed.measurableSet
  -- Measure of S_ε inside Q_in is 2 * r * ε
  have hS_vol : ∫ p in Q_in, S_ε.indicator (fun _ => (1 : ℝ)) p = r * (2 * ε) := by
    have hint_ind : IntegrableOn (S_ε.indicator (fun _ => (1 : ℝ))) Q_in volume :=
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).indicator
        hS_meas
    rw [Measure.volume_eq_prod]
    dsimp [Q_in]
    rw [← Measure.prod_restrict]
    rw [integral_prod_symm _ (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_ind)]
    have hinner_S : ∀ y ∈ Icc yL yR,
        ∫ x in Icc c d, S_ε.indicator (fun _ => (1 : ℝ)) (x, y) = 2 * ε := by
      intro y hy
      have heq : ∀ x ∈ Icc c d,
          S_ε.indicator (fun _ => (1 : ℝ)) (x, y) =
            (Icc (y - ε) (y + ε)).indicator (fun _ => (1 : ℝ)) x := by
        intro x _
        by_cases hx : |x - y| ≤ ε
        · have h1 : (x, y) ∈ S_ε := ⟨hy, hx⟩
          have h2 : x ∈ Icc (y - ε) (y + ε) := ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
          simp [h1, h2]
        · have h1 : (x, y) ∉ S_ε := fun h => hx h.2
          have h2 : x ∉ Icc (y - ε) (y + ε) := fun h =>
            hx (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
          simp [h1, h2]
      rw [setIntegral_congr_fun measurableSet_Icc heq]
      rw [MeasureTheory.integral_indicator measurableSet_Icc]
      rw [Measure.restrict_restrict measurableSet_Icc]
      have hsub : Icc (y - ε) (y + ε) ∩ Icc c d = Icc (y - ε) (y + ε) := by
        refine inter_eq_left.mpr (fun x hx => ⟨?_, ?_⟩)
        · dsimp [c, yL] at hy ⊢; linarith [hy.1, hx.1]
        · dsimp [d, yR] at hy ⊢; linarith [hy.2, hx.2]
      rw [hsub, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hinner_S]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hyLR.le]
    dsimp [yL, yR]
    ring
  -- Upper bound on ∫ φ t p * f p for t ∈ (0, T/2]
  have hint_le : ∀ t ∈ Ioc 0 (T / 2), ∫ p : ℝ × ℝ, φ t p * f p ≤ J / 2 := by
    intro t ht
    have ht_open : t ∈ Ioo 0 T := ⟨ht.1, by linarith [ht.2]⟩
    have hcomp_eq : ∫ p : ℝ × ℝ, φ t p * f p = ∫ p in Q_in, φ t p * f p := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [hf_zero_outside p (fun hS => hp (hS_sub_Q hS)), mul_zero]
    rw [hcomp_eq]
    have hφf_int : IntegrableOn (fun p : ℝ × ℝ => φ t p * f p) Q_in volume := by
      apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨ht_open, hQ_sub hp⟩)).mul hf_smooth.continuous.continuousOn
    have hv_int_Q : IntegrableOn (fun p : ℝ × ℝ => v t p.1 p.2) Q_in volume :=
      (Real.continuous_exp.comp_continuousOn <| hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun p hp => ⟨ht_open, hQ_sub hp⟩)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hrhs_int : IntegrableOn
        (fun p : ℝ × ℝ => v t p.1 p.2 / A + S_ε.indicator (fun _ => Real.log A) p) Q_in volume := by
      refine (hv_int_Q.div_const A).add ?_
      exact (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).indicator
        hS_meas
    have hpt : ∀ p ∈ Q_in,
        φ t p * f p ≤ v t p.1 p.2 / A + S_ε.indicator (fun _ => Real.log A) p := by
      intro p _
      by_cases hpS : p ∈ S_ε
      · rw [indicator_of_mem hpS]
        have hf0 : 0 ≤ f p := mul_nonneg ψ.nonneg ρ.nonneg
        have hf1 : f p ≤ 1 := by
          dsimp [f]
          calc ψ p.2 * ρ (p.1 - p.2)
              ≤ 1 * 1 := mul_le_mul ψ.le_one ρ.le_one ρ.nonneg (by norm_num)
            _ = 1 := one_mul 1
        exact mul_le_exp_div_add_log hf0 hf1 hA1
      · rw [hf_zero_outside p hpS, mul_zero, indicator_of_notMem hpS, add_zero]
        exact div_nonneg (Real.exp_pos _).le hApos.le
    have hmono := setIntegral_mono_on hφf_int hrhs_int
      (measurableSet_Icc.prod measurableSet_Icc) hpt
    have hadd : ∫ p in Q_in, (v t p.1 p.2 / A + S_ε.indicator (fun _ => Real.log A) p) =
        (∫ p in Q_in, v t p.1 p.2) / A +
          Real.log A * (∫ p in Q_in, S_ε.indicator (fun _ => (1 : ℝ)) p) := by
      rw [integral_add (hv_int_Q.div_const A)
        ((integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).indicator
          hS_meas)]
      rw [integral_div]
      congr 1
      have hind_eq : S_ε.indicator (fun _ : ℝ × ℝ => Real.log A) =
          fun p => Real.log A * S_ε.indicator (fun _ => (1 : ℝ)) p := by
        ext p
        by_cases hp : p ∈ S_ε <;> simp [hp]
      rw [hind_eq, integral_const_mul]
    rw [hadd, hS_vol] at hmono
    have hM_div : (∫ p in Q_in, v t p.1 p.2) / A ≤ M / A :=
      div_le_div_of_nonneg_right (hv_L1 t ht) hApos.le
    nlinarith
  -- Pass to the limit t → 0⁺ via DeltaTraceOn
  have htend : Tendsto (fun t => ∫ p : ℝ × ℝ, φ t p * f p) (𝓝[>] 0) (𝓝 J) := by
    rw [← hf_diag]
    exact hdelta f hf_smooth hf_compact htsupp_sub_U
  have hev : ∀ᶠ t in 𝓝[>] 0, ∫ p : ℝ × ℝ, φ t p * f p ≤ J / 2 := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hT)] with t ht
    exact hint_le t ht
  have hJ_le : J ≤ J / 2 := le_of_tendsto htend hev
  linarith

/-! ### Part 2: Cole-Hopf building blocks and non-uniqueness when `U` avoids the diagonal -/

private noncomputable def hk (xstar t x : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ * Real.exp (-((x - xstar) ^ 2) / (4 * t))

private noncomputable def chSol (xstar t x : ℝ) : ℝ :=
  Real.log (1 + hk xstar t x)

private lemma hk_pos {xstar t x : ℝ} (ht : 0 < t) : 0 < hk xstar t x := by
  dsimp [hk]
  positivity

private lemma chSol_pos {xstar t x : ℝ} (ht : 0 < t) : 0 < chSol xstar t x := by
  dsimp [chSol]
  exact Real.log_pos (by linarith [hk_pos (xstar := xstar) (x := x) ht])

private lemma chSol_le_four_sqrt {xstar t x : ℝ} (ht : 0 < t) (hx : 1 ≤ |x - xstar|) :
    chSol xstar t x ≤ 4 * Real.sqrt t := by
  have hhk_pos : 0 < hk xstar t x := hk_pos ht
  have h1 : chSol xstar t x ≤ hk xstar t x := by
    dsimp [chSol]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + hk xstar t x)
    linarith
  have hsq : 1 ≤ (x - xstar) ^ 2 := by
    have := sq_abs (x - xstar)
    nlinarith
  have hexp_le : Real.exp (-((x - xstar) ^ 2) / (4 * t)) ≤ Real.exp (-(1 / (4 * t))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
  have hexp_bound : Real.exp (-(1 / (4 * t))) ≤ 4 * t := by
    rw [Real.exp_neg]
    have hge : 1 / (4 * t) ≤ Real.exp (1 / (4 * t)) := by
      linarith [Real.add_one_le_exp (1 / (4 * t))]
    have hinv := inv_anti₀ (by positivity) hge
    simpa [one_div] using hinv
  have hhk_le : hk xstar t x ≤ 4 * Real.sqrt t := by
    dsimp [hk]
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hmul : (Real.sqrt t)⁻¹ * (4 * t) = 4 * Real.sqrt t := by
      have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
      field_simp [hsqrt_pos.ne']
      linarith [Real.mul_self_sqrt ht.le]
    calc (Real.sqrt t)⁻¹ * Real.exp (-((x - xstar) ^ 2) / (4 * t))
        ≤ (Real.sqrt t)⁻¹ * Real.exp (-(1 / (4 * t))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ (Real.sqrt t)⁻¹ * (4 * t) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = 4 * Real.sqrt t := hmul
  exact h1.trans hhk_le

private lemma contDiffOn_chSol (xstar : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => chSol xstar q.1 q.2.1) (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  have hsqrt : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => Real.sqrt r.1) q :=
    (contDiffAt_id.sqrt ht.ne').comp q contDiffAt_fst
  have hinv : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => (Real.sqrt r.1)⁻¹) q :=
    hsqrt.inv (Real.sqrt_pos.mpr ht).ne'
  have hnum : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => -((r.2.1 - xstar) ^ 2)) q :=
    (((contDiffAt_fst.comp q contDiffAt_snd).sub contDiffAt_const).pow 2).neg
  have hden : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => 4 * r.1) q :=
    contDiffAt_const.mul contDiffAt_fst
  have hexp : ContDiffAt ℝ ∞
      (fun r : ℝ × ℝ × ℝ => Real.exp (-((r.2.1 - xstar) ^ 2) / (4 * r.1))) q :=
    (hnum.div hden (by linarith)).exp
  have hhk : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => hk xstar r.1 r.2.1) q :=
    hinv.mul hexp
  have hlog : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => Real.log (1 + hk xstar r.1 r.2.1)) q :=
    (contDiffAt_const.add hhk).log (by linarith [hk_pos (xstar := xstar) (x := q.2.1) ht])
  exact hlog.contDiffWithinAt

private lemma chSol_pde (xstar : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => chSol xstar s x) t =
      deriv (fun z => deriv (fun u => chSol xstar t u) z) x +
        (deriv (fun z => chSol xstar t z) x) ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  set E : ℝ := Real.exp (-((x - xstar) ^ 2) / (4 * t))
  -- t-derivative of hk
  have hhk_t : HasDerivAt (fun s => hk xstar s x)
      ((Real.sqrt t)⁻¹ * E * ((x - xstar) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
    have h1 : HasDerivAt (fun s => (Real.sqrt s)⁻¹)
        (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) t := by
      have hs := Real.hasDerivAt_sqrt ht.ne'
      exact hs.inv hsqrt_pos.ne'
    have h2 : HasDerivAt (fun s => -((x - xstar) ^ 2) / (4 * s))
        ((x - xstar) ^ 2 / (4 * t ^ 2)) t := by
      have hden : HasDerivAt (fun s => 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      have hdiv := (hasDerivAt_const t (-((x - xstar) ^ 2))).div hden (by linarith)
      exact hdiv.congr_deriv (by field_simp [ht.ne']; ring)
    exact (h1.mul h2.exp).congr_deriv (by
      dsimp [E]
      field_simp [ht.ne', hsqrt_pos.ne']
      nlinarith [hsq])
  -- x-derivative of hk (at every z)
  have hhk_x : ∀ z : ℝ, HasDerivAt (fun u => hk xstar t u)
      (-(z - xstar) / (2 * t) * hk xstar t z) z := by
    intro z
    have harg : HasDerivAt (fun u => -((u - xstar) ^ 2) / (4 * t))
        (-(z - xstar) / (2 * t)) z := by
      have h1 : HasDerivAt (fun u => (u - xstar) ^ 2) (2 * (z - xstar)) z := by
        have h := ((hasDerivAt_id z).sub_const xstar).pow 2
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)).congr_deriv
          (by dsimp; ring)
      exact ((h1.neg).div_const (4 * t)).congr_deriv (by field_simp [ht.ne']; ring)
    exact (harg.exp.const_mul (Real.sqrt t)⁻¹).congr_deriv (by dsimp [hk]; ring)
  -- x-derivative of chSol at every z
  have hch_x : ∀ z : ℝ, HasDerivAt (fun u => chSol xstar t u)
      ((-(z - xstar) / (2 * t) * hk xstar t z) / (1 + hk xstar t z)) z := by
    intro z
    have hpos : 1 + hk xstar t z ≠ 0 := by linarith [hk_pos (xstar := xstar) (x := z) ht]
    exact ((hhk_x z).const_add 1).log hpos
  have hderiv_x_eq : (fun z => deriv (fun u => chSol xstar t u) z) =
      (fun z => (-(z - xstar) / (2 * t) * hk xstar t z) / (1 + hk xstar t z)) := by
    ext z
    exact (hch_x z).deriv
  -- second x-derivative of chSol at x
  have hch_xx : HasDerivAt (fun z => deriv (fun u => chSol xstar t u) z)
      ((((-(1 / (2 * t)) + (x - xstar) ^ 2 / (4 * t ^ 2)) * hk xstar t x) * (1 + hk xstar t x) -
        (-(x - xstar) / (2 * t) * hk xstar t x) ^ 2) / (1 + hk xstar t x) ^ 2) x := by
    rw [hderiv_x_eq]
    have hnum_d : HasDerivAt (fun z => -(z - xstar) / (2 * t) * hk xstar t z)
        ((-(1 / (2 * t)) + (x - xstar) ^ 2 / (4 * t ^ 2)) * hk xstar t x) x := by
      have hlin : HasDerivAt (fun z => -(z - xstar) / (2 * t)) (-(1 / (2 * t))) x :=
        (((hasDerivAt_id x).sub_const xstar).neg.div_const (2 * t)).congr_deriv (by ring)
      exact (hlin.mul (hhk_x x)).congr_deriv (by field_simp [ht.ne']; ring)
    have hden_d : HasDerivAt (fun z => 1 + hk xstar t z)
        (-(x - xstar) / (2 * t) * hk xstar t x) x :=
      (hhk_x x).const_add 1
    have hpos : 1 + hk xstar t x ≠ 0 := by linarith [hk_pos (xstar := xstar) (x := x) ht]
    exact (hnum_d.div hden_d hpos).congr_deriv (by ring)
  -- t-derivative of chSol at t
  have hch_t : HasDerivAt (fun s => chSol xstar s x)
      (((Real.sqrt t)⁻¹ * E * ((x - xstar) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) /
        (1 + hk xstar t x)) t := by
    have hpos : 1 + hk xstar t x ≠ 0 := by linarith [hk_pos (xstar := xstar) (x := x) ht]
    exact (hhk_t.const_add 1).log hpos
  rw [hch_t.deriv, hch_xx.deriv, (hch_x x).deriv]
  have hpos : 1 + hk xstar t x ≠ 0 := by linarith [hk_pos (xstar := xstar) (x := x) ht]
  dsimp [hk, E] at hpos ⊢
  field_simp [hpos, ht.ne']
  ring

private lemma tendsto_gaussian_cutoff_trace {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let χ₁ : ContDiffBump (0 : ℝ) :=
      { rIn := δ₀ / 4
        rOut := δ₀ / 2
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    DeltaTraceOn univ (fun t p =>
      χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp (-((p.1 - p.2) ^ 2) / (4 * t))) := by
  intro χ₁ f hf_smooth hf_compact _
  -- Bound f and its y-support
  have hf_cont : Continuous f := hf_smooth.continuous
  obtain ⟨K, hK_pos, hK_sub⟩ : ∃ K : ℝ, 0 < K ∧ tsupport f ⊆ Metric.closedBall (0 : ℝ × ℝ) K := by
    obtain ⟨R, hR⟩ := hf_compact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨M, hM_nonneg, hf_bound⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖f p‖ ≤ M := by
    have hne : (Metric.closedBall (0 : ℝ × ℝ) K).Nonempty :=
      ⟨(0, 0), Metric.mem_closedBall_self hK_pos.le⟩
    obtain ⟨pm, _, hpm⟩ := (isCompact_closedBall (0 : ℝ × ℝ) K).exists_isMaxOn hne
      hf_cont.norm.continuousOn
    refine ⟨‖f pm‖, norm_nonneg _, fun p => ?_⟩
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) K
    · exact hpm hp
    · have hf0 : f p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hK_sub h))
      simp [hf0]
  -- Rewrite the integral for t > 0 via change of variables x = 2 * √t * s + y
  let K_int : ℝ → ℝ × ℝ → ℝ := fun t q =>
    (1 / Real.sqrt Real.pi) * Real.exp (-(q.2 ^ 2)) *
      (χ₁ (2 * Real.sqrt t * q.2) * f (2 * Real.sqrt t * q.2 + q.1, q.1))
  have hint_eq : ∀ t > 0,
      (∫ p : ℝ × ℝ, χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((p.1 - p.2) ^ 2) / (4 * t)) * f p) =
      ∫ q : ℝ × ℝ, K_int t q := by
    intro t ht
    have hphi_cont : Continuous (fun p : ℝ × ℝ =>
        χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((p.1 - p.2) ^ 2) / (4 * t)) * f p) := by
      have h1 : Continuous (fun p : ℝ × ℝ => χ₁ (p.1 - p.2)) :=
        χ₁.continuous.comp (continuous_fst.sub continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.1 - p.2) ^ 2) / (4 * t))) := by
        fun_prop
      exact ((h1.mul continuous_const).mul h2).mul hf_cont
    have hphi_supp : HasCompactSupport (fun p : ℝ × ℝ =>
        χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((p.1 - p.2) ^ 2) / (4 * t)) * f p) :=
      hf_compact.mul_left
    have hphi_int : Integrable (fun p : ℝ × ℝ =>
        χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((p.1 - p.2) ^ 2) / (4 * t)) * f p) volume :=
      hphi_cont.integrable_of_hasCompactSupport hphi_supp
    -- Fubini on LHS
    rw [Measure.volume_eq_prod]
    rw [integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hphi_int)]
    -- Fubini on RHS: first show K_int t is integrable
    have hK_cont : Continuous (K_int t) := by
      dsimp [K_int]
      have h1 : Continuous (fun q : ℝ × ℝ => χ₁ (2 * Real.sqrt t * q.2)) :=
        χ₁.continuous.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun q : ℝ × ℝ => f (2 * Real.sqrt t * q.2 + q.1, q.1)) :=
        hf_cont.comp ((continuous_const.mul continuous_snd |>.add continuous_fst).prodMk continuous_fst)
      have h3 : Continuous (fun q : ℝ × ℝ => Real.exp (-(q.2 ^ 2))) := by fun_prop
      exact ((continuous_const.mul h3).mul (h1.mul h2))
    have hbound_int : Integrable
        (fun q : ℝ × ℝ => ((M / Real.sqrt Real.pi) * (Icc (-K) K).indicator (fun _ => (1 : ℝ)) q.1) *
          Real.exp (-(1 : ℝ) * q.2 ^ 2)) (volume.prod volume) :=
      Integrable.mul_prod
        (f := fun y : ℝ => (M / Real.sqrt Real.pi) * (Icc (-K) K).indicator (fun _ => (1 : ℝ)) y)
        (g := fun s : ℝ => Real.exp (-(1 : ℝ) * s ^ 2))
        (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).const_mul (M / Real.sqrt Real.pi))
        (integrable_exp_neg_mul_sq one_pos)
    have hK_int : Integrable (K_int t) (volume.prod volume) := by
      refine hbound_int.mono' hK_cont.aestronglyMeasurable ?_
      filter_upwards with q
      dsimp [K_int]
      by_cases hy : q.1 ∈ Icc (-K) K
      · rw [indicator_of_mem hy, mul_one, abs_mul, abs_mul, abs_mul]
        have hχ : |χ₁ (2 * Real.sqrt t * q.2)| ≤ 1 := by
          rw [abs_of_nonneg χ₁.nonneg]; exact χ₁.le_one
        have hf_le : |f (2 * Real.sqrt t * q.2 + q.1, q.1)| ≤ M := by
          simpa [Real.norm_eq_abs] using hf_bound (2 * Real.sqrt t * q.2 + q.1, q.1)
        have hpi : |(1 : ℝ) / Real.sqrt Real.pi| = 1 / Real.sqrt Real.pi :=
          abs_of_nonneg (by positivity)
        have hexp : |Real.exp (-(q.2 ^ 2))| = Real.exp (-(1 : ℝ) * q.2 ^ 2) := by
          rw [abs_of_nonneg (Real.exp_pos _).le]; ring_nf
        rw [hpi, hexp]
        have h1 : |χ₁ (2 * Real.sqrt t * q.2)| * |f (2 * Real.sqrt t * q.2 + q.1, q.1)| ≤ M := by
          calc _ ≤ 1 * M := mul_le_mul hχ hf_le (abs_nonneg _) (by norm_num)
            _ = M := one_mul M
        calc 1 / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) *
              (|χ₁ (2 * Real.sqrt t * q.2)| * |f (2 * Real.sqrt t * q.2 + q.1, q.1)|)
            ≤ 1 / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) * M :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) := by ring
      · have hf0 : f (2 * Real.sqrt t * q.2 + q.1, q.1) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hball := hK_sub hmem
          rw [Metric.mem_closedBall, Prod.dist_eq] at hball
          have h2 : |q.1| ≤ K := by
            have := (le_max_right _ _).trans hball
            simpa [Real.dist_eq] using this
          exact hy (abs_le.mp h2)
        simp [hf0, indicator_of_notMem hy]
    rw [integral_prod _ hK_int]
    congr 1
    ext y
    -- Substitute x = u + y
    rw [← MeasureTheory.integral_add_right_eq_self _ y]
    -- Substitute u = (2 * √t) * s
    have hc_pos : 0 < 2 * Real.sqrt t := by positivity
    have hscale := MeasureTheory.Measure.integral_comp_mul_left
      (fun u => χ₁ (u + y - y) * (1 / Real.sqrt (4 * Real.pi * t)) *
        Real.exp (-((u + y - y) ^ 2) / (4 * t)) * f (u + y, y)) (2 * Real.sqrt t)
    have hinv_eq : |(2 * Real.sqrt t)⁻¹| = (2 * Real.sqrt t)⁻¹ :=
      abs_of_pos (inv_pos.mpr hc_pos)
    rw [hinv_eq, smul_eq_mul] at hscale
    have hrewrite :
        (∫ u : ℝ, χ₁ (u + y - y) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((u + y - y) ^ 2) / (4 * t)) * f (u + y, y)) =
        (2 * Real.sqrt t) * ∫ s : ℝ, χ₁ (2 * Real.sqrt t * s + y - y) *
          (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((2 * Real.sqrt t * s + y - y) ^ 2) / (4 * t)) *
          f (2 * Real.sqrt t * s + y, y) := by
      rw [hscale]
      field_simp [hc_pos.ne']
    rw [hrewrite, ← integral_const_mul]
    congr 1
    ext s
    dsimp [K_int]
    have hsqrt_prod : Real.sqrt (4 * Real.pi * t) = 2 * Real.sqrt Real.pi * Real.sqrt t := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        Real.sqrt_mul Real.pi_pos.le, h4, Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hexp_arg : -((2 * Real.sqrt t * s) ^ 2) / (4 * t) = -(s ^ 2) := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      field_simp [ht.ne']
      nlinarith [hsq]
    simp only [add_sub_cancel_right]
    rw [hsqrt_prod, hexp_arg]
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    field_simp [hpi_pos.ne', hst_pos.ne']
  -- Apply dominated convergence to ∫ q, K_int t q as t → 0⁺
  have heq_ev : (fun t => ∫ p : ℝ × ℝ, χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
      Real.exp (-((p.1 - p.2) ^ 2) / (4 * t)) * f p) =ᶠ[𝓝[>] 0] (fun t => ∫ q : ℝ × ℝ, K_int t q) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hint_eq t ht
  rw [tendsto_congr' heq_ev]
  have hlim_val : (∫ q : ℝ × ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-(q.2 ^ 2)) * f (q.1, q.1)) =
      ∫ y : ℝ, f (y, y) := by
    rw [Measure.volume_eq_prod]
    have h_int : Integrable
        (fun q : ℝ × ℝ => f (q.1, q.1) * ((1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * q.2 ^ 2)))
        (volume.prod volume) := by
      refine Integrable.mul_prod
        (f := fun y : ℝ => f (y, y))
        (g := fun s : ℝ => (1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * s ^ 2)) ?_ ?_
      · have hc : Continuous (fun y : ℝ => f (y, y)) := hf_cont.comp (continuous_id.prodMk continuous_id)
        have hcs : HasCompactSupport (fun y : ℝ => f (y, y)) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -K) (b := K))
            (fun y hy => ?_)
          have hmem : (y, y) ∈ tsupport f := subset_closure hy
          have hball := hK_sub hmem
          rw [Metric.mem_closedBall, Prod.dist_eq] at hball
          have h2 : |y| ≤ K := by
            have := (le_max_right _ _).trans hball
            simpa [Real.dist_eq] using this
          exact abs_le.mp h2
        exact hc.integrable_of_hasCompactSupport hcs
      · exact (integrable_exp_neg_mul_sq one_pos).const_mul _
    have hrew : (fun q : ℝ × ℝ => (1 / Real.sqrt Real.pi) * Real.exp (-(q.2 ^ 2)) * f (q.1, q.1)) =
        (fun q : ℝ × ℝ => f (q.1, q.1) * ((1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * q.2 ^ 2))) := by
      ext q
      rw [mul_comm, neg_one_mul]
    rw [hrew, integral_prod _ h_int]
    have hgauss : ∫ s : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * s ^ 2) = 1 := by
      rw [integral_const_mul, integral_gaussian 1, div_one]
      exact one_div_mul_cancel (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, f (x, x) * ((1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * y ^ 2))) = f (x, x) := by
      intro x
      rw [integral_const_mul, hgauss, mul_one]
    simp_rw [hinner]
  rw [← hlim_val]
  let bound : ℝ × ℝ → ℝ := fun q =>
    ((M / Real.sqrt Real.pi) * (Icc (-K) K).indicator (fun _ => (1 : ℝ)) q.1) *
      Real.exp (-(1 : ℝ) * q.2 ^ 2)
  have hbound_int : Integrable bound volume := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod
      (f := fun y : ℝ => (M / Real.sqrt Real.pi) * (Icc (-K) K).indicator (fun _ => (1 : ℝ)) y)
      (g := fun s : ℝ => Real.exp (-(1 : ℝ) * s ^ 2))
      (((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc).const_mul (M / Real.sqrt Real.pi))
      (integrable_exp_neg_mul_sq one_pos)
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [self_mem_nhdsWithin] with t _
    dsimp [K_int]
    have h1 : Continuous (fun q : ℝ × ℝ => χ₁ (2 * Real.sqrt t * q.2)) :=
      χ₁.continuous.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => f (2 * Real.sqrt t * q.2 + q.1, q.1)) :=
      hf_cont.comp ((continuous_const.mul continuous_snd |>.add continuous_fst).prodMk continuous_fst)
    have h3 : Continuous (fun q : ℝ × ℝ => Real.exp (-(q.2 ^ 2))) := by fun_prop
    exact ((continuous_const.mul h3).mul (h1.mul h2)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t _
    filter_upwards with q
    dsimp [K_int, bound]
    by_cases hy : q.1 ∈ Icc (-K) K
    · rw [indicator_of_mem hy, mul_one, abs_mul, abs_mul, abs_mul]
      have hχ : |χ₁ (2 * Real.sqrt t * q.2)| ≤ 1 := by
        rw [abs_of_nonneg χ₁.nonneg]; exact χ₁.le_one
      have hf_le : |f (2 * Real.sqrt t * q.2 + q.1, q.1)| ≤ M := by
        simpa [Real.norm_eq_abs] using hf_bound (2 * Real.sqrt t * q.2 + q.1, q.1)
      have hpi : |(1 : ℝ) / Real.sqrt Real.pi| = 1 / Real.sqrt Real.pi :=
        abs_of_nonneg (by positivity)
      have hexp : |Real.exp (-(q.2 ^ 2))| = Real.exp (-(1 : ℝ) * q.2 ^ 2) := by
        rw [abs_of_nonneg (Real.exp_pos _).le]; ring_nf
      rw [hpi, hexp]
      have h1 : |χ₁ (2 * Real.sqrt t * q.2)| * |f (2 * Real.sqrt t * q.2 + q.1, q.1)| ≤ M := by
        calc _ ≤ 1 * M := mul_le_mul hχ hf_le (abs_nonneg _) (by norm_num)
          _ = M := one_mul M
      calc 1 / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) *
            (|χ₁ (2 * Real.sqrt t * q.2)| * |f (2 * Real.sqrt t * q.2 + q.1, q.1)|)
          ≤ 1 / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) * M :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = M / Real.sqrt Real.pi * Real.exp (-(1 : ℝ) * q.2 ^ 2) := by ring
    · have hf0 : f (2 * Real.sqrt t * q.2 + q.1, q.1) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hball := hK_sub hmem
        rw [Metric.mem_closedBall, Prod.dist_eq] at hball
        have h2 : |q.1| ≤ K := by
          have := (le_max_right _ _).trans hball
          simpa [Real.dist_eq] using this
        exact hy (abs_le.mp h2)
      simp [hf0, indicator_of_notMem hy]
  · exact hbound_int
  · filter_upwards with q
    dsimp [K_int]
    have hsqrt0 : Tendsto (fun t : ℝ => 2 * Real.sqrt t * q.2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.sqrt_zero] at h1
      simpa using (h1.const_mul 2).mul_const q.2
    have hχ0 : Tendsto (fun t : ℝ => χ₁ (2 * Real.sqrt t * q.2)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : χ₁ 0 = 1 := χ₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [← h1]
      exact χ₁.continuous.continuousAt.tendsto.comp hsqrt0
    have hf0 : Tendsto (fun t : ℝ => f (2 * Real.sqrt t * q.2 + q.1, q.1)) (𝓝[>] 0)
        (𝓝 (f (q.1, q.1))) := by
      have harg : Tendsto (fun t : ℝ => (2 * Real.sqrt t * q.2 + q.1, q.1)) (𝓝[>] 0)
          (𝓝 (q.1, q.1)) := by
        simpa using (hsqrt0.add_const q.1).prodMk_nhds (tendsto_const_nhds (x := q.1))
      exact hf_cont.continuousAt.tendsto.comp harg
    have hprod := (hχ0.mul hf0).const_mul ((1 / Real.sqrt Real.pi) * Real.exp (-(q.2 ^ 2)))
    simpa [one_mul] using hprod

private lemma isSolution_of_smooth_and_eq_on_nhds {U : Set (ℝ × ℝ)} {T : ℝ}
    (hT : 0 < T) {φ ψ : ℝ → ℝ × ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioi 0 ×ˢ univ))
    (hV_open : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ closure U ⊆ V ∧
      ∀ t > 0, ∀ p ∈ V, φ t p = ψ t p)
    (hψ_pde : ∀ t > 0, ∀ p : ℝ × ℝ,
      deriv (fun s => ψ s p) t =
        deriv (fun x => deriv (fun z => ψ t (z, p.2)) x) p.1 +
          (deriv (fun x => ψ t (x, p.2)) p.1) ^ 2)
    (hψ_mix : ∀ p : ℝ × ℝ, deriv (fun x => deriv (fun y => ψ T (x, y)) p.2) p.1 = 0)
    (hdelta : DeltaTraceOn U φ) :
    IsSolution U T φ := by
  obtain ⟨V, hV_open, hclV, hEq⟩ := hV_open
  have hIoo_sub : Ioo 0 T ×ˢ U ⊆ Ioi 0 ×ˢ (univ : Set (ℝ × ℝ)) :=
    fun q hq => ⟨hq.1.1, trivial⟩
  have hopen_dom : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdelta⟩
  · exact hφ_smooth.continuousOn.mono hIoo_sub
  · intro p _
    have h1 : ContDiffOn ℝ ∞ (fun t => φ t p) (Ioi 0) :=
      hφ_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht => ⟨ht, trivial⟩)
    exact (h1.of_le (WithTop.coe_le_coe.mpr le_top)).mono Ioo_subset_Ioi_self
  · -- ContinuousOn of ∂_t φ on (0, T) × U
    have hdt_eq : Set.EqOn (fun q : ℝ × ℝ × ℝ => deriv (fun s => φ s q.2) q.1)
        (fun q : ℝ × ℝ × ℝ => fderiv ℝ (Function.uncurry φ) q (1, (0 : ℝ × ℝ))) (Ioo 0 T ×ˢ U) := by
      intro q hq
      have hfd := (hφ_smooth.contDiffAt (hopen_dom.mem_nhds (hIoo_sub hq))).differentiableAt
        (by simp) |>.hasFDerivAt
      have hslice : HasFDerivAt (fun s : ℝ => (s, q.2))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hcomp := hfd.comp q.1 hslice
      exact hcomp.hasDerivAt.deriv
    refine ContinuousOn.congr ?_ hdt_eq
    have hfd_cont : ContinuousOn (fderiv ℝ (Function.uncurry φ)) (Ioi 0 ×ˢ univ) := by
      intro q hq
      exact ((hφ_smooth.contDiffAt (hopen_dom.mem_nhds hq)).fderiv_right
        (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact (hfd_cont.clm_apply continuousOn_const).mono hIoo_sub
  · intro t ht
    have h1 : ContDiffOn ℝ ∞ (φ t) univ :=
      hφ_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun p _ => ⟨ht.1, trivial⟩)
    exact (h1.of_le (WithTop.coe_le_coe.mpr le_top)).mono (subset_univ _)
  · intro t ht p hp
    have hpV : p ∈ V := hclV (subset_closure hp)
    have hdt : deriv (fun s => φ s p) t = deriv (fun s => ψ s p) t := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
      exact hEq s hs p hpV
    have hdx_eq : (fun x => deriv (fun z => φ t (z, p.2)) x) =ᶠ[𝓝 p.1]
        (fun x => deriv (fun z => ψ t (z, p.2)) x) := by
      have hopen_x : IsOpen {x : ℝ | (x, p.2) ∈ V} :=
        hV_open.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen_x.mem_nhds hpV] with x hx
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hopen_x.mem_nhds hx] with z hz
      exact hEq t ht.1 (z, p.2) hz
    have hdx : deriv (fun x => φ t (x, p.2)) p.1 = deriv (fun x => ψ t (x, p.2)) p.1 :=
      hdx_eq.self_of_nhds
    have hdxx : deriv (fun x => deriv (fun z => φ t (z, p.2)) x) p.1 =
        deriv (fun x => deriv (fun z => ψ t (z, p.2)) x) p.1 :=
      hdx_eq.deriv_eq
    rw [hdt, hdx, hdxx]
    exact hψ_pde t ht.1 p
  · intro p hp
    have hpV : p ∈ V := hclV (frontier_subset_closure hp)
    have hT_mem : (T, p) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := ⟨hT, trivial⟩
    have hφ_at : ContDiffAt ℝ ∞ (Function.uncurry φ) (T, p) :=
      hφ_smooth.contDiffAt (hopen_dom.mem_nhds hT_mem)
    refine ⟨hφ_at.continuousAt.continuousWithinAt, ?_, ?_⟩
    · exact (hφ_at.of_le (WithTop.coe_le_coe.mpr le_top)).comp p
        (contDiffAt_const.prodMk contDiffAt_id)
    · have hdy_eq : (fun x => deriv (fun y => φ T (x, y)) p.2) =ᶠ[𝓝 p.1]
          (fun x => deriv (fun y => ψ T (x, y)) p.2) := by
        have hopen_x : IsOpen {x : ℝ | (x, p.2) ∈ V} :=
          hV_open.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [hopen_x.mem_nhds hpV] with x hx
        apply Filter.EventuallyEq.deriv_eq
        have hopen_y : IsOpen {y : ℝ | (x, y) ∈ V} :=
          hV_open.preimage (continuous_const.prodMk continuous_id)
        filter_upwards [hopen_y.mem_nhds hx] with y hy
        exact hEq T hT (x, y) hy
      rw [hdy_eq.deriv_eq]
      exact hψ_mix p

private lemma contDiffOn_gaussCutoff (χ₁ : ContDiffBump (0 : ℝ)) :
    ContDiffOn ℝ ∞
      (Function.uncurry fun t (p : ℝ × ℝ) =>
        χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
          Real.exp (-((p.1 - p.2) ^ 2) / (4 * t))) (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => χ₁ (r.2.1 - r.2.2)) q :=
    χ₁.contDiff.contDiffAt.comp q
      ((contDiffAt_fst.comp q contDiffAt_snd).sub (contDiffAt_snd.comp q contDiffAt_snd))
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => 1 / Real.sqrt (4 * Real.pi * r.1)) q := by
    have harg : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => 4 * Real.pi * r.1) q :=
      contDiffAt_const.mul contDiffAt_fst
    have hsq : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => Real.sqrt (4 * Real.pi * r.1)) q :=
      (contDiffAt_id.sqrt (by positivity : 4 * Real.pi * q.1 ≠ 0)).comp q harg
    exact contDiffAt_const.div hsq (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : ContDiffAt ℝ ∞
      (fun r : ℝ × ℝ × ℝ => Real.exp (-((r.2.1 - r.2.2) ^ 2) / (4 * r.1))) q := by
    have hnum : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => -((r.2.1 - r.2.2) ^ 2)) q :=
      (((contDiffAt_fst.comp q contDiffAt_snd).sub
        (contDiffAt_snd.comp q contDiffAt_snd)).pow 2).neg
    have hden : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => 4 * r.1) q :=
      contDiffAt_const.mul contDiffAt_fst
    exact (hnum.div hden (by linarith)).exp
  exact ((h1.mul h2).mul h3).contDiffWithinAt

private lemma two_solutions_of_closure_disjoint {U : Set (ℝ × ℝ)} {T R : ℝ}
    (hB : Bornology.IsBounded U) (hT : 0 < T) (hne : U.Nonempty)
    (hR_nonneg : 0 ≤ R) (hcl_bound : ∀ p ∈ closure U, |p.1| ≤ R)
    (hcl : ∀ x : ℝ, (x, x) ∉ closure U) :
    ∃ φ ψ, IsSolution U T φ ∧ IsSolution U T ψ ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Ioi 0 ×ˢ univ) ∧
      DeltaTraceOn univ φ ∧ DeltaTraceOn univ ψ ∧
      ∃ t ∈ Ioo 0 T, ∃ p ∈ U, φ t p ≠ ψ t p := by
  set xstar : ℝ := R + 2
  have hch_smooth : ContDiffOn ℝ ∞ (Function.uncurry (fun t (p : ℝ × ℝ) => chSol xstar t p.1))
      (Ioi 0 ×ˢ univ) := contDiffOn_chSol xstar
  have hzero_pde : ∀ t > 0, ∀ p : ℝ × ℝ,
      deriv (fun _ : ℝ => (0 : ℝ)) t =
        deriv (fun x : ℝ => deriv (fun _ : ℝ => (0 : ℝ)) x) p.1 +
          (deriv (fun _ : ℝ => (0 : ℝ)) p.1) ^ 2 := by
    intro _ _ _; simp
  have hch_pde : ∀ t > 0, ∀ p : ℝ × ℝ,
      deriv (fun s => chSol xstar s p.1) t =
        deriv (fun x => deriv (fun z => chSol xstar t z) x) p.1 +
          (deriv (fun x => chSol xstar t x) p.1) ^ 2 := fun t ht p => chSol_pde xstar ht p.1
  have hch_mix : ∀ p : ℝ × ℝ,
      deriv (fun x => deriv (fun _ : ℝ => chSol xstar T x) p.2) p.1 = 0 := by intro p; simp
  have hzero_mix : ∀ p : ℝ × ℝ,
      deriv (fun _ : ℝ => deriv (fun _ : ℝ => (0 : ℝ)) p.2) p.1 = 0 := by intro p; simp
  have hsqrt_tend : Tendsto (fun t : ℝ => 4 * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero] at h1
    simpa using h1.const_mul 4
  have hcomp_cl : IsCompact (closure U) := hB.isCompact_closure
  have hne_cl : (closure U).Nonempty := hne.mono subset_closure
  have hdist_cont : ContinuousOn (fun p : ℝ × ℝ => |p.1 - p.2|) (closure U) :=
    (continuous_fst.sub continuous_snd).abs.continuousOn
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hcomp_cl.exists_isMinOn hne_cl hdist_cont
  set δ₀ : ℝ := |p₀.1 - p₀.2|
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hp0_eq : (p₀.1, p₀.1) = p₀ := Prod.ext rfl heq
    exact hcl p₀.1 (hp0_eq.symm ▸ hp₀_mem)
  let χ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := δ₀ / 4
      rOut := δ₀ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let η₁ : ContDiffBump (0 : ℝ) :=
    { rIn := R + 1 / 2
      rOut := R + 1
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let χ₂ : ContDiffBump (0 : ℝ) :=
    { rIn := δ₀ / 2
      rOut := 3 * δ₀ / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let η : ℝ × ℝ → ℝ := fun p => η₁ p.1 * (1 - χ₂ (p.1 - p.2))
  let φ₁ : ℝ → ℝ × ℝ → ℝ := fun t p =>
    χ₁ (p.1 - p.2) * (1 / Real.sqrt (4 * Real.pi * t)) *
      Real.exp (-((p.1 - p.2) ^ 2) / (4 * t))
  let φ₂ : ℝ → ℝ × ℝ → ℝ := fun t p => φ₁ t p + η p * chSol xstar t p.1
  have hφ₁_smooth : ContDiffOn ℝ ∞ (Function.uncurry φ₁) (Ioi 0 ×ˢ univ) :=
    contDiffOn_gaussCutoff χ₁
  have hη_smooth : ContDiff ℝ ∞ η :=
    (η₁.contDiff.comp contDiff_fst).mul
      (contDiff_const.sub (χ₂.contDiff.comp (contDiff_fst.sub contDiff_snd)))
  have hφ₂_smooth : ContDiffOn ℝ ∞ (Function.uncurry φ₂) (Ioi 0 ×ˢ univ) :=
    hφ₁_smooth.add ((hη_smooth.comp contDiff_snd).contDiffOn.mul hch_smooth)
  let V : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < R + 1 / 2 ∧ 3 * δ₀ / 4 < |p.1 - p.2|}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs)
  have hclV : closure U ⊆ V := by
    intro p hp
    refine ⟨by linarith [hcl_bound p hp], ?_⟩
    have hmin : δ₀ ≤ |p.1 - p.2| := hp₀_min hp
    linarith
  have hφ₁_V : ∀ t > 0, ∀ p ∈ V, φ₁ t p = 0 := by
    intro t _ p hp
    have hχ0 : χ₁ (p.1 - p.2) = 0 := by
      apply χ₁.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      dsimp [χ₁]; linarith [hp.2]
    simp [φ₁, hχ0]
  have hφ₂_V : ∀ t > 0, ∀ p ∈ V, φ₂ t p = chSol xstar t p.1 := by
    intro t ht p hp
    have h1 : φ₁ t p = 0 := hφ₁_V t ht p hp
    have hη1 : η₁ p.1 = 1 := by
      apply η₁.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      dsimp [η₁]; linarith [hp.1]
    have hχ2 : χ₂ (p.1 - p.2) = 0 := by
      apply χ₂.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      dsimp [χ₂]; linarith [hp.2]
    simp [φ₂, η, h1, hη1, hχ2]
  have hδ_φ₁_univ : DeltaTraceOn univ φ₁ := tendsto_gaussian_cutoff_trace hδ₀
  have hδ_φ₂_univ : DeltaTraceOn univ φ₂ := by
    intro f hf_smooth hf_compact _
    have hterm1 := hδ_φ₁_univ f hf_smooth hf_compact (subset_univ _)
    have hterm2 : Tendsto (fun t => ∫ p : ℝ × ℝ, (η p * chSol xstar t p.1) * f p)
        (𝓝[>] 0) (𝓝 0) := by
      have hf_abs_int : Integrable (fun p : ℝ × ℝ => |f p|) volume :=
        (hf_smooth.continuous.abs).integrable_of_hasCompactSupport hf_compact.abs
      have hzero : Tendsto (fun t : ℝ => (4 * Real.sqrt t) * ∫ p : ℝ × ℝ, |f p|)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hsqrt_tend.mul_const (∫ p : ℝ × ℝ, |f p|)
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [self_mem_nhdsWithin] with t ht
      calc ‖∫ p : ℝ × ℝ, (η p * chSol xstar t p.1) * f p‖
          ≤ ∫ p : ℝ × ℝ, ‖(η p * chSol xstar t p.1) * f p‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ p : ℝ × ℝ, (4 * Real.sqrt t) * |f p| := by
            apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
              (hf_abs_int.const_mul _)
            filter_upwards with p
            rw [norm_mul, Real.norm_eq_abs (f p)]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            by_cases hx : |p.1| < R + 1
            · have hη_nonneg : 0 ≤ η p :=
                mul_nonneg η₁.nonneg (by linarith [χ₂.le_one (x := p.1 - p.2)])
              have hη_le1 : η p ≤ 1 := by
                have h1 : 1 - χ₂ (p.1 - p.2) ≤ 1 := by linarith [χ₂.nonneg (x := p.1 - p.2)]
                dsimp [η]
                calc η₁ p.1 * (1 - χ₂ (p.1 - p.2))
                    ≤ 1 * 1 := mul_le_mul η₁.le_one h1 (by linarith [χ₂.le_one (x := p.1 - p.2)])
                      (by norm_num)
                  _ = 1 := one_mul 1
              have hch_pos : 0 < chSol xstar t p.1 := chSol_pos ht
              have hdist : 1 ≤ |p.1 - xstar| := by
                rw [abs_sub_comm]
                have h1 : p.1 ≤ R + 1 := (abs_le.mp hx.le).2
                dsimp [xstar]
                rw [abs_of_pos (by linarith)]
                linarith
              have hch_le := chSol_le_four_sqrt ht hdist
              rw [Real.norm_of_nonneg (mul_nonneg hη_nonneg hch_pos.le)]
              nlinarith
            · push Not at hx
              have hη1_0 : η₁ p.1 = 0 := by
                apply η₁.zero_of_le_dist
                simpa [η₁, Real.dist_eq] using hx
              simp [η, hη1_0]
        _ = (4 * Real.sqrt t) * ∫ p : ℝ × ℝ, |f p| := integral_const_mul _ _
    have hadd := hterm1.add hterm2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hint1 : Integrable (fun p : ℝ × ℝ => φ₁ t p * f p) volume := by
      have hc : Continuous (fun p : ℝ × ℝ => φ₁ t p) := by
        have h1 : Continuous (fun p : ℝ × ℝ => χ₁ (p.1 - p.2)) :=
          χ₁.continuous.comp (continuous_fst.sub continuous_snd)
        have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.1 - p.2) ^ 2) / (4 * t))) := by
          fun_prop
        exact (h1.mul continuous_const).mul h2
      exact (hc.mul hf_smooth.continuous).integrable_of_hasCompactSupport hf_compact.mul_left
    have hint2 : Integrable (fun p : ℝ × ℝ => (η p * chSol xstar t p.1) * f p) volume := by
      have hc_ch : Continuous (fun p : ℝ × ℝ => chSol xstar t p.1) := by
        dsimp [chSol, hk]
        refine Continuous.log ?_ (fun p => ?_)
        · fun_prop
        · have hpos : 0 < (Real.sqrt t)⁻¹ * Real.exp (-((p.1 - xstar) ^ 2) / (4 * t)) := by
            have ht' : 0 < t := ht
            positivity
          linarith
      exact ((hη_smooth.continuous.mul hc_ch).mul hf_smooth.continuous).integrable_of_hasCompactSupport
        hf_compact.mul_left
    rw [← integral_add hint1 hint2]
    congr 1; ext p; dsimp [φ₂]; ring
  have hsol1 : IsSolution U T φ₁ :=
    isSolution_of_smooth_and_eq_on_nhds hT hφ₁_smooth ⟨V, hV_open, hclV, hφ₁_V⟩
      hzero_pde hzero_mix (fun f hf1 hf2 _ => hδ_φ₁_univ f hf1 hf2 (subset_univ _))
  have hsol2 : IsSolution U T φ₂ :=
    isSolution_of_smooth_and_eq_on_nhds hT hφ₂_smooth ⟨V, hV_open, hclV, hφ₂_V⟩
      hch_pde hch_mix (fun f hf1 hf2 _ => hδ_φ₂_univ f hf1 hf2 (subset_univ _))
  obtain ⟨p, hp⟩ := hne
  refine ⟨φ₁, φ₂, hsol1, hsol2, hφ₁_smooth, hφ₂_smooth, hδ_φ₁_univ, hδ_φ₂_univ,
    T / 2, ⟨by linarith, by linarith⟩, p, hp, ?_⟩
  have hpV : p ∈ V := hclV (subset_closure hp)
  rw [hφ₁_V (T / 2) (by linarith) p hpV, hφ₂_V (T / 2) (by linarith) p hpV]
  exact (chSol_pos (by linarith)).ne

private lemma two_solutions_of_open_disjoint {U : Set (ℝ × ℝ)} {T R : ℝ}
    (hT : 0 < T) (hne : U.Nonempty) (hdisj : ∀ x : ℝ, (x, x) ∉ U)
    (hcl_bound : ∀ p ∈ closure U, |p.1| ≤ R) :
    ∃ φ ψ, IsSolution U T φ ∧ IsSolution U T ψ ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Ioi 0 ×ˢ univ) ∧
      ∃ t ∈ Ioo 0 T, ∃ p ∈ U, φ t p ≠ ψ t p := by
  set xstar : ℝ := R + 2
  let φ₁ : ℝ → ℝ × ℝ → ℝ := fun _ _ => 0
  let φ₂ : ℝ → ℝ × ℝ → ℝ := fun t p => chSol xstar t p.1
  have hzero_smooth : ContDiffOn ℝ ∞ (Function.uncurry φ₁) (Ioi 0 ×ˢ univ) := contDiffOn_const
  have hch_smooth : ContDiffOn ℝ ∞ (Function.uncurry φ₂) (Ioi 0 ×ˢ univ) := contDiffOn_chSol xstar
  have hzero_pde : ∀ t > 0, ∀ p : ℝ × ℝ,
      deriv (fun _ : ℝ => (0 : ℝ)) t =
        deriv (fun x : ℝ => deriv (fun _ : ℝ => (0 : ℝ)) x) p.1 +
          (deriv (fun _ : ℝ => (0 : ℝ)) p.1) ^ 2 := by intro _ _ _; simp
  have hch_pde : ∀ t > 0, ∀ p : ℝ × ℝ,
      deriv (fun s => chSol xstar s p.1) t =
        deriv (fun x => deriv (fun z => chSol xstar t z) x) p.1 +
          (deriv (fun x => chSol xstar t x) p.1) ^ 2 := fun t ht p => chSol_pde xstar ht p.1
  have hch_mix : ∀ p : ℝ × ℝ,
      deriv (fun x => deriv (fun _ : ℝ => chSol xstar T x) p.2) p.1 = 0 := by intro p; simp
  have hzero_mix : ∀ p : ℝ × ℝ,
      deriv (fun _ : ℝ => deriv (fun _ : ℝ => (0 : ℝ)) p.2) p.1 = 0 := by intro p; simp
  have hsqrt_tend : Tendsto (fun t : ℝ => 4 * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.sqrt_zero] at h1
    simpa using h1.const_mul 4
  have hδ_φ₁ : DeltaTraceOn U φ₁ := by
    intro f _ _ htsupp
    have hdiag0 : ∫ y : ℝ, f (y, y) = 0 := by
      have hzero : ∀ y : ℝ, f (y, y) = 0 := fun y =>
        image_eq_zero_of_notMem_tsupport (fun h => hdisj y (htsupp h))
      simp [hzero]
    simp [φ₁, hdiag0]
  have hδ_φ₂ : DeltaTraceOn U φ₂ := by
    intro f hf_smooth hf_compact htsupp
    have hdiag0 : ∫ y : ℝ, f (y, y) = 0 := by
      have hzero : ∀ y : ℝ, f (y, y) = 0 := fun y =>
        image_eq_zero_of_notMem_tsupport (fun h => hdisj y (htsupp h))
      simp [hzero]
    rw [hdiag0]
    have hf_abs_int : Integrable (fun p : ℝ × ℝ => |f p|) volume :=
      (hf_smooth.continuous.abs).integrable_of_hasCompactSupport hf_compact.abs
    have hzero : Tendsto (fun t : ℝ => (4 * Real.sqrt t) * ∫ p : ℝ × ℝ, |f p|)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt_tend.mul_const (∫ p : ℝ × ℝ, |f p|)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc ‖∫ p : ℝ × ℝ, φ₂ t p * f p‖
        ≤ ∫ p : ℝ × ℝ, ‖φ₂ t p * f p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, (4 * Real.sqrt t) * |f p| := by
          apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
            (hf_abs_int.const_mul _)
          filter_upwards with p
          by_cases hp : p ∈ tsupport f
          · have hpU : p ∈ closure U := subset_closure (htsupp hp)
            have hdist : 1 ≤ |p.1 - xstar| := by
              rw [abs_sub_comm]
              have h1 : p.1 ≤ R := (abs_le.mp (hcl_bound p hpU)).2
              dsimp [xstar]
              rw [abs_of_pos (by linarith)]
              linarith
            rw [norm_mul, Real.norm_eq_abs (f p),
              Real.norm_of_nonneg (chSol_pos ht).le]
            exact mul_le_mul_of_nonneg_right (chSol_le_four_sqrt ht hdist) (abs_nonneg _)
          · have hf0 : f p = 0 := image_eq_zero_of_notMem_tsupport hp
            simp [hf0]
      _ = (4 * Real.sqrt t) * ∫ p : ℝ × ℝ, |f p| := integral_const_mul _ _
  have hsol1 : IsSolution U T φ₁ :=
    isSolution_of_smooth_and_eq_on_nhds hT hzero_smooth
      ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩
      hzero_pde hzero_mix hδ_φ₁
  have hsol2 : IsSolution U T φ₂ :=
    isSolution_of_smooth_and_eq_on_nhds hT hch_smooth
      ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩
      hch_pde hch_mix hδ_φ₂
  obtain ⟨p, hp⟩ := hne
  refine ⟨φ₁, φ₂, hsol1, hsol2, hzero_smooth, hch_smooth,
    T / 2, ⟨by linarith, by linarith⟩, p, hp, ?_⟩
  dsimp [φ₁, φ₂]
  exact (chSol_pos (by linarith)).ne

private lemma two_solutions_of_disjoint {U : Set (ℝ × ℝ)} {T : ℝ}
    (_hU : IsOpen U) (hB : Bornology.IsBounded U) (_hS : SmoothBoundary U) (hT : 0 < T)
    (hne : U.Nonempty) (hdisj : ∀ x : ℝ, (x, x) ∉ U) :
    ∃ φ ψ, IsSolution U T φ ∧ IsSolution U T ψ ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Ioi 0 ×ˢ univ) ∧
      ((∀ x : ℝ, (x, x) ∉ closure U) → DeltaTraceOn univ φ ∧ DeltaTraceOn univ ψ) ∧
      ∃ t ∈ Ioo 0 T, ∃ p ∈ U, φ t p ≠ ψ t p := by
  obtain ⟨R₀, hR₀⟩ := hB.subset_closedBall (0 : ℝ × ℝ)
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hcl_bound : ∀ p ∈ closure U, |p.1| ≤ R := by
    intro p hp
    have hsub : closure U ⊆ Metric.closedBall (0 : ℝ × ℝ) R :=
      closure_minimal (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
        Metric.isClosed_closedBall
    have hball := hsub hp
    rw [Metric.mem_closedBall, Prod.dist_eq] at hball
    have h1 := (le_max_left _ _).trans hball
    simpa [Real.dist_eq] using h1
  by_cases hcl : ∀ x : ℝ, (x, x) ∉ closure U
  · obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7⟩ :=
      two_solutions_of_closure_disjoint hB hT hne hR_nonneg hcl_bound hcl
    exact ⟨φ, ψ, h1, h2, h3, h4, fun _ => ⟨h5, h6⟩, h7⟩
  · obtain ⟨φ, ψ, h1, h2, h3, h4, h5⟩ :=
      two_solutions_of_open_disjoint hT hne hdisj hcl_bound
    exact ⟨φ, ψ, h1, h2, h3, h4, fun h => (hcl h).elim, h5⟩

/-! ### Part 3: Concrete smooth bounded domain avoiding the diagonal -/

private lemma exists_disjoint_smooth_domain :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Bornology.IsBounded U ∧ SmoothBoundary U ∧
      U.Nonempty ∧ ∀ x : ℝ, (x, x) ∉ U := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 - 3) ^ 2 + p.2 ^ 2 < 1}
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (3, 0)]
    refine ⟨1, fun p hp => ?_⟩
    dsimp [U] at hp
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |p.1 - 3| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hp, sq_nonneg p.2]
    have h2 : |p.2 - 0| ≤ 1 := by
      rw [sub_zero, abs_le]; constructor <;> nlinarith [hp, sq_nonneg (p.1 - 3)]
    exact max_le h1 h2
  · intro p hp
    have hcl_sub : closure U ⊆ {q : ℝ × ℝ | (q.1 - 3) ^ 2 + q.2 ^ 2 ≤ 1} :=
      closure_minimal (fun q (hq : (q.1 - 3) ^ 2 + q.2 ^ 2 < 1) => le_of_lt hq)
        (isClosed_le (by fun_prop) continuous_const)
    have hle : (p.1 - 3) ^ 2 + p.2 ^ 2 ≤ 1 := hcl_sub hp.1
    have hnot : ¬ (p.1 - 3) ^ 2 + p.2 ^ 2 < 1 := by
      intro hlt
      have hopen : IsOpen U := isOpen_lt (by fun_prop) continuous_const
      rw [frontier, hopen.interior_eq] at hp
      exact hp.2 hlt
    have heq : (p.1 - 3) ^ 2 + p.2 ^ 2 = 1 := le_antisymm hle (not_lt.mp hnot)
    refine ⟨univ, fun q => (q.1 - 3) ^ 2 + q.2 ^ 2 - 1, isOpen_univ, trivial, ?_, ?_, ?_, ?_⟩
    · exact (((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)).sub
        contDiff_const |>.contDiffOn
    · linarith
    · have hdx : deriv (fun x : ℝ => (x - 3) ^ 2 + p.2 ^ 2 - 1) p.1 = 2 * (p.1 - 3) := by
        have hd : HasDerivAt (fun x : ℝ => (x - 3) ^ 2 + p.2 ^ 2 - 1) (2 * (p.1 - 3)) p.1 := by
          simpa using ((((hasDerivAt_id p.1).sub_const 3).pow 2).add_const (p.2 ^ 2)).sub_const 1
        exact hd.deriv
      have hdy : deriv (fun y : ℝ => (p.1 - 3) ^ 2 + y ^ 2 - 1) p.2 = 2 * p.2 := by
        have hd : HasDerivAt (fun y : ℝ => (p.1 - 3) ^ 2 + y ^ 2 - 1) (2 * p.2) p.2 := by
          simpa using (((hasDerivAt_id p.2).pow 2).const_add ((p.1 - 3) ^ 2)).sub_const 1
        exact hd.deriv
      rw [hdx, hdy]
      by_contra hboth
      push Not at hboth
      nlinarith
    · intro q _
      dsimp [U]
      exact sub_neg.symm
  · exact ⟨(3, 0), by norm_num [U]⟩
  · intro x hx
    dsimp [U] at hx
    nlinarith [sq_nonneg (x - 3 / 2)]

end OMA.P_mo_368321_c3

theorem OMA.solution : type_of% @OMA.S_mo_368321_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T hU _hB _hS hT ⟨x₀, hx₀⟩ ⟨φ, hφ⟩
    exact OMA.P_mo_368321_c3.no_solution_of_diag hU hT hx₀ hφ
  · intro U T hU hB hS hT hne hdisj
    exact OMA.P_mo_368321_c3.two_solutions_of_disjoint hU hB hS hT hne hdisj
  · intro U T hU hB hS hT
    constructor
    · intro huniq
      by_contra hnot
      push Not at hnot
      obtain ⟨hne, hdisj⟩ := hnot
      obtain ⟨φ, ψ, hφ, hψ, _, _, _, t, ht, p, hp, hne_val⟩ :=
        OMA.P_mo_368321_c3.two_solutions_of_disjoint hU hB hS hT hne hdisj
      exact hne_val (huniq φ ψ hφ hψ t ht p hp)
    · rintro (rfl | ⟨x₀, hx₀⟩) φ ψ hφ _hψ t _ht p hp
      · exact hp.elim
      · exact (OMA.P_mo_368321_c3.no_solution_of_diag hU hT hx₀ hφ).elim
  · intro hall
    obtain ⟨U, hU, hB, hS, hne, hdisj⟩ := OMA.P_mo_368321_c3.exists_disjoint_smooth_domain
    obtain ⟨φ, ψ, hφ, hψ, _, _, _, t, ht, p, hp, hne_val⟩ :=
      OMA.P_mo_368321_c3.two_solutions_of_disjoint hU hB hS one_pos hne hdisj
    exact hne_val (hall U 1 hU hB hS one_pos φ ψ hφ hψ t ht p hp)
