import OMAStatements.S_mo_227986_c2

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open OMA.S_mo_227986_c2
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227986_c2.main) := by
  intro h
  let Ω : Set (Space 1) := ball 0 1
  let μ : Measure (Space 1) := volume.restrict Ω
  have hb : Bornology.IsBounded Ω := isBounded_ball
  have hm : volume Ω ≠ ∞ := hb.measure_lt_top.ne
  letI : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ] using hm.lt_top⟩
  have hpos : volume Ω ≠ 0 := (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hμ : μ ≠ 0 := by
    intro hz
    apply hpos
    simpa [μ, Measure.restrict_apply_univ] using congrArg (fun m : Measure (Space 1) => m univ) hz
  let hc : MemLp (fun _ : Space 1 => (1 : ℝ)) 2 μ := memLp_const 1
  let v : ScalarL2 Ω := hc.toLp _
  have hv : (⇑v) =ᵐ[μ] fun _ => (1 : ℝ) := hc.coeFn_toLp
  have hV : InV Ω false v 0 := by
    refine ⟨?_, by simp⟩
    intro φ hφ e
    rcases hφ with ⟨hs, hk, hsub⟩
    have hleft : (fun x => v x * fderiv ℝ φ x e) =ᵐ[μ]
        (fun x => fderiv ℝ φ x e) :=
      hv.mono (fun x hx => by simp [hx])
    have hright : (fun x => inner ℝ ((0 : VectorL2 Ω) x) e * φ x) =ᵐ[μ]
        (fun _ => (0 : ℝ)) :=
      (Lp.coeFn_zero (E := Space 1) (p := 2) (μ := μ)).mono
        (fun x hx => by simpa only [hx, Pi.zero_apply, inner_zero_left, zero_mul])
    rw [integral_congr_ae hleft, integral_congr_ae hright]
    simp only [integral_zero, neg_zero]
    rw [← integral_indicator isOpen_ball.measurableSet]
    have heq : Ω.indicator (fun x => fderiv ℝ φ x e) = fun x => fderiv ℝ φ x e := by
      funext x
      by_cases hx : x ∈ Ω
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ (fun h => hx (hsub h)),
          ContinuousLinearMap.zero_apply]
    rw [heq]
    have hi : Integrable (fun x => fderiv ℝ φ x e) volume :=
      ((hs.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
        (hk.fderiv (𝕜 := ℝ))).apply_continuousLinearMap e
    have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (Space 1))) (f := fun _ => (1 : ℝ)) (g := φ) (v := e)
      (by simp) (by simpa using hi)
      (by simpa using hs.continuous.integrable_of_hasCompactSupport hk)
      (fun _ _ => differentiableAt_const _) (fun x _ => (hs.differentiable (by simp)) x)
    simpa using ibp
  obtain ⟨C, γ, α, hC, hγ, hα, hd⟩ :=
    h 1 (by decide) Ω isOpen_ball ((convex_ball _ _).isConnected ⟨0, mem_ball_self zero_lt_one⟩) hb false
  have hn : eLpNorm (⇑v) ∞ μ = 1 := by
    rw [eLpNorm_congr_ae hv, eLpNorm_const _ (by simp) hμ]
    simp
  have htend : Tendsto (fun t : ℝ => C * t ^ (-γ) *
      (eLpNorm (⇑v) 1 μ).toReal ^ α) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (show 0 < γ from hγ)
    simpa using (ht.const_mul C).mul_const ((eLpNorm (⇑v) 1 μ).toReal ^ α)
  have hsmall := (tendsto_order.1 htend).2 1 zero_lt_one
  obtain ⟨a, ha⟩ := eventually_atTop.1 hsmall
  let t := max a 1
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  letI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    ⟨by simp [Measure.restrict_apply_univ, Real.volume_Ioo]⟩
  have hw : WeakHeat Ω false T v (fun _ => v) (fun _ => 0) := by
    refine ⟨continuousOn_const, rfl, memLp_const v, MemLp.zero',
      Filter.Eventually.of_forall (fun _ => hV), ?_⟩
    intro w H _ s hs
    simp
  have hd' := hd T hT v ((memLp_const 1).ae_eq hv.symm) _ _ hw t
    ⟨ht, by dsimp [T]; linarith⟩
  rw [hn] at hd'
  have hk := ha t (le_max_left _ _)
  exact (not_lt_of_ge hd') (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hk)
