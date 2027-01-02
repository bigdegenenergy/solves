import OMAStatements.S_mo_353437_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_353437_c2

namespace OMA.P_mo_353437_c2

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction CompactlySupported

section Kantorovich

variable {X Y : Type}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
  [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def prodProb (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y) :
    ProbabilityMeasure (X × Y) :=
  ⟨(μ : Measure X).prod (η : Measure Y), inferInstance⟩

private lemma joint_prodProb (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y) :
    Joint μ η (prodProb μ η) := by
  constructor
  · change ((μ : Measure X).prod (η : Measure Y)).map Prod.fst = (μ : Measure X)
    simp [Measure.map_fst_prod]
  · change ((μ : Measure X).prod (η : Measure Y)).map Prod.snd = (η : Measure Y)
    simp [Measure.map_snd_prod]

private lemma continuous_integrable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) (f : C(Z, ℝ)) :
    Integrable f (μ : Measure Z) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma avg_comp_fst {μ : ProbabilityMeasure X} {η : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (X × Y)} (hJ : Joint μ η ρ) (u : C(X, ℝ)) :
    avg ρ (fun p => u p.1) = avg μ u := by
  have hmap := hJ.1
  unfold avg
  rw [← hmap, integral_map measurable_fst.aemeasurable u.continuous.aestronglyMeasurable]

private lemma avg_comp_snd {μ : ProbabilityMeasure X} {η : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (X × Y)} (hJ : Joint μ η ρ) (v : C(Y, ℝ)) :
    avg ρ (fun p => v p.2) = avg η v := by
  have hmap := hJ.2
  unfold avg
  rw [← hmap, integral_map measurable_snd.aemeasurable v.continuous.aestronglyMeasurable]

private lemma avg_le_add_of_joint {μ : ProbabilityMeasure X} {η : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (X × Y)} (hJ : Joint μ η ρ)
    (h : C(X × Y, ℝ)) (u : C(X, ℝ)) (v : C(Y, ℝ))
    (huv : ∀ x y, h (x, y) ≤ u x + v y) :
    avg ρ h ≤ avg μ u + avg η v := by
  rw [← avg_comp_fst hJ u, ← avg_comp_snd hJ v]
  unfold avg
  have hu : Integrable (fun p : X × Y => u p.1) (ρ : Measure (X × Y)) :=
    continuous_integrable ρ (u.comp ⟨Prod.fst, continuous_fst⟩)
  have hv : Integrable (fun p : X × Y => v p.2) (ρ : Measure (X × Y)) :=
    continuous_integrable ρ (v.comp ⟨Prod.snd, continuous_snd⟩)
  rw [← integral_add hu hv]
  exact integral_mono (continuous_integrable ρ h) (hu.add hv) (fun p => huv p.1 p.2)

private lemma avg_add {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) (f g : C(Z, ℝ)) :
    avg μ ⇑(f + g) = avg μ ⇑f + avg μ ⇑g := by
  unfold avg
  exact integral_add (continuous_integrable μ f) (continuous_integrable μ g)

private lemma avg_smul {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) (t : ℝ) (f : C(Z, ℝ)) :
    avg μ ⇑(t • f) = t * avg μ ⇑f := by
  unfold avg
  exact integral_smul t (fun x => f x)

private lemma avg_const {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) (c : ℝ) :
    avg μ ⇑(ContinuousMap.const Z c) = c := by
  unfold avg
  simp [ContinuousMap.const_apply]

private lemma avg_zero {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) :
    avg μ ⇑(0 : C(Z, ℝ)) = 0 := by
  unfold avg
  simp

private lemma avg_neg {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : ProbabilityMeasure Z) (f : C(Z, ℝ)) :
    avg μ ⇑(-f) = - avg μ ⇑f := by
  unfold avg
  exact integral_neg (fun x => f x)

private lemma add_le_avg_of_joint {μ : ProbabilityMeasure X} {η : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (X × Y)} (hJ : Joint μ η ρ)
    (h : C(X × Y, ℝ)) (u : C(X, ℝ)) (v : C(Y, ℝ))
    (huv : ∀ x y, u x + v y ≤ h (x, y)) :
    avg μ u + avg η v ≤ avg ρ h := by
  have := avg_le_add_of_joint hJ (-h) (-u) (-v) (fun x y => by
    simp only [ContinuousMap.neg_apply]
    linarith [huv x y])
  rw [avg_neg, avg_neg, avg_neg] at this
  linarith

private def kantSet (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) : Set ℝ :=
  { t | ∃ (u : C(X, ℝ)) (v : C(Y, ℝ)),
    (∀ x y, h (x, y) ≤ u x + v y) ∧ t = avg μ u + avg η v }

private noncomputable def kantSub (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) : ℝ :=
  sInf (kantSet μ η h)

private lemma kantSet_nonempty (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) : (kantSet μ η h).Nonempty := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨avg μ (ContinuousMap.const X M) + avg η 0,
    ContinuousMap.const X M, 0, ?_, rfl⟩
  intro x y
  have hxy : ‖h (x, y)‖ ≤ M := hM (x, y) (Set.mem_univ _)
  simp only [ContinuousMap.const_apply, ContinuousMap.zero_apply, add_zero]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hxy)

private lemma kantSet_bddBelow (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) : BddBelow (kantSet μ η h) := by
  refine ⟨avg (prodProb μ η) h, ?_⟩
  rintro t ⟨u, v, huv, rfl⟩
  exact avg_le_add_of_joint (joint_prodProb μ η) h u v huv

private lemma kantSub_le (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) (u : C(X, ℝ)) (v : C(Y, ℝ))
    (huv : ∀ x y, h (x, y) ≤ u x + v y) :
    kantSub μ η h ≤ avg μ u + avg η v :=
  csInf_le (kantSet_bddBelow μ η h) ⟨u, v, huv, rfl⟩

private lemma le_kantSub_of_joint {μ : ProbabilityMeasure X} {η : ProbabilityMeasure Y}
    {ρ : ProbabilityMeasure (X × Y)} (hJ : Joint μ η ρ) (h : C(X × Y, ℝ)) :
    avg ρ h ≤ kantSub μ η h := by
  refine le_csInf (kantSet_nonempty μ η h) ?_
  rintro t ⟨u, v, huv, rfl⟩
  exact avg_le_add_of_joint hJ h u v huv

private lemma kantSub_add (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h₁ h₂ : C(X × Y, ℝ)) :
    kantSub μ η (h₁ + h₂) ≤ kantSub μ η h₁ + kantSub μ η h₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨t₁, ⟨u₁, v₁, huv₁, rfl⟩, ht₁⟩ :=
    exists_lt_of_csInf_lt (kantSet_nonempty μ η h₁) (lt_add_of_pos_right (kantSub μ η h₁) hε2)
  obtain ⟨t₂, ⟨u₂, v₂, huv₂, rfl⟩, ht₂⟩ :=
    exists_lt_of_csInf_lt (kantSet_nonempty μ η h₂) (lt_add_of_pos_right (kantSub μ η h₂) hε2)
  have hle : kantSub μ η (h₁ + h₂) ≤ avg μ (u₁ + u₂) + avg η (v₁ + v₂) :=
    kantSub_le μ η (h₁ + h₂) (u₁ + u₂) (v₁ + v₂) fun x y => by
      simp only [ContinuousMap.add_apply]
      linarith [huv₁ x y, huv₂ x y]
  rw [show (⇑u₁ + ⇑u₂) = ⇑(u₁ + u₂) from rfl, show (⇑v₁ + ⇑v₂) = ⇑(v₁ + v₂) from rfl,
    avg_add, avg_add] at hle
  linarith

private lemma kantSub_smul_pos (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (c : ℝ) (hc : 0 < c) (h : C(X × Y, ℝ)) :
    kantSub μ η (c • h) = c * kantSub μ η h := by
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    refine le_csInf (kantSet_nonempty μ η h) ?_
    rintro t ⟨u, v, huv, rfl⟩
    rw [div_le_iff₀' hc]
    have hle := kantSub_le μ η (c • h) (c • u) (c • v) fun x y => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      nlinarith [huv x y]
    rw [avg_smul, avg_smul] at hle
    linarith
  · refine le_csInf (kantSet_nonempty μ η (c • h)) ?_
    rintro t ⟨u, v, huv, rfl⟩
    have hle := kantSub_le μ η h (c⁻¹ • u) (c⁻¹ • v) fun x y => by
      have hxy := huv x y
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at hxy ⊢
      have hc0 : c ≠ 0 := ne_of_gt hc
      have hmul := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hc.le)
      have hL : c⁻¹ * (c * h (x, y)) = h (x, y) := by field_simp [hc0]
      linarith
    rw [avg_smul, avg_smul] at hle
    have hc0 : c ≠ 0 := ne_of_gt hc
    calc c * kantSub μ η h
        ≤ c * (c⁻¹ * avg μ u + c⁻¹ * avg η v) := mul_le_mul_of_nonneg_left hle hc.le
      _ = avg μ u + avg η v := by field_simp [hc0]

private lemma kantSub_nonpos (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) (hh : ∀ p, h p ≤ 0) :
    kantSub μ η h ≤ 0 := by
  have hle := kantSub_le μ η h 0 0 (fun x y => by
    simp only [ContinuousMap.zero_apply, add_zero]
    exact hh (x, y))
  rwa [avg_zero, avg_zero, add_zero] at hle

private lemma kantSub_zero (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y) :
    kantSub μ η 0 = 0 := by
  apply le_antisymm
  · exact kantSub_nonpos μ η 0 (fun _ => le_rfl)
  · have := le_kantSub_of_joint (joint_prodProb μ η) 0
    rwa [avg_zero] at this

private lemma kantSub_comp_fst (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (u : C(X, ℝ)) :
    kantSub μ η (u.comp ⟨Prod.fst, continuous_fst⟩) = avg μ u := by
  apply le_antisymm
  · have hle := kantSub_le μ η (u.comp ⟨Prod.fst, continuous_fst⟩) u 0 (fun x y => by simp)
    rwa [avg_zero, add_zero] at hle
  · have hle := le_kantSub_of_joint (joint_prodProb μ η) (u.comp ⟨Prod.fst, continuous_fst⟩)
    change avg (prodProb μ η) (fun p => u p.1) ≤ _ at hle
    rwa [avg_comp_fst (joint_prodProb μ η) u] at hle

private lemma kantSub_comp_snd (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (v : C(Y, ℝ)) :
    kantSub μ η (v.comp ⟨Prod.snd, continuous_snd⟩) = avg η v := by
  apply le_antisymm
  · have hle := kantSub_le μ η (v.comp ⟨Prod.snd, continuous_snd⟩) 0 v (fun x y => by simp)
    rwa [avg_zero, zero_add] at hle
  · have hle := le_kantSub_of_joint (joint_prodProb μ η) (v.comp ⟨Prod.snd, continuous_snd⟩)
    change avg (prodProb μ η) (fun p => v p.2) ≤ _ at hle
    rwa [avg_comp_snd (joint_prodProb μ η) v] at hle

private theorem exists_joint_avg_eq_kantSub (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (h : C(X × Y, ℝ)) :
    ∃ ρ : ProbabilityMeasure (X × Y), Joint μ η ρ ∧ avg ρ h = kantSub μ η h := by
  by_cases hh : h = 0
  · subst hh
    exact ⟨prodProb μ η, joint_prodProb μ η, by rw [avg_zero, kantSub_zero]⟩
  let N : C(X × Y, ℝ) → ℝ := kantSub μ η
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ g, N (c • g) = c * N g :=
    fun c hc g => kantSub_smul_pos μ η c hc g
  have hN_add : ∀ g₁ g₂, N (g₁ + g₂) ≤ N g₁ + N g₂ :=
    fun g₁ g₂ => kantSub_add μ η g₁ g₂
  have hN_0 : N 0 = 0 := kantSub_zero μ η
  let φ : ℝ →ₗ[ℝ] C(X × Y, ℝ) := LinearMap.toSpanSingleton ℝ C(X × Y, ℝ) h
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hsub : (a - b) • h = 0 := by
      simp only [φ, LinearMap.toSpanSingleton_apply] at hab
      rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · linarith
    · exact absurd h0 hh
  let S : Submodule ℝ C(X × Y, ℝ) := LinearMap.range φ
  let e : S ≃ₗ[ℝ] ℝ := (LinearEquiv.ofInjective φ hφ_inj).symm
  let f₀ : S →ₗ[ℝ] ℝ := (LinearMap.toSpanSingleton ℝ ℝ (N h)).comp e.toLinearMap
  let f : C(X × Y, ℝ) →ₗ.[ℝ] ℝ := ⟨S, f₀⟩
  have hf_le : ∀ x : f.domain, f x ≤ N x := by
    intro x
    obtain ⟨t, ht⟩ := x.2
    have he : e x = t := by
      apply hφ_inj
      have h1 : (LinearEquiv.ofInjective φ hφ_inj) (e x) = x :=
        (LinearEquiv.ofInjective φ hφ_inj).apply_symm_apply x
      have h2 : φ (e x) = x.1 := congrArg Subtype.val h1
      rw [h2, ht]
    have hxval : (x : C(X × Y, ℝ)) = t • h := by
      simpa [φ, LinearMap.toSpanSingleton_apply] using ht.symm
    change f₀ x ≤ N x.1
    rw [show f₀ x = t * N h by simp [f₀, he, LinearMap.toSpanSingleton_apply, smul_eq_mul]]
    rw [hxval]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hnt : 0 < -t := neg_pos.mpr ht_neg
      have hadd : N 0 ≤ N (t • h) + N ((-t) • h) := by
        simpa [← add_smul] using hN_add (t • h) ((-t) • h)
      rw [hN_0, hN_hom (-t) hnt h] at hadd
      linarith
    · simp [hN_0]
    · rw [hN_hom t ht_pos h]
  obtain ⟨Λ, hΛ_eq, hΛ_le⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hf_le
  have hΛ_h : Λ h = N h := by
    have hmem : h ∈ f.domain := ⟨1, by simp [φ]⟩
    have he : e ⟨h, hmem⟩ = 1 := by
      apply hφ_inj
      have h1 : φ (e ⟨h, hmem⟩) = h :=
        congrArg Subtype.val ((LinearEquiv.ofInjective φ hφ_inj).apply_symm_apply ⟨h, hmem⟩)
      rw [h1]
      simp [φ]
    have := hΛ_eq ⟨h, hmem⟩
    simpa [f, f₀, he, LinearMap.toSpanSingleton_apply] using this
  have hΛ_nonneg : ∀ g : C(X × Y, ℝ), (∀ p, 0 ≤ g p) → 0 ≤ Λ g := by
    intro g hg
    have h1 : Λ (-g) ≤ N (-g) := hΛ_le (-g)
    have h2 : N (-g) ≤ 0 := kantSub_nonpos μ η (-g) (fun p => by
      simp only [ContinuousMap.neg_apply]
      linarith [hg p])
    rw [map_neg] at h1
    linarith
  have hΛ_fst : ∀ u : C(X, ℝ), Λ (u.comp ⟨Prod.fst, continuous_fst⟩) = avg μ u := by
    intro u
    let u₁ : C(X × Y, ℝ) := u.comp ⟨Prod.fst, continuous_fst⟩
    apply le_antisymm
    · exact (hΛ_le u₁).trans_eq (kantSub_comp_fst μ η u)
    · have h1 : Λ (-u₁) ≤ -avg μ u :=
        (hΛ_le (-u₁)).trans_eq ((kantSub_comp_fst μ η (-u)).trans (avg_neg μ u))
      rw [map_neg] at h1
      linarith
  have hΛ_snd : ∀ v : C(Y, ℝ), Λ (v.comp ⟨Prod.snd, continuous_snd⟩) = avg η v := by
    intro v
    let v₂ : C(X × Y, ℝ) := v.comp ⟨Prod.snd, continuous_snd⟩
    apply le_antisymm
    · exact (hΛ_le v₂).trans_eq (kantSub_comp_snd μ η v)
    · have h1 : Λ (-v₂) ≤ -avg η v :=
        (hΛ_le (-v₂)).trans_eq ((kantSub_comp_snd μ η (-v)).trans (avg_neg η v))
      rw [map_neg] at h1
      linarith
  let Λp : C_c(X × Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => Λ g.toContinuousMap
      map_add' := fun g₁ g₂ => Λ.map_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g => Λ.map_smul c g.toContinuousMap
      monotone' := fun g₁ g₂ hle => by
        have hsub : 0 ≤ Λ (g₂.toContinuousMap - g₁.toContinuousMap) :=
          hΛ_nonneg _ (fun p => sub_nonneg.mpr (hle p))
        rw [map_sub] at hsub
        linarith }
  let m : Measure (X × Y) := RealRMK.rieszMeasure Λp
  have hm_int : ∀ g : C(X × Y, ℝ), ∫ p, g p ∂m = Λ g := by
    intro g
    let gc : C_c(X × Y, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    exact RealRMK.integral_rieszMeasure Λp gc
  have hm_univ_real : m.real Set.univ = 1 := by
    have h1 := hm_int (ContinuousMap.const (X × Y) 1)
    have hΛ1 : Λ (ContinuousMap.const (X × Y) 1) = 1 := by
      have : ContinuousMap.const (X × Y) (1 : ℝ) =
          (ContinuousMap.const X 1).comp ⟨Prod.fst, continuous_fst⟩ := rfl
      rw [this, hΛ_fst, avg_const]
    rw [hΛ1] at h1
    simpa [Measure.real] using h1
  have hm_univ_lt_top : m Set.univ < ⊤ := isCompact_univ.measure_lt_top
  have hm_prob : IsProbabilityMeasure m := by
    constructor
    have : m Set.univ = ENNReal.ofReal (m.real Set.univ) :=
      (ENNReal.ofReal_toReal hm_univ_lt_top.ne).symm
    rw [this, hm_univ_real, ENNReal.ofReal_one]
  let ρ : ProbabilityMeasure (X × Y) := ⟨m, hm_prob⟩
  refine ⟨ρ, ?_, ?_⟩
  · constructor
    · change m.map Prod.fst = (μ : Measure X)
      have : IsFiniteMeasure (m.map Prod.fst) := Measure.isFiniteMeasure_map m Prod.fst
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro u
      rw [integral_map measurable_fst.aemeasurable u.continuous.aestronglyMeasurable]
      change ∫ p, (u.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩) p ∂m =
        avg μ u.toContinuousMap
      rw [hm_int, hΛ_fst]
    · change m.map Prod.snd = (η : Measure Y)
      have : IsFiniteMeasure (m.map Prod.snd) := Measure.isFiniteMeasure_map m Prod.snd
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro v
      rw [integral_map measurable_snd.aemeasurable v.continuous.aestronglyMeasurable]
      change ∫ p, (v.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) p ∂m =
        avg η v.toContinuousMap
      rw [hm_int, hΛ_snd]
  · change ∫ p, h p ∂m = N h
    rw [hm_int, hΛ_h]

private lemma exists_joint_min_eq_dual (μ : ProbabilityMeasure X) (η : ProbabilityMeasure Y)
    (c : C(X × Y, ℝ)) :
    ∃ ν : ProbabilityMeasure (X × Y), Joint μ η ν ∧
      ∀ r : ℝ,
        (∀ f : C(X, ℝ), ∀ g : C(Y, ℝ), (∀ x y, f x + g y ≤ c (x, y)) →
          avg μ f + avg η g ≤ r) →
        avg ν c ≤ r := by
  obtain ⟨ν, hJ, havg⟩ := exists_joint_avg_eq_kantSub μ η (-c)
  refine ⟨ν, hJ, fun r hr => ?_⟩
  have hν_eq : avg ν c = - kantSub μ η (-c) := by
    have := avg_neg ν c
    linarith
  rw [hν_eq, neg_le]
  refine le_csInf (kantSet_nonempty μ η (-c)) ?_
  rintro t ⟨u, v, huv, rfl⟩
  have hfg : ∀ x y, (-u) x + (-v) y ≤ c (x, y) := by
    intro x y
    simp only [ContinuousMap.neg_apply]
    have := huv x y
    simp only [ContinuousMap.neg_apply] at this
    linarith
  have hbound := hr (-u) (-v) hfg
  rw [avg_neg, avg_neg] at hbound
  linarith

end Kantorovich

section Part1

private noncomputable def sqC (a b : ℕ) : C(Blocks a b × Blocks a b, ℝ) :=
  ⟨OMA.S_mo_353437_c2.sq, by
    unfold OMA.S_mo_353437_c2.sq
    fun_prop⟩

private lemma cost_nonneg {a b : ℕ} (z : Blocks a b × Blocks a b) : 0 ≤ OMA.S_mo_353437_c2.sq z := by
  unfold OMA.S_mo_353437_c2.sq
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma sq_le_dim {a b : ℕ} (z : Blocks a b × Blocks a b) : OMA.S_mo_353437_c2.sq z ≤ (a : ℝ) + (b : ℝ) := by
  unfold OMA.S_mo_353437_c2.sq
  have hunit : ∀ x y : unitInterval, ((x : ℝ) - (y : ℝ)) ^ 2 ≤ 1 := by
    intro x y
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hy0 : 0 ≤ (y : ℝ) := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    nlinarith
  apply add_le_add
  · calc ∑ i : Fin a, ((z.1.1 i : ℝ) - (z.2.1 i : ℝ)) ^ 2
        ≤ ∑ _i : Fin a, (1 : ℝ) := Finset.sum_le_sum fun i _ => hunit _ _
      _ = (a : ℝ) := by simp
  · calc ∑ j : Fin b, ((z.1.2 j : ℝ) - (z.2.2 j : ℝ)) ^ 2
        ≤ ∑ _j : Fin b, (1 : ℝ) := Finset.sum_le_sum fun j _ => hunit _ _
      _ = (b : ℝ) := by simp

private lemma inner_nonempty {a b : ℕ} (π τ : ProbabilityMeasure (Blocks a b)) :
    {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq}.Nonempty :=
  ⟨avg (prodProb π τ) OMA.S_mo_353437_c2.sq, prodProb π τ, joint_prodProb π τ, rfl⟩

private lemma inner_bddBelow {a b : ℕ} (π τ : ProbabilityMeasure (Blocks a b)) :
    BddBelow {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq} := by
  refine ⟨0, ?_⟩
  rintro t ⟨ν, _, rfl⟩
  unfold avg
  exact integral_nonneg fun z => cost_nonneg z

private lemma outer_nonempty {a b : ℕ} (μ : ProbabilityMeasure (Cube a))
    (η : ProbabilityMeasure (Cube b)) (τ : ProbabilityMeasure (Blocks a b)) :
    {v | ∃ π, Joint μ η π ∧ v = sInf {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq}}.Nonempty :=
  ⟨_, prodProb μ η, joint_prodProb μ η, rfl⟩

private lemma outer_bddAbove {a b : ℕ} (μ : ProbabilityMeasure (Cube a))
    (η : ProbabilityMeasure (Cube b)) (τ : ProbabilityMeasure (Blocks a b)) :
    BddAbove {v | ∃ π, Joint μ η π ∧ v = sInf {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq}} := by
  refine ⟨(a : ℝ) + (b : ℝ), ?_⟩
  rintro v ⟨π, _, rfl⟩
  have hle := csInf_le (inner_bddBelow π τ) ⟨prodProb π τ, joint_prodProb π τ, rfl⟩
  refine hle.trans ?_
  unfold avg
  calc ∫ z, OMA.S_mo_353437_c2.sq z ∂(prodProb π τ : Measure (Blocks a b × Blocks a b))
      ≤ ∫ _z, ((a : ℝ) + (b : ℝ)) ∂(prodProb π τ : Measure (Blocks a b × Blocks a b)) :=
        integral_mono (continuous_integrable (prodProb π τ) (sqC a b))
          (integrable_const _) (fun z => sq_le_dim z)
    _ = (a : ℝ) + (b : ℝ) := by simp

private theorem part1 (a b : ℕ) (μ : ProbabilityMeasure (Cube a))
    (η : ProbabilityMeasure (Cube b)) (τ : ProbabilityMeasure (Blocks a b)) (r : ℝ) :
    value μ η τ ≤ r ↔ DualBound μ η τ r := by
  constructor
  · intro hval f g hfg ε hε
    have hsup : ∀ π, Joint μ η π → avg π f ≤ r - avg τ g := by
      intro π hJπ
      have hinner_le : sInf {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq} ≤ r :=
        (le_csSup (outer_bddAbove μ η τ) ⟨π, hJπ, rfl⟩).trans hval
      have hfg_le : avg π f + avg τ g ≤ sInf {t | ∃ ν, Joint π τ ν ∧ t = avg ν OMA.S_mo_353437_c2.sq} := by
        refine le_csInf (inner_nonempty π τ) ?_
        rintro t ⟨ν, hJν, rfl⟩
        exact add_le_avg_of_joint hJν (sqC a b) f g hfg
      linarith
    obtain ⟨π₀, hJπ₀, havgπ₀⟩ := exists_joint_avg_eq_kantSub μ η f
    have hK_lt : kantSub μ η f < r - avg τ g + ε := by
      have := hsup π₀ hJπ₀
      linarith
    obtain ⟨t, ⟨u, v, huv, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (kantSet_nonempty μ η f) hK_lt
    exact ⟨u, v, huv, by linarith⟩
  · intro hdual
    refine csSup_le (outer_nonempty μ η τ) ?_
    rintro v ⟨π, hJπ, rfl⟩
    obtain ⟨ν, hJν, hν_bound⟩ := exists_joint_min_eq_dual π τ (sqC a b)
    have hinf_le : sInf {t | ∃ ν', Joint π τ ν' ∧ t = avg ν' OMA.S_mo_353437_c2.sq} ≤ avg ν OMA.S_mo_353437_c2.sq :=
      csInf_le (inner_bddBelow π τ) ⟨ν, hJν, rfl⟩
    refine hinf_le.trans (hν_bound r ?_)
    intro f g hfg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, v, huv, hsum⟩ := hdual f g hfg ε hε
    have hpf : avg π f ≤ avg μ u + avg η v :=
      avg_le_add_of_joint hJπ f u v huv
    linarith

end Part1

section Part2

private lemma sq_basisPt {n m : ℕ} (i i' : Fin n) (j j' : Fin m) :
    OMA.S_mo_353437_c2.sq ((basisPt i, basisPt j), (basisPt i', basisPt j')) =
      (if i = i' then (0 : ℝ) else 2) + (if j = j' then (0 : ℝ) else 2) := by
  have hblock : ∀ {d : ℕ} (k k' : Fin d),
      ∑ l : Fin d, ((basisPt k l : ℝ) - (basisPt k' l : ℝ)) ^ 2 =
        if k = k' then 0 else 2 := by
    intro d k k'
    by_cases hkk' : k = k'
    · subst hkk'
      simp
    · rw [if_neg hkk']
      have hterm : ∀ l : Fin d,
          ((basisPt k l : ℝ) - (basisPt k' l : ℝ)) ^ 2 =
            (if l = k then (1 : ℝ) else 0) + (if l = k' then 1 else 0) := by
        intro l
        simp only [basisPt]
        by_cases hlk : l = k
        · subst hlk
          simp [hkk']
        · by_cases hlk' : l = k'
          · subst hlk'
            simp [Ne.symm hkk']
          · simp [hlk, hlk']
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
      norm_num
  unfold OMA.S_mo_353437_c2.sq
  rw [hblock i i', hblock j j']

private lemma exists_coupling_diag {n m : ℕ} (r : Fin n → ℝ) (u : ℝ) (hu : 0 < u)
    (hm : (m : ℝ) * u = 1) (hr_nonneg : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (p : Fin n → Fin m → ℝ) (hp : Plan r (fun _ => u) p) :
    ∃ q : (Fin n × Fin m) → (Fin n × Fin m) → ℝ,
      Plan (fun ij : Fin n × Fin m => p ij.1 ij.2) (fun ij => r ij.1 * u) q ∧
      ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2)) =
        2 * (1 - ∑ i, ∑ j, min (p i j) (r i * u)) := by
  let d : Fin n → Fin m → ℝ := fun i j => min (p i j) (r i * u)
  let a : Fin n → Fin m → ℝ := fun i j => p i j - d i j
  let b : Fin n → Fin m → ℝ := fun i j => r i * u - d i j
  let Δ : Fin n → ℝ := fun i => r i - ∑ j, d i j
  have ha_nonneg : ∀ i j, 0 ≤ a i j := fun i j => sub_nonneg.mpr (min_le_left _ _)
  have hb_nonneg : ∀ i j, 0 ≤ b i j := fun i j => sub_nonneg.mpr (min_le_right _ _)
  have hsum_a : ∀ i, ∑ j, a i j = Δ i := by
    intro i
    simp only [a, Δ, Finset.sum_sub_distrib, hp.2.1 i]
  have hsum_b : ∀ i, ∑ j, b i j = Δ i := by
    intro i
    simp only [b, Δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    calc (m : ℝ) * (r i * u) = r i * ((m : ℝ) * u) := by ring
      _ = r i := by rw [hm, mul_one]
  have hΔ_nonneg : ∀ i, 0 ≤ Δ i := fun i => by
    rw [← hsum_a i]
    exact Finset.sum_nonneg fun j _ => ha_nonneg i j
  have hab_zero : ∀ i j, a i j * b i j = 0 := by
    intro i j
    rcases le_total (p i j) (r i * u) with h | h
    · have : d i j = p i j := min_eq_left h
      simp [a, this]
    · have : d i j = r i * u := min_eq_right h
      simp [b, this]
  let q : (Fin n × Fin m) → (Fin n × Fin m) → ℝ := fun ij k =>
    if ij.1 = k.1 then
      (if ij.2 = k.2 then d ij.1 ij.2 else 0) +
      (if Δ ij.1 = 0 then 0 else a ij.1 ij.2 * b ij.1 k.2 / Δ ij.1)
    else 0
  have hd_nonneg : ∀ i j, 0 ≤ d i j := fun i j =>
    le_min (hp.1 i j) (mul_nonneg (hr_nonneg i) hu.le)
  have hPlan : Plan (fun ij : Fin n × Fin m => p ij.1 ij.2) (fun ij => r ij.1 * u) q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩
      dsimp only [q]
      by_cases hi : i = i'
      · rw [if_pos hi]
        refine add_nonneg ?_ ?_
        · by_cases hj : j = j'
          · rw [if_pos hj]; exact hd_nonneg i j
          · rw [if_neg hj]
        · by_cases hΔ : Δ i = 0
          · rw [if_pos hΔ]
          · rw [if_neg hΔ]; exact div_nonneg (mul_nonneg (ha_nonneg i j) (hb_nonneg i j')) (hΔ_nonneg i)
      · rw [if_neg hi]
    · rintro ⟨i, j⟩
      rw [Fintype.sum_prod_type]
      simp only [q]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        by_cases hΔ : Δ i = 0
        · simp only [hΔ, ite_true, Finset.sum_const_zero, add_zero]
          have ha0 : a i j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => ha_nonneg i j')).mp
              (by rw [hsum_a i, hΔ]) j (Finset.mem_univ j)
          simp only [a, sub_eq_zero] at ha0
          exact ha0.symm
        · simp only [hΔ, ite_false]
          have hfac : ∑ j' : Fin m, a i j * b i j' / Δ i = a i j := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hsum_b i, mul_div_cancel_right₀ _ hΔ]
          rw [hfac]
          simp [a]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => if_neg (Ne.symm hi')
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rintro ⟨i', j'⟩
      rw [Fintype.sum_prod_type]
      simp only [q]
      rw [Finset.sum_eq_single i']
      · simp only [ite_true]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hΔ : Δ i' = 0
        · simp only [hΔ, ite_true, Finset.sum_const_zero, add_zero]
          have hb0 : b i' j' = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb_nonneg i' j)).mp
              (by rw [hsum_b i', hΔ]) j' (Finset.mem_univ j')
          simp only [b, sub_eq_zero] at hb0
          exact hb0.symm
        · simp only [hΔ, ite_false]
          have hfac : ∑ j : Fin m, a i' j * b i' j' / Δ i' = b i' j' := by
            rw [← Finset.sum_div, ← Finset.sum_mul, hsum_a i', mul_div_cancel_left₀ _ hΔ]
          rw [hfac]
          simp [b]
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => if_neg hi
      · intro hi'; exact absurd (Finset.mem_univ i') hi'
  refine ⟨q, hPlan, ?_⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin m, ∑ k : Fin n × Fin m,
        q (i, j) k * OMA.S_mo_353437_c2.sq ((basisPt i, basisPt j), (basisPt k.1, basisPt k.2)) =
      2 * Δ i := by
    intro i
    have hinner : ∀ j : Fin m,
        ∑ k : Fin n × Fin m,
          q (i, j) k * OMA.S_mo_353437_c2.sq ((basisPt i, basisPt j), (basisPt k.1, basisPt k.2)) =
        2 * a i j := by
      intro j
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp only [q, sq_basisPt, ite_true, zero_add]
        by_cases hΔ : Δ i = 0
        · have ha0 : a i j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => ha_nonneg i j')).mp
              (by rw [hsum_a i, hΔ]) j (Finset.mem_univ j)
          simp only [hΔ, ite_true, ha0, zero_mul, zero_div, add_zero, mul_zero]
          refine Finset.sum_eq_zero fun j' _ => by by_cases hjj' : j = j' <;> simp [hjj']
        · simp only [hΔ, ite_false]
          have hterm : ∀ j' : Fin m,
              ((if j = j' then d i j else 0) + a i j * b i j' / Δ i) *
                (if j = j' then (0 : ℝ) else 2) =
              2 * (a i j * b i j' / Δ i) := by
            intro j'
            by_cases hjj' : j = j'
            · subst hjj'
              simp only [ite_true, mul_zero]
              have : a i j * b i j = 0 := hab_zero i j
              rw [this, zero_div, mul_zero]
            · simp only [hjj', ite_false, zero_add]
              ring
          calc ∑ j' : Fin m, ((if j = j' then d i j else 0) + a i j * b i j' / Δ i) *
                  (if j = j' then (0 : ℝ) else 2)
              = ∑ j' : Fin m, 2 * (a i j * b i j' / Δ i) :=
                Finset.sum_congr rfl fun j' _ => hterm j'
            _ = 2 * a i j := by
                rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, hsum_b i,
                  mul_div_cancel_right₀ _ hΔ]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => by
          simp only [q, if_neg (Ne.symm hi'), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [← Finset.mul_sum, hsum_a i]
  simp_rw [hrow]
  rw [← Finset.mul_sum]
  simp only [Δ, Finset.sum_sub_distrib, hr_sum]
  rfl

private theorem part2 (m B : ℕ) (hm : 0 < m) (hB : 0 < B) (w : Fin (3 * m) → ℕ)
    (hw_sum : ∑ i, w i = m * B) (_hw_bnd : ∀ i, B < 4 * w i ∧ 2 * w i < B) :
    let r := fun i => (w i : ℝ) / ((m : ℝ) * B)
    let u := 1 / (m : ℝ)
    let V := finiteValue basisPt basisPt
      (fun ij : Fin (3 * m) × Fin m => (basisPt ij.1, basisPt ij.2))
      r (fun _ : Fin m => u) (fun ij => r ij.1 * u)
    V ≤ 2 * (1 - u) ∧ (V = 2 * (1 - u) ↔ EqualBins B w) ∧
      (¬ EqualBins B w → V ≤ 2 * (1 - u) - 2 * u * (1 / ((m : ℝ) * B)) ^ 2) := by
  intro r u V
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hmB_pos : (0 : ℝ) < (m : ℝ) * B := mul_pos hm_pos hB_pos
  have hu_pos : 0 < u := div_pos one_pos hm_pos
  have hu_le_one : u ≤ 1 := by
    change 1 / (m : ℝ) ≤ 1
    rw [div_le_one hm_pos]
    exact_mod_cast hm
  have hmu : (m : ℝ) * u = 1 := by
    change (m : ℝ) * (1 / (m : ℝ)) = 1
    field_simp [ne_of_gt hm_pos]
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => div_nonneg (Nat.cast_nonneg _) hmB_pos.le
  have hr_sum : ∑ i, r i = 1 := by
    change ∑ i, (w i : ℝ) / ((m : ℝ) * B) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, hw_sum, Nat.cast_mul, div_self (ne_of_gt hmB_pos)]
  have hplan_prod : Plan r (fun _ : Fin m => u) (fun i _ => r i * u) := by
    refine ⟨fun i _ => mul_nonneg (hr_nonneg i) hu_pos.le, ?_, ?_⟩
    · intro i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (m : ℝ) * (r i * u) = r i * ((m : ℝ) * u) := by ring
        _ = r i := by rw [hmu, mul_one]
    · intro _
      rw [← Finset.sum_mul, hr_sum, one_mul]
  have hinner_bddBelow : ∀ p : Fin (3 * m) → Fin m → ℝ,
      BddBelow {d | ∃ q : (Fin (3 * m) × Fin m) → (Fin (3 * m) × Fin m) → ℝ,
        Plan (fun ij : Fin (3 * m) × Fin m => p ij.1 ij.2)
          (fun ij : Fin (3 * m) × Fin m => r ij.1 * u) q ∧
        d = ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2))} := by
    intro p
    refine ⟨0, ?_⟩
    rintro d ⟨q, hq, rfl⟩
    exact Finset.sum_nonneg fun ij _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hq.1 ij k) (cost_nonneg _)
  have hinner_le : ∀ p : Fin (3 * m) → Fin m → ℝ, Plan r (fun _ => u) p →
      sInf {d | ∃ q : (Fin (3 * m) × Fin m) → (Fin (3 * m) × Fin m) → ℝ,
        Plan (fun ij : Fin (3 * m) × Fin m => p ij.1 ij.2)
          (fun ij : Fin (3 * m) × Fin m => r ij.1 * u) q ∧
        d = ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2))} ≤
      2 * (1 - ∑ i, ∑ j, min (p i j) (r i * u)) := by
    intro p hp
    obtain ⟨q, hq, hcost⟩ := exists_coupling_diag r u hu_pos hmu hr_nonneg hr_sum p hp
    exact (csInf_le (hinner_bddBelow p) ⟨q, hq, hcost.symm⟩)
  have houter_nonempty :
      {v | ∃ p, Plan r (fun _ : Fin m => u) p ∧
        v = sInf {d | ∃ q : (Fin (3 * m) × Fin m) → (Fin (3 * m) × Fin m) → ℝ,
          Plan (fun ij : Fin (3 * m) × Fin m => p ij.1 ij.2)
            (fun ij : Fin (3 * m) × Fin m => r ij.1 * u) q ∧
          d = ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2))}}.Nonempty :=
    ⟨_, fun i _ => r i * u, hplan_prod, rfl⟩
  have hV_le : V ≤ 2 * (1 - u) := by
    refine csSup_le houter_nonempty ?_
    rintro v ⟨p, hp, rfl⟩
    refine (hinner_le p hp).trans ?_
    have hsum_ge : u ≤ ∑ i, ∑ j, min (p i j) (r i * u) := by
      have hmin_ge : ∀ i j, u * p i j ≤ min (p i j) (r i * u) := by
        intro i j
        have hp_le_r : p i j ≤ r i := by
          rw [← hp.2.1 i]
          exact Finset.single_le_sum (fun j' _ => hp.1 i j') (Finset.mem_univ j)
        exact le_min (mul_le_of_le_one_left (hp.1 i j) hu_le_one)
          (by nlinarith [hu_pos.le])
      calc u = u * ∑ i, r i := by rw [hr_sum, mul_one]
        _ = ∑ i, ∑ j, u * p i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hp.2.1 i, Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, min (p i j) (r i * u) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmin_ge i j
    linarith
  have houter_bddAbove :
      BddAbove {v | ∃ p, Plan r (fun _ : Fin m => u) p ∧
        v = sInf {d | ∃ q : (Fin (3 * m) × Fin m) → (Fin (3 * m) × Fin m) → ℝ,
          Plan (fun ij : Fin (3 * m) × Fin m => p ij.1 ij.2)
            (fun ij : Fin (3 * m) × Fin m => r ij.1 * u) q ∧
          d = ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2))}} := by
    refine ⟨2 * (1 - u), ?_⟩
    rintro v ⟨p, hp, rfl⟩
    refine (hinner_le p hp).trans ?_
    have hsum_ge : u ≤ ∑ i, ∑ j, min (p i j) (r i * u) := by
      have hmin_ge : ∀ i j, u * p i j ≤ min (p i j) (r i * u) := by
        intro i j
        have hp_le_r : p i j ≤ r i := by
          rw [← hp.2.1 i]
          exact Finset.single_le_sum (fun j' _ => hp.1 i j') (Finset.mem_univ j)
        exact le_min (mul_le_of_le_one_left (hp.1 i j) hu_le_one)
          (by nlinarith [hu_pos.le])
      calc u = u * ∑ i, r i := by rw [hr_sum, mul_one]
        _ = ∑ i, ∑ j, u * p i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hp.2.1 i, Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, min (p i j) (r i * u) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmin_ge i j
    linarith
  have hgap : ¬ EqualBins B w → V ≤ 2 * (1 - u) - 2 * u * (1 / ((m : ℝ) * B)) ^ 2 := by
    intro hne
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      apply hne
      refine ⟨fun _ => ⟨0, hm⟩, ?_⟩
      intro j
      have hj0 : j = ⟨0, hm⟩ := by ext; omega
      subst hj0
      simp only [ite_true]
      rw [hw_sum, hm1, one_mul]
    have hu_le_half : u ≤ 1 - u := by
      change 1 / (m : ℝ) ≤ 1 - 1 / (m : ℝ)
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have : 2 * (1 / (m : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hm_pos]
        exact hm2r
      linarith
    refine csSup_le houter_nonempty ?_
    rintro v ⟨p, hp, rfl⟩
    refine (hinner_le p hp).trans ?_
    have hnonempty_m : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hσ_exists : ∀ i : Fin (3 * m), ∃ j₀ : Fin m, ∀ j : Fin m, p i j ≤ p i j₀ := by
      intro i
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (p i) hnonempty_m
      exact ⟨j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
    choose σ hσ_max using hσ_exists
    have hmin_step : ∀ i : Fin (3 * m),
        ∑ j : Fin m, (min (p i j) (r i * u) - u * p i j) ≥ u * (r i - p i (σ i)) := by
      intro i
      have hterm : ∀ j : Fin m,
          u * min (p i j) (r i - p i j) ≤ min (p i j) (r i * u) - u * p i j := by
        intro j
        rcases le_total (p i j) (r i * u) with h | h
        · rw [min_eq_left h]
          have h1 : min (p i j) (r i - p i j) ≤ p i j := min_le_left _ _
          nlinarith [hu_le_half, hp.1 i j]
        · rw [min_eq_right h]
          have h1 : min (p i j) (r i - p i j) ≤ r i - p i j := min_le_right _ _
          nlinarith [hu_pos.le]
      have hsum_min : r i - p i (σ i) ≤ ∑ j : Fin m, min (p i j) (r i - p i j) := by
        by_cases hhalf : r i / 2 ≤ p i (σ i)
        · have hsingle := Finset.single_le_sum
            (f := fun j => min (p i j) (r i - p i j))
            (fun j _ => by
              have hp_le : p i j ≤ r i := by
                rw [← hp.2.1 i]
                exact Finset.single_le_sum (fun j' _ => hp.1 i j') (Finset.mem_univ j)
              exact le_min (hp.1 i j) (sub_nonneg.mpr hp_le))
            (Finset.mem_univ (σ i))
          have hm_eq : min (p i (σ i)) (r i - p i (σ i)) = r i - p i (σ i) :=
            min_eq_right (by linarith)
          rwa [hm_eq] at hsingle
        · push Not at hhalf
          have halleq : ∀ j : Fin m, min (p i j) (r i - p i j) = p i j := fun j =>
            min_eq_left (by linarith [hσ_max i j])
          simp_rw [halleq]
          rw [hp.2.1 i]
          linarith [hp.1 i (σ i)]
      calc u * (r i - p i (σ i))
          ≤ u * ∑ j : Fin m, min (p i j) (r i - p i j) :=
            mul_le_mul_of_nonneg_left hsum_min hu_pos.le
        _ = ∑ j : Fin m, u * min (p i j) (r i - p i j) := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin m, (min (p i j) (r i * u) - u * p i j) :=
            Finset.sum_le_sum fun j _ => hterm j
    let S : Fin m → ℕ := fun j => ∑ i : Fin (3 * m), if σ i = j then w i else 0
    have hS_sum : ∑ j : Fin m, S j = m * B := by
      simp only [S]
      rw [Finset.sum_comm]
      simp [hw_sum]
    have hS_exists : ∃ j₀ : Fin m, B + 1 ≤ S j₀ := by
      by_contra hall
      push Not at hall
      have hle : ∀ j : Fin m, S j ≤ B := fun j => Nat.lt_succ_iff.mp (hall j)
      have heq : ∀ j : Fin m, S j = B := by
        have hsum_eq : ∑ j : Fin m, S j = ∑ _j : Fin m, B := by
          rw [hS_sum]
          simp
        exact fun j => (Finset.sum_eq_sum_iff_of_le (fun j' _ => hle j')).mp hsum_eq j
          (Finset.mem_univ j)
      exact hne ⟨σ, heq⟩
    obtain ⟨j₀, hj₀⟩ := hS_exists
    have hbin_le : ∀ j : Fin m,
        ∑ i : Fin (3 * m), (if σ i = j then p i j else 0) ≤
          (min (S j) B : ℝ) / ((m : ℝ) * B) := by
      intro j
      have h1 : ∑ i : Fin (3 * m), (if σ i = j then p i j else 0) ≤
          (B : ℝ) / ((m : ℝ) * B) := by
        have hBu : (B : ℝ) / ((m : ℝ) * B) = u := by
          change (B : ℝ) / ((m : ℝ) * B) = 1 / (m : ℝ)
          field_simp [ne_of_gt hB_pos, ne_of_gt hm_pos]
        rw [hBu, show u = ∑ i : Fin (3 * m), p i j from (hp.2.2 j).symm]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs <;> [exact le_rfl; exact hp.1 i j]
      have h2 : ∑ i : Fin (3 * m), (if σ i = j then p i j else 0) ≤
          (S j : ℝ) / ((m : ℝ) * B) := by
        have : (S j : ℝ) / ((m : ℝ) * B) =
            ∑ i : Fin (3 * m), if σ i = j then r i else 0 := by
          simp only [S, r, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [this]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · rw [← hp.2.1 i]
          exact Finset.single_le_sum (fun j' _ => hp.1 i j') (Finset.mem_univ j)
        · exact le_rfl
      rcases le_total (S j : ℝ) (B : ℝ) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hmin_sum : ∑ j : Fin m, min (S j) B + 1 ≤ m * B := by
      have hsplit : ∑ j : Fin m, min (S j) B + 1 ≤ ∑ j : Fin m, S j := by
        have hle_j : ∀ j ∈ Finset.univ, min (S j) B ≤ S j := fun j _ => min_le_left _ _
        have hsub : ∑ j ∈ Finset.univ.erase j₀, min (S j) B ≤
            ∑ j ∈ Finset.univ.erase j₀, S j :=
          Finset.sum_le_sum fun j _ => min_le_left _ _
        have hadd1 := Finset.add_sum_erase Finset.univ (fun j => min (S j) B) (Finset.mem_univ j₀)
        have hadd2 := Finset.add_sum_erase Finset.univ S (Finset.mem_univ j₀)
        have hj0_le : min (S j₀) B + 1 ≤ S j₀ := by
          have : min (S j₀) B = B := min_eq_right (by omega)
          omega
        omega
      omega
    have hsum_pσ : ∑ i : Fin (3 * m), p i (σ i) ≤ 1 - 1 / ((m : ℝ) * B) := by
      have hreidx : ∑ i : Fin (3 * m), p i (σ i) =
          ∑ j : Fin m, ∑ i : Fin (3 * m), (if σ i = j then p i j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hreidx]
      calc ∑ j : Fin m, ∑ i : Fin (3 * m), (if σ i = j then p i j else 0)
          ≤ ∑ j : Fin m, (min (S j) B : ℝ) / ((m : ℝ) * B) :=
            Finset.sum_le_sum fun j _ => hbin_le j
        _ = (∑ j : Fin m, min (S j) B : ℝ) / ((m : ℝ) * B) := by
            rw [← Finset.sum_div]
        _ ≤ (((m * B : ℕ) : ℝ) - 1) / ((m : ℝ) * B) := by
            refine div_le_div_of_nonneg_right ?_ hmB_pos.le
            have hcast : ((∑ j : Fin m, min (S j) B + 1 : ℕ) : ℝ) ≤ ((m * B : ℕ) : ℝ) :=
              by exact_mod_cast hmin_sum
            push_cast at hcast ⊢
            linarith
        _ = 1 - 1 / ((m : ℝ) * B) := by
            push_cast
            field_simp [ne_of_gt hmB_pos]
    have hdiff_ge : 1 / ((m : ℝ) * B) ≤ ∑ i : Fin (3 * m), (r i - p i (σ i)) := by
      rw [Finset.sum_sub_distrib, hr_sum]
      linarith
    have hsum_min_ge : u + u * (1 / ((m : ℝ) * B)) ≤ ∑ i, ∑ j, min (p i j) (r i * u) := by
      have hsum_u : ∑ i : Fin (3 * m), ∑ j : Fin m, u * p i j = u := by
        calc ∑ i, ∑ j, u * p i j
            = ∑ i, u * ∑ j, p i j := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i, u * r i := Finset.sum_congr rfl fun i _ => by rw [hp.2.1 i]
          _ = u * ∑ i, r i := (Finset.mul_sum _ _ _).symm
          _ = u := by rw [hr_sum, mul_one]
      have hsub_ge : u * (1 / ((m : ℝ) * B)) ≤
          ∑ i : Fin (3 * m), ∑ j : Fin m, (min (p i j) (r i * u) - u * p i j) := by
        calc u * (1 / ((m : ℝ) * B))
            ≤ u * ∑ i, (r i - p i (σ i)) := mul_le_mul_of_nonneg_left hdiff_ge hu_pos.le
          _ = ∑ i, u * (r i - p i (σ i)) := Finset.mul_sum _ _ _
          _ ≤ ∑ i, ∑ j, (min (p i j) (r i * u) - u * p i j) :=
              Finset.sum_le_sum fun i _ => hmin_step i
      have hrew : ∑ i : Fin (3 * m), ∑ j : Fin m, (min (p i j) (r i * u) - u * p i j) =
          (∑ i, ∑ j, min (p i j) (r i * u)) - u := by
        simp_rw [Finset.sum_sub_distrib]
        rw [hsum_u]
      linarith
    have hsq_le : (1 / ((m : ℝ) * B)) ^ 2 ≤ 1 / ((m : ℝ) * B) := by
      have hle1 : 1 / ((m : ℝ) * B) ≤ 1 := by
        rw [div_le_one hmB_pos]
        exact_mod_cast Nat.mul_pos hm hB
      have hge0 : 0 ≤ 1 / ((m : ℝ) * B) := div_nonneg zero_le_one hmB_pos.le
      nlinarith
    nlinarith [hu_pos.le]
  have heq_iff : V = 2 * (1 - u) ↔ EqualBins B w := by
    constructor
    · intro hVeq
      by_contra hne
      have hlt := hgap hne
      have hpos : 0 < 2 * u * (1 / ((m : ℝ) * B)) ^ 2 := by positivity
      linarith
    · rintro ⟨σ, hσ⟩
      apply le_antisymm hV_le
      let p : Fin (3 * m) → Fin m → ℝ := fun i j => if σ i = j then r i else 0
      have hp : Plan r (fun _ : Fin m => u) p := by
        refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
        · dsimp only [p]; split_ifs <;> [exact hr_nonneg i; exact le_rfl]
        · dsimp only [p]; simp
        · dsimp only [p]
          have : ∑ i : Fin (3 * m), (if σ i = j then r i else 0) =
              ((∑ i : Fin (3 * m), if σ i = j then w i else 0 : ℕ) : ℝ) / ((m : ℝ) * B) := by
            simp only [r, Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
          rw [this, hσ j]
          change (B : ℝ) / ((m : ℝ) * B) = 1 / (m : ℝ)
          field_simp [ne_of_gt hB_pos, ne_of_gt hm_pos]
      have hinner_ge : 2 * (1 - u) ≤
          sInf {d | ∃ q : (Fin (3 * m) × Fin m) → (Fin (3 * m) × Fin m) → ℝ,
            Plan (fun ij : Fin (3 * m) × Fin m => p ij.1 ij.2)
              (fun ij : Fin (3 * m) × Fin m => r ij.1 * u) q ∧
            d = ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2))} := by
        obtain ⟨q0, hq0, _⟩ := exists_coupling_diag r u hu_pos hmu hr_nonneg hr_sum p hp
        refine le_csInf ⟨_, q0, hq0, rfl⟩ ?_
        rintro d ⟨q, hq, rfl⟩
        have hpt : ∀ ij k : Fin (3 * m) × Fin m,
            q ij k * (if σ k.1 = k.2 then (0 : ℝ) else 2) ≤
            q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2)) := by
          rintro ⟨i, j⟩ ⟨i', j'⟩
          by_cases hj : σ i = j
          · rw [sq_basisPt]
            refine mul_le_mul_of_nonneg_left ?_ (hq.1 (i, j) (i', j'))
            by_cases hi : i = i'
            · subst hi
              rw [hj]
              simp
            · rw [if_neg hi]
              split_ifs <;> norm_num
          · have hq0_val : q (i, j) (i', j') = 0 := by
              have hp0 : p i j = 0 := if_neg hj
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hq.1 (i, j) k)).mp
                (by rw [hq.2.1 (i, j)]; exact hp0) (i', j') (Finset.mem_univ _)
            simp [hq0_val]
        calc 2 * (1 - u)
            = ∑ k : Fin (3 * m) × Fin m, r k.1 * u * (if σ k.1 = k.2 then (0 : ℝ) else 2) := by
              rw [Fintype.sum_prod_type]
              have hrow : ∀ i' : Fin (3 * m),
                  ∑ j' : Fin m, r i' * u * (if σ i' = j' then (0 : ℝ) else 2) =
                  r i' * (2 * (1 - u)) := by
                intro i'
                have hsplit : ∑ j' : Fin m, (if σ i' = j' then (0 : ℝ) else 2) =
                    2 * ((m : ℝ) - 1) := by
                  have hadd : ∑ j' : Fin m, ((if σ i' = j' then (2 : ℝ) else 0) +
                      (if σ i' = j' then 0 else 2)) = ∑ _j' : Fin m, (2 : ℝ) := by
                    refine Finset.sum_congr rfl fun j' _ => by split_ifs <;> ring
                  rw [Finset.sum_add_distrib] at hadd
                  simp at hadd
                  linarith
                rw [← Finset.mul_sum, hsplit]
                calc r i' * u * (2 * ((m : ℝ) - 1))
                    = r i' * (2 * ((m : ℝ) * u - u)) := by ring
                  _ = r i' * (2 * (1 - u)) := by rw [hmu]
              simp_rw [hrow]
              rw [← Finset.sum_mul, hr_sum, one_mul]
          _ = ∑ ij : Fin (3 * m) × Fin m, ∑ k : Fin (3 * m) × Fin m,
                q ij k * (if σ k.1 = k.2 then (0 : ℝ) else 2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_mul, hq.2.2 k]
          _ ≤ ∑ ij, ∑ k, q ij k * OMA.S_mo_353437_c2.sq ((basisPt ij.1, basisPt ij.2), (basisPt k.1, basisPt k.2)) :=
              Finset.sum_le_sum fun ij _ => Finset.sum_le_sum fun k _ => hpt ij k
      exact hinner_ge.trans (le_csSup houter_bddAbove ⟨p, hp, rfl⟩)
  exact ⟨hV_le, heq_iff, hgap⟩

end Part2

end OMA.P_mo_353437_c2

theorem OMA.solution : type_of% @OMA.S_mo_353437_c2.main :=
  ⟨OMA.P_mo_353437_c2.part1, OMA.P_mo_353437_c2.part2⟩
