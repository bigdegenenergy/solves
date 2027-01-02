import OMAStatements.S_mo_300957_c3

/-!
Proof of `OMA.S_mo_300957_c3.main`.

The finite approximation lemma (`finiteApprox`), the pushforward integral
identity (`lawIntegral`), and the Feller characterization of continuity
(`feller`) are adapted from `mo-300957-c2`.

For the Prokhorov Lipschitz / contraction characterization:
- Forward: test on two-point probability measures `(1 - δ) δ_{x₁} + δ δ_{x₂}`
  and `(1 - δ) δ_{y₁} + δ δ_{y₂}` with `dist x₁ y₁ ≤ δ`, whose Prokhorov
  distance is at most `δ`.
- Backward: first deduce continuity of `x ↦ Φ (diracProba x)` and hence Feller
  continuity of `Φ`. Then prove the contraction bound on finitely supported
  measures using a finite Strassen coupling theorem (proved via compactness and
  alternating-path augmentation on a finite bipartite graph), and conclude for
  general probability measures by density of finitely supported measures.
-/

open MeasureTheory Filter Topology OMA.S_mo_300957_c3
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OMA.P_mo_300957_c3

section FiniteStrassen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flowSet (a b : ι → ℝ) (R : ι → ι → Prop) : Set (ι → ι → ℝ) :=
  { f | (∀ i j, 0 ≤ f i j) ∧ (∀ i j, ¬ R i j → f i j = 0) ∧
    (∀ i, ∑ j, f i j ≤ a i) ∧ (∀ j, ∑ i, f i j ≤ b j) }

private def flowTotal (f : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, f i j

private def Reach (a : ι → ℝ) (R : ι → ι → Prop) (g : ι → ι → ℝ) : ℕ → ι → Prop
  | 0, i => ∑ j, g i j < a i
  | n + 1, i' => ∃ i j, Reach a R g n i ∧ R i j ∧ 0 < g i' j

omit [DecidableEq ι] in
private lemma reach_mono {a : ι → ℝ} {R : ι → ι → Prop} {g g' : ι → ι → ℝ}
    (hsum : ∀ i, ∑ j, g' i j = ∑ j, g i j)
    (hpos : ∀ i j, 0 < g i j → 0 < g' i j) :
    ∀ n i, Reach a R g n i → Reach a R g' n i
  | 0, i, h => by simpa [Reach, hsum i] using h
  | n + 1, i', ⟨i, j, hr, hR, hp⟩ =>
    ⟨i, j, reach_mono hsum hpos n i hr, hR, hpos i' j hp⟩

private lemma exists_augmenting_flow (a b : ι → ℝ) (R : ι → ι → Prop) :
    ∀ n (g : ι → ι → ℝ), g ∈ flowSet a b R → ∀ i j,
      Reach a R g n i → R i j → ∑ k, g k j < b j →
      ∃ h ∈ flowSet a b R, flowTotal g < flowTotal h
  | 0, g, hg, i, j, hi, hR, hj => by
    obtain ⟨hg0, hgR, hga, hgb⟩ := hg
    let η : ℝ := min (a i - ∑ k, g i k) (b j - ∑ k, g k j)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
    have hη_a : η ≤ a i - ∑ k, g i k := min_le_left _ _
    have hη_b : η ≤ b j - ∑ k, g k j := min_le_right _ _
    let h : ι → ι → ℝ := fun u v => g u v + if u = i ∧ v = j then η else 0
    refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u v
      dsimp only [h]
      split_ifs <;> linarith [hg0 u v]
    · intro u v hnR
      dsimp only [h]
      rw [hgR u v hnR, zero_add, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hnR hR
    · intro u
      have hsu : ∑ v, h u v = ∑ v, g u v + if u = i then η else 0 := by
        simp only [h, Finset.sum_add_distrib]
        congr 1
        by_cases hu : u = i
        · subst hu; simp
        · simp [hu]
      rw [hsu]
      split_ifs with hu
      · subst hu; linarith
      · linarith [hga u]
    · intro v
      have hsv : ∑ u, h u v = ∑ u, g u v + if v = j then η else 0 := by
        simp only [h, Finset.sum_add_distrib]
        congr 1
        by_cases hv : v = j
        · subst hv; simp
        · simp [hv]
      rw [hsv]
      split_ifs with hv
      · subst hv; linarith
      · linarith [hgb v]
    · have htot : flowTotal h = flowTotal g + η := by
        simp only [flowTotal, h, Finset.sum_add_distrib]
        have : ∑ u : ι, ∑ v : ι, (if u = i ∧ v = j then η else 0) = η := by
          trans ∑ u : ι, (if u = i then η else 0)
          · refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u = i
            · subst hu; simp
            · simp [hu]
          · simp
        rw [this]
      linarith
  | n + 1, g, hg, i', j, ⟨i, j₁, hreach, hR₁, hpos⟩, hR, hj => by
    by_cases hjeq : j₁ = j
    · subst hjeq
      exact exists_augmenting_flow a b R n g hg i j₁ hreach hR₁ hj
    · obtain ⟨hg0, hgR, hga, hgb⟩ := hg
      let η : ℝ := min (g i' j₁ / 2) (b j - ∑ k, g k j)
      have hη_pos : 0 < η := lt_min (half_pos hpos) (sub_pos.mpr hj)
      have hη_g : η ≤ g i' j₁ / 2 := min_le_left _ _
      have hη_b : η ≤ b j - ∑ k, g k j := min_le_right _ _
      let g' : ι → ι → ℝ := fun u v =>
        g u v + (if u = i' ∧ v = j then η else 0) - (if u = i' ∧ v = j₁ then η else 0)
      have hg'_left : ∀ u, ∑ v, g' u v = ∑ v, g u v := by
        intro u
        simp only [g', Finset.sum_sub_distrib, Finset.sum_add_distrib]
        by_cases hu : u = i'
        · subst hu; simp
        · simp [hu]
      have hg'_right : ∀ v, ∑ u, g' u v =
          ∑ u, g u v + (if v = j then η else 0) - (if v = j₁ then η else 0) := by
        intro v
        simp only [g', Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ u : ι, (if u = i' ∧ v = j then η else 0) = if v = j then η else 0 := by
          by_cases hv : v = j <;> simp [hv]
        have h2 : ∑ u : ι, (if u = i' ∧ v = j₁ then η else 0) = if v = j₁ then η else 0 := by
          by_cases hv : v = j₁ <;> simp [hv]
        rw [h1, h2]
      have hg'_mem : g' ∈ flowSet a b R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro u v
          dsimp only [g']
          split_ifs with h1 h2 h3
          · exfalso; exact hjeq (h2.2.symm.trans h1.2)
          · linarith [hg0 u v]
          · rcases h3 with ⟨rfl, rfl⟩; linarith
          · linarith [hg0 u v]
        · intro u v hnR
          dsimp only [g']
          have h1 : ¬ (u = i' ∧ v = j) := by rintro ⟨rfl, rfl⟩; exact hnR hR
          have h2 : ¬ (u = i' ∧ v = j₁) := by
            rintro ⟨rfl, rfl⟩
            linarith [hgR u v hnR]
          simp [hgR u v hnR, h1, h2]
        · intro u
          rw [hg'_left u]
          exact hga u
        · intro v
          rw [hg'_right v]
          by_cases hvj : v = j
          · rw [if_pos hvj, if_neg (fun h => hjeq (h.symm.trans hvj)), hvj]
            linarith
          · by_cases hvj₁ : v = j₁
            · rw [if_neg hvj, if_pos hvj₁, hvj₁]
              linarith [hgb j₁]
            · rw [if_neg hvj, if_neg hvj₁]
              linarith [hgb v]
      have hg'_pos : ∀ u v, 0 < g u v → 0 < g' u v := by
        intro u v huv
        dsimp only [g']
        split_ifs with h1 h2 h3
        · exfalso; exact hjeq (h2.2.symm.trans h1.2)
        · linarith
        · rcases h3 with ⟨rfl, rfl⟩; linarith
        · linarith
      have hg'_tot : flowTotal g' = flowTotal g := by
        simp only [flowTotal, hg'_left]
      have hj₁_lt : ∑ k, g' k j₁ < b j₁ := by
        rw [hg'_right j₁, if_neg hjeq, if_pos rfl]
        linarith [hgb j₁]
      have hreach' : Reach a R g' n i :=
        reach_mono hg'_left hg'_pos n i hreach
      obtain ⟨h, hh, hlt⟩ :=
        exists_augmenting_flow a b R n g' hg'_mem i j₁ hreach' hR₁ hj₁_lt
      exact ⟨h, hh, hg'_tot ▸ hlt⟩

omit [DecidableEq ι] in
private lemma flowSet_isCompact (a b : ι → ℝ) (R : ι → ι → Prop) :
    IsCompact (flowSet a b R) := by
  let box : Set (ι → ι → ℝ) :=
    Set.pi Set.univ fun i => Set.pi Set.univ fun _ => Set.Icc 0 (a i)
  have hbox : IsCompact box :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : flowSet a b R ⊆ box := by
    intro f hf i _ j _
    refine ⟨hf.1 i j, ?_⟩
    exact (Finset.single_le_sum (fun k _ => hf.1 i k) (Finset.mem_univ j)).trans (hf.2.2.1 i)
  have hclosed : IsClosed (flowSet a b R) := by
    have h1 : IsClosed { f : ι → ι → ℝ | ∀ i j, 0 ≤ f i j } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed { f : ι → ι → ℝ | ∀ i j, ¬ R i j → f i j = 0 } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
    have h3 : IsClosed { f : ι → ι → ℝ | ∀ i, ∑ j, f i j ≤ a i } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
    have h4 : IsClosed { f : ι → ι → ℝ | ∀ j, ∑ i, f i j ≤ b j } := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le
        (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  exact hbox.of_isClosed_subset hclosed hsub

private theorem finite_strassen (a b : ι → ℝ) (R : ι → ι → Prop) [DecidableRel R] (δ : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsa : ∑ i, a i = 1) (hsb : ∑ j, b j = 1) (hδ : 0 ≤ δ)
    (hhall : ∀ B : Finset ι, ∑ i ∈ B, a i ≤
      ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ B, R i j), b j + δ) :
    ∃ w : ι → ι → ℝ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = a i) ∧
      (∀ j, ∑ i, w i j = b j) ∧
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), w i j ≤ δ := by
  classical
  have hne : (flowSet a b R).Nonempty := by
    refine ⟨0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i; simpa using ha i
    · intro j; simpa using hb j
  have hTcont : Continuous (flowTotal (ι := ι)) :=
    continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i)
  obtain ⟨f, hf, hmax⟩ :=
    (flowSet_isCompact a b R).exists_isMaxOn hne hTcont.continuousOn
  let B : Finset ι := Finset.univ.filter fun i => ∃ n, Reach a R f n i
  let N : Finset ι := Finset.univ.filter fun j => ∃ i ∈ B, R i j
  have hclaim1 : ∀ j ∈ N, ∑ i, f i j = b j := by
    intro j hj
    apply le_antisymm (hf.2.2.2 j)
    by_contra hlt
    push Not at hlt
    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hiB, hRij⟩
    rcases (Finset.mem_filter.mp hiB).2 with ⟨n, hr⟩
    obtain ⟨g, hg, hgt⟩ := exists_augmenting_flow a b R n f hf i j hr hRij hlt
    exact not_lt.mpr (hmax hg) hgt
  have hclaim2 : ∀ i ∉ B, ∀ j ∈ N, f i j = 0 := by
    intro i hiB j hjN
    apply le_antisymm _ (hf.1 i j)
    by_contra hpos
    push Not at hpos
    rcases (Finset.mem_filter.mp hjN).2 with ⟨i₀, hi₀B, hRi₀j⟩
    rcases (Finset.mem_filter.mp hi₀B).2 with ⟨n, hr⟩
    have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, n + 1, i₀, j, hr, hRi₀j, hpos⟩
    exact hiB this
  have hclaim3 : ∀ i ∉ B, ∑ j, f i j = a i := by
    intro i hiB
    apply le_antisymm (hf.2.2.1 i)
    by_contra hlt
    push Not at hlt
    have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, 0, hlt⟩
    exact hiB this
  have hclaim4 : ∀ i ∈ B, ∀ j ∉ N, f i j = 0 := by
    intro i hiB j hjN
    apply hf.2.1 i j
    intro hRij
    exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hiB, hRij⟩)
  have hTf_ge : 1 - δ ≤ flowTotal f := by
    have h1 : flowTotal f = ∑ i ∈ B, ∑ j, f i j + ∑ i ∈ Bᶜ, ∑ j, f i j := by
      unfold flowTotal
      exact (Finset.sum_add_sum_compl B fun i => ∑ j, f i j).symm
    have h2 : ∑ i ∈ Bᶜ, ∑ j, f i j = 1 - ∑ i ∈ B, a i := by
      have ha_split := Finset.sum_add_sum_compl B a
      rw [hsa] at ha_split
      have : ∑ i ∈ Bᶜ, ∑ j, f i j = ∑ i ∈ Bᶜ, a i :=
        Finset.sum_congr rfl fun i hi => hclaim3 i (Finset.mem_compl.mp hi)
      linarith
    have h3 : ∑ i ∈ B, ∑ j, f i j = ∑ j ∈ N, b j := by
      calc ∑ i ∈ B, ∑ j, f i j
          = ∑ i ∈ B, ∑ j ∈ N, f i j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← Finset.sum_subset (Finset.subset_univ N)]
            intro j _ hjN
            exact hclaim4 i hi j hjN
        _ = ∑ j ∈ N, ∑ i ∈ B, f i j := Finset.sum_comm
        _ = ∑ j ∈ N, ∑ i, f i j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_subset (Finset.subset_univ B)]
            intro i _ hiB
            exact hclaim2 i hiB j hj
        _ = ∑ j ∈ N, b j := Finset.sum_congr rfl fun j hj => hclaim1 j hj
    have hhallB := hhall B
    have hN_eq : N = Finset.univ.filter (fun j => ∃ i ∈ B, R i j) := rfl
    linarith
  have hTf_le : flowTotal f ≤ 1 := by
    calc flowTotal f = ∑ i, ∑ j, f i j := rfl
      _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hf.2.2.1 i
      _ = 1 := hsa
  let r : ℝ := 1 - flowTotal f
  have hr0 : 0 ≤ r := sub_nonneg.mpr hTf_le
  have hrδ : r ≤ δ := by linarith
  let a' : ι → ℝ := fun i => a i - ∑ j, f i j
  let b' : ι → ℝ := fun j => b j - ∑ i, f i j
  have ha'0 : ∀ i, 0 ≤ a' i := fun i => sub_nonneg.mpr (hf.2.2.1 i)
  have hb'0 : ∀ j, 0 ≤ b' j := fun j => sub_nonneg.mpr (hf.2.2.2 j)
  have hsa' : ∑ i, a' i = r := by
    simp only [a', Finset.sum_sub_distrib, hsa, r, flowTotal]
  have hsb' : ∑ j, b' j = r := by
    simp only [b', Finset.sum_sub_distrib, hsb, r, flowTotal]
    rw [Finset.sum_comm]
  by_cases hr : r = 0
  · refine ⟨f, hf.1, ?_, ?_, ?_⟩
    · intro i
      have h0 : a' i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ha'0 k).mp (hsa'.trans hr) i (Finset.mem_univ i)
      linarith [show a' i = a i - ∑ j, f i j from rfl]
    · intro j
      have h0 : b' j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hb'0 k).mp (hsb'.trans hr) j (Finset.mem_univ j)
      linarith [show b' j = b j - ∑ i, f i j from rfl]
    · have : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), f i j = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        exact hf.2.1 i j (Finset.mem_filter.mp hj).2
      linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let w : ι → ι → ℝ := fun i j => f i j + a' i * b' j / r
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact add_nonneg (hf.1 i j) (div_nonneg (mul_nonneg (ha'0 i) (hb'0 j)) hr0)
    · intro i
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsb']
      rw [mul_div_cancel_right₀ _ hr]
      dsimp only [a']
      ring
    · intro j
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsa']
      rw [mul_div_cancel_left₀ _ hr]
      dsimp only [b']
      ring
    · have hnr : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), w i j =
          ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), (a' i * b' j / r) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        simp only [w, hf.2.1 i j (Finset.mem_filter.mp hj).2, zero_add]
      rw [hnr]
      calc ∑ i, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), (a' i * b' j / r)
          ≤ ∑ i, ∑ j, (a' i * b' j / r) := by
            refine Finset.sum_le_sum fun i _ =>
              Finset.sum_le_univ_sum_of_nonneg fun j =>
                div_nonneg (mul_nonneg (ha'0 i) (hb'0 j)) hr0
        _ = (∑ i, a' i) * (∑ j, b' j) / r := by
            simp only [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = r := by rw [hsa', hsb', mul_div_cancel_right₀ _ hr]
        _ ≤ δ := hrδ

end FiniteStrassen

section RandomLaw

variable {S : Type} [MetricSpace S] [TopologicalSpace.SeparableSpace S]
  [MeasurableSpace S] [BorelSpace S]

private theorem finiteApprox (μ : ProbabilityMeasure S) :
    ∃ u : ℕ → ProbabilityMeasure S, Tendsto u atTop (𝓝 μ) ∧
      ∀ n, ∃ s : Finset S, (u n : Measure S) (s : Set S)ᶜ = 0 := by
  classical
  have hi : StronglyMeasurable (id : S → S) := measurable_id.stronglyMeasurable
  let a := hi.approx
  let u := fun n => μ.map (a n).measurable.aemeasurable
  refine ⟨u, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_, ?_⟩
  · intro f
    simp only [u, ProbabilityMeasure.toMeasure_map,
      integral_map (a _).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (a n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm (a n x))
      (ae_of_all _ fun x => (f.continuous.tendsto x).comp (hi.tendsto_approx x))
  · intro n
    refine ⟨(a n).range, ?_⟩
    rw [show (u n : Measure S) = (μ : Measure S).map (a n) from
      ProbabilityMeasure.toMeasure_map _ _, Measure.map_apply (a n).measurable
        (Finset.measurableSet _).compl]
    have he : (a n) ⁻¹' ((a n).range : Set S)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx ((a n).mem_range_self x)
    rw [he, measure_empty]

private noncomputable def twoPoint (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x₁ x₂ : S) :
    ProbabilityMeasure S :=
  ⟨ENNReal.ofReal (1 - δ) • Measure.dirac x₁ + ENNReal.ofReal δ • Measure.dirac x₂, by
    refine ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma twoPoint_support [DecidableEq S] (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x₁ x₂ : S) :
    (twoPoint δ h0 h1 x₁ x₂ : Measure S) (({x₁, x₂} : Finset S) : Set S)ᶜ = 0 := by
  have hm : MeasurableSet (({x₁, x₂} : Finset S) : Set S)ᶜ := (Finset.measurableSet _).compl
  simp only [twoPoint, ProbabilityMeasure.coe_mk, Measure.coe_add, Measure.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
  simp

omit [TopologicalSpace.SeparableSpace S] in
private lemma rho_twoPoint_le (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {x₁ y₁ x₂ y₂ : S} (hxy : dist x₁ y₁ ≤ δ) :
    rho (twoPoint δ h0 h1 x₁ x₂) (twoPoint δ h0 h1 y₁ y₂) ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ h0
  intro r B hr hB
  have hth : MeasurableSet (Metric.thickening r B) := Metric.isOpen_thickening.measurableSet
  simp only [twoPoint, ProbabilityMeasure.coe_mk, Measure.coe_add, Measure.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB,
    Measure.dirac_apply' _ hth]
  have h1_le : B.indicator (1 : S → ℝ≥0∞) x₁ ≤ (Metric.thickening r B).indicator 1 y₁ := by
    by_cases hx : x₁ ∈ B
    · have hy : y₁ ∈ Metric.thickening r B :=
        Metric.mem_thickening_iff.mpr ⟨x₁, hx, by rw [dist_comm]; linarith⟩
      simp [hx, hy]
    · simp [hx]
  have h2_le : ENNReal.ofReal δ * B.indicator (1 : S → ℝ≥0∞) x₂ ≤ ENNReal.ofReal r := by
    have hind : B.indicator (1 : S → ℝ≥0∞) x₂ ≤ 1 := by
      by_cases hx : x₂ ∈ B <;> simp [hx]
    calc ENNReal.ofReal δ * B.indicator (1 : S → ℝ≥0∞) x₂
        ≤ ENNReal.ofReal δ * 1 := by gcongr
      _ = ENNReal.ofReal δ := mul_one _
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr.le
  calc ENNReal.ofReal (1 - δ) * B.indicator 1 x₁ + ENNReal.ofReal δ * B.indicator 1 x₂
      ≤ ENNReal.ofReal (1 - δ) * (Metric.thickening r B).indicator 1 y₁ + ENNReal.ofReal r :=
        add_le_add (by gcongr) h2_le
    _ ≤ ENNReal.ofReal (1 - δ) * (Metric.thickening r B).indicator 1 y₁ +
        ENNReal.ofReal δ * (Metric.thickening r B).indicator 1 y₂ + ENNReal.ofReal r := by
        rw [add_assoc]
        exact add_le_add le_rfl le_add_self

variable {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (F : Ω → S → S)
  (hF : Measurable (Function.uncurry F)) (Φ : ProbabilityMeasure S → ProbabilityMeasure S)
  (law : ∀ μ, (Φ μ : Measure S) =
      ((P : Measure Ω).prod (μ : Measure S)).map (Function.uncurry F))

include hF law in
private theorem lawIntegral (f : S →ᵇ ℝ) (μ : ProbabilityMeasure S) :
    ∫ y, f y ∂(Φ μ : Measure S) =
      ∫ x, ∫ ω, f (F ω x) ∂(P : Measure Ω) ∂(μ : Measure S) := by
  rw [law, integral_map hF.aemeasurable f.continuous.aestronglyMeasurable]
  exact integral_prod_symm _ (Integrable.of_bound
    (f.continuous.measurable.comp hF).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z => f.norm_coe_le_norm _))

include hF law in
private theorem feller :
    Continuous Φ ↔ ∀ f : S →ᵇ ℝ,
      Continuous fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω) := by
  have avg := lawIntegral P F hF Φ law
  constructor
  · intro h f
    have hc := (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h f).comp
      (continuous_diracProba (X := S))
    change Continuous (fun x => ∫ y, f y ∂(Φ (diracProba x) : Measure S)) at hc
    simp_rw [avg f] at hc
    simpa only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac] using hc
  · intro h
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    let g : S → ℝ := fun x => ∫ ω, f (F ω x) ∂(P : Measure Ω)
    have b (x : S) : ‖g x‖ ≤ ‖f‖ := by
      simpa [g] using norm_integral_le_of_norm_le_const
        (μ := (P : Measure Ω)) (f := fun ω => f (F ω x))
        (ae_of_all _ fun ω => f.norm_coe_le_norm (F ω x))
    let G : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, h f⟩ (‖f‖ + ‖f‖)
      (fun x y => (dist_le_norm_add_norm _ _).trans (add_le_add (b x) (b y)))
    simp_rw [avg]
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction G

include hF law in
private theorem eval_finite_ennreal (μ : ProbabilityMeasure S) (V : Finset S)
    (hV : (μ : Measure S) (V : Set S)ᶜ = 0) (A : Set S) (hA : MeasurableSet A) :
    (Φ μ : Measure S) A =
      ∑ x ∈ V, (P : Measure Ω) {ω | F ω x ∈ A} * (μ : Measure S) {x} := by
  have hr : (μ : Measure S).restrict (V : Set S) = (μ : Measure S) :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hV)
  rw [law, Measure.map_apply hF hA, Measure.prod_apply_symm (hF hA), ← lintegral_finset, hr]
  rfl

include hF law in
private theorem eval_finite_real (μ : ProbabilityMeasure S) (V : Finset S)
    (hV : (μ : Measure S) (V : Set S)ᶜ = 0) (A : Set S) (hA : MeasurableSet A) :
    ((Φ μ : Measure S) A).toReal =
      ∑ x ∈ V, ((μ : Measure S) {x}).toReal * transitionProb P F x A := by
  rw [eval_finite_ennreal P F hF Φ law μ V hV A hA, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, mul_comm]
    rfl
  · intro x _
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

include hF law in
private theorem eval_twoPoint_real (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x₁ x₂ : S)
    (A : Set S) (hA : MeasurableSet A) :
    ((Φ (twoPoint δ h0 h1 x₁ x₂) : Measure S) A).toReal =
      (1 - δ) * transitionProb P F x₁ A + δ * transitionProb P F x₂ A := by
  classical
  rw [eval_finite_real P F hF Φ law (twoPoint δ h0 h1 x₁ x₂) {x₁, x₂}
    (twoPoint_support δ h0 h1 x₁ x₂) A hA]
  by_cases h : x₁ = x₂
  · subst h
    have hsing : (({x₁, x₁} : Finset S) : Finset S) = {x₁} := by simp
    rw [hsing, Finset.sum_singleton]
    have hm : ((twoPoint δ h0 h1 x₁ x₁ : Measure S) {x₁}).toReal = 1 := by
      simp only [twoPoint, ProbabilityMeasure.coe_mk, Measure.coe_add, Measure.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x₁),
        Set.indicator_of_mem (Set.mem_singleton x₁), Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    rw [hm]
    ring
  · rw [Finset.sum_pair h]
    have hm1 : ((twoPoint δ h0 h1 x₁ x₂ : Measure S) {x₁}).toReal = 1 - δ := by
      have hne : x₂ ∉ ({x₁} : Set S) := fun hx => h (Set.mem_singleton_iff.mp hx).symm
      simp only [twoPoint, ProbabilityMeasure.coe_mk, Measure.coe_add, Measure.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x₁), Set.indicator_of_mem (Set.mem_singleton x₁),
        Set.indicator_of_notMem hne, Pi.one_apply, mul_one, mul_zero, add_zero,
        ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    have hm2 : ((twoPoint δ h0 h1 x₁ x₂ : Measure S) {x₂}).toReal = δ := by
      have hne : x₁ ∉ ({x₂} : Set S) := fun hx => h (Set.mem_singleton_iff.mp hx)
      simp only [twoPoint, ProbabilityMeasure.coe_mk, Measure.coe_add, Measure.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton x₂), Set.indicator_of_mem (Set.mem_singleton x₂),
        Set.indicator_of_notMem hne, Pi.one_apply, mul_one, mul_zero, zero_add,
        ENNReal.toReal_ofReal h0]
    rw [hm1, hm2]

private lemma ennreal_le_of_toReal_sub_le {a b : ℝ≥0∞} {ε : ℝ}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hε : 0 ≤ ε) (h : a.toReal - b.toReal ≤ ε) :
    a ≤ b + ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
  exact ENNReal.ofReal_le_ofReal (by linarith)

include hF law in
private theorem contraction_iff_fourPoint (c : ℝ≥0) :
    (∀ μ ν, rho (Φ μ) (Φ ν) ≤ c * rho μ ν) ↔
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (ε : ℝ), (c : ℝ) * δ < ε →
      ∀ (A : Set S), MeasurableSet A →
      ∀ (x₁ y₁ x₂ y₂ : S), dist x₁ y₁ ≤ δ →
        (1 - δ) * (transitionProb P F x₁ A -
          transitionProb P F y₁ (Metric.thickening ε A)) +
        δ * (transitionProb P F x₂ A -
          transitionProb P F y₂ (Metric.thickening ε A)) ≤ ε := by
  let H : ProbabilityMeasure S ≃ₜ LevyProkhorov (ProbabilityMeasure S) :=
    LevyProkhorov.probabilityMeasureHomeomorph
  have rho_nonneg (μ ν : ProbabilityMeasure S) : 0 ≤ rho μ ν :=
    dist_nonneg (x := H μ) (y := H ν)
  constructor
  · intro hΦ δ hδ_pos hδ1 ε hε A hA x₁ y₁ x₂ y₂ hxy
    let μ := twoPoint δ hδ_pos.le hδ1 x₁ x₂
    let ν := twoPoint δ hδ_pos.le hδ1 y₁ y₂
    have hρ : rho (Φ μ) (Φ ν) < ε :=
      calc rho (Φ μ) (Φ ν) ≤ c * rho μ ν := hΦ μ ν
        _ ≤ c * δ := mul_le_mul_of_nonneg_left (rho_twoPoint_le δ hδ_pos.le hδ1 hxy) c.coe_nonneg
        _ < ε := hε
    have hε_pos : 0 < ε := lt_of_le_of_lt (mul_nonneg c.coe_nonneg hδ_pos.le) hε
    have hd : levyProkhorovEDist (Φ μ : Measure S) (Φ ν : Measure S) < ENNReal.ofReal ε :=
      (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hρ
    have hle := left_measure_le_of_levyProkhorovEDist_lt hd hA
    rw [ENNReal.toReal_ofReal hε_pos.le] at hle
    have hreal : ((Φ μ : Measure S) A).toReal ≤
        ((Φ ν : Measure S) (Metric.thickening ε A)).toReal + ε := by
      have hne : (Φ ν : Measure S) (Metric.thickening ε A) + ENNReal.ofReal ε ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
      have := ENNReal.toReal_mono hne hle
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε_pos.le] at this
      exact this
    rw [eval_twoPoint_real P F hF Φ law δ hδ_pos.le hδ1 x₁ x₂ A hA,
      eval_twoPoint_real P F hF Φ law δ hδ_pos.le hδ1 y₁ y₂
        (Metric.thickening ε A) Metric.isOpen_thickening.measurableSet] at hreal
    linarith
  · intro h4
    -- Step 1: Feller continuity of Φ from single-point tests.
    have hdirac_dist : ∀ x y : S, dist x y ≤ 1 →
        rho (Φ (diracProba x)) (Φ (diracProba y)) ≤ (c : ℝ) * dist x y := by
      intro x y hxy
      by_cases heq : x = y
      · subst heq; simp [rho, levyProkhorovDist_self]
      · have hpos : 0 < dist x y := dist_pos.mpr heq
        apply levyProkhorovDist_le_of_forall_le _ _ (mul_nonneg c.coe_nonneg dist_nonneg)
        intro ε A hε hA
        have hε_pos : 0 < ε := lt_of_le_of_lt (mul_nonneg c.coe_nonneg dist_nonneg) hε
        have hstep := h4 (dist x y) hpos hxy ε hε A hA x y x y le_rfl
        have hdiff : transitionProb P F x A - transitionProb P F y (Metric.thickening ε A) ≤ ε := by
          linarith
        have hfx : ((Φ (diracProba x) : Measure S) A).toReal = transitionProb P F x A := by
          have := eval_finite_real P F hF Φ law (diracProba x) {x}
            (by simp [Set.indicator]) A hA
          simpa [diracProba] using this
        have hfy : ((Φ (diracProba y) : Measure S) (Metric.thickening ε A)).toReal =
            transitionProb P F y (Metric.thickening ε A) := by
          have := eval_finite_real P F hF Φ law (diracProba y) {y}
            (by simp [Set.indicator]) (Metric.thickening ε A) Metric.isOpen_thickening.measurableSet
          simpa [diracProba] using this
        exact ennreal_le_of_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _)
          hε_pos.le (by rw [hfx, hfy]; exact hdiff)
    have hD : Continuous (fun x : S => Φ (diracProba x)) := by
      let T : S → LevyProkhorov (ProbabilityMeasure S) := fun x => H (Φ (diracProba x))
      have hT : Continuous T := by
        apply continuous_iff_continuousAt.mpr
        intro x
        apply tendsto_iff_dist_tendsto_zero.mpr
        have z : Tendsto (fun y => (c : ℝ) * dist y x) (𝓝 x) (𝓝 0) := by
          simpa using ((continuous_id.dist (continuous_const (y := x))).tendsto x).const_mul (c : ℝ)
        refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
        filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
        exact hdirac_dist y x (Metric.mem_closedBall.mp hy)
      exact H.symm.continuous.comp hT
    have hΦ : Continuous Φ := by
      apply (feller P F hF Φ law).mpr
      intro f
      have h := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hD f
      simp_rw [lawIntegral P F hF Φ law f] at h
      simpa only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac] using h
    -- Step 2: Contraction on finitely supported measures via finite Strassen.
    have finiteLaw : ∀ (μ ν : ProbabilityMeasure S) (s t : Finset S),
        (μ : Measure S) (s : Set S)ᶜ = 0 → (ν : Measure S) (t : Set S)ᶜ = 0 →
        rho (Φ μ) (Φ ν) ≤ (c : ℝ) * rho μ ν := by
      classical
      intro μ ν s t hs ht
      let V : Finset S := s ∪ t
      have hμV : (μ : Measure S) (V : Set S)ᶜ = 0 := by
        refine measure_mono_null (Set.compl_subset_compl.mpr ?_) hs
        exact_mod_cast Finset.subset_union_left (s₁ := s) (s₂ := t)
      have hνV : (ν : Measure S) (V : Set S)ᶜ = 0 := by
        refine measure_mono_null (Set.compl_subset_compl.mpr ?_) ht
        exact_mod_cast Finset.subset_union_right (s₁ := s) (s₂ := t)
      let a : V → ℝ := fun i => ((μ : Measure S) {(i : S)}).toReal
      let b : V → ℝ := fun j => ((ν : Measure S) {(j : S)}).toReal
      have ha0 : ∀ i : V, 0 ≤ a i := fun _ => ENNReal.toReal_nonneg
      have hb0 : ∀ j : V, 0 ≤ b j := fun _ => ENNReal.toReal_nonneg
      have hsum_set : ∀ (κ : ProbabilityMeasure S), (κ : Measure S) (V : Set S)ᶜ = 0 →
          ∀ (B : Finset V), ((κ : Measure S) (B.image Subtype.val : Set S)).toReal =
            ∑ i ∈ B, ((κ : Measure S) {(i : S)}).toReal := by
        intro κ _ B
        have hfin : (B.image Subtype.val : Set S) = ⋃ i ∈ B, ({(i : S)} : Set S) := by
          ext x; simp
        rw [hfin, measure_biUnion_finset]
        · rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
        · intro i _ j _ hij
          simp only [Set.disjoint_singleton]
          exact fun heq => hij (Subtype.ext heq)
        · intro i _; exact measurableSet_singleton _
      have hsa : ∑ i : V, a i = 1 := by
        have h1 := hsum_set μ hμV Finset.univ
        have himg : ((Finset.univ : Finset V).image Subtype.val : Set S) = (V : Set S) := by
          ext x; simp
        rw [himg] at h1
        have hμval : (μ : Measure S) (V : Set S) = 1 := by
          have := measure_add_measure_compl (μ := (μ : Measure S)) (V.measurableSet)
          rw [hμV, add_zero, measure_univ] at this
          exact this
        rw [← h1, hμval, ENNReal.toReal_one]
      have hsb : ∑ j : V, b j = 1 := by
        have h1 := hsum_set ν hνV Finset.univ
        have himg : ((Finset.univ : Finset V).image Subtype.val : Set S) = (V : Set S) := by
          ext x; simp
        rw [himg] at h1
        have hνval : (ν : Measure S) (V : Set S) = 1 := by
          have := measure_add_measure_compl (μ := (ν : Measure S)) (V.measurableSet)
          rw [hνV, add_zero, measure_univ] at this
          exact this
        rw [← h1, hνval, ENNReal.toReal_one]
      have hVne : Nonempty V := by
        by_contra hempty
        have : IsEmpty V := not_nonempty_iff.mp hempty
        simp at hsa
      have hevalμ : ∀ (A : Set S), MeasurableSet A →
          ((Φ μ : Measure S) A).toReal = ∑ i : V, a i * transitionProb P F (i : S) A := by
        intro A hA
        rw [eval_finite_real P F hF Φ law μ V hμV A hA, ← Finset.sum_attach V]
        rfl
      have hevalν : ∀ (A : Set S), MeasurableSet A →
          ((Φ ν : Measure S) A).toReal = ∑ j : V, b j * transitionProb P F (j : S) A := by
        intro A hA
        rw [eval_finite_real P F hF Φ law ν V hνV A hA, ← Finset.sum_attach V]
        rfl
      by_cases hρ1 : 1 ≤ rho μ ν
      · have hle_c : rho (Φ μ) (Φ ν) ≤ (c : ℝ) := by
          apply levyProkhorovDist_le_of_forall_le _ _ c.coe_nonneg
          intro ε A hε hA
          have hε_pos : 0 < ε := lt_of_le_of_lt c.coe_nonneg hε
          have hpair : ∀ i j : V,
              transitionProb P F (i : S) A -
                transitionProb P F (j : S) (Metric.thickening ε A) ≤ ε := by
            intro i j
            have := h4 1 zero_lt_one le_rfl ε (by simpa using hε) A hA (i : S) (i : S) (i : S) (j : S)
              (by simp)
            linarith
          have hdiff : ((Φ μ : Measure S) A).toReal -
              ((Φ ν : Measure S) (Metric.thickening ε A)).toReal ≤ ε := by
            rw [hevalμ A hA, hevalν _ Metric.isOpen_thickening.measurableSet]
            have hrewrite :
                ∑ i : V, a i * transitionProb P F (i : S) A -
                  ∑ j : V, b j * transitionProb P F (j : S) (Metric.thickening ε A) =
                ∑ i : V, ∑ j : V, a i * b j *
                  (transitionProb P F (i : S) A -
                    transitionProb P F (j : S) (Metric.thickening ε A)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                have : ∑ j : V, a i * b j * transitionProb P F (i : S) A =
                    a i * transitionProb P F (i : S) A * ∑ j : V, b j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [this, hsb, mul_one]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                have : ∑ i : V, a i * b j *
                      transitionProb P F (j : S) (Metric.thickening ε A) =
                    (∑ i : V, a i) * (b j * transitionProb P F (j : S) (Metric.thickening ε A)) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
                rw [this, hsa, one_mul]
            rw [hrewrite]
            calc ∑ i : V, ∑ j : V, a i * b j *
                    (transitionProb P F (i : S) A -
                      transitionProb P F (j : S) (Metric.thickening ε A))
                ≤ ∑ i : V, ∑ j : V, a i * b j * ε := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (ha0 i) (hb0 j))
              _ = (∑ i : V, a i) * (∑ j : V, b j) * ε := by
                  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
              _ = ε := by rw [hsa, hsb]; ring
          exact ennreal_le_of_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _)
            hε_pos.le hdiff
        exact hle_c.trans (by nlinarith [c.coe_nonneg])
      · push Not at hρ1
        have hstep_δ : ∀ δ : ℝ, rho μ ν < δ → δ ≤ 1 → rho (Φ μ) (Φ ν) ≤ (c : ℝ) * δ := by
          intro δ hδ_gt hδ1
          have hδ_pos : 0 < δ := lt_of_le_of_lt (rho_nonneg μ ν) hδ_gt
          let δ' : ℝ := (rho μ ν + δ) / 2
          have hδ'_gt : rho μ ν < δ' := by dsimp [δ']; linarith
          have hδ'_lt : δ' < δ := by dsimp [δ']; linarith
          have hδ'_pos : 0 < δ' := lt_of_le_of_lt (rho_nonneg μ ν) hδ'_gt
          let R : V → V → Prop := fun i j => dist (i : S) (j : S) < δ'
          have hhall : ∀ B : Finset V, ∑ i ∈ B, a i ≤
              ∑ j ∈ Finset.univ.filter (fun j : V => ∃ i ∈ B, R i j), b j + δ' := by
            intro B
            let Bset : Set S := (B.image Subtype.val : Finset S)
            have hd : levyProkhorovEDist (μ : Measure S) (ν : Measure S) < ENNReal.ofReal δ' :=
              (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hδ'_gt
            have hle := left_measure_le_of_levyProkhorovEDist_lt hd
              (B.image Subtype.val).measurableSet
            rw [ENNReal.toReal_ofReal hδ'_pos.le] at hle
            have hreal : ((μ : Measure S) Bset).toReal ≤
                ((ν : Measure S) (Metric.thickening δ' Bset)).toReal + δ' := by
              have hne : (ν : Measure S) (Metric.thickening δ' Bset) + ENNReal.ofReal δ' ≠ ∞ :=
                ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
              have := ENNReal.toReal_mono hne hle
              rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal hδ'_pos.le] at this
              exact this
            have hBμ : ((μ : Measure S) Bset).toReal = ∑ i ∈ B, a i := hsum_set μ hμV B
            let N : Finset V := Finset.univ.filter (fun j : V => ∃ i ∈ B, R i j)
            have hNν : ((ν : Measure S) (Metric.thickening δ' Bset)).toReal = ∑ j ∈ N, b j := by
              have hsub_eq : (ν : Measure S) (Metric.thickening δ' Bset) =
                  (ν : Measure S) ((N.image Subtype.val : Finset S) : Set S) := by
                have hr : (ν : Measure S).restrict (V : Set S) = (ν : Measure S) :=
                  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνV)
                rw [← hr, Measure.restrict_apply Metric.isOpen_thickening.measurableSet,
                  Measure.restrict_apply (N.image Subtype.val).measurableSet]
                congr 1
                ext y
                simp only [Set.mem_inter_iff, Finset.mem_coe, Metric.mem_thickening_iff,
                  Finset.mem_image, Bset, N, Finset.mem_filter, Finset.mem_univ, true_and, R]
                constructor
                · rintro ⟨⟨x, ⟨i, hiB, rfl⟩, hdist⟩, hyV⟩
                  exact ⟨⟨⟨y, hyV⟩, ⟨i, hiB, by rwa [dist_comm]⟩, rfl⟩, hyV⟩
                · rintro ⟨⟨j, ⟨i, hiB, hdist⟩, rfl⟩, hyV⟩
                  exact ⟨⟨(i : S), ⟨i, hiB, rfl⟩, by rwa [dist_comm]⟩, hyV⟩
              rw [hsub_eq]
              exact hsum_set ν hνV N
            rw [hBμ, hNν] at hreal
            exact hreal
          obtain ⟨w, hw0, hwa, hwb, hwR⟩ :=
            finite_strassen a b R δ' ha0 hb0 hsa hsb hδ'_pos.le hhall
          apply levyProkhorovDist_le_of_forall_le _ _ (mul_nonneg c.coe_nonneg hδ_pos.le)
          intro ε A hε hA
          have hε_pos : 0 < ε := lt_of_le_of_lt (mul_nonneg c.coe_nonneg hδ_pos.le) hε
          let g : V × V → ℝ := fun z =>
            transitionProb P F (z.1 : S) A -
              transitionProb P F (z.2 : S) (Metric.thickening ε A)
          let E : Finset (V × V) := Finset.univ.filter fun z => R z.1 z.2
          obtain ⟨i₀⟩ := hVne
          have hEne : E.Nonempty :=
            ⟨(i₀, i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [R, hδ'_pos]⟩⟩
          have hUne : (Finset.univ : Finset (V × V)).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
          obtain ⟨z₁, hz₁E, hz₁max⟩ := Finset.exists_max_image E g hEne
          obtain ⟨z₂, _, hz₂max⟩ := Finset.exists_max_image Finset.univ g hUne
          have hz₁_dist : dist (z₁.1 : S) (z₁.2 : S) ≤ δ :=
            (Finset.mem_filter.mp hz₁E).2.le.trans hδ'_lt.le
          have hg12 : g z₁ ≤ g z₂ := hz₂max z₁ (Finset.mem_univ _)
          let p : ℝ := ∑ z ∈ Eᶜ, w z.1 z.2
          have hp_le : p ≤ δ := by
            have hEc : Eᶜ = Finset.univ.filter fun z : V × V => ¬ R z.1 z.2 := by
              ext z; simp [E]
            have : p = ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => ¬ R i j), w i j := by
              dsimp only [p]
              rw [hEc, Finset.sum_filter, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_filter]
            linarith [hwR, hδ'_lt]
          have hsum_w : ∑ z : V × V, w z.1 z.2 = 1 := by
            rw [Fintype.sum_prod_type]
            simp_rw [hwa, hsa]
          have hsum_E : ∑ z ∈ E, w z.1 z.2 = 1 - p := by
            have := Finset.sum_add_sum_compl E (fun z : V × V => w z.1 z.2)
            rw [hsum_w] at this
            linarith
          have hdiff : ((Φ μ : Measure S) A).toReal -
              ((Φ ν : Measure S) (Metric.thickening ε A)).toReal ≤ ε := by
            rw [hevalμ A hA, hevalν _ Metric.isOpen_thickening.measurableSet]
            have hrewrite :
                ∑ i : V, a i * transitionProb P F (i : S) A -
                  ∑ j : V, b j * transitionProb P F (j : S) (Metric.thickening ε A) =
                ∑ z : V × V, w z.1 z.2 * g z := by
              rw [Fintype.sum_prod_type]
              simp_rw [g, mul_sub, Finset.sum_sub_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_mul, hwa i]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← Finset.sum_mul, hwb j]
            rw [hrewrite, ← Finset.sum_add_sum_compl E (fun z : V × V => w z.1 z.2 * g z)]
            have h1 : ∑ z ∈ E, w z.1 z.2 * g z ≤ (1 - p) * g z₁ := by
              rw [← hsum_E, Finset.sum_mul]
              exact Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left (hz₁max z hz) (hw0 z.1 z.2)
            have h2 : ∑ z ∈ Eᶜ, w z.1 z.2 * g z ≤ p * g z₂ := by
              rw [show p = ∑ z ∈ Eᶜ, w z.1 z.2 from rfl, Finset.sum_mul]
              exact Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (hz₂max z (Finset.mem_univ _)) (hw0 z.1 z.2)
            have h3 : (1 - p) * g z₁ + p * g z₂ ≤ (1 - δ) * g z₁ + δ * g z₂ := by
              nlinarith
            have h4step : (1 - δ) * g z₁ + δ * g z₂ ≤ ε :=
              h4 δ hδ_pos hδ1 ε hε A hA (z₁.1 : S) (z₁.2 : S) (z₂.1 : S) (z₂.2 : S) hz₁_dist
            linarith
          exact ennreal_le_of_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _)
            hε_pos.le hdiff
        by_contra hlt
        push Not at hlt
        by_cases hc0 : (c : ℝ) = 0
        · let δ : ℝ := (rho μ ν + 1) / 2
          have h1 := hstep_δ δ (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
          rw [hc0, zero_mul] at h1 hlt
          linarith
        · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne c.coe_nonneg (Ne.symm hc0)
          let δ : ℝ := min 1 (rho μ ν + (rho (Φ μ) (Φ ν) - (c : ℝ) * rho μ ν) / (2 * (c : ℝ)))
          have hδ_gt : rho μ ν < δ := by
            apply lt_min hρ1
            have : 0 < (rho (Φ μ) (Φ ν) - (c : ℝ) * rho μ ν) / (2 * (c : ℝ)) :=
              div_pos (sub_pos.mpr hlt) (by positivity)
            linarith
          have hδ1 : δ ≤ 1 := min_le_left _ _
          have h1 := hstep_δ δ hδ_gt hδ1
          have hδ_le : δ ≤ rho μ ν + (rho (Φ μ) (Φ ν) - (c : ℝ) * rho μ ν) / (2 * (c : ℝ)) :=
            min_le_right _ _
          have hmul : (c : ℝ) * δ ≤
              (c : ℝ) * (rho μ ν + (rho (Φ μ) (Φ ν) - (c : ℝ) * rho μ ν) / (2 * (c : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le c.coe_nonneg
          have hsimp : (c : ℝ) * (rho μ ν +
              (rho (Φ μ) (Φ ν) - (c : ℝ) * rho μ ν) / (2 * (c : ℝ))) =
              ((c : ℝ) * rho μ ν + rho (Φ μ) (Φ ν)) / 2 := by
            field_simp [hc_pos.ne']
            ring
          linarith
    -- Step 3: Extend from finitely supported measures to all probability measures.
    intro μ ν
    obtain ⟨u, hu, su⟩ := finiteApprox μ
    obtain ⟨v, hv, sv⟩ := finiteApprox ν
    apply le_of_tendsto_of_tendsto
      ((H.continuous.continuousAt.tendsto.comp (hΦ.continuousAt.tendsto.comp hu)).dist
        (H.continuous.continuousAt.tendsto.comp (hΦ.continuousAt.tendsto.comp hv)))
      (((H.continuous.continuousAt.tendsto.comp hu).dist
        (H.continuous.continuousAt.tendsto.comp hv)).const_mul (c : ℝ))
    exact Eventually.of_forall fun n =>
      finiteLaw _ _ _ _ (su n).choose_spec (sv n).choose_spec

end RandomLaw

end OMA.P_mo_300957_c3

theorem OMA.solution : type_of% @OMA.S_mo_300957_c3.main := by
  intro S Ω _ _ _ _ _ _ P F hF Φ law
  exact ⟨OMA.P_mo_300957_c3.feller P F hF Φ law,
    fun c => OMA.P_mo_300957_c3.contraction_iff_fourPoint P F hF Φ law c⟩
