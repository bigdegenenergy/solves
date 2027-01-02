import OMAStatements.S_mo_306911_c3

/-!
Proof of `OMA.S_mo_306911_c3.main`.

Parts of the ultrafilter-to-Borel charge construction and the discrete/compact
Stone-Cech extension arguments adapt and generalize lemmas from `mo-306911-c2`.
-/

namespace OMA.P_mo_306911_c3

open Set Filter MeasureTheory OMA.S_mo_306911_c3
open scoped Topology ENNReal

section ChargeHelpers

variable {X : Type*} {𝒜 : Set (Set X)} {m : Set X → ℕ}

private structure IsSetAlg (𝒜 : Set (Set X)) : Prop where
  empty_mem : ∅ ∈ 𝒜
  compl_mem : ∀ {s}, s ∈ 𝒜 → sᶜ ∈ 𝒜
  union_mem : ∀ {s t}, s ∈ 𝒜 → t ∈ 𝒜 → s ∪ t ∈ 𝒜

private lemma IsSetAlg.univ_mem (h𝒜 : IsSetAlg 𝒜) : Set.univ ∈ 𝒜 := by
  simpa using h𝒜.compl_mem h𝒜.empty_mem

private lemma IsSetAlg.inter_mem (h𝒜 : IsSetAlg 𝒜) {s t : Set X} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) :
    s ∩ t ∈ 𝒜 := by
  have h : (sᶜ ∪ tᶜ)ᶜ ∈ 𝒜 := h𝒜.compl_mem (h𝒜.union_mem (h𝒜.compl_mem hs) (h𝒜.compl_mem ht))
  simpa [compl_union] using h

private lemma IsSetAlg.diff_mem (h𝒜 : IsSetAlg 𝒜) {s t : Set X} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) :
    s \ t ∈ 𝒜 :=
  h𝒜.inter_mem hs (h𝒜.compl_mem ht)

private lemma charge_compl (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {s : Set X} (hs : s ∈ 𝒜) : m s + m sᶜ = 1 := by
  have h := hm.2.2.2.2 s sᶜ hs (h𝒜.compl_mem hs) disjoint_compl_right
  rw [union_compl_self, hm.2.2.2.1] at h
  exact h.symm

private lemma charge_compl_eq_one (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {s : Set X} (hs : s ∈ 𝒜) : m sᶜ = 1 ↔ m s = 0 := by
  have hc := charge_compl h𝒜 hm hs
  omega

private lemma charge_compl_eq_zero (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {s : Set X} (hs : s ∈ 𝒜) : m sᶜ = 0 ↔ m s = 1 := by
  have hc := charge_compl h𝒜 hm hs
  omega

private lemma charge_mono (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {s t : Set X} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) (hst : s ⊆ t) : m s ≤ m t := by
  have hd : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hu : s ∪ (t \ s) = t := union_diff_cancel hst
  have h := hm.2.2.2.2 s (t \ s) hs (h𝒜.diff_mem ht hs) hd
  rw [hu] at h
  omega

private lemma charge_inter_eq_one (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {s t : Set X} (hs : s ∈ 𝒜) (ht : t ∈ 𝒜) (hms : m s = 1) (hmt : m t = 1) :
    m (s ∩ t) = 1 := by
  have hcs : m sᶜ = 0 := (charge_compl_eq_zero h𝒜 hm hs).mpr hms
  have hct : m tᶜ = 0 := (charge_compl_eq_zero h𝒜 hm ht).mpr hmt
  have hdiff : m (tᶜ \ sᶜ) ≤ m tᶜ :=
    charge_mono h𝒜 hm (h𝒜.diff_mem (h𝒜.compl_mem ht) (h𝒜.compl_mem hs))
      (h𝒜.compl_mem ht) diff_subset
  have hadd := hm.2.2.2.2 sᶜ (tᶜ \ sᶜ) (h𝒜.compl_mem hs)
    (h𝒜.diff_mem (h𝒜.compl_mem ht) (h𝒜.compl_mem hs)) disjoint_sdiff_self_right
  rw [union_diff_self, ← compl_inter] at hadd
  have hci : m (s ∩ t)ᶜ = 0 := by omega
  exact (charge_compl_eq_zero h𝒜 hm (h𝒜.inter_mem hs ht)).mp hci

private lemma charge_sInter_fin (h𝒜 : IsSetAlg 𝒜) (hm : IsTwoValuedCharge 𝒜 m)
    {T : Set (Set X)} (hTfin : T.Finite) (hT𝒜 : ∀ t ∈ T, t ∈ 𝒜) (hTm : ∀ t ∈ T, m t = 1) :
    ⋂₀ T ∈ 𝒜 ∧ m (⋂₀ T) = 1 := by
  revert hT𝒜 hTm
  refine Set.Finite.induction_on T hTfin ?_ ?_
  · intro _ _
    simp [h𝒜.univ_mem, hm.2.2.2.1]
  · intro a s ha hsfin ih hT𝒜 hTm
    have ha𝒜 : a ∈ 𝒜 := hT𝒜 a (mem_insert a s)
    have ham : m a = 1 := hTm a (mem_insert a s)
    have ⟨hs𝒜, hsm⟩ := ih (fun t ht => hT𝒜 t (mem_insert_of_mem a ht))
      (fun t ht => hTm t (mem_insert_of_mem a ht))
    rw [sInter_insert]
    exact ⟨h𝒜.inter_mem ha𝒜 hs𝒜, charge_inter_eq_one h𝒜 hm ha𝒜 hs𝒜 ham hsm⟩

private lemma charge_nonempty (hm : IsTwoValuedCharge 𝒜 m) {s : Set X} (hs : m s = 1) :
    s.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h, hm.2.2.1] at hs
  omega

private lemma charge_from_ultra (h𝒜 : IsSetAlg 𝒜) (u : Ultrafilter X) :
    ∃ m, IsTwoValuedCharge 𝒜 m ∧ ∀ s ∈ 𝒜, (m s = 1 ↔ s ∈ u) := by
  classical
  let m : Set X → ℕ := fun s => if s ∈ 𝒜 ∧ s ∈ u then 1 else 0
  refine ⟨m, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp [m, hs]
  · intro s
    by_cases h : s ∈ 𝒜 ∧ s ∈ u <;> simp [m, h]
  · simp [m, show (∅ : Set X) ∉ u from fun h => (nonempty_of_mem (f := (u : Filter X)) h).ne_empty rfl]
  · simp [m, h𝒜.univ_mem, show (Set.univ : Set X) ∈ u from univ_mem]
  · intro s t hs ht hd
    have hn : ¬ (s ∈ u ∧ t ∈ u) := by
      rintro ⟨a, b⟩
      have h : s ∩ t ∈ u := inter_mem a b
      rw [disjoint_iff_inter_eq_empty.mp hd] at h
      simp at h
    by_cases a : s ∈ u
    · have b : t ∉ u := fun b => hn ⟨a, b⟩
      simp [m, hs, ht, h𝒜.union_mem hs ht, Ultrafilter.union_mem_iff, a, b]
    · simp [m, hs, ht, h𝒜.union_mem hs ht, Ultrafilter.union_mem_iff, a]
  · intro s hs
    simp [m, hs]

private lemma existsUnique_representsOpen [TopologicalSpace X]
    (h𝒜 : IsSetAlg 𝒜) (hopen : ∀ U : Set X, IsOpen U → U ∈ 𝒜)
    (hm : IsTwoValuedCharge 𝒜 m) :
    ∃! p : StoneCech X, RepresentsOpen p m := by
  let 𝒞 : Set (Set (StoneCech X)) :=
    {F | IsClosed F ∧ m (stoneCechUnit ⁻¹' F) = 1}
  have hcl : ∀ F ∈ 𝒞, IsClosed F := fun _ hF => hF.1
  have hfip : ∀ T ⊆ 𝒞, T.Finite → (⋂₀ T).Nonempty := by
    intro T hT hTfin
    let S : Set (Set X) := (fun F => stoneCechUnit ⁻¹' F) '' T
    have hSfin : S.Finite := hTfin.image _
    have hS𝒜 : ∀ s ∈ S, s ∈ 𝒜 := by
      rintro _ ⟨F, hFT, rfl⟩
      have hFc : IsClosed (stoneCechUnit ⁻¹' F) :=
        (hT hFT).1.preimage continuous_stoneCechUnit
      simpa using h𝒜.compl_mem (hopen _ hFc.isOpen_compl)
    have hSm : ∀ s ∈ S, m s = 1 := by
      rintro _ ⟨F, hFT, rfl⟩
      exact (hT hFT).2
    have ⟨_, h1⟩ := charge_sInter_fin h𝒜 hm hSfin hS𝒜 hSm
    obtain ⟨x, hx⟩ := charge_nonempty hm h1
    refine ⟨stoneCechUnit x, ?_⟩
    intro F hFT
    exact hx (stoneCechUnit ⁻¹' F) ⟨F, hFT, rfl⟩
  obtain ⟨p, hp⟩ := CompactSpace.nonempty_sInter hcl hfip
  refine ⟨p, ?_, ?_⟩
  · intro U hU hpU
    have hpre : stoneCechUnit ⁻¹' U ∈ 𝒜 := hopen _ (hU.preimage continuous_stoneCechUnit)
    rcases hm.2.1 (stoneCechUnit ⁻¹' U) with h0 | h1
    · exfalso
      have hc1 : m (stoneCechUnit ⁻¹' Uᶜ) = 1 := by
        simpa [preimage_compl] using (charge_compl_eq_one h𝒜 hm hpre).mpr h0
      exact hp Uᶜ ⟨hU.isClosed_compl, hc1⟩ hpU
    · exact h1
  · intro q hq
    by_contra hne
    obtain ⟨U, V, hU, hV, hqU, hpV, hd⟩ := t2_separation hne
    have h1 := hq U hU hqU
    have h2 : m (stoneCechUnit ⁻¹' V) = 1 := by
      have hpre : stoneCechUnit ⁻¹' V ∈ 𝒜 := hopen _ (hV.preimage continuous_stoneCechUnit)
      rcases hm.2.1 (stoneCechUnit ⁻¹' V) with h0 | h1'
      · exfalso
        have hc1 : m (stoneCechUnit ⁻¹' Vᶜ) = 1 := by
          simpa [preimage_compl] using (charge_compl_eq_one h𝒜 hm hpre).mpr h0
        exact hp Vᶜ ⟨hV.isClosed_compl, hc1⟩ hpV
      · exact h1'
    have hadd := hm.2.2.2.2 _ _
      (hopen _ (hU.preimage continuous_stoneCechUnit))
      (hopen _ (hV.preimage continuous_stoneCechUnit))
      (hd.preimage stoneCechUnit)
    rw [h1, h2] at hadd
    rcases hm.2.1 (stoneCechUnit ⁻¹' U ∪ stoneCechUnit ⁻¹' V) with h | h <;> omega

private lemma exists_representsOpen [TopologicalSpace X]
    (h𝒜 : IsSetAlg 𝒜) (hopen : ∀ U : Set X, IsOpen U → U ∈ 𝒜)
    (p : StoneCech X) :
    ∃ m, IsTwoValuedCharge 𝒜 m ∧ RepresentsOpen p m := by
  let f := comap (stoneCechUnit : X → StoneCech X) (𝓝 p)
  have hf : f.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨_, hy, x, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_stoneCechUnit p) t ht
    exact ⟨x, hy⟩
  obtain ⟨m, hm, em⟩ := charge_from_ultra h𝒜 (Ultrafilter.of f)
  refine ⟨m, hm, fun U hU hp => ?_⟩
  exact (em _ (hopen _ (hU.preimage continuous_stoneCechUnit))).mpr
    (Ultrafilter.of_le f (mem_comap.mpr ⟨U, hU.mem_nhds hp, Subset.rfl⟩))

private lemma unique_of_clopen [TopologicalSpace X]
    (h𝒜 : IsSetAlg 𝒜) (hm₁ : IsTwoValuedCharge 𝒜 m) {m₂ : Set X → ℕ}
    (hm₂ : IsTwoValuedCharge 𝒜 m₂) {p : StoneCech X}
    (hp₁ : RepresentsOpen p m) (hp₂ : RepresentsOpen p m₂)
    {s : Set X} (hs𝒜 : s ∈ 𝒜) (hso : IsOpen s) (hsc : IsClosed s) :
    m s = m₂ s := by
  classical
  let g : X → Bool := fun x => decide (x ∈ s)
  have cg : Continuous g := by
    rw [continuous_def]
    intro U _
    have hpre : g ⁻¹' U = (if true ∈ U then s else ∅) ∪ (if false ∈ U then sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ s <;> simp [g, hx]
    rw [hpre]
    apply IsOpen.union
    · split_ifs
      · exact hso
      · exact isOpen_empty
    · split_ifs
      · exact hsc.isOpen_compl
      · exact isOpen_empty
  let G := stoneCechExtend cg
  have hg (x : X) : G (stoneCechUnit x) = g x :=
    congrFun (stoneCechExtend_extends cg) x
  have h1 : m (stoneCechUnit ⁻¹' (G ⁻¹' {G p})) = 1 :=
    hp₁ _ ((isOpen_discrete _).preimage (continuous_stoneCechExtend cg)) rfl
  have h2 : m₂ (stoneCechUnit ⁻¹' (G ⁻¹' {G p})) = 1 :=
    hp₂ _ ((isOpen_discrete _).preimage (continuous_stoneCechExtend cg)) rfl
  cases e : G p with
  | false =>
    have he : stoneCechUnit ⁻¹' (G ⁻¹' {G p}) = sᶜ := by
      ext x
      simp [hg, e, g]
    rw [he] at h1 h2
    have c1 := charge_compl h𝒜 hm₁ hs𝒜
    have c2 := charge_compl h𝒜 hm₂ hs𝒜
    omega
  | true =>
    have he : stoneCechUnit ⁻¹' (G ⁻¹' {G p}) = s := by
      ext x
      simp [hg, e, g]
    rw [he] at h1 h2
    exact h1.trans h2.symm

end ChargeHelpers

section Part1AndPart2

private lemma isSetAlg_univ (X : Type*) : IsSetAlg (Set.univ : Set (Set X)) where
  empty_mem := mem_univ _
  compl_mem _ := mem_univ _
  union_mem _ _ := mem_univ _

private lemma isSetAlg_measurable (X : Type*) [MeasurableSpace X] :
    IsSetAlg {s : Set X | MeasurableSet s} where
  empty_mem := MeasurableSet.empty
  compl_mem hs := hs.compl
  union_mem hs ht := hs.union ht

private lemma part1 (X : Type*) [TopologicalSpace X] :
    (∀ m, IsTwoValuedCharge Set.univ m → ∃! p : StoneCech X, RepresentsOpen p m) ∧
    (∀ p : StoneCech X, ∃ m, IsTwoValuedCharge Set.univ m ∧ RepresentsOpen p m) ∧
    ((∀ p : StoneCech X, ∃! m, IsTwoValuedCharge Set.univ m ∧ RepresentsOpen p m) ↔
      DiscreteTopology X) := by
  have h𝒜 := isSetAlg_univ X
  refine ⟨fun m hm => existsUnique_representsOpen h𝒜 (fun _ _ => mem_univ _) hm,
    fun p => exists_representsOpen h𝒜 (fun _ _ => mem_univ _) p, ?_⟩
  constructor
  · intro h
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro x
    rw [Filter.mem_iff_ultrafilter]
    intro u hu
    obtain ⟨m₁, hm₁, em₁⟩ := charge_from_ultra h𝒜 u
    obtain ⟨m₂, hm₂, em₂⟩ := charge_from_ultra h𝒜 (pure x)
    have hr₁ : RepresentsOpen (stoneCechUnit x) m₁ := fun U hU hxU =>
      (em₁ _ (mem_univ _)).mpr (hu ((hU.preimage continuous_stoneCechUnit).mem_nhds hxU))
    have hr₂ : RepresentsOpen (stoneCechUnit x) m₂ := fun U hU hxU =>
      (em₂ _ (mem_univ _)).mpr hxU
    have heq : m₁ = m₂ := (h (stoneCechUnit x)).unique ⟨hm₁, hr₁⟩ ⟨hm₂, hr₂⟩
    have h2 : m₂ {x} = 1 := (em₂ {x} (mem_univ _)).mpr (by simp)
    rw [← heq] at h2
    exact (em₁ {x} (mem_univ _)).mp h2
  · intro hdisc p
    have : DiscreteTopology X := hdisc
    obtain ⟨m, hm, hr⟩ := exists_representsOpen h𝒜 (fun _ _ => mem_univ _) p
    refine ⟨m, ⟨hm, hr⟩, ?_⟩
    rintro m₂ ⟨hm₂, hr₂⟩
    funext s
    exact (unique_of_clopen h𝒜 hm hm₂ hr hr₂ (mem_univ s) (isOpen_discrete s) (isClosed_discrete s)).symm

private lemma part2 (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] :
    (∀ m, IsTwoValuedCharge {s | MeasurableSet s} m → ∃! p : StoneCech X, RepresentsOpen p m) ∧
    (∀ p : StoneCech X, ∃ m, IsTwoValuedCharge {s | MeasurableSet s} m ∧ RepresentsOpen p m) ∧
    ((∀ p : StoneCech X, ∃! m, IsTwoValuedCharge {s | MeasurableSet s} m ∧ RepresentsOpen p m) ↔
      (∀ U : Set X, IsOpen U → IsClosed U)) ∧
    (∀ [T0Space X], (∀ U : Set X, IsOpen U → IsClosed U) ↔ DiscreteTopology X) := by
  have h𝒜 := isSetAlg_measurable X
  have hopen : ∀ U : Set X, IsOpen U → U ∈ {s : Set X | MeasurableSet s} :=
    fun _ hU => hU.measurableSet
  refine ⟨fun m hm => existsUnique_representsOpen h𝒜 hopen hm,
    fun p => exists_representsOpen h𝒜 hopen p, ?_, ?_⟩
  · constructor
    · intro h U hU
      rw [← closure_subset_iff_isClosed]
      intro x hx
      by_contra hxU
      have hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
      let u : Ultrafilter X := Ultrafilter.of (𝓝[U] x)
      obtain ⟨m₁, hm₁, em₁⟩ := charge_from_ultra h𝒜 u
      obtain ⟨m₂, hm₂, em₂⟩ := charge_from_ultra h𝒜 (pure x)
      have hr₁ : RepresentsOpen (stoneCechUnit x) m₁ := fun V hV hxV =>
        (em₁ _ (hV.preimage continuous_stoneCechUnit).measurableSet).mpr
          (Ultrafilter.of_le _ (mem_nhdsWithin_of_mem_nhds
            ((hV.preimage continuous_stoneCechUnit).mem_nhds hxV)))
      have hr₂ : RepresentsOpen (stoneCechUnit x) m₂ := fun V hV hxV =>
        (em₂ _ (hV.preimage continuous_stoneCechUnit).measurableSet).mpr hxV
      have heq : m₁ = m₂ := (h (stoneCechUnit x)).unique ⟨hm₁, hr₁⟩ ⟨hm₂, hr₂⟩
      have h1 : m₁ U = 1 := (em₁ U hU.measurableSet).mpr
        (Ultrafilter.of_le _ self_mem_nhdsWithin)
      rw [heq] at h1
      exact hxU ((em₂ U hU.measurableSet).mp h1)
    · intro hclopen p
      have hmeas_clopen : ∀ s : Set X, MeasurableSet s → IsOpen s ∧ IsClosed s := by
        have hle : ‹MeasurableSpace X› ≤
            ({ MeasurableSet' := fun s => IsOpen s ∧ IsClosed s
               measurableSet_empty := ⟨isOpen_empty, isClosed_empty⟩
               measurableSet_compl := fun _ ⟨ho, hc⟩ => ⟨hc.isOpen_compl, ho.isClosed_compl⟩
               measurableSet_iUnion := fun f hf =>
                 have ho : IsOpen (⋃ i, f i) := isOpen_iUnion (fun i => (hf i).1)
                 ⟨ho, hclopen _ ho⟩ } : MeasurableSpace X) := by
          rw [BorelSpace.measurable_eq (α := X)]
          exact MeasurableSpace.generateFrom_le (fun U hU => ⟨hU, hclopen U hU⟩)
        exact fun s hs => hle s hs
      obtain ⟨m, hm, hr⟩ := exists_representsOpen h𝒜 hopen p
      refine ⟨m, ⟨hm, hr⟩, ?_⟩
      rintro m₂ ⟨hm₂, hr₂⟩
      funext s
      by_cases hs : MeasurableSet s
      · obtain ⟨hso, hsc⟩ := hmeas_clopen s hs
        exact (unique_of_clopen h𝒜 hm hm₂ hr hr₂ hs hso hsc).symm
      · rw [hm₂.1 s hs, hm.1 s hs]
  · intro _
    constructor
    · intro hclopen
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      let F : Set X := closure ({x} : Set X)
      have hFopen : IsOpen F := by
        have hc : IsClosed Fᶜ := hclopen Fᶜ isClosed_closure.isOpen_compl
        simpa using hc.isOpen_compl
      have hFeq : F = {x} := by
        ext y
        constructor
        · intro hy
          have hinsep : Inseparable x y := by
            rw [inseparable_iff_forall_isOpen]
            intro V hV
            constructor
            · intro hxV
              exact closure_minimal (singleton_subset_iff.mpr hxV) (hclopen V hV) hy
            · intro hyV
              obtain ⟨z, hzV, hzx⟩ := mem_closure_iff.mp hy V hV hyV
              rw [mem_singleton_iff.mp hzx] at hzV
              exact hzV
          exact (t0Space_iff_inseparable X |>.mp inferInstance x y hinsep).symm
        · intro hy
          rw [mem_singleton_iff.mp hy]
          exact subset_closure (mem_singleton x)
      rwa [← hFeq]
    · intro hdisc U _
      have : DiscreteTopology X := hdisc
      exact isClosed_discrete U

end Part1AndPart2

section ZeroSetHelpers

variable {X : Type*} [TopologicalSpace X]

private lemma isZeroSet_empty : IsZeroSet (∅ : Set X) :=
  ⟨fun _ => (1 : ℝ), continuous_const, by ext x; simp⟩

private lemma isZeroSet_univ : IsZeroSet (Set.univ : Set X) :=
  ⟨fun _ => (0 : ℝ), continuous_const, by ext x; simp⟩

private lemma isZeroSet_inter {s t : Set X} (hs : IsZeroSet s) (ht : IsZeroSet t) :
    IsZeroSet (s ∩ t) := by
  rcases hs with ⟨f, hf, rfl⟩
  rcases ht with ⟨g, hg, rfl⟩
  refine ⟨fun x => |f x| + |g x|, hf.abs.add hg.abs, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    simp [h1, h2]
  · intro h
    have h1 : 0 ≤ |f x| := abs_nonneg _
    have h2 : 0 ≤ |g x| := abs_nonneg _
    exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith)⟩

private lemma isZeroSet_union {s t : Set X} (hs : IsZeroSet s) (ht : IsZeroSet t) :
    IsZeroSet (s ∪ t) := by
  rcases hs with ⟨f, hf, rfl⟩
  rcases ht with ⟨g, hg, rfl⟩
  refine ⟨fun x => f x * g x, hf.mul hg, ?_⟩
  ext x
  simp [mul_eq_zero]

private lemma isZeroSet_le {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    IsZeroSet {x : X | f x ≤ c} := by
  refine ⟨fun x => max (f x - c) 0, (hf.sub continuous_const).max continuous_const, ?_⟩
  ext x
  simp

private lemma isZeroSet_ge {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    IsZeroSet {x : X | c ≤ f x} := by
  refine ⟨fun x => max (c - f x) 0, (continuous_const.sub hf).max continuous_const, ?_⟩
  ext x
  simp

private lemma isZeroSet_preimage {Y : Type*} [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {s : Set Y} (hs : IsZeroSet s) :
    IsZeroSet (g ⁻¹' s) := by
  rcases hs with ⟨f, hf, rfl⟩
  exact ⟨f ∘ g, hf.comp hg, rfl⟩

private lemma isCozeroSet_preimage {Y : Type*} [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {s : Set Y} (hs : IsCozeroSet s) :
    IsCozeroSet (g ⁻¹' s) := by
  simpa [IsCozeroSet, preimage_compl] using isZeroSet_preimage hg hs

private lemma isZeroSet_isClosed {s : Set X} (hs : IsZeroSet s) : IsClosed s := by
  rcases hs with ⟨f, hf, rfl⟩
  exact isClosed_singleton.preimage hf

private lemma isCozeroSet_isOpen {s : Set X} (hs : IsCozeroSet s) : IsOpen s := by
  simpa using (isZeroSet_isClosed hs).isOpen_compl

private lemma isZeroSet_unit_fun {s : Set X} (hs : IsZeroSet s) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ s = f ⁻¹' {0} := by
  rcases hs with ⟨g, hg, rfl⟩
  refine ⟨fun x => min 1 |g x|, continuous_const.min hg.abs,
    fun x => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩, ?_⟩
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    by_cases h1 : (1 : ℝ) ≤ |g x|
    · rw [min_eq_left h1] at h
      linarith
    · rw [min_eq_right (le_of_not_ge h1)] at h
      exact abs_eq_zero.mp h

private lemma isZeroSet_iInter {z : ℕ → Set X} (hz : ∀ n, IsZeroSet (z n)) :
    IsZeroSet (⋂ n, z n) := by
  choose f hfc hf01 hzeq using fun n => isZeroSet_unit_fun (hz n)
  let term : ℕ → X → ℝ := fun n x => ((1 / 2 : ℝ) ^ n) * f n x
  have hcont : Continuous (fun x => ∑' n, term n x) := by
    refine continuous_tsum (fun n => continuous_const.mul (hfc n)) summable_geometric_two ?_
    intro n x
    have hnn : 0 ≤ term n x := mul_nonneg (by positivity) (hf01 n x).1
    rw [Real.norm_of_nonneg hnn]
    calc ((1 / 2 : ℝ) ^ n) * f n x ≤ ((1 / 2 : ℝ) ^ n) * 1 :=
          mul_le_mul_of_nonneg_left (hf01 n x).2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  refine ⟨fun x => ∑' n, term n x, hcont, ?_⟩
  ext x
  simp only [mem_iInter, mem_preimage, mem_singleton_iff]
  have hsum : Summable (fun n => term n x) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hf01 n x).1)
      (fun n => ?_) summable_geometric_two
    calc ((1 / 2 : ℝ) ^ n) * f n x ≤ ((1 / 2 : ℝ) ^ n) * 1 :=
          mul_le_mul_of_nonneg_left (hf01 n x).2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  constructor
  · intro hx
    have h0 : ∀ n, term n x = 0 := by
      intro n
      have hfx : f n x = 0 := by
        have hxn := hx n
        rw [hzeq n] at hxn
        exact hxn
      simp [term, hfx]
    simp [h0]
  · intro h0 n
    have hle : term n x ≤ ∑' k, term k x :=
      hsum.le_tsum n (fun k _ => mul_nonneg (by positivity) (hf01 k x).1)
    have hge : 0 ≤ term n x := mul_nonneg (by positivity) (hf01 n x).1
    have htn : term n x = 0 := by linarith
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hfx : f n x = 0 := (mul_eq_zero.mp htn).resolve_left hpos.ne'
    rw [hzeq n]
    exact hfx

private lemma isSetAlg_zeroSetAlg (X : Type*) [TopologicalSpace X] :
    IsSetAlg {s : Set X | ZeroSetAlg s} where
  empty_mem := ZeroSetAlg.of_zero isZeroSet_empty
  compl_mem hs := ZeroSetAlg.compl hs
  union_mem hs ht := ZeroSetAlg.union hs ht

private lemma disjoint_closure_stoneCech_of_disjoint_isZeroSet
    {z₁ z₂ : Set X} (hz₁ : IsZeroSet z₁) (hz₂ : IsZeroSet z₂) (hd : Disjoint z₁ z₂) :
    Disjoint (closure (stoneCechUnit '' z₁)) (closure (stoneCechUnit '' z₂)) := by
  rcases hz₁ with ⟨f₁, hf₁, rfl⟩
  rcases hz₂ with ⟨f₂, hf₂, rfl⟩
  have hpos : ∀ x : X, 0 < |f₁ x| + |f₂ x| := by
    intro x
    have h1 : 0 ≤ |f₁ x| := abs_nonneg _
    have h2 : 0 ≤ |f₂ x| := abs_nonneg _
    by_contra hle
    have h0 : |f₁ x| + |f₂ x| = 0 := by linarith
    have hx₁ : x ∈ f₁ ⁻¹' {0} := abs_eq_zero.mp (by linarith)
    have hx₂ : x ∈ f₂ ⁻¹' {0} := abs_eq_zero.mp (by linarith)
    exact disjoint_left.mp hd hx₁ hx₂
  let g : X → Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨|f₁ x| / (|f₁ x| + |f₂ x|),
      div_nonneg (abs_nonneg _) (le_of_lt (hpos x)),
      (div_le_one (hpos x)).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩
  have cg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    exact hf₁.abs.div (hf₁.abs.add hf₂.abs) (fun x => (hpos x).ne')
  let G : StoneCech X → Set.Icc (0 : ℝ) 1 := stoneCechExtend cg
  have hG : Continuous (fun q => (G q : ℝ)) :=
    continuous_subtype_val.comp (continuous_stoneCechExtend cg)
  have hG0 : ∀ q ∈ closure (stoneCechUnit '' (f₁ ⁻¹' {0})), (G q : ℝ) = 0 := by
    have hsub : stoneCechUnit '' (f₁ ⁻¹' {0}) ⊆ (fun q => (G q : ℝ)) ⁻¹' {0} := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, G, stoneCechExtend_stoneCechUnit, g]
      have hx0 : f₁ x = 0 := hx
      simp [hx0]
    exact closure_minimal hsub (isClosed_singleton.preimage hG)
  have hG1 : ∀ q ∈ closure (stoneCechUnit '' (f₂ ⁻¹' {0})), (G q : ℝ) = 1 := by
    have hsub : stoneCechUnit '' (f₂ ⁻¹' {0}) ⊆ (fun q => (G q : ℝ)) ⁻¹' {1} := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, G, stoneCechExtend_stoneCechUnit, g]
      have hx0 : f₂ x = 0 := hx
      have h1ne : |f₁ x| ≠ 0 := by
        have hp := hpos x
        rw [hx0, abs_zero, add_zero] at hp
        exact hp.ne'
      simp [hx0, div_self h1ne]
    exact closure_minimal hsub (isClosed_singleton.preimage hG)
  rw [disjoint_left]
  intro q hq1 hq2
  have e0 := hG0 q hq1
  have e1 := hG1 q hq2
  linarith

private lemma exists_isZeroSet_subset_compl_of_notMem_closure
    {p : StoneCech X} {s : Set X} (hp : p ∉ closure (stoneCechUnit '' s)) :
    ∃ w : Set X, IsZeroSet w ∧ w ⊆ sᶜ ∧ p ∈ closure (stoneCechUnit '' w) := by
  have hd : Disjoint ({p} : Set (StoneCech X)) (closure (stoneCechUnit '' s)) :=
    disjoint_singleton_left.mpr hp
  obtain ⟨H, hH0, hH1, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_closure hd
  let w : Set X := {x : X | H (stoneCechUnit x) ≤ (1 / 2 : ℝ)}
  refine ⟨w, isZeroSet_le (H.continuous.comp continuous_stoneCechUnit) (1 / 2), ?_, ?_⟩
  · intro x hxw hxs
    have h1 : H (stoneCechUnit x) = 1 := hH1 (subset_closure ⟨x, hxs, rfl⟩)
    change H (stoneCechUnit x) ≤ (1 / 2 : ℝ) at hxw
    linarith
  · rw [mem_closure_iff]
    intro V hV hpV
    let U : Set (StoneCech X) := V ∩ H ⁻¹' Iio (1 / 2 : ℝ)
    have hUo : IsOpen U := hV.inter (isOpen_Iio.preimage H.continuous)
    have hpU : p ∈ U := ⟨hpV, by change H p < 1 / 2; rw [hH0 (mem_singleton p)]; norm_num⟩
    obtain ⟨q, ⟨hqV, hqH⟩, x, rfl⟩ :=
      mem_closure_iff.mp (denseRange_stoneCechUnit p) U hUo hpU
    refine ⟨stoneCechUnit x, hqV, x, ?_, rfl⟩
    change H (stoneCechUnit x) ≤ 1 / 2
    exact le_of_lt (show H (stoneCechUnit x) < 1 / 2 from hqH)

private lemma mem_closure_stoneCech_inter {p : StoneCech X} {z₁ z₂ : Set X}
    (hz₁ : IsZeroSet z₁) (hz₂ : IsZeroSet z₂)
    (hp₁ : p ∈ closure (stoneCechUnit '' z₁))
    (hp₂ : p ∈ closure (stoneCechUnit '' z₂)) :
    p ∈ closure (stoneCechUnit '' (z₁ ∩ z₂)) := by
  by_contra hnot
  have hd : Disjoint ({p} : Set (StoneCech X)) (closure (stoneCechUnit '' (z₁ ∩ z₂))) :=
    disjoint_singleton_left.mpr hnot
  obtain ⟨H, hH0, hH1, _⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_closure hd
  let w : Set X := {x : X | H (stoneCechUnit x) ≤ (1 / 2 : ℝ)}
  have hw : IsZeroSet w := isZeroSet_le (H.continuous.comp continuous_stoneCechUnit) (1 / 2)
  have hdisj : Disjoint (z₁ ∩ w) (z₂ ∩ w) := by
    rw [disjoint_left]
    rintro x ⟨hx1, hxw⟩ ⟨hx2, _⟩
    have h1 : H (stoneCechUnit x) = 1 := hH1 (subset_closure ⟨x, ⟨hx1, hx2⟩, rfl⟩)
    change H (stoneCechUnit x) ≤ (1 / 2 : ℝ) at hxw
    linarith
  have hcl : ∀ z : Set X, p ∈ closure (stoneCechUnit '' z) →
      p ∈ closure (stoneCechUnit '' (z ∩ w)) := by
    intro z hpz
    rw [mem_closure_iff]
    intro V hV hpV
    let U : Set (StoneCech X) := V ∩ H ⁻¹' Iio (1 / 2 : ℝ)
    have hUo : IsOpen U := hV.inter (isOpen_Iio.preimage H.continuous)
    have hpU : p ∈ U := ⟨hpV, by change H p < 1 / 2; rw [hH0 (mem_singleton p)]; norm_num⟩
    obtain ⟨q, ⟨hqV, hqH⟩, x, hxz, rfl⟩ := mem_closure_iff.mp hpz U hUo hpU
    refine ⟨stoneCechUnit x, hqV, x, ⟨hxz, ?_⟩, rfl⟩
    change H (stoneCechUnit x) ≤ 1 / 2
    exact le_of_lt (show H (stoneCechUnit x) < 1 / 2 from hqH)
  exact disjoint_left.mp
    (disjoint_closure_stoneCech_of_disjoint_isZeroSet
      (isZeroSet_inter hz₁ hw) (isZeroSet_inter hz₂ hw) hdisj)
    (hcl z₁ hp₁) (hcl z₂ hp₂)

private lemma mem_closure_stoneCech_biInter {p : StoneCech X} {z : ℕ → Set X}
    (hz : ∀ n, IsZeroSet (z n))
    (hp : ∀ n, p ∈ closure (stoneCechUnit '' z n)) (N : ℕ) :
    IsZeroSet (⋂ i ∈ Finset.range N, z i) ∧
      p ∈ closure (stoneCechUnit '' ⋂ i ∈ Finset.range N, z i) := by
  induction N with
  | zero =>
    have heq : (⋂ i ∈ Finset.range 0, z i) = Set.univ := by simp
    rw [heq, image_univ]
    exact ⟨isZeroSet_univ, denseRange_stoneCechUnit p⟩
  | succ N ih =>
    have heq : (⋂ i ∈ Finset.range (N + 1), z i) = (⋂ i ∈ Finset.range N, z i) ∩ z N := by
      ext x
      simp [Finset.mem_range, le_iff_lt_or_eq, or_imp, forall_and]
    rw [heq]
    exact ⟨isZeroSet_inter ih.1 (hz N),
      mem_closure_stoneCech_inter ih.1 (hz N) ih.2 (hp N)⟩

end ZeroSetHelpers

section Part3

variable {X : Type*} [TopologicalSpace X]

private lemma zeroSetRegular_mem_closure {p : StoneCech X} {m : Set X → ℕ}
    (hm : IsZeroSetRegularCharge m) (hrep : RepresentsCozero p m)
    {z : Set X} (hz : IsZeroSet z) :
    m z = 1 ↔ p ∈ closure (stoneCechUnit '' z) := by
  have h𝒜 := isSetAlg_zeroSetAlg X
  constructor
  · intro hmz
    by_contra hp
    have hd : Disjoint ({p} : Set (StoneCech X)) (closure (stoneCechUnit '' z)) :=
      disjoint_singleton_left.mpr hp
    obtain ⟨H, hH0, hH1, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_closure hd
    let U : Set (StoneCech X) := {q | H q ≠ 1}
    have hU : IsCozeroSet U := by
      refine ⟨fun q => H q - 1, H.continuous.sub continuous_const, ?_⟩
      ext q
      simp [U, sub_eq_zero]
    have hpU : p ∈ U := by
      change H p ≠ 1
      rw [hH0 (mem_singleton p)]
      norm_num
    have h1 : m (stoneCechUnit ⁻¹' U) = 1 := hrep U hU hpU
    have hpre : stoneCechUnit ⁻¹' U ∈ {s : Set X | ZeroSetAlg s} := by
      have hc : IsZeroSet (stoneCechUnit ⁻¹' U)ᶜ := isCozeroSet_preimage continuous_stoneCechUnit hU
      simpa using h𝒜.compl_mem (ZeroSetAlg.of_zero hc)
    have hdisj : Disjoint z (stoneCechUnit ⁻¹' U) := by
      rw [disjoint_left]
      intro x hxz hxU
      exact hxU (hH1 (subset_closure ⟨x, hxz, rfl⟩))
    have hadd := hm.1.2.2.2.2 z (stoneCechUnit ⁻¹' U) (ZeroSetAlg.of_zero hz) hpre hdisj
    rw [hmz, h1] at hadd
    rcases hm.1.2.1 (z ∪ stoneCechUnit ⁻¹' U) with h | h <;> omega
  · intro hp
    rcases hm.1.2.1 z with h0 | h1
    · exfalso
      have hzc : m zᶜ = 1 := (charge_compl_eq_one h𝒜 hm.1 (ZeroSetAlg.of_zero hz)).mpr h0
      obtain ⟨w, hw, hwsub, hmw⟩ := hm.2 zᶜ (ZeroSetAlg.compl (ZeroSetAlg.of_zero hz)) hzc
      have hpw : p ∈ closure (stoneCechUnit '' w) := by
        by_contra hpw'
        have hd : Disjoint ({p} : Set (StoneCech X)) (closure (stoneCechUnit '' w)) :=
          disjoint_singleton_left.mpr hpw'
        obtain ⟨H, hH0, hH1, _⟩ :=
          exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_closure hd
        let U : Set (StoneCech X) := {q | H q ≠ 1}
        have hU : IsCozeroSet U := by
          refine ⟨fun q => H q - 1, H.continuous.sub continuous_const, ?_⟩
          ext q
          simp [U, sub_eq_zero]
        have hpU : p ∈ U := by
          change H p ≠ 1
          rw [hH0 (mem_singleton p)]
          norm_num
        have h1' : m (stoneCechUnit ⁻¹' U) = 1 := hrep U hU hpU
        have hpre : stoneCechUnit ⁻¹' U ∈ {s : Set X | ZeroSetAlg s} := by
          have hc : IsZeroSet (stoneCechUnit ⁻¹' U)ᶜ :=
            isCozeroSet_preimage continuous_stoneCechUnit hU
          simpa using h𝒜.compl_mem (ZeroSetAlg.of_zero hc)
        have hdisj : Disjoint w (stoneCechUnit ⁻¹' U) := by
          rw [disjoint_left]
          intro x hxw hxU
          exact hxU (hH1 (subset_closure ⟨x, hxw, rfl⟩))
        have hadd := hm.1.2.2.2.2 w (stoneCechUnit ⁻¹' U) (ZeroSetAlg.of_zero hw) hpre hdisj
        rw [hmw, h1'] at hadd
        rcases hm.1.2.1 (w ∪ stoneCechUnit ⁻¹' U) with h | h <;> omega
      have hdisj : Disjoint z w := disjoint_compl_right.mono_right hwsub
      exact disjoint_left.mp
        (disjoint_closure_stoneCech_of_disjoint_isZeroSet hz hw hdisj) hp hpw
    · exact h1

private lemma part3_existsUnique_point {m : Set X → ℕ} (hm : IsZeroSetRegularCharge m) :
    ∃! p : StoneCech X, RepresentsCozero p m := by
  have h𝒜 := isSetAlg_zeroSetAlg X
  let 𝒞 : Set (Set (StoneCech X)) :=
    {K | ∃ z : Set X, IsZeroSet z ∧ m z = 1 ∧ K = closure (stoneCechUnit '' z)}
  have hcl : ∀ K ∈ 𝒞, IsClosed K := by
    rintro K ⟨z, _, _, rfl⟩
    exact isClosed_closure
  have hfip : ∀ T ⊆ 𝒞, T.Finite → (⋂₀ T).Nonempty := by
    intro T hT hTfin
    have hex : ∀ K : T, ∃ z : Set X, IsZeroSet z ∧ m z = 1 ∧ (K : Set (StoneCech X)) =
        closure (stoneCechUnit '' z) := fun K => hT K.2
    choose z hz hmz hKeq using hex
    let S : Set (Set X) := range z
    have : Finite T := hTfin.to_subtype
    have hSfin : S.Finite := finite_range z
    have hS𝒜 : ∀ s ∈ S, s ∈ {s : Set X | ZeroSetAlg s} := by
      rintro _ ⟨K, rfl⟩
      exact ZeroSetAlg.of_zero (hz K)
    have hSm : ∀ s ∈ S, m s = 1 := by
      rintro _ ⟨K, rfl⟩
      exact hmz K
    have ⟨_, h1⟩ := charge_sInter_fin h𝒜 hm.1 hSfin hS𝒜 hSm
    obtain ⟨x, hx⟩ := charge_nonempty hm.1 h1
    refine ⟨stoneCechUnit x, ?_⟩
    intro K hKT
    have hK : K = closure (stoneCechUnit '' z ⟨K, hKT⟩) := hKeq ⟨K, hKT⟩
    rw [hK]
    exact subset_closure ⟨x, hx (z ⟨K, hKT⟩) ⟨⟨K, hKT⟩, rfl⟩, rfl⟩
  obtain ⟨p, hp⟩ := CompactSpace.nonempty_sInter hcl hfip
  refine ⟨p, ?_, ?_⟩
  · intro U hU hpU
    have hz : IsZeroSet (stoneCechUnit ⁻¹' Uᶜ) :=
      isZeroSet_preimage continuous_stoneCechUnit hU
    have hpre : stoneCechUnit ⁻¹' U ∈ {s : Set X | ZeroSetAlg s} := by
      have hc : (stoneCechUnit ⁻¹' U)ᶜ = stoneCechUnit ⁻¹' Uᶜ := rfl
      rw [← compl_compl (stoneCechUnit ⁻¹' U), hc]
      exact ZeroSetAlg.compl (ZeroSetAlg.of_zero hz)
    rcases hm.1.2.1 (stoneCechUnit ⁻¹' U) with h0 | h1
    · exfalso
      have hzc : m (stoneCechUnit ⁻¹' Uᶜ) = 1 := by
        simpa [preimage_compl] using (charge_compl_eq_one h𝒜 hm.1 hpre).mpr h0
      have hpcl : p ∈ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' Uᶜ)) :=
        hp _ ⟨_, hz, hzc, rfl⟩
      have hsub : stoneCechUnit '' (stoneCechUnit ⁻¹' Uᶜ) ⊆ Uᶜ := image_preimage_subset _ _
      exact closure_minimal hsub (isCozeroSet_isOpen hU).isClosed_compl hpcl hpU
    · exact h1
  · intro q hq
    by_contra hne
    have hd : Disjoint ({q} : Set (StoneCech X)) ({p} : Set (StoneCech X)) :=
      disjoint_singleton.mpr hne
    obtain ⟨H, hH0, hH1, _⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hd
    let U₁ : Set (StoneCech X) := {r | H r < (1 / 2 : ℝ)}
    let U₂ : Set (StoneCech X) := {r | (1 / 2 : ℝ) < H r}
    have hU₁ : IsCozeroSet U₁ := by
      have hc : U₁ᶜ = {r | (1 / 2 : ℝ) ≤ H r} := by ext r; simp [U₁]
      rw [IsCozeroSet, hc]
      exact isZeroSet_ge H.continuous (1 / 2)
    have hU₂ : IsCozeroSet U₂ := by
      have hc : U₂ᶜ = {r | H r ≤ (1 / 2 : ℝ)} := by ext r; simp [U₂]
      rw [IsCozeroSet, hc]
      exact isZeroSet_le H.continuous (1 / 2)
    have hqU₁ : q ∈ U₁ := by change H q < 1 / 2; rw [hH0 (mem_singleton q)]; norm_num
    have hpU₂ : p ∈ U₂ := by change 1 / 2 < H p; rw [hH1 (mem_singleton p)]; norm_num
    have h1 : m (stoneCechUnit ⁻¹' U₁) = 1 := hq U₁ hU₁ hqU₁
    have h2 : m (stoneCechUnit ⁻¹' U₂) = 1 := by
      have hz : IsZeroSet (stoneCechUnit ⁻¹' U₂ᶜ) :=
        isZeroSet_preimage continuous_stoneCechUnit hU₂
      have hpre : stoneCechUnit ⁻¹' U₂ ∈ {s : Set X | ZeroSetAlg s} := by
        simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero hz)
      rcases hm.1.2.1 (stoneCechUnit ⁻¹' U₂) with h0 | h1'
      · exfalso
        have hzc : m (stoneCechUnit ⁻¹' U₂ᶜ) = 1 := by
          simpa [preimage_compl] using (charge_compl_eq_one h𝒜 hm.1 hpre).mpr h0
        have hpcl : p ∈ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' U₂ᶜ)) :=
          hp _ ⟨_, hz, hzc, rfl⟩
        exact closure_minimal (image_preimage_subset _ _)
          (isCozeroSet_isOpen hU₂).isClosed_compl hpcl hpU₂
      · exact h1'
    have hdisj : Disjoint (stoneCechUnit ⁻¹' U₁) (stoneCechUnit ⁻¹' U₂) := by
      rw [disjoint_left]
      intro x hx1 hx2
      change H (stoneCechUnit x) < 1 / 2 at hx1
      change 1 / 2 < H (stoneCechUnit x) at hx2
      linarith
    have hpre1 : stoneCechUnit ⁻¹' U₁ ∈ {s : Set X | ZeroSetAlg s} := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
        (isZeroSet_preimage continuous_stoneCechUnit hU₁))
    have hpre2 : stoneCechUnit ⁻¹' U₂ ∈ {s : Set X | ZeroSetAlg s} := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
        (isZeroSet_preimage continuous_stoneCechUnit hU₂))
    have hadd := hm.1.2.2.2.2 _ _ hpre1 hpre2 hdisj
    rw [h1, h2] at hadd
    rcases hm.1.2.1 (stoneCechUnit ⁻¹' U₁ ∪ stoneCechUnit ⁻¹' U₂) with h | h <;> omega

private lemma part3_existsUnique_charge (p : StoneCech X) :
    ∃! m, IsZeroSetRegularCharge m ∧ RepresentsCozero p m := by
  classical
  let P : Set X → Prop := fun s =>
    ∃ z : Set X, IsZeroSet z ∧ z ⊆ s ∧ p ∈ closure (stoneCechUnit '' z)
  have hP_not_both : ∀ s, ¬ (P s ∧ P sᶜ) := by
    rintro s ⟨⟨z₁, hz₁, hsub₁, hp₁⟩, ⟨z₂, hz₂, hsub₂, hp₂⟩⟩
    have hdisj : Disjoint z₁ z₂ := disjoint_compl_right.mono hsub₁ hsub₂
    exact disjoint_left.mp
      (disjoint_closure_stoneCech_of_disjoint_isZeroSet hz₁ hz₂ hdisj) hp₁ hp₂
  have hP_inter : ∀ {s t}, P s → P t → P (s ∩ t) := by
    rintro s t ⟨z₁, hz₁, hsub₁, hp₁⟩ ⟨z₂, hz₂, hsub₂, hp₂⟩
    exact ⟨z₁ ∩ z₂, isZeroSet_inter hz₁ hz₂, inter_subset_inter hsub₁ hsub₂,
      mem_closure_stoneCech_inter hz₁ hz₂ hp₁ hp₂⟩
  have hP_mono : ∀ {s t}, s ⊆ t → P s → P t := by
    rintro s t hst ⟨z, hz, hsub, hp⟩
    exact ⟨z, hz, hsub.trans hst, hp⟩
  have hP_decide : ∀ s, ZeroSetAlg s → P s ∨ P sᶜ := by
    intro s hs
    induction hs with
    | @of_zero z hz =>
      by_cases hp : p ∈ closure (stoneCechUnit '' z)
      · exact Or.inl ⟨z, hz, Subset.rfl, hp⟩
      · exact Or.inr (exists_isZeroSet_subset_compl_of_notMem_closure hp)
    | compl _ ih =>
      rcases ih with h | h
      · exact Or.inr (by simpa using h)
      · exact Or.inl h
    | union _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1
      · exact Or.inl (hP_mono subset_union_left h1)
      · rcases ih2 with h2 | h2
        · exact Or.inl (hP_mono subset_union_right h2)
        · exact Or.inr (by rw [compl_union]; exact hP_inter h1 h2)
  let m : Set X → ℕ := fun s => if ZeroSetAlg s ∧ P s then 1 else 0
  have hm_charge : IsTwoValuedCharge {s | ZeroSetAlg s} m := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      have hs' : ¬ ZeroSetAlg s := hs
      simp [m, hs']
    · intro s
      by_cases h : ZeroSetAlg s ∧ P s <;> simp [m, h]
    · have hne : ¬ P ∅ := by
        rintro ⟨z, _, hzsub, hp⟩
        rw [subset_empty_iff.mp hzsub] at hp
        simp at hp
      simp [m, hne]
    · have huniv : P Set.univ := ⟨Set.univ, isZeroSet_univ, Subset.rfl,
        by rw [image_univ]; exact denseRange_stoneCechUnit p⟩
      simp [m, ZeroSetAlg.of_zero isZeroSet_univ, huniv]
    · intro s t hs ht hd
      change ZeroSetAlg s at hs
      change ZeroSetAlg t at ht
      have hnb : ¬ (P s ∧ P t) := fun ⟨hps, hpt⟩ =>
        hP_not_both s ⟨hps, hP_mono (disjoint_right.mp hd) hpt⟩
      by_cases hps : P s
      · have hpt : ¬ P t := fun h => hnb ⟨hps, h⟩
        have hpu : P (s ∪ t) := hP_mono subset_union_left hps
        simp [m, hs, ht, ZeroSetAlg.union hs ht, hps, hpt, hpu]
      · by_cases hpt : P t
        · have hpu : P (s ∪ t) := hP_mono subset_union_right hpt
          simp [m, hs, ht, ZeroSetAlg.union hs ht, hps, hpt, hpu]
        · have hpsc : P sᶜ := (hP_decide s hs).resolve_left hps
          have hptc : P tᶜ := (hP_decide t ht).resolve_left hpt
          have hpuc : P (s ∪ t)ᶜ := by rw [compl_union]; exact hP_inter hpsc hptc
          have hpu : ¬ P (s ∪ t) := fun h => hP_not_both (s ∪ t) ⟨h, hpuc⟩
          simp [m, hs, ht, ZeroSetAlg.union hs ht, hps, hpt, hpu]
  have hm_reg : IsZeroSetRegularCharge m := by
    refine ⟨hm_charge, ?_⟩
    intro s hs hms
    have hPs : P s := by
      by_contra h
      simp [m, hs, h] at hms
    rcases hPs with ⟨z, hz, hsub, hpz⟩
    refine ⟨z, hz, hsub, ?_⟩
    have hPz : P z := ⟨z, hz, Subset.rfl, hpz⟩
    simp [m, ZeroSetAlg.of_zero hz, hPz]
  have hm_rep : RepresentsCozero p m := by
    intro U hU hpU
    have hz : IsZeroSet (stoneCechUnit ⁻¹' Uᶜ) :=
      isZeroSet_preimage continuous_stoneCechUnit hU
    have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero hz)
    have hnot : p ∉ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' Uᶜ)) := by
      intro hpcl
      exact closure_minimal (image_preimage_subset _ _)
        (isCozeroSet_isOpen hU).isClosed_compl hpcl hpU
    obtain ⟨w, hw, hwsub, hpw⟩ := exists_isZeroSet_subset_compl_of_notMem_closure hnot
    have hwsub' : w ⊆ stoneCechUnit ⁻¹' U := by simpa [preimage_compl] using hwsub
    have hPpre : P (stoneCechUnit ⁻¹' U) := ⟨w, hw, hwsub', hpw⟩
    simp [m, hpre, hPpre]
  refine ⟨m, ⟨hm_reg, hm_rep⟩, ?_⟩
  rintro m₂ ⟨hm₂_reg, hm₂_rep⟩
  funext s
  by_cases hs : ZeroSetAlg s
  · have heq1 : m₂ s = 1 ↔ m s = 1 := by
      constructor
      · intro h1
        obtain ⟨z, hz, hsub, hmz⟩ := hm₂_reg.2 s hs h1
        have hpz : p ∈ closure (stoneCechUnit '' z) :=
          (zeroSetRegular_mem_closure hm₂_reg hm₂_rep hz).mp hmz
        have hPs : P s := ⟨z, hz, hsub, hpz⟩
        simp [m, hs, hPs]
      · intro h1
        obtain ⟨z, hz, hsub, hmz⟩ := hm_reg.2 s hs h1
        have hpz : p ∈ closure (stoneCechUnit '' z) :=
          (zeroSetRegular_mem_closure hm_reg hm_rep hz).mp hmz
        have hmz2 : m₂ z = 1 :=
          (zeroSetRegular_mem_closure hm₂_reg hm₂_rep hz).mpr hpz
        have hle := charge_mono (isSetAlg_zeroSetAlg X) hm₂_reg.1
          (ZeroSetAlg.of_zero hz) hs hsub
        rcases hm₂_reg.1.2.1 s with h0 | h1' <;> omega
    rcases hm₂_reg.1.2.1 s with h0 | h1 <;> rcases hm_reg.1.2.1 s with k0 | k1
    · rw [h0, k0]
    · exfalso; have := heq1.mpr k1; omega
    · exfalso; have := heq1.mp h1; omega
    · rw [h1, k1]
  · rw [hm₂_reg.1.1 s hs, hm_reg.1.1 s hs]

end Part3

section Part4

variable {X : Type*} [TopologicalSpace X]

private lemma isZeroSet_measurable {s : Set X} (hs : IsZeroSet s) :
    MeasurableSet[baireMeasurableSpace X] s :=
  MeasurableSpace.measurableSet_generateFrom (s := {t : Set X | IsZeroSet t}) hs

private lemma zeroSetAlg_measurable {s : Set X} (hs : ZeroSetAlg s) :
    MeasurableSet[baireMeasurableSpace X] s := by
  induction hs with
  | of_zero hz => exact isZeroSet_measurable hz
  | compl _ ih => exact ih.compl
  | union _ _ ih1 ih2 => exact ih1.union ih2

private lemma baire_auto_regular
    {μ : @Measure X (baireMeasurableSpace X)} (hμ : IsBaireTwoValuedProb μ) :
    ∀ s, MeasurableSet[baireMeasurableSpace X] s → μ s = 1 →
      ∃ z, IsZeroSet z ∧ z ⊆ s ∧ μ z = 1 := by
  let : MeasurableSpace X := baireMeasurableSpace X
  have : IsProbabilityMeasure μ := hμ.1
  have hle : baireMeasurableSpace X ≤
      ({ MeasurableSet' := fun s => MeasurableSet s ∧
          (μ s = 1 → ∃ z, IsZeroSet z ∧ z ⊆ s ∧ μ z = 1) ∧
          (μ sᶜ = 1 → ∃ z, IsZeroSet z ∧ z ⊆ sᶜ ∧ μ z = 1)
         measurableSet_empty := ⟨MeasurableSet.empty,
          fun h => by simp at h,
          fun _ => ⟨Set.univ, isZeroSet_univ, by simp, measure_univ⟩⟩
         measurableSet_compl := fun s ⟨hs, h1, h2⟩ =>
          ⟨hs.compl, h2, by simpa [compl_compl] using h1⟩
         measurableSet_iUnion := fun f hf => by
          refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), ?_, ?_⟩
          · intro h1
            have hne : μ (⋃ i, f i) ≠ 0 := by rw [h1]; exact one_ne_zero
            obtain ⟨i, hi⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
            have hfi : μ (f i) = 1 := by
              rcases hμ.2 (f i) (hf i).1 with h0 | h1'
              · rw [h0] at hi; exact absurd hi (lt_irrefl 0)
              · exact h1'
            obtain ⟨z, hz, hsub, hmz⟩ := (hf i).2.1 hfi
            exact ⟨z, hz, hsub.trans (subset_iUnion f i), hmz⟩
          · intro h1
            have hfi : ∀ i, μ (f i)ᶜ = 1 := by
              intro i
              have hle : μ (⋃ k, f k)ᶜ ≤ μ (f i)ᶜ :=
                measure_mono (compl_subset_compl.mpr (subset_iUnion f i))
              rcases hμ.2 (f i)ᶜ (hf i).1.compl with h0 | h1'
              · rw [h1, h0] at hle; exact absurd hle (by simp)
              · exact h1'
            choose z hz hsub hmz using fun i => (hf i).2.2 (hfi i)
            refine ⟨⋂ i, z i, isZeroSet_iInter hz, ?_, ?_⟩
            · rw [compl_iUnion]
              exact iInter_mono hsub
            · have hzm : ∀ i, MeasurableSet (z i) :=
                fun i => isZeroSet_measurable (hz i)
              have hzc0 : ∀ i, μ (z i)ᶜ = 0 := fun i => by
                have h := measure_compl (hzm i) (measure_ne_top μ (z i))
                rw [measure_univ, hmz i] at h
                simpa using h
              have hnull : μ (⋂ i, z i)ᶜ = 0 := by
                rw [compl_iInter]
                exact measure_iUnion_null hzc0
              have h := measure_compl (MeasurableSet.iInter hzm) (measure_ne_top μ _)
              rw [measure_univ] at h
              rcases hμ.2 (⋂ i, z i) (MeasurableSet.iInter hzm) with h0 | h1'
              · rw [h0, tsub_zero] at h
                rw [h] at hnull
                exact absurd hnull one_ne_zero
              · exact h1' } : MeasurableSpace X) := by
    apply MeasurableSpace.generateFrom_le
    intro z hz
    change IsZeroSet z at hz
    have hzm : MeasurableSet z := isZeroSet_measurable hz
    refine ⟨hzm, fun h1 => ⟨z, hz, Subset.rfl, h1⟩, ?_⟩
    intro hzc
    rcases hz with ⟨g, hg, rfl⟩
    let w : ℕ → Set X := fun n => {x : X | (1 / (n + 1 : ℝ)) ≤ |g x|}
    have hw : ∀ n, IsZeroSet (w n) := fun n => isZeroSet_ge hg.abs (1 / (n + 1 : ℝ))
    have hu : (g ⁻¹' {0})ᶜ = ⋃ n : ℕ, w n := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, w, mem_ofPred_eq]
      constructor
      · intro hx
        have hpos : 0 < |g x| := abs_pos.mpr hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, le_of_lt hn⟩
      · rintro ⟨n, hn⟩ h0
        rw [h0, abs_zero] at hn
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    rw [hu] at hzc
    have hne : μ (⋃ n, w n) ≠ 0 := by rw [hzc]; exact one_ne_zero
    obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
    have hwn : μ (w n) = 1 := by
      rcases hμ.2 (w n) (isZeroSet_measurable (hw n)) with h0 | h1'
      · rw [h0] at hn; exact absurd hn (lt_irrefl 0)
      · exact h1'
    exact ⟨w n, hw n, by rw [hu]; exact subset_iUnion w n, hwn⟩
  exact fun s hs h1 => (hle s hs).2.1 h1

private lemma baire_to_zeroSetRegular
    {μ : @Measure X (baireMeasurableSpace X)} (hμ : IsBaireTwoValuedProb μ) :
    ∃ m : Set X → ℕ, IsZeroSetRegularCharge m ∧
      (∀ s, ZeroSetAlg s → (m s = 1 ↔ μ s = 1)) := by
  classical
  let : MeasurableSpace X := baireMeasurableSpace X
  have : IsProbabilityMeasure μ := hμ.1
  let m : Set X → ℕ := fun s => if ZeroSetAlg s ∧ μ s = 1 then 1 else 0
  refine ⟨m, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro s hs; have hs' : ¬ ZeroSetAlg s := hs; simp [m, hs']
  · intro s; by_cases h : ZeroSetAlg s ∧ μ s = 1 <;> simp [m, h]
  · simp [m]
  · simp [m, ZeroSetAlg.of_zero isZeroSet_univ, measure_univ]
  · intro s t hs ht hd
    change ZeroSetAlg s at hs
    change ZeroSetAlg t at ht
    have hsm : MeasurableSet s := zeroSetAlg_measurable hs
    have htm : MeasurableSet t := zeroSetAlg_measurable ht
    have hadd : μ (s ∪ t) = μ s + μ t := measure_union hd htm
    rcases hμ.2 s hsm with hs0 | hs1 <;> rcases hμ.2 t htm with ht0 | ht1
    · simp [m, ZeroSetAlg.union hs ht, hadd, hs0, ht0]
    · simp [m, hs, ht, ZeroSetAlg.union hs ht, hadd, hs0, ht1]
    · simp [m, hs, ht, ZeroSetAlg.union hs ht, hadd, hs1, ht0]
    · exfalso
      have hle : μ (s ∪ t) ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
      rw [hadd, hs1, ht1] at hle
      have h2 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
      rw [h2] at hle
      norm_num at hle
  · intro s hs hms
    have hμs : μ s = 1 := by
      by_contra h
      simp [m, hs, h] at hms
    obtain ⟨z, hz, hsub, hμz⟩ := baire_auto_regular hμ s (zeroSetAlg_measurable hs) hμs
    exact ⟨z, hz, hsub, by simp [m, ZeroSetAlg.of_zero hz, hμz]⟩
  · intro s hs
    simp [m, hs]

private lemma baire_existsUnique_point
    {μ : @Measure X (baireMeasurableSpace X)} (hμ : IsBaireTwoValuedProb μ) :
    ∃! p : StoneCech X, RepresentsBaire p μ := by
  obtain ⟨m, hm_reg, hm_eq⟩ := baire_to_zeroSetRegular hμ
  have hiff : ∀ p : StoneCech X, RepresentsBaire p μ ↔ RepresentsCozero p m := by
    intro p
    constructor <;> intro h U hU hpU
    · have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
        simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
          (isZeroSet_preimage continuous_stoneCechUnit hU))
      exact (hm_eq _ hpre).mpr (h U hU hpU)
    · have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
        simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
          (isZeroSet_preimage continuous_stoneCechUnit hU))
      exact (hm_eq _ hpre).mp (h U hU hpU)
  simpa only [hiff] using part3_existsUnique_point hm_reg

private lemma baire_unique_measure {p : StoneCech X}
    {μ₁ μ₂ : @Measure X (baireMeasurableSpace X)}
    (hμ₁ : IsBaireTwoValuedProb μ₁) (hμ₂ : IsBaireTwoValuedProb μ₂)
    (hr₁ : RepresentsBaire p μ₁) (hr₂ : RepresentsBaire p μ₂) :
    μ₁ = μ₂ := by
  let : MeasurableSpace X := baireMeasurableSpace X
  obtain ⟨m₁, hm₁_reg, hm₁_eq⟩ := baire_to_zeroSetRegular hμ₁
  obtain ⟨m₂, hm₂_reg, hm₂_eq⟩ := baire_to_zeroSetRegular hμ₂
  have hcr₁ : RepresentsCozero p m₁ := fun U hU hpU => by
    have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
        (isZeroSet_preimage continuous_stoneCechUnit hU))
    exact (hm₁_eq _ hpre).mpr (hr₁ U hU hpU)
  have hcr₂ : RepresentsCozero p m₂ := fun U hU hpU => by
    have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
        (isZeroSet_preimage continuous_stoneCechUnit hU))
    exact (hm₂_eq _ hpre).mpr (hr₂ U hU hpU)
  have hmeq : m₁ = m₂ :=
    (part3_existsUnique_charge p).unique ⟨hm₁_reg, hcr₁⟩ ⟨hm₂_reg, hcr₂⟩
  have hzeq : ∀ z : Set X, IsZeroSet z → (μ₁ z = 1 ↔ μ₂ z = 1) := by
    intro z hz
    rw [← hm₁_eq z (ZeroSetAlg.of_zero hz), ← hm₂_eq z (ZeroSetAlg.of_zero hz), hmeq]
  apply Measure.ext
  intro s hs
  have hiff : μ₁ s = 1 ↔ μ₂ s = 1 := by
    constructor
    · intro h1
      obtain ⟨z, hz, hsub, hμz⟩ := baire_auto_regular hμ₁ s hs h1
      have hμ2z : μ₂ z = 1 := (hzeq z hz).mp hμz
      have hle : (1 : ℝ≥0∞) ≤ μ₂ s := by rw [← hμ2z]; exact measure_mono hsub
      rcases hμ₂.2 s hs with h0 | h1'
      · rw [h0] at hle; exact absurd hle (by simp)
      · exact h1'
    · intro h1
      obtain ⟨z, hz, hsub, hμz⟩ := baire_auto_regular hμ₂ s hs h1
      have hμ1z : μ₁ z = 1 := (hzeq z hz).mpr hμz
      have hle : (1 : ℝ≥0∞) ≤ μ₁ s := by rw [← hμ1z]; exact measure_mono hsub
      rcases hμ₁.2 s hs with h0 | h1'
      · rw [h0] at hle; exact absurd hle (by simp)
      · exact h1'
  rcases hμ₁.2 s hs with h0 | h1 <;> rcases hμ₂.2 s hs with k0 | k1
  · rw [h0, k0]
  · exfalso; have := hiff.mpr k1; rw [h0] at this; exact zero_ne_one this
  · exfalso; have := hiff.mp h1; rw [k0] at this; exact zero_ne_one this
  · rw [h1, k1]

private lemma baire_mem_closure {p : StoneCech X}
    {μ : @Measure X (baireMeasurableSpace X)}
    (hμ : IsBaireTwoValuedProb μ) (hrep : RepresentsBaire p μ)
    {z : Set X} (hz : IsZeroSet z) :
    μ z = 1 ↔ p ∈ closure (stoneCechUnit '' z) := by
  obtain ⟨m, hm_reg, hm_eq⟩ := baire_to_zeroSetRegular hμ
  have hcr : RepresentsCozero p m := fun U hU hpU => by
    have hpre : ZeroSetAlg (stoneCechUnit ⁻¹' U) := by
      simpa [preimage_compl] using ZeroSetAlg.compl (ZeroSetAlg.of_zero
        (isZeroSet_preimage continuous_stoneCechUnit hU))
    exact (hm_eq _ hpre).mpr (hrep U hU hpU)
  rw [← hm_eq z (ZeroSetAlg.of_zero hz)]
  exact zeroSetRegular_mem_closure hm_reg hcr hz

private lemma cip_of_pseudocompact (hpseudo : IsPseudocompact X) (p : StoneCech X)
    {z : ℕ → Set X} (hz : ∀ n, IsZeroSet (z n))
    (hp : ∀ n, p ∈ closure (stoneCechUnit '' z n)) :
    (⋂ n, z n).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  choose f hfc hf01 hzeq using fun n => isZeroSet_unit_fun (hz n)
  let term : ℕ → X → ℝ := fun n x => ((1 / 2 : ℝ) ^ n) * f n x
  have hsum : ∀ x, Summable (fun n => term n x) := fun x => by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hf01 n x).1)
      (fun n => ?_) summable_geometric_two
    calc ((1 / 2 : ℝ) ^ n) * f n x ≤ ((1 / 2 : ℝ) ^ n) * 1 :=
          mul_le_mul_of_nonneg_left (hf01 n x).2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  let g : X → ℝ := fun x => ∑' n, term n x
  have hg_cont : Continuous g := by
    refine continuous_tsum (fun n => continuous_const.mul (hfc n)) summable_geometric_two ?_
    intro n x
    have hnn : 0 ≤ term n x := mul_nonneg (by positivity) (hf01 n x).1
    rw [Real.norm_of_nonneg hnn]
    calc ((1 / 2 : ℝ) ^ n) * f n x ≤ ((1 / 2 : ℝ) ^ n) * 1 :=
          mul_le_mul_of_nonneg_left (hf01 n x).2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  have hg_pos : ∀ x, 0 < g x := by
    intro x
    have hnot : ¬ (∀ n, x ∈ z n) := by
      intro hall
      have hx : x ∈ ⋂ n, z n := mem_iInter.mpr hall
      rw [hemp] at hx
      exact hx
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    have hfx : 0 < f n x := by
      have hne : f n x ≠ 0 := by
        intro h0
        apply hn
        rw [hzeq n]
        exact h0
      exact lt_of_le_of_ne (hf01 n x).1 hne.symm
    have htpos : 0 < term n x := mul_pos (by positivity) hfx
    exact lt_of_lt_of_le htpos
      ((hsum x).le_tsum n (fun k _ => mul_nonneg (by positivity) (hf01 k x).1))
  obtain ⟨C, hC⟩ := hpseudo (fun x => (g x)⁻¹) (hg_cont.inv₀ (fun x => (hg_pos x).ne'))
  let M : ℝ := max C 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hg_lb : ∀ x, M⁻¹ ≤ g x := by
    intro x
    have h1 : (g x)⁻¹ ≤ M := by
      calc (g x)⁻¹ = |(g x)⁻¹| := (abs_of_pos (inv_pos.mpr (hg_pos x))).symm
        _ ≤ C := hC x
        _ ≤ M := le_max_left C 1
    exact (inv_le_comm₀ hMpos (hg_pos x)).mpr h1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (inv_pos.mpr hMpos) (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hNbound : (1 / 2 : ℝ) ^ N * 2 < M⁻¹ := by linarith
  have ⟨_, hclN⟩ := mem_closure_stoneCech_biInter hz hp N
  have hneN : (⋂ i ∈ Finset.range N, z i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hclN
    simp at hclN
  obtain ⟨x, hx⟩ := hneN
  have hzero : ∀ i < N, term i x = 0 := by
    intro i hi
    have hxi : x ∈ z i := mem_iInter₂.mp hx i (Finset.mem_range.mpr hi)
    rw [hzeq i] at hxi
    have hfi : f i x = 0 := hxi
    simp [term, hfi]
  have htail_le : g x ≤ (1 / 2 : ℝ) ^ N * 2 := by
    have hsplit := (hsum x).sum_add_tsum_nat_add N
    have hfin0 : ∑ i ∈ Finset.range N, term i x = 0 :=
      Finset.sum_eq_zero (fun i hi => hzero i (Finset.mem_range.mp hi))
    rw [hfin0, zero_add] at hsplit
    have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k)) :=
      summable_geometric_two.mul_left _
    have hle_tail : ∑' k, term (k + N) x ≤ ∑' k, ((1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) := by
      refine Summable.tsum_le_tsum (fun k => ?_) ((hsum x).comp_injective (add_left_injective N)) hgeom
      calc term (k + N) x = ((1 / 2 : ℝ) ^ (k + N)) * f (k + N) x := rfl
        _ ≤ ((1 / 2 : ℝ) ^ (k + N)) * 1 :=
              mul_le_mul_of_nonneg_left (hf01 (k + N) x).2 (by positivity)
        _ = ((1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) := by rw [mul_one, pow_add, mul_comm]
    have hgeom_val : ∑' k : ℕ, ((1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ N * 2 := by
      rw [tsum_mul_left, tsum_geometric_two]
    calc g x = ∑' k, term (k + N) x := hsplit.symm
      _ ≤ (1 / 2 : ℝ) ^ N * 2 := by linarith
  linarith [hg_lb x]

private lemma baire_exists_of_pseudocompact (hpseudo : IsPseudocompact X) (p : StoneCech X) :
    ∃ μ : @Measure X (baireMeasurableSpace X),
      IsBaireTwoValuedProb μ ∧ RepresentsBaire p μ := by
  classical
  let : MeasurableSpace X := baireMeasurableSpace X
  let P : Set X → Prop := fun s =>
    ∃ z : Set X, IsZeroSet z ∧ z ⊆ s ∧ p ∈ closure (stoneCechUnit '' z)
  have hP_not_both : ∀ s, ¬ (P s ∧ P sᶜ) := by
    rintro s ⟨⟨z₁, hz₁, hsub₁, hp₁⟩, ⟨z₂, hz₂, hsub₂, hp₂⟩⟩
    exact disjoint_left.mp
      (disjoint_closure_stoneCech_of_disjoint_isZeroSet hz₁ hz₂
        (disjoint_compl_right.mono hsub₁ hsub₂)) hp₁ hp₂
  have hP_mono : ∀ {s t}, s ⊆ t → P s → P t := by
    rintro s t hst ⟨z, hz, hsub, hp⟩
    exact ⟨z, hz, hsub.trans hst, hp⟩
  have hP_iInter : ∀ {f : ℕ → Set X}, (∀ n, P (f n)) → P (⋂ n, f n) := by
    intro f hf
    choose z hz hsub hpz using hf
    refine ⟨⋂ n, z n, isZeroSet_iInter hz, iInter_mono hsub, ?_⟩
    by_contra hnot
    obtain ⟨w, hw, hwsub, hpw⟩ := exists_isZeroSet_subset_compl_of_notMem_closure hnot
    let seq : ℕ → Set X := fun n => Nat.casesOn n w z
    have hseqz : ∀ n, IsZeroSet (seq n) := fun n => by cases n with | zero => exact hw | succ k => exact hz k
    have hseqp : ∀ n, p ∈ closure (stoneCechUnit '' seq n) := fun n => by
      cases n with | zero => exact hpw | succ k => exact hpz k
    obtain ⟨x, hx⟩ := cip_of_pseudocompact hpseudo p hseqz hseqp
    have hxw : x ∈ w := mem_iInter.mp hx 0
    have hxz : x ∈ ⋂ k, z k := mem_iInter.mpr (fun k => mem_iInter.mp hx (k + 1))
    exact hwsub hxw hxz
  have hP_decide : ∀ s, MeasurableSet s → P s ∨ P sᶜ := by
    let M : MeasurableSpace X :=
      { MeasurableSet' := fun s => P s ∨ P sᶜ
        measurableSet_empty := Or.inr ⟨Set.univ, isZeroSet_univ, by simp,
          by rw [image_univ]; exact denseRange_stoneCechUnit p⟩
        measurableSet_compl := fun s hs => by
          rcases hs with h | h
          · exact Or.inr (by simpa using h)
          · exact Or.inl h
        measurableSet_iUnion := fun f hf => by
          by_cases hex : ∃ n, P (f n)
          · rcases hex with ⟨n, hn⟩
            exact Or.inl (hP_mono (subset_iUnion f n) hn)
          · push Not at hex
            have hfc : ∀ n, P (f n)ᶜ := fun n => (hf n).resolve_left (hex n)
            exact Or.inr (by rw [compl_iUnion]; exact hP_iInter hfc) }
    have hle : baireMeasurableSpace X ≤ M := by
      apply MeasurableSpace.generateFrom_le
      intro z hz
      by_cases hp : p ∈ closure (stoneCechUnit '' z)
      · exact Or.inl ⟨z, hz, Subset.rfl, hp⟩
      · exact Or.inr (exists_isZeroSet_subset_compl_of_notMem_closure hp)
    exact fun s hs => hle s hs
  let mfun : ∀ s : Set X, MeasurableSet s → ℝ≥0∞ := fun s _ => if P s then 1 else 0
  have hm0 : mfun ∅ MeasurableSet.empty = 0 := by
    have hne : ¬ P ∅ := by
      rintro ⟨z, _, hsub, hp⟩
      rw [subset_empty_iff.mp hsub] at hp
      simp at hp
    simp [mfun, hne]
  have hmU : ∀ ⦃f : ℕ → Set X⦄ (h : ∀ i, MeasurableSet (f i)),
      Pairwise (Function.onFun Disjoint f) →
      mfun (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, mfun (f i) (h i) := by
    intro f hf hd
    by_cases hex : ∃ k, P (f k)
    · rcases hex with ⟨k, hk⟩
      have hu : P (⋃ i, f i) := hP_mono (subset_iUnion f k) hk
      have hother : ∀ j, j ≠ k → mfun (f j) (hf j) = 0 := by
        intro j hjk
        have hnj : ¬ P (f j) := fun hj =>
          hP_not_both (f k) ⟨hk, hP_mono (disjoint_left.mp (hd hjk)) hj⟩
        simp [mfun, hnj]
      rw [tsum_eq_single k hother]
      simp [mfun, hu, hk]
    · push Not at hex
      have hfc : ∀ i, P (f i)ᶜ := fun i => (hP_decide (f i) (hf i)).resolve_left (hex i)
      have huc : P (⋃ i, f i)ᶜ := by rw [compl_iUnion]; exact hP_iInter hfc
      have hnu : ¬ P (⋃ i, f i) := fun hu => hP_not_both _ ⟨hu, huc⟩
      have hall0 : ∀ i, mfun (f i) (hf i) = 0 := fun i => by simp [mfun, hex i]
      simp [mfun, hnu, hall0]
  let μ : Measure X := Measure.ofMeasurable mfun hm0 hmU
  have hμ_apply : ∀ s (hs : MeasurableSet s), μ s = if P s then 1 else 0 :=
    fun s hs => Measure.ofMeasurable_apply s hs
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ_apply Set.univ MeasurableSet.univ]
    have huniv : P Set.univ := ⟨Set.univ, isZeroSet_univ, Subset.rfl,
      by rw [image_univ]; exact denseRange_stoneCechUnit p⟩
    simp [huniv]
  refine ⟨μ, ⟨hprob, ?_⟩, ?_⟩
  · intro s hs
    rw [hμ_apply s hs]
    by_cases h : P s <;> simp [h]
  · intro U hU hpU
    have hz : IsZeroSet (stoneCechUnit ⁻¹' Uᶜ) :=
      isZeroSet_preimage continuous_stoneCechUnit hU
    have hpre : MeasurableSet (stoneCechUnit ⁻¹' U) := by
      have hc : (stoneCechUnit ⁻¹' U)ᶜ = stoneCechUnit ⁻¹' Uᶜ := rfl
      rw [← compl_compl (stoneCechUnit ⁻¹' U), hc]
      exact (isZeroSet_measurable hz).compl
    rw [hμ_apply _ hpre]
    have hnot : p ∉ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' Uᶜ)) := by
      intro hpcl
      exact closure_minimal (image_preimage_subset _ _)
        (isCozeroSet_isOpen hU).isClosed_compl hpcl hpU
    obtain ⟨w, hw, hwsub, hpw⟩ := exists_isZeroSet_subset_compl_of_notMem_closure hnot
    have hPpre : P (stoneCechUnit ⁻¹' U) := ⟨w, hw, by simpa [preimage_compl] using hwsub, hpw⟩
    simp [hPpre]

private lemma part4 (X : Type*) [TopologicalSpace X] :
    (∀ μ, IsBaireTwoValuedProb μ →
      ∀ s, MeasurableSet[baireMeasurableSpace X] s → μ s = 1 →
        ∃ z, IsZeroSet z ∧ z ⊆ s ∧ μ z = 1) ∧
    (∀ μ, IsBaireTwoValuedProb μ → ∃! p : StoneCech X, RepresentsBaire p μ) ∧
    (∀ (p : StoneCech X) μ₁ μ₂, IsBaireTwoValuedProb μ₁ → IsBaireTwoValuedProb μ₂ →
      RepresentsBaire p μ₁ → RepresentsBaire p μ₂ → μ₁ = μ₂) ∧
    ((∀ p : StoneCech X, ∃! μ, IsBaireTwoValuedProb μ ∧ RepresentsBaire p μ) ↔
      IsPseudocompact X) := by
  refine ⟨fun _ hμ => baire_auto_regular hμ, fun _ hμ => baire_existsUnique_point hμ,
    fun _ _ _ h1 h2 r1 r2 => baire_unique_measure h1 h2 r1 r2, ?_⟩
  constructor
  · intro hall f hf
    by_contra hunb
    push Not at hunb
    let z : ℕ → Set X := fun n => {x : X | (n : ℝ) ≤ |f x|}
    have hz : ∀ n, IsZeroSet (z n) := fun n => isZeroSet_ge hf.abs (n : ℝ)
    have hzne : ∀ n, (z n).Nonempty := by
      intro n
      obtain ⟨x, hx⟩ := hunb (n : ℝ)
      exact ⟨x, le_of_lt hx⟩
    let K : ℕ → Set (StoneCech X) := fun n => closure (stoneCechUnit '' z n)
    have hKdec : ∀ n, K (n + 1) ⊆ K n := fun n => by
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact closure_mono (image_mono (fun x hx => le_trans hle hx))
    have hKne : ∀ n, (K n).Nonempty := fun n =>
      let ⟨x, hx⟩ := hzne n
      ⟨stoneCechUnit x, subset_closure ⟨x, hx, rfl⟩⟩
    obtain ⟨p, hp⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKdec hKne
        isClosed_closure.isCompact (fun _ => isClosed_closure)
    obtain ⟨μ, ⟨hμ, hrep⟩, _⟩ := hall p
    let : MeasurableSpace X := baireMeasurableSpace X
    have : IsProbabilityMeasure μ := hμ.1
    have hμz : ∀ n, μ (z n) = 1 := fun n =>
      (baire_mem_closure hμ hrep (hz n)).mpr (mem_iInter.mp hp n)
    have hzc0 : ∀ n, μ (z n)ᶜ = 0 := fun n => by
      have h := measure_compl (isZeroSet_measurable (hz n))
        (measure_ne_top μ (z n))
      rw [measure_univ, hμz n] at h
      simpa using h
    have hcov : (⋃ n, (z n)ᶜ) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_le, mem_univ, iff_true, z]
      exact exists_nat_gt |f x|
    have hnull : μ Set.univ = 0 := by
      rw [← hcov]
      exact measure_iUnion_null hzc0
    rw [measure_univ] at hnull
    exact one_ne_zero hnull
  · intro hpseudo p
    obtain ⟨μ, hμ, hrep⟩ := baire_exists_of_pseudocompact hpseudo p
    exact ⟨μ, ⟨hμ, hrep⟩, fun μ₂ ⟨hμ₂, hrep₂⟩ => baire_unique_measure hμ₂ hμ hrep₂ hrep⟩

end Part4

section Part5

private lemma radon_dirac {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    IsRadonTwoValuedProb (Measure.dirac x) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro s _
    by_cases hx : x ∈ s <;> simp [Measure.dirac_apply, hx]
  · intro s hs h1
    have hx : x ∈ s := by
      by_contra h
      simp [Measure.dirac_apply' _ hs, h] at h1
    exact ⟨{x}, isCompact_singleton, singleton_subset_iff.mpr hx,
      Measure.dirac_apply_of_mem (mem_singleton x)⟩

private lemma part5_t2 (X : Type*) [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) :
    IsRadonTwoValuedProb μ ↔ ∃! x : X, μ = Measure.dirac x := by
  constructor
  · rintro ⟨hprob, h01, hreg⟩
    have : IsProbabilityMeasure μ := hprob
    obtain ⟨K₀, hK₀, _, hμK₀⟩ := hreg Set.univ MeasurableSet.univ measure_univ
    let 𝒞 : Set (Set X) := {K | IsCompact K ∧ μ K = 1}
    have hcl : ∀ K ∈ 𝒞, IsClosed K := fun _ hK => hK.1.isClosed
    have hfip : ∀ T ⊆ 𝒞, T.Finite → (K₀ ∩ ⋂₀ T).Nonempty := by
      intro T hT hTfin
      have h1 : μ (K₀ ∩ ⋂₀ T) = 1 := by
        revert hT
        refine Set.Finite.induction_on T hTfin ?_ ?_
        · intro _
          simpa using hμK₀
        · intro a s ha hsfin ih hT
          have hT' : s ⊆ 𝒞 := (subset_insert a s).trans hT
          have ih' : μ (K₀ ∩ ⋂₀ s) = 1 := ih hT'
          have haC : a ∈ 𝒞 := hT (mem_insert a s)
          have hma : MeasurableSet a := haC.1.isClosed.measurableSet
          have hms : MeasurableSet (K₀ ∩ ⋂₀ s) :=
            hK₀.isClosed.measurableSet.inter (MeasurableSet.sInter hsfin.countable
              (fun b hb => (hT' hb).1.isClosed.measurableSet))
          have hca : μ aᶜ = 0 := by
            have h := measure_compl hma (measure_ne_top μ a)
            rw [measure_univ, haC.2] at h; simpa using h
          have hcs : μ (K₀ ∩ ⋂₀ s)ᶜ = 0 := by
            have h := measure_compl hms (measure_ne_top μ _)
            rw [measure_univ, ih'] at h; simpa using h
          have heq : K₀ ∩ ⋂₀ insert a s = a ∩ (K₀ ∩ ⋂₀ s) := by
            rw [sInter_insert, inter_left_comm]
          rw [heq]
          have hnull : μ (a ∩ (K₀ ∩ ⋂₀ s))ᶜ = 0 := by
            rw [compl_inter]
            exact measure_union_null hca hcs
          have h := measure_compl (hma.inter hms) (measure_ne_top μ _)
          rw [measure_univ] at h
          rcases h01 _ (hma.inter hms) with h0 | h1'
          · rw [h0, tsub_zero] at h
            rw [h] at hnull
            exact absurd hnull one_ne_zero
          · exact h1'
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨x, _, hx⟩ := hK₀.nonempty_inter_sInter hcl hfip
    have hμeq : μ = Measure.dirac x := by
      apply Measure.ext
      intro s hs
      by_cases hxs : x ∈ s
      · rw [Measure.dirac_apply' _ hs, indicator_of_mem hxs]
        rcases h01 s hs with h0 | h1
        · exfalso
          have hsc : μ sᶜ = 1 := by
            have h := measure_compl hs (measure_ne_top μ s)
            rw [measure_univ, h0, tsub_zero] at h
            exact h
          obtain ⟨K, hK, hKsub, hμK⟩ := hreg sᶜ hs.compl hsc
          exact hKsub (hx K ⟨hK, hμK⟩) hxs
        · exact h1
      · rw [Measure.dirac_apply' _ hs, indicator_of_notMem hxs]
        rcases h01 s hs with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨K, hK, hKsub, hμK⟩ := hreg s hs h1
          exact hxs (hKsub (hx K ⟨hK, hμK⟩))
    refine ⟨x, hμeq, ?_⟩
    intro y hy
    have hxy : Measure.dirac y {x} = Measure.dirac x {x} := by rw [← hy, hμeq]
    rw [Measure.dirac_apply_of_mem (mem_singleton x),
      Measure.dirac_apply' _ (measurableSet_singleton x)] at hxy
    by_contra hne
    have hyx : y ∉ ({x} : Set X) := fun h => hne (mem_singleton_iff.mp h)
    simp [hyx] at hxy
  · rintro ⟨x, rfl, _⟩
    exact radon_dirac x

private lemma part5_t35 (X : Type*) [TopologicalSpace X] [T35Space X]
    [MeasurableSpace X] [BorelSpace X] :
    (∀ μ : Measure X, IsRadonTwoValuedProb μ →
      ∃! p : StoneCech X, RepresentsBorelMeasure p μ) ∧
    (∀ (p : StoneCech X) (μ₁ μ₂ : Measure X),
      IsRadonTwoValuedProb μ₁ → IsRadonTwoValuedProb μ₂ →
      RepresentsBorelMeasure p μ₁ → RepresentsBorelMeasure p μ₂ → μ₁ = μ₂) ∧
    (∀ p : StoneCech X,
      (∃! μ : Measure X, IsRadonTwoValuedProb μ ∧ RepresentsBorelMeasure p μ) ↔
        p ∈ Set.range stoneCechUnit) ∧
    ((∀ p : StoneCech X,
        ∃! μ : Measure X, IsRadonTwoValuedProb μ ∧ RepresentsBorelMeasure p μ) ↔
      CompactSpace X) := by
  have hdirac_rep : ∀ (x : X) (p : StoneCech X),
      RepresentsBorelMeasure p (Measure.dirac x) ↔ p = stoneCechUnit x := by
    intro x p
    constructor
    · intro hrep
      by_contra hne
      obtain ⟨U, V, hU, hV, hpU, hxV, hd⟩ := t2_separation hne
      have h1 := hrep U hU hpU
      have hnot : x ∉ stoneCechUnit ⁻¹' U := fun hxU =>
        disjoint_left.mp hd hxU hxV
      rw [Measure.dirac_apply' _ (hU.preimage continuous_stoneCechUnit).measurableSet,
        indicator_of_notMem hnot] at h1
      exact zero_ne_one h1
    · rintro rfl U _ hxU
      exact Measure.dirac_apply_of_mem hxU
  have hex_iff : ∀ p : StoneCech X,
      (∃! μ : Measure X, IsRadonTwoValuedProb μ ∧ RepresentsBorelMeasure p μ) ↔
        p ∈ Set.range stoneCechUnit := by
    intro p
    constructor
    · rintro ⟨μ, ⟨hμ, hrep⟩, _⟩
      obtain ⟨x, rfl, _⟩ := (part5_t2 X μ).mp hμ
      exact ⟨x, ((hdirac_rep x p).mp hrep).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨Measure.dirac x, ⟨radon_dirac x, (hdirac_rep x _).mpr rfl⟩, ?_⟩
      rintro μ ⟨hμ, hrep⟩
      obtain ⟨y, rfl, _⟩ := (part5_t2 X μ).mp hμ
      have heq : stoneCechUnit x = stoneCechUnit y := (hdirac_rep y _).mp hrep
      rw [isEmbedding_stoneCechUnit.injective heq]
  refine ⟨?_, ?_, hex_iff, ?_⟩
  · intro μ hμ
    obtain ⟨x, rfl, _⟩ := (part5_t2 X μ).mp hμ
    refine ⟨stoneCechUnit x, (hdirac_rep x _).mpr rfl, fun p hp => (hdirac_rep x p).mp hp⟩
  · intro p μ₁ μ₂ h1 h2 r1 r2
    obtain ⟨x₁, rfl, _⟩ := (part5_t2 X μ₁).mp h1
    obtain ⟨x₂, rfl, _⟩ := (part5_t2 X μ₂).mp h2
    have h1' : p = stoneCechUnit x₁ := (hdirac_rep x₁ p).mp r1
    have h2' : p = stoneCechUnit x₂ := (hdirac_rep x₂ p).mp r2
    rw [isEmbedding_stoneCechUnit.injective (h1'.symm.trans h2')]
  · simp only [hex_iff]
    rw [← isCompact_univ_iff, isEmbedding_stoneCechUnit.isCompact_iff, image_univ]
    constructor
    · intro h
      rw [show range (stoneCechUnit : X → StoneCech X) = univ from eq_univ_of_forall h]
      exact isCompact_univ
    · intro h p
      exact h.isClosed.closure_subset (denseRange_stoneCechUnit p)

end Part5

end OMA.P_mo_306911_c3

theorem OMA.solution : type_of% @OMA.S_mo_306911_c3.main := by
  intro X _
  refine ⟨OMA.P_mo_306911_c3.part1 X,
    OMA.P_mo_306911_c3.part2 X,
    ⟨fun _ hm => OMA.P_mo_306911_c3.part3_existsUnique_point hm,
      fun p => OMA.P_mo_306911_c3.part3_existsUnique_charge p⟩,
    OMA.P_mo_306911_c3.part4 X,
    ⟨fun μ => OMA.P_mo_306911_c3.part5_t2 X μ,
      OMA.P_mo_306911_c3.part5_t35 X⟩⟩
