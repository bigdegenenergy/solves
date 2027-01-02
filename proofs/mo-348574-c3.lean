import OMAStatements.S_mo_348574_c3

/-!
Proof of `OMA.S_mo_348574_c3.main`, giving the full intrinsic characterization of topological
spaces admitting a β-structure (compact, locally compact, coherent, and quasi-sober), the exact
bijection between β-spaces and compact Hausdorff spaces equipped with a closed preorder
(preordered Nachbin spaces), and the uniqueness of the β-structure as the patch topology in the
`T₀` (stably compact) case.

The compactness transfer lemma (`cpt_transfer`) and the necessity of compactness and local
compactness (`compact_and_locallyCompact_of_beta`) follow `mo-348574-c2`.
-/

namespace OMA.P_mo_348574_c3

open OMA.S_mo_348574_c3

section Basic

lemma cpt_transfer {X : Type} {σ τ : TopologicalSpace X} (h : σ ≤ τ) {K : Set X}
    (hK : @IsCompact X σ K) : @IsCompact X τ K := by
  intro f hf hfK
  obtain ⟨x, hx, hcl⟩ := @hK f hf hfK
  exact ⟨x, hx, Filter.NeBot.mono hcl (inf_le_inf_right f (nhds_mono h))⟩

lemma mem_closure_singleton_iff {X : Type} (τ : TopologicalSpace X) (x y : X) :
    y ∈ @closure X τ {x} ↔ SpecLe τ y x := by
  let _ : TopologicalSpace X := τ
  rw [mem_closure_iff]
  constructor
  · intro h U hU hyU
    obtain ⟨z, hzU, hzx⟩ := h U hU hyU
    rw [Set.mem_singleton_iff.mp hzx] at hzU
    exact hzU
  · intro h U hU hyU
    exact ⟨x, h U hU hyU, rfl⟩

lemma isSaturated_iff_isUpperSet {X : Type} (τ : TopologicalSpace X) (S : Set X) :
    IsSaturated τ S ↔ IsUpperSetFor (SpecLe τ) S := by
  constructor
  · rintro ⟨𝒰, h𝒰, rfl⟩ x y hx hxy U hU
    exact hxy U (h𝒰 U hU) (hx U hU)
  · intro hS
    refine ⟨{U : Set X | @IsOpen X τ U ∧ S ⊆ U}, fun U hU => hU.1, ?_⟩
    ext y
    constructor
    · intro hy U hU
      exact hU.2 hy
    · intro hy
      by_contra hyS
      let _ : TopologicalSpace X := τ
      have hU0 : IsOpen (closure ({y} : Set X))ᶜ := isClosed_closure.isOpen_compl
      have hsub : S ⊆ (closure ({y} : Set X))ᶜ := by
        intro x hx hxy
        exact hyS (hS hx ((mem_closure_singleton_iff τ y x).mp hxy))
      have hyU0 : y ∈ (closure ({y} : Set X))ᶜ := hy _ ⟨hU0, hsub⟩
      exact hyU0 (subset_closure rfl)

def saturation {X : Type} (τ : TopologicalSpace X) (K : Set X) : Set X :=
  {y : X | ∃ x ∈ K, SpecLe τ x y}

lemma subset_saturation {X : Type} (τ : TopologicalSpace X) (K : Set X) :
    K ⊆ saturation τ K :=
  fun x hx => ⟨x, hx, fun _ _ h => h⟩

lemma isSaturated_saturation {X : Type} (τ : TopologicalSpace X) (K : Set X) :
    IsSaturated τ (saturation τ K) := by
  rw [isSaturated_iff_isUpperSet]
  rintro a b ⟨x, hxK, hxa⟩ hab
  exact ⟨x, hxK, fun U hU hxU => hab U hU (hxa U hU hxU)⟩

lemma saturation_subset_of_isOpen {X : Type} {τ : TopologicalSpace X} {K U : Set X}
    (hU : @IsOpen X τ U) (hKU : K ⊆ U) : saturation τ K ⊆ U := by
  rintro y ⟨x, hxK, hxy⟩
  exact hxy U hU (hKU hxK)

lemma isCompact_saturation {X : Type} {τ : TopologicalSpace X} {K : Set X}
    (hK : @IsCompact X τ K) : @IsCompact X τ (saturation τ K) := by
  let _ : TopologicalSpace X := τ
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  have hKcov : K ⊆ ⋃ i, U i := (subset_saturation τ K).trans hcov
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hKcov
  refine ⟨t, ?_⟩
  exact saturation_subset_of_isOpen (isOpen_biUnion fun i _ => hUo i) ht

end Basic

section ForwardBeta

lemma compact_and_locallyCompact_of_beta {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) :
    @CompactSpace X τ ∧ @LocallyCompactSpace X τ := by
  obtain ⟨hc, _, hle, hs⟩ := hb
  refine ⟨@CompactSpace.mk X τ (cpt_transfer hle (@isCompact_univ X σ hc)), ?_⟩
  let _ : TopologicalSpace X := τ
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨U, hUn, hUo, hxU⟩ := mem_nhds_iff.mp hn
  obtain ⟨V, hVo, hxV, hVU⟩ := hs x U hUo hxU
  have hK : @IsCompact X τ (@closure X σ V) :=
    cpt_transfer hle (@IsClosed.isCompact X σ _ hc (@isClosed_closure X σ V))
  have hVK : V ⊆ @closure X σ V := @subset_closure X σ V
  exact ⟨@closure X σ V, Filter.mem_of_superset (hVo.mem_nhds hxV) hVK, hVU.trans hUn, hK⟩

lemma isClosed_of_isCompact_isSaturated {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) {K : Set X}
    (hK : @IsCompact X τ K) (hSat : IsSaturated τ K) :
    @IsClosed X σ K := by
  have hUp : IsUpperSetFor (SpecLe τ) K := (isSaturated_iff_isUpperSet τ K).mp hSat
  let _ : TopologicalSpace X := σ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hyK
  have hpt : ∀ x : K, ∃ V : Set X, @IsOpen X τ V ∧ x.1 ∈ V ∧ y ∉ @closure X σ V := by
    intro x
    have hnot : ¬ SpecLe τ x.1 y := fun hle => hyK (hUp x.2 hle)
    unfold SpecLe at hnot
    push Not at hnot
    obtain ⟨U, hUo, hxU, hyU⟩ := hnot
    obtain ⟨V, hVo, hxV, hcl⟩ := hb.2.2.2 x.1 U hUo hxU
    exact ⟨V, hVo, hxV, fun hycl => hyU (hcl hycl)⟩
  choose V hVo hxV hycl using hpt
  have hcov : K ⊆ ⋃ x : K, V x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ :=
    (let _ : TopologicalSpace X := τ; hK.elim_finite_subcover V hVo hcov)
  refine ⟨⋂ x ∈ t, (@closure X σ (V x))ᶜ, ?_, ?_, ?_⟩
  · intro z hz hzK
    obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hzK)
    have hzc : z ∈ (@closure X σ (V x))ᶜ := (Set.mem_iInter₂.mp hz) x hxt
    exact hzc ((@subset_closure X σ (V x)) hzx)
  · exact isOpen_biInter_finset fun x _ => (@isClosed_closure X σ (V x)).isOpen_compl
  · exact Set.mem_iInter₂.mpr fun x _ => hycl x

lemma isCoherent_of_beta {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) : IsCoherent τ := by
  intro K₁ K₂ hK₁ hS₁ hK₂ hS₂
  have hc₁ : @IsClosed X σ K₁ := isClosed_of_isCompact_isSaturated hb hK₁ hS₁
  have hc₂ : @IsClosed X σ K₂ := isClosed_of_isCompact_isSaturated hb hK₂ hS₂
  have hci : @IsClosed X σ (K₁ ∩ K₂) := by
    let _ : TopologicalSpace X := σ
    exact hc₁.inter hc₂
  have hcpt : @IsCompact X σ (K₁ ∩ K₂) := by
    let _ : TopologicalSpace X := σ
    have _ : CompactSpace X := hb.1
    exact hci.isCompact
  exact cpt_transfer hb.2.2.1 hcpt

lemma quasiSober_of_beta {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) : @QuasiSober X τ := by
  refine @QuasiSober.mk X τ (fun {F} hIrr hFcl => ?_)
  let ι := {V : Set X // @IsOpen X τ V ∧ (F ∩ V).Nonempty}
  let f : ι → Set X := fun V => F ∩ @closure X σ V.1
  have hFc : @IsOpen X τ Fᶜ := by
    let _ : TopologicalSpace X := τ
    exact hFcl.isOpen_compl
  have hFclσ : @IsClosed X σ F := by
    let _ : TopologicalSpace X := σ
    rw [← isOpen_compl_iff]
    exact hb.2.2.1 Fᶜ hFc
  have hfcl : ∀ V : ι, @IsClosed X σ (f V) := fun V => by
    let _ : TopologicalSpace X := σ
    exact hFclσ.inter isClosed_closure
  have hfin : ∀ t : Finset ι, (⋂ V ∈ t, f V).Nonempty := by
    have hfinV : ∀ t : Finset ι, (F ∩ ⋂ V ∈ t, V.1).Nonempty := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simpa using hIrr.1
      | @insert a s _ ih =>
        have hopenS : @IsOpen X τ (⋂ V ∈ s, V.1) := by
          let _ : TopologicalSpace X := τ
          exact isOpen_biInter_finset fun V _ => V.2.1
        have hne := hIrr.2 a.1 (⋂ V ∈ s, V.1) a.2.1 hopenS a.2.2 ih
        simpa [Finset.set_biInter_insert] using hne
    intro t
    obtain ⟨z, hzF, hzV⟩ := hfinV t
    refine ⟨z, Set.mem_iInter₂.mpr fun V hVt => ⟨hzF, ?_⟩⟩
    exact (@subset_closure X σ V.1) (Set.mem_iInter₂.mp hzV V hVt)
  have hne_all : (⋂ V : ι, f V).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUcov : (Set.univ : Set X) ⊆ ⋃ V : ι, (f V)ᶜ := by
      intro z _
      by_contra hz
      have hzall : z ∈ ⋂ V : ι, f V := by
        refine Set.mem_iInter.mpr fun V => ?_
        by_contra hzf
        exact hz (Set.mem_iUnion.mpr ⟨V, hzf⟩)
      rw [hemp] at hzall
      exact hzall
    obtain ⟨t, ht⟩ := by
      let _ : TopologicalSpace X := σ
      have _ : CompactSpace X := hb.1
      exact isCompact_univ.elim_finite_subcover (fun V => (f V)ᶜ)
        (fun V => (hfcl V).isOpen_compl) hUcov
    obtain ⟨z, hz⟩ := hfin t
    obtain ⟨V, hVt, hzV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    exact hzV (Set.mem_iInter₂.mp hz V hVt)
  obtain ⟨x, hx⟩ := hne_all
  have hxF : x ∈ F := by
    have huniv : (F ∩ Set.univ).Nonempty := by simpa using hIrr.1
    exact (Set.mem_iInter.mp hx ⟨Set.univ, @isOpen_univ X τ, huniv⟩).1
  refine ⟨x, ?_⟩
  change @closure X τ {x} = F
  apply Set.Subset.antisymm
  · let _ : TopologicalSpace X := τ
    exact closure_minimal (Set.singleton_subset_iff.mpr hxF) hFcl
  · intro y hyF
    rw [mem_closure_singleton_iff]
    intro U hUo hyU
    obtain ⟨V, hVo, hyV, hcl⟩ := hb.2.2.2 y U hUo hyU
    have hxV : x ∈ f ⟨V, hVo, ⟨y, hyF, hyV⟩⟩ := Set.mem_iInter.mp hx ⟨V, hVo, ⟨y, hyF, hyV⟩⟩
    exact hcl hxV.2

end ForwardBeta

section CharacterizationBeta

lemma isClosedPreorder_specLe_of_beta {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) : IsClosedPreorder σ (SpecLe τ) := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ hxy hyz U hU hxU => hyz U hU (hxy U hU hxU), ?_⟩
  let _ : TopologicalSpace X := σ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  change ¬ SpecLe τ x y at hxy
  unfold SpecLe at hxy
  push Not at hxy
  obtain ⟨U, hUo, hxU, hyU⟩ := hxy
  obtain ⟨V, hVo, hxV, hcl⟩ := hb.2.2.2 x U hUo hxU
  refine ⟨V ×ˢ (@closure X σ V)ᶜ, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨haV, hbcl⟩ hab
    exact hbcl ((@subset_closure X σ V) (hab V hVo haV))
  · exact IsOpen.prod (hb.2.2.1 V hVo) isClosed_closure.isOpen_compl
  · exact ⟨hxV, fun hycl => hyU (hcl hycl)⟩

lemma eq_upperTopology_of_beta {X : Type} {τ σ : TopologicalSpace X}
    (hb : IsBetaStructure τ σ) : τ = upperTopology σ (SpecLe τ) := by
  ext U
  constructor
  · intro hU
    exact ⟨hb.2.2.1 U hU, fun _ _ hx hxy => hxy U hU hx⟩
  · rintro ⟨hUσ, hUp⟩
    let _ : TopologicalSpace X := τ
    rw [isOpen_iff_forall_mem_open]
    intro x hxU
    have hFcpt : @IsCompact X σ Uᶜ := by
      let _ : TopologicalSpace X := σ
      have _ : CompactSpace X := hb.1
      exact hUσ.isClosed_compl.isCompact
    have hpt : ∀ y : (Uᶜ : Set X),
        ∃ V : Set X, @IsOpen X τ V ∧ x ∈ V ∧ y.1 ∉ @closure X σ V := by
      intro y
      have hnot : ¬ SpecLe τ x y.1 := fun hle => y.2 (hUp hxU hle)
      unfold SpecLe at hnot
      push Not at hnot
      obtain ⟨Uy, hUyo, hxUy, hyUy⟩ := hnot
      obtain ⟨V, hVo, hxV, hcl⟩ := hb.2.2.2 x Uy hUyo hxUy
      exact ⟨V, hVo, hxV, fun hycl => hyUy (hcl hycl)⟩
    choose V hVo hxV hycl using hpt
    have hcov : Uᶜ ⊆ ⋃ y : (Uᶜ : Set X), (@closure X σ (V y))ᶜ :=
      fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hycl ⟨y, hy⟩⟩
    obtain ⟨t, ht⟩ := by
      let _ : TopologicalSpace X := σ
      exact hFcpt.elim_finite_subcover (fun y : (Uᶜ : Set X) => (closure (V y))ᶜ)
        (fun y => isClosed_closure.isOpen_compl) hcov
    refine ⟨⋂ y ∈ t, V y, ?_, ?_, ?_⟩
    · intro z hz
      by_contra hzU
      obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht hzU)
      exact hzy ((@subset_closure X σ (V y)) (Set.mem_iInter₂.mp hz y hyt))
    · exact isOpen_biInter_finset fun y _ => hVo y
    · exact Set.mem_iInter₂.mpr fun y _ => hxV y

lemma beta_of_closedPreorder_upper {X : Type} {σ : TopologicalSpace X} {r : X → X → Prop}
    (hC : @CompactSpace X σ) (hT : @T2Space X σ) (hr : IsClosedPreorder σ r) :
    IsBetaStructure (upperTopology σ r) σ := by
  let _ : TopologicalSpace X := σ
  have _ : CompactSpace X := hC
  have _ : T2Space X := hT
  refine ⟨hC, hT, fun _ hU => hU.1, ?_⟩
  intro x U hU hxU
  let R : Set (X × X) := {p : X × X | r p.1 p.2}
  have hR : IsClosed R := hr.2.2
  have hdown : ∀ C : Set X, IsClosed C → IsClosed {a : X | ∃ c ∈ C, r a c} := by
    intro C hCcl
    have heq : {a : X | ∃ c ∈ C, r a c} = Prod.fst '' ((Set.univ ×ˢ C) ∩ R) := by
      ext a
      simp [R]
    rw [heq]
    have hcl : IsClosed ((Set.univ ×ˢ C) ∩ R) := (isClosed_univ.prod hCcl).inter hR
    exact (hcl.isCompact.image continuous_fst).isClosed
  let K : Set X := {b : X | r x b}
  have hKcl : IsClosed K := hR.preimage (continuous_const.prodMk continuous_id)
  have hKU : K ⊆ U := fun b hxb => hU.2 hxU hxb
  have hdisj : Disjoint K Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hKU
  obtain ⟨O, O', hOo, hO'o, hKO, hUcO', hOO'⟩ :=
    normal_separation hKcl hU.1.isClosed_compl hdisj
  have hclO : closure O ⊆ U := by
    have h1 : closure O ⊆ O'ᶜ :=
      closure_minimal (Set.disjoint_left.mp hOO') hO'o.isClosed_compl
    intro z hz
    by_contra hzU
    exact h1 hz (hUcO' hzU)
  let D : Set X := {a : X | ∃ c ∈ Oᶜ, r a c}
  have hDcl : IsClosed D := hdown Oᶜ hOo.isClosed_compl
  refine ⟨Dᶜ, ⟨hDcl.isOpen_compl, ?_⟩, ?_, ?_⟩
  · rintro a b haD hab ⟨c, hcO, hbc⟩
    exact haD ⟨c, hcO, hr.2.1 a b c hab hbc⟩
  · rintro ⟨c, hcO, hxc⟩
    exact hcO (hKO hxc)
  · have hVO : Dᶜ ⊆ O := by
      intro a ha
      by_contra haO
      exact ha ⟨a, haO, hr.1 a⟩
    exact (closure_mono hVO).trans hclO

lemma specLe_upperTopology {X : Type} {σ : TopologicalSpace X} {r : X → X → Prop}
    (hr : IsClosedPreorder σ r) : SpecLe (upperTopology σ r) = r := by
  funext x y
  apply propext
  constructor
  · intro h
    by_contra hxy
    let _ : TopologicalSpace X := σ
    let U : Set X := {a : X | ¬ r a y}
    have hUo : IsOpen U :=
      hr.2.2.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
    have hUup : IsUpperSetFor r U := fun a b ha hab hby => ha (hr.2.1 a b y hab hby)
    exact h U ⟨hUo, hUup⟩ hxy (hr.1 y)
  · intro hxy U hU hx
    exact hU.2 hx hxy

end CharacterizationBeta

section PatchAndConverse

lemma patch_le {X : Type} (τ : TopologicalSpace X) : patchTopology τ ≤ τ :=
  fun _ hU => TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl hU)

lemma patch_compact {X : Type} (τ : TopologicalSpace X)
    (hC : @CompactSpace X τ) (hLC : @LocallyCompactSpace X τ)
    (hCoh : IsCoherent τ) (hQS : @QuasiSober X τ) :
    @CompactSpace X (patchTopology τ) := by
  refine @CompactSpace.mk X (patchTopology τ) ?_
  rw [@isCompact_iff_ultrafilter_le_nhds X (patchTopology τ)]
  intro u _
  let F : Set X := {x : X | (u : Filter X) ≤ @nhds X τ x}
  have hFcl : @IsClosed X τ F := by
    let _ : TopologicalSpace X := τ
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxF
    have hnot : ¬ (u : Filter X) ≤ nhds x := hxF
    rw [Filter.le_def] at hnot
    push Not at hnot
    obtain ⟨s, hs, hsu⟩ := hnot
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
    refine ⟨U, ?_, hUo, hxU⟩
    intro z hzU hzF
    exact hsu (hzF (Filter.mem_of_superset (hUo.mem_nhds hzU) hUs))
  have hFne : F.Nonempty := by
    obtain ⟨x, _, hx⟩ := (@isCompact_iff_ultrafilter_le_nhds X τ Set.univ).mp
      (@isCompact_univ X τ hC) u (by simp)
    exact ⟨x, hx⟩
  have hFirr : @IsPreirreducible X τ F := by
    intro U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁F, hx₁U₁⟩ ⟨x₂, hx₂F, hx₂U₂⟩
    obtain ⟨s₁, hs₁n, hs₁U, hs₁c⟩ :=
      @LocallyCompactSpace.local_compact_nhds X τ hLC x₁ U₁ (@IsOpen.mem_nhds X τ _ _ hU₁ hx₁U₁)
    obtain ⟨s₂, hs₂n, hs₂U, hs₂c⟩ :=
      @LocallyCompactSpace.local_compact_nhds X τ hLC x₂ U₂ (@IsOpen.mem_nhds X τ _ _ hU₂ hx₂U₂)
    let K₁ := saturation τ s₁
    let K₂ := saturation τ s₂
    have hK₁c : @IsCompact X τ K₁ := isCompact_saturation hs₁c
    have hK₂c : @IsCompact X τ K₂ := isCompact_saturation hs₂c
    have hK₁s : IsSaturated τ K₁ := isSaturated_saturation τ s₁
    have hK₂s : IsSaturated τ K₂ := isSaturated_saturation τ s₂
    have hKc : @IsCompact X τ (K₁ ∩ K₂) := hCoh K₁ K₂ hK₁c hK₁s hK₂c hK₂s
    have hK₁u : K₁ ∈ u := Filter.mem_of_superset (hx₁F hs₁n) (subset_saturation τ s₁)
    have hK₂u : K₂ ∈ u := Filter.mem_of_superset (hx₂F hs₂n) (subset_saturation τ s₂)
    have hKu : (u : Filter X) ≤ Filter.principal (K₁ ∩ K₂) :=
      Filter.le_principal_iff.mpr (Filter.inter_mem hK₁u hK₂u)
    obtain ⟨z, hzK, hzu⟩ := @IsCompact.ultrafilter_le_nhds X τ (K₁ ∩ K₂) hKc u hKu
    exact ⟨z, hzu, saturation_subset_of_isOpen hU₁ hs₁U hzK.1,
      saturation_subset_of_isOpen hU₂ hs₂U hzK.2⟩
  obtain ⟨x, hxgen⟩ := @QuasiSober.sober X τ hQS F ⟨hFne, hFirr⟩ hFcl
  have hxF : x ∈ F := by
    change @closure X τ {x} = F at hxgen
    rw [← hxgen]
    exact (@subset_closure X τ {x}) rfl
  refine ⟨x, Set.mem_univ x, ?_⟩
  let _ : TopologicalSpace X := patchTopology τ
  rw [Filter.le_def]
  intro s hs
  obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.mp hs
  suffices hWu : W ∈ u from Filter.mem_of_superset hWu hWs
  have hgen : ∀ W : Set X,
      TopologicalSpace.GenerateOpen
        ({U : Set X | @IsOpen X τ U} ∪ {U : Set X | @IsCompact X τ Uᶜ ∧ IsSaturated τ Uᶜ}) W →
      x ∈ W → W ∈ u := by
    intro W hW
    induction hW with
    | basic U hU =>
      intro hxU
      rcases hU with hUo | ⟨hUc, hUsat⟩
      · exact hxF (@IsOpen.mem_nhds X τ _ _ hUo hxU)
      · by_contra hUu
        have hUcu : Uᶜ ∈ u := (Ultrafilter.compl_mem_iff_notMem.mpr hUu)
        obtain ⟨y, hyUc, hyu⟩ := @IsCompact.ultrafilter_le_nhds X τ Uᶜ hUc u
          (Filter.le_principal_iff.mpr hUcu)
        have hyF : y ∈ F := hyu
        change @closure X τ {x} = F at hxgen
        rw [← hxgen, mem_closure_singleton_iff] at hyF
        have hUp : IsUpperSetFor (SpecLe τ) Uᶜ := (isSaturated_iff_isUpperSet τ Uᶜ).mp hUsat
        exact hUp hyUc hyF hxU
    | univ =>
      intro _
      exact Filter.univ_mem
    | inter s t _ _ ihs iht =>
      intro hxst
      exact Filter.inter_mem (ihs hxst.1) (iht hxst.2)
    | sUnion S _ ih =>
      rintro ⟨U, hUS, hxU⟩
      exact Filter.mem_of_superset (ih U hUS hxU) (Set.subset_sUnion_of_mem hUS)
  exact hgen W hWo hxW

lemma patch_insep_iff {X : Type} (τ : TopologicalSpace X) {x y : X}
    (h : SpecLe τ x y ∧ SpecLe τ y x) {W : Set X} (hW : @IsOpen X (patchTopology τ) W) :
    x ∈ W ↔ y ∈ W := by
  have hgen : ∀ W : Set X,
      TopologicalSpace.GenerateOpen
        ({U : Set X | @IsOpen X τ U} ∪ {U : Set X | @IsCompact X τ Uᶜ ∧ IsSaturated τ Uᶜ}) W →
      (x ∈ W ↔ y ∈ W) := by
    intro W hW
    induction hW with
    | basic U hU =>
      rcases hU with hUo | ⟨_, hUsat⟩
      · exact ⟨h.1 U hUo, h.2 U hUo⟩
      · have hUp := (isSaturated_iff_isUpperSet τ Uᶜ).mp hUsat
        constructor
        · intro hxU
          by_contra hyUc
          exact (hUp hyUc h.2) hxU
        · intro hyU
          by_contra hxUc
          exact (hUp hxUc h.1) hyU
    | univ => exact Iff.rfl
    | inter s t _ _ ihs iht => exact and_congr ihs iht
    | sUnion S _ ih =>
      constructor
      · rintro ⟨U, hUS, hxU⟩; exact ⟨U, hUS, (ih U hUS).mp hxU⟩
      · rintro ⟨U, hUS, hyU⟩; exact ⟨U, hUS, (ih U hUS).mpr hyU⟩
  exact hgen W hW

lemma patch_sep_of_not_le {X : Type} (τ : TopologicalSpace X) (hLC : @LocallyCompactSpace X τ)
    {x y : X} (h : ¬ SpecLe τ x y) :
    ∃ U V : Set X, @IsOpen X (patchTopology τ) U ∧ @IsOpen X (patchTopology τ) V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  unfold SpecLe at h
  push Not at h
  obtain ⟨U₀, hU₀o, hxU₀, hyU₀⟩ := h
  obtain ⟨s, hsn, hsU₀, hsc⟩ :=
    @LocallyCompactSpace.local_compact_nhds X τ hLC x U₀ (@IsOpen.mem_nhds X τ _ _ hU₀o hxU₀)
  obtain ⟨V, hVs, hVo, hxV⟩ := (@mem_nhds_iff X τ x s).mp hsn
  let K := saturation τ s
  have hKc : @IsCompact X τ K := isCompact_saturation hsc
  have hKs : IsSaturated τ K := isSaturated_saturation τ s
  have hVK : V ⊆ K := hVs.trans (subset_saturation τ s)
  have hKU₀ : K ⊆ U₀ := saturation_subset_of_isOpen hU₀o hsU₀
  refine ⟨V, Kᶜ, patch_le τ V hVo, ?_, hxV, fun hyK => hyU₀ (hKU₀ hyK),
    Set.disjoint_compl_right_iff_subset.mpr hVK⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨by simpa using hKc, by simpa using hKs⟩)

lemma patch_sep_of_not_equiv {X : Type} (τ : TopologicalSpace X) (hLC : @LocallyCompactSpace X τ)
    {x y : X} (h : ¬ (SpecLe τ x y ∧ SpecLe τ y x)) :
    ∃ U V : Set X, @IsOpen X (patchTopology τ) U ∧ @IsOpen X (patchTopology τ) V ∧
      x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  by_cases hxy : SpecLe τ x y
  · have hyx : ¬ SpecLe τ y x := fun h' => h ⟨hxy, h'⟩
    obtain ⟨U, V, hUo, hVo, hyU, hxV, hd⟩ := patch_sep_of_not_le τ hLC hyx
    exact ⟨V, U, hVo, hUo, hxV, hyU, hd.symm⟩
  · exact patch_sep_of_not_le τ hLC hxy

structure DiscreteWrap (X : Type) where
  val : X

instance (X : Type) : TopologicalSpace (DiscreteWrap X) := ⊥

instance (X : Type) : DiscreteTopology (DiscreteWrap X) := ⟨rfl⟩

def specSetoid {X : Type} (τ : TopologicalSpace X) : Setoid X where
  r x y := SpecLe τ x y ∧ SpecLe τ y x
  iseqv :=
    ⟨fun _ => ⟨fun _ _ h => h, fun _ _ h => h⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h1 h2 => ⟨fun U hU hx => h2.1 U hU (h1.1 U hU hx),
                   fun U hU hz => h1.2 U hU (h2.2 U hU hz)⟩⟩

lemma exists_beta_of_stablyCompact {X : Type} (τ : TopologicalSpace X)
    (hC : @CompactSpace X τ) (hLC : @LocallyCompactSpace X τ)
    (hCoh : IsCoherent τ) (hQS : @QuasiSober X τ) :
    ∃ σ : TopologicalSpace X, IsBetaStructure τ σ := by
  open Classical in
  let S := specSetoid τ
  let Y := Quotient S
  let q : X → Y := Quotient.mk S
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  let π : TopologicalSpace X := patchTopology τ
  have hπC : @CompactSpace X π := patch_compact τ hC hLC hCoh hQS
  let σY : TopologicalSpace Y := @instTopologicalSpaceQuotient X S π
  have hq_cont_π : @Continuous X Y π σY q := @continuous_quot_mk X π S
  have hYC : @CompactSpace Y σY := by
    let _ : TopologicalSpace X := π
    let _ : TopologicalSpace Y := σY
    refine ⟨?_⟩
    rw [← hq_surj.range_eq, ← Set.image_univ]
    exact (@isCompact_univ X π hπC).image hq_cont_π
  have hinv_pre : ∀ W : Set X, @IsOpen X π W → q ⁻¹' (q '' W) = W := by
    intro W hW
    ext z
    constructor
    · rintro ⟨x, hxW, hqx⟩
      have hrel : S.r x z := Quotient.exact hqx
      exact (patch_insep_iff τ hrel hW).mp hxW
    · intro hzW
      exact ⟨z, hzW, rfl⟩
  have hq_open_img : ∀ W : Set X, @IsOpen X π W → @IsOpen Y σY (q '' W) := by
    intro W hW
    change @IsOpen X π (q ⁻¹' (q '' W))
    rw [hinv_pre W hW]
    exact hW
  have hYT2 : @T2Space Y σY := by
    let _ : TopologicalSpace Y := σY
    refine ⟨fun y₁ y₂ hne => ?_⟩
    obtain ⟨x₁, rfl⟩ := hq_surj y₁
    obtain ⟨x₂, rfl⟩ := hq_surj y₂
    have hnot : ¬ (SpecLe τ x₁ x₂ ∧ SpecLe τ x₂ x₁) := fun hrel => hne (Quotient.sound hrel)
    obtain ⟨U, V, hUo, hVo, hx₁U, hx₂V, hdisj⟩ := patch_sep_of_not_equiv τ hLC hnot
    refine ⟨q '' U, q '' V, hq_open_img U hUo, hq_open_img V hVo,
      ⟨x₁, hx₁U, rfl⟩, ⟨x₂, hx₂V, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, haU, rfl⟩ ⟨b, hbV, hqab⟩
    have hrel : S.r b a := Quotient.exact hqab
    exact Set.disjoint_left.mp hdisj haU ((patch_insep_iff τ hrel hVo).mp hbV)
  let Z := OnePoint (DiscreteWrap X)
  let sec : Y → X := Function.surjInv hq_surj
  have hq_sec : ∀ y : Y, q (sec y) = y := Function.surjInv_eq hq_surj
  let emb : X → Y × Z :=
    fun x => if x = sec (q x) then (q x, (OnePoint.infty : Z)) else (q x, ((⟨x⟩ : DiscreteWrap X) : Z))
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    by_cases ha : a = sec (q a) <;> by_cases hb : b = sec (q b)
    · dsimp only [emb] at hab
      rw [if_pos ha, if_pos hb] at hab
      have h1 : q a = q b := (Prod.mk.inj hab).1
      rw [ha, hb, h1]
    · dsimp only [emb] at hab
      rw [if_pos ha, if_neg hb] at hab
      exact absurd (Prod.mk.inj hab).2 (OnePoint.infty_ne_coe _)
    · dsimp only [emb] at hab
      rw [if_neg ha, if_pos hb] at hab
      exact absurd (Prod.mk.inj hab).2 (OnePoint.coe_ne_infty _)
    · dsimp only [emb] at hab
      rw [if_neg ha, if_neg hb] at hab
      have h2 : (⟨a⟩ : DiscreteWrap X) = ⟨b⟩ := OnePoint.coe_eq_coe.mp (Prod.mk.inj hab).2
      exact congrArg DiscreteWrap.val h2
  have hfst_emb : ∀ x : X, (emb x).1 = q x := by
    intro x
    dsimp only [emb]
    by_cases hx : x = sec (q x)
    · rw [if_pos hx]
    · rw [if_neg hx]
  let _ : TopologicalSpace Y := σY
  have _ : CompactSpace Y := hYC
  have _ : T2Space Y := hYT2
  have _ : CompactSpace Z := inferInstance
  have _ : T2Space Z := inferInstance
  have hrange_cl : IsClosed (Set.range emb) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨y, z⟩ hyz
    rcases z with _ | d
    · exfalso
      apply hyz
      refine ⟨sec y, ?_⟩
      dsimp only [emb]
      rw [hq_sec y, if_pos rfl]
      rfl
    · let x₀ : X := d.val
      have hsingle_open : IsOpen ({((d : DiscreteWrap X) : Z)} : Set Z) := by
        have hopen : IsOpen ({d} : Set (DiscreteWrap X)) := isOpen_discrete _
        simpa [Set.image_singleton] using OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen
      by_cases hx₀ : x₀ = sec (q x₀)
      · refine ⟨Set.univ ×ˢ {((d : DiscreteWrap X) : Z)}, ?_, isOpen_univ.prod hsingle_open,
          ⟨Set.mem_univ _, rfl⟩⟩
        rintro ⟨y', z'⟩ ⟨_, hz'⟩ ⟨x, hx⟩
        have hz'eq : z' = ((d : DiscreteWrap X) : Z) := hz'
        dsimp only [emb] at hx
        by_cases hxe : x = sec (q x)
        · rw [if_pos hxe] at hx
          exact OnePoint.infty_ne_coe d ((Prod.mk.inj hx).2.trans hz'eq)
        · rw [if_neg hxe] at hx
          have hxx₀ : x = x₀ :=
            congrArg DiscreteWrap.val (OnePoint.coe_eq_coe.mp ((Prod.mk.inj hx).2.trans hz'eq))
          subst hxx₀
          exact hxe hx₀
      · have hyne : y ≠ q x₀ := by
          intro hyeq
          apply hyz
          refine ⟨x₀, ?_⟩
          dsimp only [emb]
          rw [if_neg hx₀, hyeq]
          rfl
        refine ⟨({q x₀}ᶜ) ×ˢ {((d : DiscreteWrap X) : Z)}, ?_,
          isClosed_singleton.isOpen_compl.prod hsingle_open, ⟨hyne, rfl⟩⟩
        rintro ⟨y', z'⟩ ⟨hy', hz'⟩ ⟨x, hx⟩
        have hz'eq : z' = ((d : DiscreteWrap X) : Z) := hz'
        dsimp only [emb] at hx
        by_cases hxe : x = sec (q x)
        · rw [if_pos hxe] at hx
          exact OnePoint.infty_ne_coe d ((Prod.mk.inj hx).2.trans hz'eq)
        · rw [if_neg hxe] at hx
          have hxx₀ : x = x₀ :=
            congrArg DiscreteWrap.val (OnePoint.coe_eq_coe.mp ((Prod.mk.inj hx).2.trans hz'eq))
          exact hy' ((Prod.mk.inj hx).1.symm.trans (congrArg q hxx₀))
  let σ : TopologicalSpace X := TopologicalSpace.induced emb inferInstance
  have hemb_ind : @Topology.IsInducing X (Y × Z) σ inferInstance emb := ⟨rfl⟩
  have hemb_emb : @Topology.IsEmbedding X (Y × Z) σ inferInstance emb := ⟨hemb_ind, hemb_inj⟩
  have hσC : @CompactSpace X σ := by
    let _ : TopologicalSpace X := σ
    refine ⟨?_⟩
    have hrc : IsCompact (Set.range emb) := hrange_cl.isCompact
    have hpre : emb ⁻¹' Set.range emb = Set.univ := Set.preimage_range emb
    rw [← hpre]
    exact hemb_ind.isCompact_preimage' hrc (fun _ hz => hz)
  have hσT2 : @T2Space X σ := by
    let _ : TopologicalSpace X := σ
    exact hemb_emb.t2Space
  have hq_cont_σ : @Continuous X Y σ σY q := by
    let _ : TopologicalSpace X := σ
    have hcomp : q = Prod.fst ∘ emb := funext fun x => (hfst_emb x).symm
    rw [hcomp]
    exact continuous_fst.comp hemb_ind.continuous
  have hσ_le_π : σ ≤ π := by
    intro W hW
    have hWopen : IsOpen (q '' W) := hq_open_img W hW
    have hpre := hq_cont_σ.isOpen_preimage (q '' W) hWopen
    rwa [hinv_pre W hW] at hpre
  refine ⟨σ, hσC, hσT2, hσ_le_π.trans (patch_le τ), ?_⟩
  intro x U hUo hxU
  obtain ⟨s, hsn, hsU, hsc⟩ :=
    @LocallyCompactSpace.local_compact_nhds X τ hLC x U (@IsOpen.mem_nhds X τ _ _ hUo hxU)
  obtain ⟨V, hVs, hVo, hxV⟩ := (@mem_nhds_iff X τ x s).mp hsn
  let K := saturation τ s
  have hKc : @IsCompact X τ K := isCompact_saturation hsc
  have hKs : IsSaturated τ K := isSaturated_saturation τ s
  have hVK : V ⊆ K := hVs.trans (subset_saturation τ s)
  have hKU : K ⊆ U := saturation_subset_of_isOpen hUo hsU
  have hKc_open_π : @IsOpen X π Kᶜ :=
    TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨by simpa using hKc, by simpa using hKs⟩)
  have hKcl_σ : @IsClosed X σ K := by
    let _ : TopologicalSpace X := σ
    rw [← isOpen_compl_iff]
    exact hσ_le_π Kᶜ hKc_open_π
  exact ⟨V, hVo, hxV, (@closure_minimal X σ V K hVK hKcl_σ).trans hKU⟩

end PatchAndConverse

section T0Uniqueness

lemma eq_patchTopology_of_t0_beta {X : Type} {τ σ : TopologicalSpace X}
    (hT0 : @T0Space X τ) (hb : IsBetaStructure τ σ) : σ = patchTopology τ := by
  have h1 : σ ≤ patchTopology τ := by
    apply le_generateFrom
    rintro U (hUo | ⟨hUc, hUsat⟩)
    · exact hb.2.2.1 U hUo
    · have hcl : @IsClosed X σ Uᶜ := isClosed_of_isCompact_isSaturated hb hUc hUsat
      let _ : TopologicalSpace X := σ
      simpa using hcl.isOpen_compl
  have hLC : @LocallyCompactSpace X τ := (compact_and_locallyCompact_of_beta hb).2
  have hT2p : @T2Space X (patchTopology τ) := by
    let _ : TopologicalSpace X := patchTopology τ
    refine ⟨fun x y hne => ?_⟩
    have hnot : ¬ (SpecLe τ x y ∧ SpecLe τ y x) := by
      rintro ⟨hxy, hyx⟩
      apply hne
      let _ : TopologicalSpace X := τ
      have hinsep : Inseparable x y := by
        rw [inseparable_iff_forall_isOpen]
        intro U hUo
        exact ⟨hxy U hUo, hyx U hUo⟩
      exact hinsep.eq
    exact patch_sep_of_not_equiv τ hLC hnot
  have h2 : patchTopology τ ≤ σ := by
    intro U hUσ
    have hcl : @IsClosed X σ Uᶜ := by
      let _ : TopologicalSpace X := σ
      exact hUσ.isClosed_compl
    have hcptσ : @IsCompact X σ Uᶜ := by
      let _ : TopologicalSpace X := σ
      have _ : CompactSpace X := hb.1
      exact hcl.isCompact
    have hcptp : @IsCompact X (patchTopology τ) Uᶜ := cpt_transfer h1 hcptσ
    have hclp : @IsClosed X (patchTopology τ) Uᶜ := by
      let _ : TopologicalSpace X := patchTopology τ
      exact hcptp.isClosed
    let _ : TopologicalSpace X := patchTopology τ
    simpa using hclp.isOpen_compl
  exact le_antisymm h1 h2

end T0Uniqueness

end OMA.P_mo_348574_c3

open OMA.S_mo_348574_c3 OMA.P_mo_348574_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_348574_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X τ
    constructor
    · rintro ⟨σ, hb⟩
      have h1 := compact_and_locallyCompact_of_beta hb
      exact ⟨h1.1, h1.2, isCoherent_of_beta hb, quasiSober_of_beta hb⟩
    · rintro ⟨hC, hLC, hCoh, hQS⟩
      exact exists_beta_of_stablyCompact τ hC hLC hCoh hQS
  · intro X τ σ
    constructor
    · intro hb
      exact ⟨hb.1, hb.2.1, isClosedPreorder_specLe_of_beta hb, eq_upperTopology_of_beta hb⟩
    · rintro ⟨hC, hT, hr, hτ⟩
      rw [hτ]
      exact beta_of_closedPreorder_upper hC hT hr
  · intro X σ r hC hT hr
    exact ⟨beta_of_closedPreorder_upper hC hT hr, specLe_upperTopology hr⟩
  · intro X τ σ hT0 hb
    exact eq_patchTopology_of_t0_beta hT0 hb
