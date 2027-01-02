import OMAStatements.S_mo_347840_c3

/-!
Proof of `OMA.S_mo_347840_c3.main`.

The helper lemma `isCompact_preimage_of_isQuotientMap` adapts the Whitehead descent
argument from `mo-347840-c2` to the corestriction onto `Set.range f`.
-/

namespace OMA.P_mo_347840_c3

open scoped unitInterval

lemma urysohn_lch {B : Type*} [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
    {b : B} {F : Set B} (hF : IsClosed F) (hb : b ∉ F) :
    ∃ g : C(B, I), g b = 1 ∧ ∀ z ∈ F, g z = 0 := by
  obtain ⟨N, hN_comp, hb_int, hN_sub⟩ := exists_compact_subset hF.isOpen_compl hb
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp
  have hbN : b ∈ N := interior_subset hb_int
  have h1 : IsClosed ({(⟨b, hbN⟩ : N)} : Set N) := isClosed_singleton
  have h2 : IsClosed ({x : N | x.1 ∉ interior N}) :=
    (isOpen_interior.preimage continuous_subtype_val).isClosed_compl
  have hdisj : Disjoint ({x : N | x.1 ∉ interior N}) ({(⟨b, hbN⟩ : N)} : Set N) := by
    rw [Set.disjoint_singleton_right]
    exact fun h => h hb_int
  obtain ⟨h, hh0, hh1, hh01⟩ := exists_continuous_zero_one_of_isClosed h2 h1 hdisj
  classical
  let gfun : B → I := fun x => if hx : x ∈ N then ⟨h ⟨x, hx⟩, hh01 _⟩ else 0
  have hg_cont : Continuous gfun := by
    have hc1 : ContinuousOn gfun N := by
      have h' : Continuous (fun x : N => (⟨h x, hh01 x⟩ : I)) :=
        Continuous.subtype_mk h.continuous hh01
      rw [continuousOn_iff_continuous_domRestrict]
      exact h'.congr fun x => by simp [gfun, x.2]
    have hc2 : ContinuousOn gfun (interior N)ᶜ := by
      refine (continuousOn_const (c := (0 : I))).congr fun x hx => ?_
      by_cases hxN : x ∈ N
      · simp only [gfun, dif_pos hxN]
        exact Subtype.ext (hh0 (show (⟨x, hxN⟩ : N).1 ∉ interior N from hx))
      · simp [gfun, dif_neg hxN]
    have hunion : N ∪ (interior N)ᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ interior N
      · exact Or.inl (interior_subset hx)
      · exact Or.inr hx
    rw [← continuousOn_univ, ← hunion]
    exact hc1.union_of_isClosed hc2 hN_comp.isClosed isOpen_interior.isClosed_compl
  refine ⟨⟨gfun, hg_cont⟩, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, gfun, dif_pos hbN]
    exact Subtype.ext (hh1 rfl)
  · intro z hz
    have hzN : z ∉ N := fun h => hN_sub h hz
    simp [gfun, dif_neg hzN]

lemma equicontinuous_of_isCompact {B : Type*} [TopologicalSpace B] [LocallyCompactSpace B]
    {E : Set C(B, I)} (hE : IsCompact E) (b : B) :
    ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ ∀ g ∈ E, ∀ y ∈ W, |(g y : ℝ) - (g b : ℝ)| < 1 / 2 := by
  let Φ : C(B, I) × B → ℝ := fun p => |(p.1 p.2 : ℝ) - (p.1 b : ℝ)|
  have hΦ : Continuous Φ :=
    continuous_abs.comp
      ((continuous_subtype_val.comp continuous_eval).sub
        (continuous_subtype_val.comp ((continuous_eval_const b).comp continuous_fst)))
  have hopen : IsOpen (Φ ⁻¹' Set.Iio (1 / 2)) := isOpen_Iio.preimage hΦ
  have hsub : E ×ˢ ({b} : Set B) ⊆ Φ ⁻¹' Set.Iio (1 / 2) := by
    rintro ⟨g, y⟩ ⟨_, rfl⟩
    simp [Φ]
  obtain ⟨u, W, _, hW_open, hEu, hbW, huW⟩ :=
    generalized_tube_lemma hE isCompact_singleton hopen hsub
  exact ⟨W, hW_open, hbW (Set.mem_singleton b),
    fun g hg y hy => huW (show (g, y) ∈ u ×ˢ W from ⟨hEu hg, hy⟩)⟩

lemma clopen_closure_and_discrete_compl_of_compact_zero_fiber
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace B] [T2Space B] (f : C(A, B))
    (hE : IsCompact {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)}) :
    IsClopen (closure (Set.range f)) ∧ ∀ b, b ∉ closure (Set.range f) → IsOpen ({b} : Set B) := by
  have hdisc : ∀ b, b ∉ closure (Set.range f) → IsOpen ({b} : Set B) := by
    intro b hb
    obtain ⟨W, hW_open, hbW, hW_lt⟩ := equicontinuous_of_isCompact hE b
    let W' := W ∩ (closure (Set.range f))ᶜ
    have hW'_open : IsOpen W' := hW_open.inter isClosed_closure.isOpen_compl
    have hW'_eq : W' = {b} := by
      ext y
      constructor
      · intro hy
        by_contra hne
        have hF : IsClosed (closure (Set.range f) ∪ {y}) :=
          isClosed_closure.union isClosed_singleton
        have hbF : b ∉ closure (Set.range f) ∪ {y} := by
          simp [hb, Ne.symm hne]
        obtain ⟨g, hgb, hgF⟩ := urysohn_lch hF hbF
        have hgE : g ∈ {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)} := by
          ext a
          exact congrArg Subtype.val (hgF (f a) (Or.inl (subset_closure ⟨a, rfl⟩)))
        have hlt := hW_lt g hgE y hy.1
        have hgy : g y = 0 := hgF y (Or.inr rfl)
        rw [hgb, hgy] at hlt
        norm_num at hlt
      · rintro rfl
        exact ⟨hbW, hb⟩
    rw [← hW'_eq]
    exact hW'_open
  refine ⟨⟨isClosed_closure, ?_⟩, hdisc⟩
  rw [isOpen_iff_forall_mem_open]
  intro b hb
  obtain ⟨W, hW_open, hbW, hW_lt⟩ := equicontinuous_of_isCompact hE b
  refine ⟨W, ?_, hW_open, hbW⟩
  intro y hyW
  by_contra hy
  have hy_open : IsOpen ({y} : Set B) := hdisc y hy
  have hy_closed : IsClosed ({y} : Set B) := isClosed_singleton
  classical
  let gfun : B → I := fun x => if x = y then 1 else 0
  have hg_cont : Continuous gfun := by
    have hc1 : ContinuousOn gfun {y} :=
      (continuousOn_const (c := (1 : I))).congr fun x hx => by
        simp [gfun, Set.mem_singleton_iff.mp hx]
    have hc2 : ContinuousOn gfun ({y} : Set B)ᶜ :=
      (continuousOn_const (c := (0 : I))).congr fun x hx => by
        simp [gfun, show x ≠ y from hx]
    rw [← continuousOn_univ, ← Set.union_compl_self ({y} : Set B)]
    exact hc1.union_of_isClosed hc2 hy_closed hy_open.isClosed_compl
  let g : C(B, I) := ⟨gfun, hg_cont⟩
  have hgE : g ∈ {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)} := by
    ext a
    have hne : f a ≠ y := fun h => hy (h ▸ subset_closure ⟨a, rfl⟩)
    simp [g, gfun, hne]
  have hby : b ≠ y := fun h => hy (h ▸ hb)
  have hlt := hW_lt g hgE y hyW
  simp only [g, gfun, ContinuousMap.coe_mk, ite_true, ite_false, hby,
    Set.Icc.coe_one, Set.Icc.coe_zero] at hlt
  norm_num at hlt

lemma compact_covering_of_isClosedMap
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace B] [T2Space B] (f : C(A, B))
    (hclosed : IsClosedMap (fun g : C(B, I) => g.comp f)) :
    ∀ L ⊆ closure (Set.range f), IsCompact L → ∃ K : Set A, IsCompact K ∧ L ⊆ f '' K := by
  intro L hL_sub hL
  by_contra hno
  push Not at hno
  let E : Set C(B, I) := {g : C(B, I) | Set.MapsTo g L {x : I | x ≠ 1}}ᶜ
  have hE_closed : IsClosed E :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hL isOpen_ne).isClosed_compl
  have hIm_closed : IsClosed ((fun g : C(B, I) => g.comp f) '' E) := hclosed E hE_closed
  let z0 : C(A, I) := ContinuousMap.const A 0
  have hz0_cl : z0 ∈ closure ((fun g : C(B, I) => g.comp f) '' E) := by
    rw [mem_closure_iff]
    intro W hW_open hz0W
    have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
      (ContinuousMap.compactOpen_eq (X := A) (Y := I))
    obtain ⟨U, ⟨T, ⟨hT_fin, hT_sub⟩, rfl⟩, hz0U, hUW⟩ :=
      hbasis.isOpen_iff.mp hW_open z0 hz0W
    have hT_ex : ∀ s ∈ T, ∃ K : Set A, ∃ V : Set I,
        IsCompact K ∧ IsOpen V ∧ s = {u : C(A, I) | Set.MapsTo u K V} := by
      intro s hs
      obtain ⟨K, hK, V, hV, rfl⟩ := hT_sub hs
      exact ⟨K, V, hK, hV, rfl⟩
    choose K_s V_s hK_s hV_s hs_eq using hT_ex
    let K : Set A := ⋃ s : T, K_s s.1 s.2
    have : Finite T := hT_fin.to_subtype
    have hK_comp : IsCompact K := isCompact_iUnion fun s => hK_s s.1 s.2
    obtain ⟨b, hbL, hbK⟩ := Set.not_subset.mp (hno K hK_comp)
    have hfK_closed : IsClosed (f '' K) := (hK_comp.image f.continuous).isClosed
    obtain ⟨g, hgb, hgfK⟩ := urysohn_lch hfK_closed hbK
    have hgE : g ∈ E := by
      intro hmaps
      exact hmaps hbL hgb
    have hgfW : g.comp f ∈ W := by
      apply hUW
      rw [Set.mem_sInter]
      intro s hsT
      rw [hs_eq s hsT]
      intro a haK
      have haK' : a ∈ K := Set.mem_iUnion.mpr ⟨⟨s, hsT⟩, haK⟩
      have hga : (g.comp f) a = 0 := hgfK (f a) ⟨a, haK', rfl⟩
      have hz0s : z0 ∈ s := Set.mem_sInter.mp hz0U s hsT
      rw [hs_eq s hsT] at hz0s
      rw [hga]
      exact hz0s haK
    exact ⟨g.comp f, hgfW, g, hgE, rfl⟩
  rw [hIm_closed.closure_eq] at hz0_cl
  obtain ⟨g, hgE, hgf⟩ := hz0_cl
  apply hgE
  intro b hbL
  have hsub : closure (Set.range f) ⊆ g ⁻¹' {0} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage g.continuous)
    rintro _ ⟨a, rfl⟩
    exact congrArg (fun u : C(A, I) => u a) hgf
  have hgb0 : g b = 0 := hsub (hL_sub hbL)
  rw [hgb0]
  exact zero_ne_one

def postcompHomeomorph {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : C(A, X) ≃ₜ C(A, Y) where
  toFun g := (⟨e, e.continuous⟩ : C(X, Y)).comp g
  invFun g := (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp g
  left_inv g := by ext a; exact e.symm_apply_apply (g a)
  right_inv g := by ext a; exact e.apply_symm_apply (g a)
  continuous_toFun := ContinuousMap.continuous_postcomp ⟨e, e.continuous⟩
  continuous_invFun := ContinuousMap.continuous_postcomp ⟨e.symm, e.symm.continuous⟩

noncomputable def splitHomeomorph {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    {S : Set B} (hS : IsClopen S) : C(B, X) ≃ₜ C(S, X) × C(↑(Sᶜ), X) := by
  classical
  exact
    { toFun := fun g =>
        (g.comp ⟨Subtype.val, continuous_subtype_val⟩,
         g.comp ⟨Subtype.val, continuous_subtype_val⟩)
      invFun := fun p =>
        ⟨fun b => if hb : b ∈ S then p.1 ⟨b, hb⟩ else p.2 ⟨b, hb⟩, by
          have hc1 : ContinuousOn (fun b => if hb : b ∈ S then p.1 ⟨b, hb⟩ else p.2 ⟨b, hb⟩) S := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact p.1.continuous.congr fun x => by simp
          have hc2 : ContinuousOn (fun b => if hb : b ∈ S then p.1 ⟨b, hb⟩ else p.2 ⟨b, hb⟩) Sᶜ := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact p.2.continuous.congr fun x => by simp [dif_neg x.2]
          rw [← continuousOn_univ, ← Set.union_compl_self S]
          exact hc1.union_of_isClosed hc2 hS.isClosed hS.isOpen.isClosed_compl⟩
      left_inv := fun g => by
        ext b
        by_cases hb : b ∈ S
        · simp
        · simp
      right_inv := fun p => by
        ext x
        · simp
        · simp [dif_neg x.2]
      continuous_toFun :=
        (ContinuousMap.continuous_precomp _).prodMk (ContinuousMap.continuous_precomp _)
      continuous_invFun := by
        rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
        rintro _ ⟨L, hL, U, hU, rfl⟩
        have hLS : IsCompact ((Subtype.val : S → B) ⁻¹' L) :=
          hS.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hL
        have hLc : IsCompact ((Subtype.val : ↑(Sᶜ) → B) ⁻¹' L) :=
          hS.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.isCompact_preimage hL
        convert (ContinuousMap.isOpen_setOfPred_mapsTo hLS hU).prod
          (ContinuousMap.isOpen_setOfPred_mapsTo hLc hU) using 1
        ext ⟨p1, p2⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.MapsTo,
          ContinuousMap.coe_mk]
        constructor
        · intro h
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · simpa [dif_pos x.2] using h hx
          · simpa [dif_neg x.2] using h hx
        · rintro ⟨h1, h2⟩ b hb
          by_cases hbS : b ∈ S
          · simpa [dif_pos hbS] using h1 (show (⟨b, hbS⟩ : S) ∈ Subtype.val ⁻¹' L from hb)
          · simpa [dif_neg hbS] using h2 (show (⟨b, hbS⟩ : ↑(Sᶜ)) ∈ Subtype.val ⁻¹' L from hb) }

lemma compactSpace_continuousMap_of_discrete {D X : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace X] [CompactSpace X] :
    CompactSpace C(D, X) := by
  let e : (D → X) ≃ₜ C(D, X) :=
    { toFun := fun f => ⟨f, continuous_of_discreteTopology⟩
      invFun := fun g => g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
        rintro _ ⟨L, hL, U, hU, rfl⟩
        have hL_fin : L.Finite := hL.finite_of_discrete
        have heq : (fun f : D → X => (⟨f, continuous_of_discreteTopology⟩ : C(D, X))) ⁻¹'
            {g : C(D, X) | Set.MapsTo g L U} = ⋂ d ∈ L, (fun f : D → X => f d) ⁻¹' U := by
          ext f
          simp [Set.MapsTo]
        rw [heq]
        exact hL_fin.isOpen_biInter fun d _ => (show IsOpen U from hU).preimage (continuous_apply d)
      continuous_invFun := continuous_pi fun d => continuous_eval_const d }
  rw [← isCompact_univ_iff, ← e.surjective.range_eq]
  exact isCompact_range e.continuous

lemma isQuotientMap_of_compact_covering {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyCompactSpace B] [T2Space B] (f : C(A, B))
    (hS : IsClopen (Set.range f))
    (hCov : ∀ L ⊆ Set.range f, IsCompact L → ∃ K : Set A, IsCompact K ∧ f '' K = L) :
    Topology.IsQuotientMap (Set.rangeFactorization f) := by
  have : LocallyCompactSpace (Set.range f) :=
    hS.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨Set.rangeFactorization_surjective, fun V => ⟨fun hV => hV.preimage (f.continuous.subtype_mk _), ?_⟩⟩
  intro hpre
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨L, hL_comp, hL_nhds⟩ := exists_compact_mem_nhds x
  have hL_B : IsCompact (Subtype.val '' L) := hL_comp.image continuous_subtype_val
  have hL_sub : Subtype.val '' L ⊆ Set.range f := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  obtain ⟨K, hK_comp, hK_eq⟩ := hCov _ hL_sub hL_B
  have hf0K : Set.rangeFactorization f '' K = L := by
    apply Subtype.val_injective.image_injective
    rw [← Set.image_comp]
    exact hK_eq
  have hLV_comp : IsCompact (L ∩ V) := by
    have hcomp : IsCompact (Set.rangeFactorization f '' (K ∩ Set.rangeFactorization f ⁻¹' V)) :=
      (hK_comp.inter_right hpre).image (f.continuous.subtype_mk _)
    rwa [Set.image_inter_preimage, hf0K] at hcomp
  refine ⟨interior L ∩ (L ∩ V)ᶜ, ?_, isOpen_interior.inter hLV_comp.isClosed.isOpen_compl, ?_⟩
  · intro y hy
    exact fun hyV => hy.2 ⟨interior_subset hy.1, hyV⟩
  · exact ⟨mem_interior_iff_mem_nhds.mpr hL_nhds, fun h => hx h.2⟩

lemma isClosedEmbedding_precomp_of_compact_covering
    {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [LocallyCompactSpace B] [T2Space B] [T2Space X] (f : C(A, B))
    (hS : IsClopen (Set.range f))
    (hCov : ∀ L ⊆ Set.range f, IsCompact L → ∃ K : Set A, IsCompact K ∧ f '' K = L) :
    Topology.IsClosedEmbedding
      (fun g : C(Set.range f, X) => g.comp ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩) := by
  let f0 : C(A, Set.range f) := ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩
  have hq : Topology.IsQuotientMap f0 := isQuotientMap_of_compact_covering f hS hCov
  have hinj : Function.Injective (fun g : C(Set.range f, X) => g.comp f0) := by
    intro g1 g2 h
    ext y
    obtain ⟨a, ha⟩ := hq.surjective y
    have := congrArg (fun u : C(A, X) => u a) h
    simpa [ha] using this
  have hind : Topology.IsInducing (fun g : C(Set.range f, X) => g.comp f0) := by
    rw [Topology.isInducing_iff]
    apply le_antisymm
    · exact continuous_iff_le_induced.mp (ContinuousMap.continuous_precomp f0)
    · rw [ContinuousMap.compactOpen_eq]
      refine le_generateFrom ?_
      rintro _ ⟨L, hL, U, hU, rfl⟩
      have hL_B : IsCompact (Subtype.val '' L) := hL.image continuous_subtype_val
      have hL_sub : Subtype.val '' L ⊆ Set.range f := by
        rintro _ ⟨y, _, rfl⟩; exact y.2
      obtain ⟨K, hK_comp, hK_eq⟩ := hCov _ hL_sub hL_B
      have hf0K : f0 '' K = L := by
        apply Subtype.val_injective.image_injective
        rw [← Set.image_comp]
        exact hK_eq
      refine ⟨{u : C(A, X) | Set.MapsTo u K U}, ContinuousMap.isOpen_setOfPred_mapsTo hK_comp hU, ?_⟩
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.MapsTo]
      constructor
      · intro h y hy
        rw [← hf0K] at hy
        obtain ⟨a, haK, rfl⟩ := hy
        exact h haK
      · intro h a haK
        exact h (hf0K ▸ ⟨a, haK, rfl⟩)
  have hrange : Set.range (fun g : C(Set.range f, X) => g.comp f0) =
      {u : C(A, X) | ∀ a1 a2 : A, f0 a1 = f0 a2 → u a1 = u a2} := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩ a1 a2 h
      exact congrArg g h
    · intro hu
      choose s hs using hq.surjective
      have he : ∀ a, u (s (f0 a)) = u a := fun a => hu _ _ (hs (f0 a))
      refine ⟨⟨fun y => u (s y), ?_⟩, ContinuousMap.ext he⟩
      rw [hq.continuous_iff]
      exact u.continuous.congr fun a => (he a).symm
  have hclosed : IsClosed (Set.range (fun g : C(Set.range f, X) => g.comp f0)) := by
    rw [hrange]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a1 => isClosed_iInter fun a2 => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const a1) (continuous_eval_const a2)
  exact ⟨⟨hind, hinj⟩, hclosed⟩

lemma isCompact_preimage_of_isQuotientMap
    {A S X : Type*} [TopologicalSpace A] [TopologicalSpace S] [TopologicalSpace X]
    [LocallyCompactSpace A] [LocallyCompactSpace S] [T2Space X]
    (f0 : C(A, S)) (hf0 : Topology.IsQuotientMap f0)
    (K : Set C(A, X)) (hK : IsCompact K) :
    IsCompact ((fun g : C(S, X) => g.comp f0) ⁻¹' K) := by
  let F : Set C(A, X) := {u | ∀ a b : A, f0 a = f0 b → u a = u b}
  have hF : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (continuous_eval_const a) (continuous_eval_const b)
  let T := K ∩ F
  have : CompactSpace T := isCompact_iff_compactSpace.mp (hK.inter_right hF)
  choose s hs using hf0.surjective
  have he : ∀ (u : T) (a : A), u.val (s (f0 a)) = u.val a := fun u a =>
    u.property.2 _ _ (hs (f0 a))
  let d : T → C(S, X) := fun u => ⟨fun b => u.val (s b), by
    rw [hf0.continuous_iff]
    exact u.val.continuous.congr fun a => (he u a).symm⟩
  have hd : Continuous d := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply hf0.continuous_lift_prod_right
    have hc : Continuous fun p : T × A => p.1.val p.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact hc.congr fun p => (he p.1 p.2).symm
  have hr : (fun g : C(S, X) => g.comp f0) ⁻¹' K = Set.range d := by
    ext g
    constructor
    · intro hg
      refine ⟨⟨g.comp f0, hg, fun a b hab => congrArg g hab⟩, ?_⟩
      exact ContinuousMap.ext fun b => congrArg g (hs b)
    · rintro ⟨u, rfl⟩
      change (d u).comp f0 ∈ K
      rw [show (d u).comp f0 = u.val from ContinuousMap.ext (he u)]
      exact u.property.1
  rw [hr]
  exact isCompact_range hd

end OMA.P_mo_347840_c3

theorem OMA.solution : type_of% @OMA.S_mo_347840_c3.main := by
  open scoped unitInterval in
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ _ _ _ _ _ f
    constructor
    · intro hprop
      have hpropI : IsProperMap (fun g : C(B, I) => g.comp f) := by
        have hU := hprop (ULift I)
        let eB := OMA.P_mo_347840_c3.postcompHomeomorph (A := B) (Homeomorph.ulift (X := I))
        let eA := OMA.P_mo_347840_c3.postcompHomeomorph (A := A) (Homeomorph.ulift (X := I))
        have hcomp : (fun g : C(B, I) => g.comp f) = eA ∘ (fun g : C(B, ULift I) => g.comp f) ∘ eB.symm := by
          ext g a
          simp [eA, eB, OMA.P_mo_347840_c3.postcompHomeomorph]
        rw [hcomp]
        exact eA.isProperMap.comp (hU.comp eB.symm.isProperMap)
      have hE : IsCompact {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)} := by
        simpa [Set.preimage] using hpropI.isCompact_preimage (isCompact_singleton (x := ContinuousMap.const A (0 : I)))
      obtain ⟨hclopen_cl, hdisc_cl⟩ :=
        OMA.P_mo_347840_c3.clopen_closure_and_discrete_compl_of_compact_zero_fiber f hE
      have hcov_cl := OMA.P_mo_347840_c3.compact_covering_of_isClosedMap f hpropI.isClosedMap
      have hrange_eq : closure (Set.range f) = Set.range f := by
        apply subset_antisymm _ subset_closure
        intro b hb
        obtain ⟨K, _, hsub⟩ := hcov_cl {b} (Set.singleton_subset_iff.mpr hb) isCompact_singleton
        obtain ⟨a, _, rfl⟩ := hsub rfl
        exact ⟨a, rfl⟩
      rw [hrange_eq] at hclopen_cl hdisc_cl hcov_cl
      refine ⟨hclopen_cl, hdisc_cl, fun L hL_sub hL => ?_⟩
      obtain ⟨K, hK, hLK⟩ := hcov_cl L hL_sub hL
      refine ⟨K ∩ f ⁻¹' L, hK.inter_right (hL.isClosed.preimage f.continuous), ?_⟩
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hLK]
    · rintro ⟨hS, hD, hCov⟩ X _ _ _
      have : DiscreteTopology ↑((Set.range f)ᶜ) :=
        discreteTopology_iff_isOpen_singleton.mpr fun ⟨b, hb⟩ => by
          have : ({(⟨b, hb⟩ : ↑((Set.range f)ᶜ))} : Set ↑((Set.range f)ᶜ)) =
              Subtype.val ⁻¹' ({b} : Set B) := by
            ext x; simp [Subtype.ext_iff]
          rw [this]
          exact (hD b hb).preimage continuous_subtype_val
      have : CompactSpace C(↑((Set.range f)ᶜ), X) :=
        OMA.P_mo_347840_c3.compactSpace_continuousMap_of_discrete
      let e := OMA.P_mo_347840_c3.splitHomeomorph (X := X) hS
      let f0 : C(A, Set.range f) := ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩
      have hcomp : (fun g : C(B, X) => g.comp f) =
          (fun g : C(Set.range f, X) => g.comp f0) ∘ Prod.fst ∘ e := by
        ext g a; rfl
      rw [hcomp]
      exact (OMA.P_mo_347840_c3.isClosedEmbedding_precomp_of_compact_covering f hS hCov).isProperMap.comp
        ((isProperMap_fst_of_compactSpace (X := C(Set.range f, X)) (Y := C(↑((Set.range f)ᶜ), X))).comp e.isProperMap)
  · intro A B _ _ _ _ _ _ f hS hD hq X _ _ _ K hK
    have : LocallyCompactSpace (Set.range f) :=
      hS.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have : DiscreteTopology ↑((Set.range f)ᶜ) :=
      discreteTopology_iff_isOpen_singleton.mpr fun ⟨b, hb⟩ => by
        have : ({(⟨b, hb⟩ : ↑((Set.range f)ᶜ))} : Set ↑((Set.range f)ᶜ)) =
            Subtype.val ⁻¹' ({b} : Set B) := by
          ext x; simp [Subtype.ext_iff]
        rw [this]
        exact (hD b hb).preimage continuous_subtype_val
    have : CompactSpace C(↑((Set.range f)ᶜ), X) :=
      OMA.P_mo_347840_c3.compactSpace_continuousMap_of_discrete
    let e := OMA.P_mo_347840_c3.splitHomeomorph (X := X) hS
    let f0 : C(A, Set.range f) := ⟨Set.rangeFactorization f, f.continuous.subtype_mk _⟩
    have hcomp : (fun g : C(B, X) => g.comp f) =
        (fun g : C(Set.range f, X) => g.comp f0) ∘ Prod.fst ∘ e := by
      ext g a; rfl
    rw [hcomp, Set.preimage_comp, Set.preimage_comp]
    have h1 := OMA.P_mo_347840_c3.isCompact_preimage_of_isQuotientMap f0 hq K hK
    have h2 := (isProperMap_fst_of_compactSpace (X := C(Set.range f, X)) (Y := C(↑((Set.range f)ᶜ), X))).isCompact_preimage h1
    exact e.isProperMap.isCompact_preimage h2
  · intro A B _ _ _ _ _ _ f hcomp
    have hE : IsCompact {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)} := by
      let eB := OMA.P_mo_347840_c3.postcompHomeomorph (A := B) (Homeomorph.ulift (X := I))
      have hU := hcomp (ULift I) {ContinuousMap.const A (ULift.up (0 : I))} isCompact_singleton
      have heq : {g : C(B, I) | g.comp f = ContinuousMap.const A (0 : I)} =
          eB '' ((fun g : C(B, ULift I) => g.comp f) ⁻¹' {ContinuousMap.const A (ULift.up (0 : I))}) := by
        ext g
        constructor
        · intro hg
          refine ⟨eB.symm g, ?_, eB.apply_symm_apply g⟩
          ext a
          have h := congrArg (fun u : C(A, I) => (u a : ℝ)) hg
          simpa [eB, OMA.P_mo_347840_c3.postcompHomeomorph, Homeomorph.ulift] using h
        · rintro ⟨u, hu, rfl⟩
          ext a
          have h := congrArg (fun v : C(A, ULift I) => ((v a).down : ℝ)) hu
          simpa [eB, OMA.P_mo_347840_c3.postcompHomeomorph, Homeomorph.ulift] using h
      rw [heq]
      exact hU.image eB.continuous
    exact OMA.P_mo_347840_c3.clopen_closure_and_discrete_compl_of_compact_zero_fiber f hE
