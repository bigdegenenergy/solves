import OMAStatements.S_mo_283633_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_283633_c2 TypeCat

universe u

private def writer : Type u ⥤ Type u where
  obj X := ULift.{u} Bool × X
  map f := ofHom fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

private def tag (a b : ULift.{u} Bool) : ULift.{u} Bool :=
  ⟨a.down && b.down⟩

private def writerB : Bimonad (Type u) where
  toFunctor := writer
  η := { app := fun _ => ofHom fun x => (⟨true⟩, x), naturality := by intros; rfl }
  μ := { app := fun _ => ofHom fun p => (tag p.1 p.2.1, p.2.2), naturality := by intros; rfl }
  ε := { app := fun _ => ofHom fun p => p.2, naturality := by intros; rfl }
  δ := { app := fun _ => ofHom fun p => (p.1, p), naturality := by intros; rfl }
  distributive := { app := fun _ => ofHom fun p => (tag p.1 p.2.1, p.1, p.2.2), naturality := by intros; rfl }
  assoc X := by ext ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, x⟩ <;> cases a <;> cases b <;> cases c <;> rfl
  left_unit X := by rfl
  right_unit X := by ext ⟨⟨a⟩, x⟩ <;> cases a <;> rfl
  coassoc X := by rfl
  left_counit X := by rfl
  right_counit X := by rfl
  distributive_unit X := by rfl
  distributive_counit X := by rfl
  distributive_mul X := by ext ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, x⟩ <;> cases a <;> cases b <;> cases c <;> rfl
  distributive_comul X := by ext ⟨⟨a⟩, ⟨b⟩, x⟩ <;> cases a <;> cases b <;> rfl
  unit_counit X := by rfl
  mul_counit X := by rfl
  unit_comul X := by rfl
  mul_comul X := by rfl

private def identB : Bimonad (Type u) where
  toFunctor := 𝟭 _
  η := 𝟙 _
  μ := 𝟙 _
  ε := 𝟙 _
  δ := 𝟙 _
  distributive := 𝟙 _
  assoc X := by simp
  left_unit X := by simp
  right_unit X := by simp
  coassoc X := by simp
  left_counit X := by simp
  right_counit X := by simp
  distributive_unit X := by simp
  distributive_counit X := by simp
  distributive_mul X := by simp
  distributive_comul X := by simp
  unit_counit X := by simp
  mul_counit X := by simp
  unit_comul X := by simp
  mul_comul X := by simp

private theorem writer_eq : PreservesLimitsOfShape WalkingParallelPair writer.{u} := by
  constructor
  intro K
  let f := K.map WalkingParallelPairHom.left
  let g := K.map WalkingParallelPairHom.right
  suffices PreservesLimit (parallelPair f g) writer from
    preservesLimit_of_iso_diagram writer (diagramIsoParallelPair K).symm
  let i : {x // f x = g x} ⟶ _ := ofHom Subtype.val
  have w : i ≫ f = i ≫ g := by
    ext x
    exact x.property
  apply preservesLimit_of_preserves_limit_cone
    (Types.equalizerLimit (g := f) (h := g)).isLimit
  change IsLimit (writer.mapCone (Fork.ofι i w))
  refine (isLimitMapConeForkEquiv writer w).symm ?_
  apply Types.typeEqualizerOfUnique
  rintro ⟨a, x⟩ hx
  change (a, f x) = (a, g x) at hx
  have hx' : f x = g x := congrArg Prod.snd hx
  refine ⟨(a, ⟨x, hx'⟩), rfl, ?_⟩
  rintro ⟨b, y⟩ hy
  change (b, y.val) = (a, x) at hy
  have hab : b = a := congrArg Prod.fst hy
  have hxy : y.val = x := congrArg Prod.snd hy
  exact Prod.ext hab (Subtype.ext hxy)

private theorem unit_iso (B : Bimonad (Type u)) [PreservesFiniteLimits B.toFunctor]
    [PreservesFiniteColimits B.toFunctor] : IsIso B.η := by
  classical
  haveI (X : Type u) : IsIso (B.η.app X) := by
    apply (isIso_iff_bijective _).2
    constructor
    · intro a b h
      exact (types_congr_hom (B.unit_counit X) a).symm.trans
        ((congrArg (B.ε.app X) h).trans (types_congr_hom (B.unit_counit X) b))
    · intro y
      let x := B.ε.app X y
      let A := PUnit.{u+1}
      let C := {z : X // z ≠ x}
      let i : A ⟶ X := ofHom fun _ => x
      let j : C ⟶ X := ofHom Subtype.val
      have hc : Nonempty (IsColimit (BinaryCofan.mk i j)) := by
        apply (Types.binaryCofan_isColimit_iff _).2
        have hi : Function.Injective (fun _ : A => x) := by
          intro a b _
          exact Subsingleton.elim a b
        refine ⟨hi, Subtype.val_injective, eq_compl_iff_isCompl.1 ?_⟩
        change Set.range i = (Set.range j)ᶜ
        ext z
        change (∃ a : A, x = z) ↔ ¬ (∃ b : C, b.val = z)
        constructor
        · rintro ⟨_, hz⟩ ⟨b, hb⟩
          exact b.property (hb.trans hz.symm)
        · intro hz
          by_contra hn
          exact hz ⟨⟨z, Ne.symm (fun h => hn ⟨PUnit.unit, h⟩)⟩, rfl⟩
      have hp := mapIsColimitOfPreservesOfIsColimit B.toFunctor i j hc.some
      have hr := ((Types.binaryCofan_isColimit_iff _).1 ⟨hp⟩).2.2
      change IsCompl (Set.range (B.map i)) (Set.range (B.map j)) at hr
      have hy : y ∈ Set.range (B.map i) ∨ y ∈ Set.range (B.map j) := by
        rw [eq_compl_iff_isCompl.2 hr]
        exact (em _).symm
      rcases hy with ⟨a, ha_y⟩ | ⟨b, hb⟩
      · let h := Types.isTerminalEquivUnique (B.obj A)
            (Types.isTerminalPUnit.isTerminalObj B.toFunctor)
        have ha : a = B.η.app A PUnit.unit := h.uniq a |>.trans (h.uniq _).symm
        refine ⟨x, ?_⟩
        exact (types_congr_hom (B.η.naturality i) PUnit.unit).trans
          ((congrArg (B.map i) ha).symm.trans ha_y)
      · exfalso
        apply (B.ε.app C b).property
        exact (types_congr_hom (B.ε.naturality j) b).symm.trans (congrArg (B.ε.app X) hb)
  exact NatIso.isIso_of_isIso_app _

private theorem writer_not_iso : ¬ Nonempty (writerB.{u}.toFunctor ≅ 𝟭 (Type u)) := by
  rintro ⟨e⟩
  have he := (isIso_iff_bijective (e.hom.app (ULift.{u} Unit))).1 inferInstance
  have h : ((⟨false⟩, ⟨()⟩) : ULift Bool × ULift Unit) = (⟨true⟩, ⟨()⟩) :=
    he.1 (show (_ : ULift.{u} Unit) = _ from Subsingleton.elim _ _)
  cases h

theorem OMA.solution : type_of% @OMA.S_mo_283633_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · letI : PreservesLimitsOfShape WalkingParallelPair writerB.toFunctor := writer_eq
    exact ⟨writerB, inferInstance, inferInstance, inferInstance, writer_not_iso⟩
  · exact ⟨identB, inferInstanceAs (PreservesFiniteLimits (𝟭 _)),
      inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
  · intro B
    constructor
    · rintro ⟨h₁, h₂⟩
      exact unit_iso B
    · intro h
      let e := asIso B.η
      exact ⟨preservesFiniteLimits_of_natIso e, preservesFiniteColimits_of_natIso e⟩
  · intro B h X
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (cancel_epi (B.η.app X)).1
      simpa using B.unit_counit X
    · apply (cancel_epi (B.η.app (B.obj X))).1
      simpa using B.left_unit X
    · exact (cancel_epi (B.η.app X)).1 (B.unit_comul X)
    · apply (cancel_epi (B.η.app (B.obj X))).1
      simpa using B.distributive_unit X
