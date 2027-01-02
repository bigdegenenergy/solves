import OMAStatements.S_mo_316923_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open OMA.S_mo_316923_c2

private noncomputable def liftGroupIso {D : Type} [SmallCategory D] [Preadditive D]
    [HasBinaryBiproducts D] (F G : D ⥤ AddCommGrpCat.{0}) [F.Additive] [G.Additive]
    (e : F ⋙ forget AddCommGrpCat ≅ G ⋙ forget AddCommGrpCat) : F ≅ G := by
  have hn {X Y : D} (f : X ⟶ Y) (x : F.obj X) :
      e.hom.app Y (F.map f x) = G.map f (e.hom.app X x) :=
    NatTrans.naturality_apply e.hom f x
  have ha (X : D) (x y : F.obj X) :
      e.hom.app X (x + y) = e.hom.app X x + e.hom.app X y := by
    let Z := X ⊞ X
    let p : Z ⟶ X := biprod.fst
    let q : Z ⟶ X := biprod.snd
    let z : F.obj Z := F.map (biprod.inl : X ⟶ Z) x + F.map (biprod.inr : X ⟶ Z) y
    have hp : F.map p z = x := by
      simp [z, p, ← AddCommGrpCat.comp_apply, ← F.map_comp]
    have hq : F.map q z = y := by
      simp [z, q, ← AddCommGrpCat.comp_apply, ← F.map_comp]
    have hs : F.map (p + q) z = x + y := by simp [hp, hq]
    rw [← hs, hn, ← hp, ← hq, hn, hn]
    simp [hp, hq] <;> rfl
  let a (X : D) : F.obj X ≃+ G.obj X :=
    { ((e.app X).toEquiv) with map_add' := ha X }
  exact NatIso.ofComponents (fun X => (a X).toAddCommGrpIso) (by
    intro X Y f
    ext x
    exact hn f x)

private noncomputable def indHomIso {C : Type} [SmallCategory C] [Abelian C] (Z : Ind C) :
    (Ind.yoneda.op ⋙ preadditiveYoneda.obj Z) ⋙ forget AddCommGrpCat ≅
      (Ind.inclusion C).obj Z := by
  let I := Ind.inclusion C
  let e : Ind.yoneda ⋙ I ≅ yoneda := Ind.yonedaCompInclusion
  let a (X : Cᵒᵖ) :
      (Ind.yoneda.obj (unop X) ⟶ Z) ≃ (I.obj Z).obj X :=
    Ind.inclusion.fullyFaithful.homEquiv.trans ((Iso.homCongr (e.app (unop X)) (Iso.refl _)).trans yonedaEquiv)
  refine NatIso.ofComponents (fun X => (a X).toIso) ?_
  intro X Y f
  ext u
  change (Ind.yoneda.obj (unop X) ⟶ Z) at u
  change yonedaEquiv (e.inv.app (unop Y) ≫ I.map (Ind.yoneda.map f.unop ≫ u)) =
    (I.obj Z).map f (yonedaEquiv (e.inv.app (unop X) ≫ I.map u))
  rw [yonedaEquiv_naturality', I.map_comp]
  apply congrArg yonedaEquiv
  have he := e.inv.naturality f.unop
  change yoneda.map f.unop ≫ e.inv.app (unop X) =
    e.inv.app (unop Y) ≫ I.map (Ind.yoneda.map f.unop) at he
  rw [← Category.assoc, ← he, Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_316923_c2.main := by
  intro C _ _ _
  have construct (T : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [PreservesFiniteLimits T] :
      SerreConstruction T := by
    let P := T ⋙ forget AddCommGrpCat
    change _ ∧ _ ∧ _ ∧ IsFiltered (minimalPair P).FullSubcategory ∧ _ ∧ _
    letI : IsFiltered (Pairs P) := isFiltered_costructuredArrow_yoneda_of_preservesFiniteLimits P
    have quotient (A : Pairs P) :
        ∃ (B : Pairs P) (f : A ⟶ B), Epi f.left ∧ minimalPair P B := by
      let S : Set (Subobject A.left) :=
        {K | ∃ (B : Pairs P) (f : A ⟶ B), Epi f.left ∧ kernelSubobject f.left = K}
      have hS : S.Nonempty := by
        refine ⟨kernelSubobject (𝟙 A.left), A, 𝟙 A, ?_, rfl⟩
        exact inferInstanceAs (Epi (𝟙 A.left))
      obtain ⟨K, hmem, hK⟩ := wellFounded_gt.has_min S hS
      obtain ⟨B, f, hf, rfl⟩ := hmem
      refine ⟨B, f, hf, ?_⟩
      intro D g hg
      haveI : Epi (f.left ≫ g.left) := inferInstance
      have heq : kernelSubobject f.left = kernelSubobject (f.left ≫ g.left) :=
        eq_of_le_of_not_lt (kernelSubobject_comp_le f.left g.left)
          (hK _ ⟨D, f ≫ g, inferInstanceAs (Epi (f.left ≫ g.left)), rfl⟩)
      have hk : kernel.ι (f.left ≫ g.left) ≫ f.left = 0 := by
        apply (kernelSubobject_factors_iff f.left _).mp
        rw [heq]
        apply kernelSubobject_factors
        simp
      let r := Abelian.epiDesc (f.left ≫ g.left) f.left hk
      have hr : g.left ≫ r = 𝟙 _ := by
        apply (cancel_epi f.left).mp
        simpa [r, ← Category.assoc] using Abelian.comp_epiDesc (f.left ≫ g.left) f.left hk
      exact ⟨⟨r, hr, (cancel_epi g.left).mp (by simp [← Category.assoc, hr])⟩⟩
    have monic (A B : Pairs P) (hA : minimalPair P A) (f : A ⟶ B) : Mono f.left := by
      let D : Pairs P := CostructuredArrow.mk (yoneda.map (image.ι f.left) ≫ B.hom)
      let h : A ⟶ D := CostructuredArrow.homMk (factorThruImage f.left) (by
        dsimp [D]
        rw [← Functor.map_comp_assoc, image.fac]
        exact f.w)
      haveI : IsIso h.left := hA D h (inferInstanceAs (Epi (factorThruImage f.left)))
      rw [← image.fac f.left]
      exact inferInstanceAs (Mono (h.left ≫ image.ι f.left))
    have unique (A B : Pairs P) (hB : minimalPair P B) : Subsingleton (A ⟶ B) := by
      constructor
      intro f g
      let h := IsFiltered.coeqHom f g
      haveI : Mono h.left := monic _ _ hB h
      apply CostructuredArrow.hom_ext
      exact (cancel_mono h.left).mp
        (congrArg (fun t => t.left) (IsFiltered.coeq_condition f g))
    let J := (minimalPair P).ι
    have reaches (A : Pairs P) : ∃ B, Nonempty (A ⟶ J.obj B) := by
      obtain ⟨B, f, _, hB⟩ := quotient A
      exact ⟨⟨B, hB⟩, ⟨f⟩⟩
    letI := IsFiltered.of_exists_of_isFiltered_of_fullyFaithful J reaches
    letI := Functor.final_of_exists_of_isFiltered_of_fullyFaithful J reaches
    let hP := (Functor.Final.isColimitWhiskerEquiv J _).symm (Presheaf.isColimitTautologicalCocone P)
    refine ⟨quotient, unique, monic, inferInstance, ⟨hP⟩, ?_⟩
    let F := stages P
    let c := colimit.cocone (F ⋙ Ind.yoneda)
    let h := colimit.isColimit (F ⋙ Ind.yoneda)
    refine ⟨c, ⟨h⟩, ⟨?_⟩⟩
    let I := Ind.inclusion C
    let e : (F ⋙ Ind.yoneda) ⋙ I ≅ F ⋙ yoneda :=
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft F Ind.yonedaCompInclusion
    let hI := isColimitOfPreserves I h
    let hP' := (IsColimit.precomposeHomEquiv e _).symm hP
    let U := Ind.yoneda.op ⋙ preadditiveYoneda.obj c.pt
    letI : (Ind.yoneda (C := C)).Additive := Ind.yoneda.additive_of_preserves_binary_products
    letI : U.Additive := inferInstanceAs (Ind.yoneda.op ⋙ preadditiveYoneda.obj c.pt).Additive
    letI : T.Additive := T.additive_of_preserves_binary_products
    exact liftGroupIso U T (indHomIso c.pt ≪≫ hI.coconePointUniqueUpToIso hP')
  refine ⟨fun T _ _ => construct T, ?_⟩
  intro G M n _
  letI := preservesFiniteLimits_op (cohomologyGroups M n)
  exact construct (dualCohomology M n)
