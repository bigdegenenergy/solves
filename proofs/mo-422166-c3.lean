import OMAStatements.S_mo_422166_c3

namespace OMA.P_mo_422166_c3

open CategoryTheory MonoidalCategory OMA.S_mo_422166_c3

universe v w u z

section Lift
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type z} [Category.{w} D] {F : D ⥤ C} (L : ObjectLift F)

theorem closed_of_compatible {s : MonoidalCategoryStruct D}
    (h : L.CompatibleStruct s) : L.Closed := by
  obtain ⟨ht, hu, d, hμ, hε⟩ := h
  cases L with
  | mk tensor unit μ ε =>
    cases s with
    | mk t wl wr th i a l r =>
      change t = tensor at ht
      change i = unit at hu
      subst t
      subst i
      have eμ := eq_of_heq hμ
      have eε := eq_of_heq hε
      letI : MonoidalCategoryStruct D := ⟨tensor, wl, wr, th, unit, a, l, r⟩
      constructor
      · intro X X' Y Y' f g
        refine ⟨f ⊗ₘ g, ?_⟩
        have hd := d.tensorHom_eq f g
        rw [eμ] at hd
        exact hd
      · intro X Y Z
        refine ⟨α_ X Y Z, Iso.ext ?_⟩
        have hd := d.associator_eq X Y Z
        rw [eμ] at hd
        exact hd
      · intro X
        refine ⟨λ_ X, Iso.ext ?_⟩
        have hd := d.leftUnitor_eq X
        rw [eμ, eε] at hd
        exact hd
      · intro X
        refine ⟨ρ_ X, Iso.ext ?_⟩
        have hd := d.rightUnitor_eq X
        rw [eμ, eε] at hd
        exact hd

variable [F.Faithful]

theorem compatible_struct_unique {s t : MonoidalCategoryStruct D}
    (hs : L.CompatibleStruct s) (ht : L.CompatibleStruct t) : s = t := by
  obtain ⟨hsT, hsU, ds, hsμ, hsε⟩ := hs
  obtain ⟨htT, htU, dt, htμ, htε⟩ := ht
  cases s with
  | mk tensor wl wr th unit a l r =>
    cases t with
    | mk tensor' wl' wr' th' unit' a' l' r' =>
      have hT : tensor' = tensor := htT.trans hsT.symm
      have hU : unit' = unit := htU.trans hsU.symm
      subst tensor'
      subst unit'
      have hμ := eq_of_heq (hsμ.trans htμ.symm)
      have hε := eq_of_heq (hsε.trans htε.symm)
      let ss : MonoidalCategoryStruct D := ⟨tensor, wl, wr, th, unit, a, l, r⟩
      let tt : MonoidalCategoryStruct D := ⟨tensor, wl', wr', th', unit, a', l', r'⟩
      have hwl : @wl = @wl' := by
        funext X Y Z f
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.whiskerLeft_eq _ _ _ _ _ tt F dt X _ _ f
        rw [← hμ] at hd
        exact (@Monoidal.InducingFunctorData.whiskerLeft_eq _ _ _ _ _ ss F ds X _ _ f).trans hd.symm
      have hwr : @wr = @wr' := by
        funext X Y f Z
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.whiskerRight_eq _ _ _ _ _ tt F dt _ _ f Z
        rw [← hμ] at hd
        exact (@Monoidal.InducingFunctorData.whiskerRight_eq _ _ _ _ _ ss F ds _ _ f Z).trans hd.symm
      have hth : @th = @th' := by
        funext X X' Y Y' f g
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.tensorHom_eq _ _ _ _ _ tt F dt _ _ _ _ f g
        rw [← hμ] at hd
        exact (@Monoidal.InducingFunctorData.tensorHom_eq _ _ _ _ _ ss F ds _ _ _ _ f g).trans hd.symm
      have ha : a = a' := by
        funext X Y Z
        apply Iso.ext
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.associator_eq _ _ _ _ _ tt F dt X Y Z
        rw [← hμ] at hd
        exact (@Monoidal.InducingFunctorData.associator_eq _ _ _ _ _ ss F ds X Y Z).trans hd.symm
      have hl : l = l' := by
        funext X
        apply Iso.ext
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.leftUnitor_eq _ _ _ _ _ tt F dt X
        rw [← hμ, ← hε] at hd
        exact (@Monoidal.InducingFunctorData.leftUnitor_eq _ _ _ _ _ ss F ds X).trans hd.symm
      have hr : r = r' := by
        funext X
        apply Iso.ext
        apply F.map_injective
        have hd := @Monoidal.InducingFunctorData.rightUnitor_eq _ _ _ _ _ tt F dt X
        rw [← hμ, ← hε] at hd
        exact (@Monoidal.InducingFunctorData.rightUnitor_eq _ _ _ _ _ ss F ds X).trans hd.symm
      cases hwl
      cases hwr
      cases hth
      cases ha
      cases hl
      cases hr
      rfl

theorem compatible_unique {m n : MonoidalCategory D}
    (hm : L.Compatible m) (hn : L.Compatible n) : m = n := by
  have h := compatible_struct_unique L hm hn
  cases m
  cases n
  cases h
  rfl

noncomputable abbrev liftedStruct (h : L.Closed) : MonoidalCategoryStruct D where
  tensorObj := L.tensor
  tensorUnit := L.unit
  tensorHom f g := Classical.choose (h.tensor f g)
  whiskerLeft X _ _ f := Classical.choose (h.tensor (𝟙 X) f)
  whiskerRight f Y := Classical.choose (h.tensor f (𝟙 Y))
  associator X Y Z := Classical.choose (h.assoc X Y Z)
  leftUnitor X := Classical.choose (h.left X)
  rightUnitor X := Classical.choose (h.right X)

noncomputable def inducingData (h : L.Closed) :
    letI := liftedStruct L h
    Monoidal.InducingFunctorData F := by
  letI := liftedStruct L h
  refine {
    μIso := L.μ
    εIso := L.ε
    tensorHom_eq := ?_
    whiskerLeft_eq := ?_
    whiskerRight_eq := ?_
    associator_eq := ?_
    leftUnitor_eq := ?_
    rightUnitor_eq := ?_ }
  · intro X Y Y' f
    refine (Classical.choose_spec (h.tensor (𝟙 X) f)).trans ?_
    rw [ObjectLift.tensorImage, F.map_id, id_tensorHom]
  · intro X X' f Y
    refine (Classical.choose_spec (h.tensor f (𝟙 Y))).trans ?_
    rw [ObjectLift.tensorImage, F.map_id, tensorHom_id]
  · intro X X' Y Y' f g
    exact Classical.choose_spec (h.tensor f g)
  · intro X Y Z
    exact congrArg Iso.hom (Classical.choose_spec (h.assoc X Y Z))
  · intro X
    exact congrArg Iso.hom (Classical.choose_spec (h.left X))
  · intro X
    exact congrArg Iso.hom (Classical.choose_spec (h.right X))

theorem criterion :
    L.Closed ↔ ∃! m : MonoidalCategory D, L.Compatible m ∧ Strong F m := by
  constructor
  · intro h
    letI := liftedStruct L h
    let d := inducingData L h
    let m := Monoidal.induced F d
    have hc : L.Compatible m := ⟨rfl, rfl, d, HEq.rfl, HEq.rfl⟩
    exact ⟨m, ⟨hc, ⟨Monoidal.fromInducedMonoidal F d⟩⟩,
      fun _ hn => compatible_unique L hn.1 hc⟩
  · rintro ⟨m, hm, _⟩
    exact closed_of_compatible L hm.1

end Lift

section IdentityComparisons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensor_refl (X Y : C) :
    Iso.refl X ⊗ᵢ Iso.refl Y = Iso.refl (X ⊗ Y) :=
  Iso.ext (id_tensorHom_id X Y)

theorem assoc_refl (X Y Z : C) :
    ((Iso.refl ((X ⊗ Y) ⊗ Z)).symm ≪≫ ((Iso.refl (X ⊗ Y)).symm ⊗ᵢ Iso.refl Z))
      ≪≫ α_ X Y Z ≪≫ ((Iso.refl X ⊗ᵢ Iso.refl (Y ⊗ Z)) ≪≫ Iso.refl (X ⊗ (Y ⊗ Z))) =
      α_ X Y Z := by
  simp [Iso.refl_symm, tensor_refl]

theorem left_refl (X : C) :
    ((Iso.refl (𝟙_ C ⊗ X)).symm ≪≫ ((Iso.refl (𝟙_ C)).symm ⊗ᵢ Iso.refl X)) ≪≫ λ_ X =
      λ_ X := by
  simp [Iso.refl_symm, tensor_refl]

theorem right_refl (X : C) :
    ((Iso.refl (X ⊗ 𝟙_ C)).symm ≪≫ (Iso.refl X ⊗ᵢ (Iso.refl (𝟙_ C)).symm)) ≪≫ ρ_ X =
      ρ_ X := by
  simp [Iso.refl_symm, tensor_refl]

end IdentityComparisons

section HilbertExample

instance : Hilbert.forget.Faithful where
  map_injective h := by
    apply LinearIsometryEquiv.ext
    intro x
    exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom) h) x

def hilbertIso {X Y : Hilbert} (e : X.carrier ≃ₗᵢ[ℂ] Y.carrier) : X ≅ Y where
  hom := e
  inv := e.symm
  hom_inv_id := by exact LinearIsometryEquiv.ext e.symm_apply_apply
  inv_hom_id := by exact LinearIsometryEquiv.ext e.apply_symm_apply

theorem hilbert_closed : hilbertLift.Closed := by
  constructor
  · intro X X' Y Y' f g
    refine ⟨TensorProduct.congrIsometry f g, ?_⟩
    simp only [ObjectLift.tensorImage, hilbertLift, Iso.refl_inv, Iso.refl_hom,
      Category.id_comp, Category.comp_id]
    apply (finiteComplex.ι).map_injective
    apply ModuleCat.hom_ext
    rfl
  · intro X Y Z
    refine ⟨hilbertIso (TensorProduct.assocIsometry ℂ X.carrier Y.carrier Z.carrier), Iso.ext ?_⟩
    exact congrArg Iso.hom (assoc_refl (Hilbert.forget.obj X) (Hilbert.forget.obj Y) (Hilbert.forget.obj Z)).symm
  · intro X
    refine ⟨hilbertIso (TensorProduct.lidIsometry ℂ X.carrier), Iso.ext ?_⟩
    exact congrArg Iso.hom (left_refl (Hilbert.forget.obj X)).symm
  · intro X
    refine ⟨hilbertIso (TensorProduct.ridIsometry ℂ X.carrier), Iso.ext ?_⟩
    exact congrArg Iso.hom (right_refl (Hilbert.forget.obj X)).symm

end HilbertExample

def constantLift (b : Bool) : ObjectLift constantForget where
  tensor X _ := X
  unit := b
  μ _ _ := Iso.refl _
  ε := Iso.refl _

theorem constant_closed (b : Bool) : (constantLift b).Closed := by
  constructor
  · intro X X' Y Y' f g
    exact ⟨f, Subsingleton.elim _ _⟩
  · intro X Y Z
    exact ⟨Iso.refl _, Iso.ext (Subsingleton.elim _ _)⟩
  · intro X
    exact ⟨InducedCategory.isoMk (Iso.refl _), Iso.ext (Subsingleton.elim _ _)⟩
  · intro X
    exact ⟨Iso.refl _, Iso.ext (Subsingleton.elim _ _)⟩

theorem nonunique :
    ∃ m n : MonoidalCategory TwoObjects,
      Strong constantForget m ∧ Strong constantForget n ∧
      m.toMonoidalCategoryStruct.tensorUnit ≠ n.toMonoidalCategoryStruct.tensorUnit := by
  obtain ⟨m, hm, _⟩ := (criterion (constantLift false)).mp (constant_closed false)
  obtain ⟨n, hn, _⟩ := (criterion (constantLift true)).mp (constant_closed true)
  have em : m.toMonoidalCategoryStruct.tensorUnit = false := hm.1.2.1
  have en : n.toMonoidalCategoryStruct.tensorUnit = true := hn.1.2.1
  exact ⟨m, n, hm.2, hn.2, fun e => Bool.noConfusion (em.symm.trans (e.trans en))⟩

end OMA.P_mo_422166_c3

open OMA.P_mo_422166_c3 OMA.S_mo_422166_c3

theorem OMA.solution : type_of% @OMA.S_mo_422166_c3.main := by
  refine ⟨?_, ?_, inferInstance, (criterion hilbertLift).mp hilbert_closed, nonunique⟩
  · intro C c mc D d F faithful L
    exact criterion L
  · intro C c D obj P hP
    unfold rawForget
    infer_instance
