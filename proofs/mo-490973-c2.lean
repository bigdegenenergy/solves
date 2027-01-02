import OMAStatements.S_mo_490973_c2

open CategoryTheory SSet Simplicial
open OMA.S_mo_490973_c2

private theorem realizesLocalization {C L : Type} [SmallCategory C] [Groupoid.{0} L]
    (q : C ⥤ L) (W : MorphismProperty C) [q.IsLocalization W] : Realizes q := by
  intro T _
  letI := Localization.full_whiskeringLeft q W T
  letI := Localization.faithful_whiskeringLeft q W T
  refine { essSurj := ⟨?_⟩ }
  intro F
  have hF : W.IsInvertedBy F := fun _ _ f _ => inferInstance
  exact ⟨Localization.lift F hF q, ⟨Localization.fac F hF q⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_490973_c2.main := by
  constructor
  · intro X
    let C := hoFunctor.obj X
    let W : MorphismProperty C := ⊤
    letI : Groupoid W.Localization := Localization.groupoid
    refine ⟨Grpd.of W.Localization, W.Q, realizesLocalization W.Q W, ?_⟩
    intro K
    let V := MorphismProperty.isomorphisms K
    constructor
    · exact realizesLocalization (W.Q.prod (𝟭 K)) (W.prod V)
    · exact realizesLocalization ((𝟭 K).prod W.Q) (V.prod W)
  · let A := Multiplicative (ZMod 2)
    let act : MulAction A PUnit :=
      { smul := fun _ _ => PUnit.unit
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    letI : MulAction A PUnit := act
    let B := Vertex A PUnit PUnit
    letI : Groupoid B :=
      { barCategory A PUnit PUnit with
        inv := fun f => ⟨f.val⁻¹, rfl, rfl⟩
        inv_comp := fun f => Subtype.ext (mul_inv_cancel f.val)
        comp_inv := fun f => Subtype.ext (inv_mul_cancel f.val) }
    let e : hoFunctor.obj (bar A PUnit PUnit) ≌ B :=
      Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of B))
    let q := e.functor
    letI : q.IsEquivalence := e.isEquivalence_functor
    refine ⟨A, inferInstance, PUnit, PUnit, act, act, Grpd.of B, q, ?_, ?_⟩
    · intro T _
      change ((Functor.whiskeringLeft _ _ T).obj q).IsEquivalence
      infer_instance
    · intro epi
      let b : B := ⟨PUnit.unit, PUnit.unit⟩
      have hb (x : B) : x = b := by cases x; rfl
      let F : B ⥤ B := 𝟭 B
      let G : B ⥤ B := (Functor.const B).obj b
      let W := (Functor.whiskeringLeft _ _ B).obj (degreeZero _ q)
      letI : W.Full := (epi B).1
      let t : W.obj F ⟶ W.obj G :=
        Discrete.natTrans (fun x => eqToHom (hb _))
      let s := W.preimage t
      let f : b ⟶ b := ⟨Multiplicative.ofAdd 1, rfl, rfl⟩
      have h := s.naturality f
      change f ≫ s.app b = s.app b ≫ 𝟙 b at h
      rw [Category.comp_id] at h
      have hf : f = 𝟙 b := (cancel_mono (s.app b)).mp (h.trans (Category.id_comp _).symm)
      have hh := congrArg Subtype.val hf
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) hh
