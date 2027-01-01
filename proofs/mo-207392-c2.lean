import OMAStatements.S_mo_207392_c2

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_207392_c2

private theorem stalk_eq_transport (X : Scheme) {x y : X} (e : x = y) :
    eqToHom (congrArg X.presheaf.stalk e) =
      X.presheaf.stalkSpecializes (specializes_of_eq e.symm) := by
  subst y
  simp

private theorem closed_of_dim_one {X : Scheme} [IsIntegral X]
    (h : topologicalKrullDim X = 1) {p : X} (hp : p ≠ genericPoint X) :
    IsClosed ({p} : Set X) := by
  letI := @specializationOrder X _
  apply closure_eq_iff_isClosed.mp
  apply Set.Subset.antisymm _ subset_closure
  intro q hq
  by_contra hn
  have hqp : q < p := lt_of_le_of_ne (specializes_iff_mem_closure.mpr hq) (by simpa using hn)
  have hpg : p < genericPoint X := lt_of_le_of_ne (genericPoint_specializes p) hp
  let E := (irreducibleSetEquivPoints (α := X)).symm
  let chain : LTSeries (TopologicalSpace.IrreducibleCloseds X) :=
    ((RelSeries.singleton _ (E (genericPoint X))).cons (E p) (E.lt_iff_lt.mpr hpg)).cons
      (E q) (E.lt_iff_lt.mpr hqp)
  have hd := Order.LTSeries.length_le_krullDim chain
  change (2 : WithBot ℕ∞) ≤ topologicalKrullDim X at hd
  rw [h] at hd
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hd

theorem OMA.solution : type_of% @OMA.S_mo_207392_c2.main := by
  intro k _ _ C C' _ _ s s' _ _ hC hC' φ hφk hφ Q hQ hfibre R hR hRK hcontains
  let i : C'.presheaf.stalk Q →+* R :=
    ((functionFieldMap φ hφ).comp (algebraMap _ _)).codRestrict R hcontains
  let b : Spec (CommRingCat.of R) ⟶ C' := Spec.map (CommRingCat.ofHom i) ≫ C'.fromSpecStalk Q
  let a : Spec (CommRingCat.of C.functionField) ⟶ C := C.fromSpecStalk (genericPoint C)
  let j := Spec.map (CommRingCat.ofHom R.subtype)
  haveI : IsProper (φ ≫ s') := hφk.symm ▸ inferInstance
  haveI : IsProper φ := IsProper.of_comp φ s'
  have hg : φ (genericPoint C) = genericPoint C' := by
    apply IsGenericPoint.eq _ (genericPoint_spec C')
    simpa [Set.image_univ, hφ.range_eq] using (genericPoint_spec C).image φ.continuous
  have sq : CommSq a j φ b := by
    constructor
    change C.fromSpecStalk (genericPoint C) ≫ φ =
      j ≫ Spec.map (CommRingCat.ofHom i) ≫ C'.fromSpecStalk Q
    have hi : CommRingCat.ofHom i ≫ CommRingCat.ofHom R.subtype =
        C'.presheaf.stalkSpecializes (genericPoint_specializes Q) ≫
          eqToHom (congrArg C'.presheaf.stalk hg.symm) ≫ φ.stalkMap (genericPoint C) := by
      apply CommRingCat.hom_ext
      rfl
    rw [← Spec.map_comp_assoc, hi, Spec.map_comp_assoc, Spec.map_comp_assoc,
      stalk_eq_transport C' hg.symm]
    simp
  have vc : ValuativeCriterion φ := by
    have h : IsProper φ := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let D : ValuativeCommSq φ :=
    { R := R, K := C.functionField, i₁ := a, i₂ := b, commSq := sq }
  have hs : sq.HasLift := vc.existence D
  let l := sq.lift
  have hl : j ≫ l = a := sq.fac_left
  have hr : l ≫ φ = b := sq.fac_right
  let P : C := l (IsLocalRing.closedPoint R)
  let f : C.presheaf.stalk P ⟶ CommRingCat.of R := Scheme.stalkClosedPointTo l
  letI : IsLocalHom f.hom := Scheme.isLocalHom_stalkClosedPointTo' l
  let t := C.presheaf.stalkSpecializes (genericPoint_specializes P)
  have ht : f ≫ CommRingCat.ofHom R.subtype = t := by
    have hmap : Spec.map (f ≫ CommRingCat.ofHom R.subtype) = Spec.map t := by
      rw [← cancel_mono (C.fromSpecStalk P), Spec.map_comp_assoc]
      change j ≫ Spec.map f ≫ C.fromSpecStalk P = _
      rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hl,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Spec.map_injective hmap
  have ht' : R.subtype.comp f.hom = algebraMap (C.presheaf.stalk P) C.functionField := by
    exact congrArg CommRingCat.Hom.hom ht
  have hle : (algebraMap (C.presheaf.stalk P) C.functionField).range ≤ R := by
    rintro x ⟨y, rfl⟩
    rw [← ht']
    exact (f.hom y).property
  have hp : P ≠ genericPoint C := by
    intro hp
    have htop : (⊤ : Subring C.functionField) ≤ R := by
      rw [hp] at hle
      apply le_trans _ hle
      intro x _
      exact ⟨x, by
        change (C.presheaf.stalkSpecializes (specializes_refl _)).hom x = x
        rw [TopCat.Presheaf.stalkSpecializes_refl]
        rfl⟩
    have hf : Function.Surjective R.subtype := fun x => ⟨⟨x, htop trivial⟩, rfl⟩
    exact IsDiscreteValuationRing.not_isField R
      (IsFractionRing.surjective_iff_isField.mp hf)
  have hclosed : IsClosed ({φ P} : Set C') := by
    simpa using φ.isClosedMap _ (closed_of_dim_one hC hp)
  have he : φ P = b (IsLocalRing.closedPoint R) := by
    exact congrArg (fun m : Spec (CommRingCat.of R) ⟶ C' => m (IsLocalRing.closedPoint R)) hr
  have hsp : φ P ⤳ Q := by
    rw [he]
    exact (IsLocalRing.specializes_closedPoint (Spec.map (CommRingCat.ofHom i)
      (IsLocalRing.closedPoint R))).map (C'.fromSpecStalk Q).continuous |>.trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  have hP : φ P = Q := by
    exact (Set.mem_singleton_iff.mp (hsp.mem_closed hclosed (Set.mem_singleton _))).symm
  letI := hfibre P hP
  refine ⟨P, hP, le_antisymm ?_ hle⟩
  have hbij := bijective_rangeRestrict_comp_of_valuationRing f.hom R.subtype ht'
  intro x hx
  obtain ⟨y, hy⟩ := hbij.2 (R.subtype.rangeRestrict ⟨x, hx⟩)
  exact ⟨y, by simpa [← ht'] using congrArg Subtype.val hy⟩
