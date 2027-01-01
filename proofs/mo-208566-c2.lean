import OMAStatements.S_mo_208566_c2

open OMA.S_mo_208566_c2
open ProfiniteGrp.ProfiniteCompletion CategoryTheory InfiniteGalois

private theorem lift_apply_eta {G : GrpCat} {P : ProfiniteGrp}
    (f : G ⟶ GrpCat.of P) (n : G) : lift f (etaFn G n) = f n :=
  congrArg (fun g : G ⟶ GrpCat.of P => g n) (lift_eta f)

theorem OMA.solution : type_of% @OMA.S_mo_208566_c2.main := by
  classical
  let G := GrpCat.of (Multiplicative ℤ)
  constructor
  · let P := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
    let f : G ⟶ GrpCat.of P :=
      GrpCat.ofHom (Int.castAddHom (ZMod 2)).toMultiplicative
    intro h
    have hh := congrArg (fun x : profiniteIntegers => lift f x) h
    change lift f (etaFn G (Multiplicative.ofAdd (1 : ℤ))) = lift f 1 at hh
    have hh' : f (Multiplicative.ofAdd (1 : ℤ)) = 1 :=
      (lift_apply_eta f _).symm.trans (hh.trans (map_one (lift f).hom))
    have he : ((1 : ℤ) : ZMod 2) = 0 := congrArg Multiplicative.toAdd hh'
    exact one_ne_zero (Int.cast_one.trans he)
  · intro K L _ _ _ _ Kur _ e σ hσ
    let P := profiniteGalGrp K L
    let f : G ⟶ GrpCat.of P := GrpCat.ofHom (zpowersHom (Gal(L/K)) σ)
    let F := lift f
    let r : Gal(L/K) →* profiniteIntegers :=
      e.toMonoidHom.comp (AlgEquiv.restrictNormalHom Kur)
    have hr : Continuous r :=
      e.continuous.comp (restrictNormalHom_continuous Kur)
    have hF : Continuous F := F.hom.continuous
    have hleft : Function.LeftInverse r F := by
      intro x
      refine DenseRange.induction_on (denseRange G) x
        (isClosed_eq (hr.comp hF) continuous_id) ?_
      intro n
      change r (F (etaFn G n)) = etaFn G n
      rw [show F (etaFn G n) = f n from lift_apply_eta f n]
      change r (σ ^ (Multiplicative.toAdd (show Multiplicative ℤ from n))) = (eta G) n
      rw [map_zpow, show r σ = frobeniusGenerator from hσ]
      exact (MonoidHom.apply_mint _ (eta G).hom n).symm
    let C : ClosedSubgroup Gal(L/K) :=
      ⟨F.hom.toMonoidHom.range, (isCompact_range hF).isClosed⟩
    have hsub : Subgroup.zpowers σ ≤ C.toSubgroup := by
      intro τ hτ
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
      exact ⟨etaFn G (Multiplicative.ofAdd n), lift_apply_eta f _⟩
    have hfix : (IntermediateField.fixedField (Subgroup.zpowers σ)).fixingSubgroup ≤
        C.toSubgroup := by
      have hC := fixingSubgroup_fixedField C
      rw [← hC]
      exact IntermediateField.fixingSubgroup_antitone (IntermediateField.fixedField_antitone hsub)
    suffices hs : (Kur ⊔ IntermediateField.fixedField (Subgroup.zpowers σ)).fixingSubgroup =
        (⊤ : IntermediateField K L).fixingSubgroup by
      simpa only [fixedField_fixingSubgroup] using congrArg IntermediateField.fixedField hs
    rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_top]
    apply le_antisymm _ bot_le
    intro τ hτ
    rw [Subgroup.mem_bot]
    obtain ⟨x, rfl⟩ := hfix hτ.2
    have hτK : (F.hom.toMonoidHom x : Gal(L/K)) ∈ Kur.fixingSubgroup := hτ.1
    have hk : AlgEquiv.restrictNormalHom Kur (F x) = 1 :=
      (show (F.hom.toMonoidHom x : Gal(L/K)) ∈
        (AlgEquiv.restrictNormalHom Kur).ker from Kur.restrictNormalHom_ker ▸ hτK)
    have hr1 : r (F x) = 1 := by
      change e (AlgEquiv.restrictNormalHom Kur (F x)) = 1
      exact (congrArg e hk).trans (map_one e)
    have hx : x = 1 := (hleft x).symm.trans hr1
    change F x = 1
    exact (congrArg (fun y => F y) hx).trans (map_one F.hom)
