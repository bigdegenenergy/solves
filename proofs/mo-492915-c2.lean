import OMAStatements.S_mo_492915_c2

import Mathlib.Data.Fintype.Sigma
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
open CategoryTheory CategoryTheory.Limits OMA.S_mo_492915_c2

private theorem local_of_idempotents (k R : Type) [Field k] [Ring R] [Algebra k R]
    [Module.Finite k R] [Nontrivial R]
    (h : ∀ e : R, e * e = e → e = 0 ∨ e = 1) : IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  let S := Algebra.adjoin k ({x} : Set R)
  letI : CommRing S := { (inferInstance : Ring S) with mul_comm := fun a b => mul_comm' a b }
  let a : S := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
  letI : IsArtinianRing S := isArtinian_of_tower k (inferInstance : IsArtinian k S)
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes S a
  let m := n + 1
  have hr := (hn m (by omega)).symm.trans (hn (m + m) (by omega))
  have hm : a ^ m ∈ LinearMap.range (a ^ m • LinearMap.id : S →ₗ[S] S) :=
    ⟨1, by simp [smul_eq_mul]⟩
  obtain ⟨b, hb⟩ := hr ▸ hm
  have hab : a ^ m * a ^ m * b = a ^ m := by
    simpa [pow_add, smul_eq_mul] using hb
  let e := a ^ m * b
  have he : e * e = e := by
    dsimp [e]
    linear_combination b * hab
  rcases h (e : R) (congrArg Subtype.val he) with hz | ho
  · have hz' : e = 0 := Subtype.ext hz
    have han : a ^ m = 0 := by
      calc
        a ^ m = a ^ m * e := hab.symm.trans (mul_assoc _ _ _)
        _ = 0 := by rw [hz', mul_zero]
    right
    have hnx : IsNilpotent x := ⟨m, by
      simpa using congrArg (S.val : S →ₐ[k] R) han⟩
    exact hnx.isUnit_one_sub
  · have ho' : e = 1 := Subtype.ext ho
    have hu : IsUnit a := isUnit_pow_succ_iff.mp (IsUnit.of_mul_eq_one b ho')
    exact Or.inl (hu.map S.val.toMonoidHom)

theorem OMA.solution : type_of% @OMA.S_mo_492915_c2.main := by
  classical
  intro k _ C _ _ _ _ _ hfin
  have hlocal : ∀ X : C, IsLocalRing (End X) ↔
      ¬ IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X := by
    intro X
    letI : Module.Finite k (End X) := hfin X
    constructor
    · intro h
      refine ⟨fun hz => (zero_ne_one : (0 : End X) ≠ 1) (hz.eq_of_src 0 (𝟙 X)), ?_⟩
      intro p hp
      have he : IsIdempotentElem (show End X from p) := hp
      let a : End X := p
      have ha : IsIdempotentElem a := he
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel (1 : End X) a) with hu | hu
      · exact Or.inl (sub_eq_self.mp ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha.one_sub))
      · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha)
    · rintro ⟨hn, he⟩
      letI : Nontrivial (End X) :=
        ⟨⟨0, 1, fun e => hn ((IsZero.iff_id_eq_zero X).2 e.symm)⟩⟩
      exact local_of_idempotents k (End X) he
  have smaller {X U : C} (i : U ⟶ X) (p : X ⟶ U) (hi : i ≫ p = 𝟙 U)
      (hp : p ≫ i ≠ 𝟙 X) : Module.finrank k (U ⟶ U) < Module.finrank k (X ⟶ X) := by
    letI := hfin X
    let f : (U ⟶ U) →ₗ[k] (X ⟶ X) :=
      { toFun := fun a => p ≫ a ≫ i
        map_add' := fun a b => by simp [Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun a b => by simp }
    have hf : Function.Injective f := by
      intro a b hab
      have hh := congrArg (fun u => i ≫ u ≫ p) hab
      change i ≫ (p ≫ a ≫ i) ≫ p = i ≫ (p ≫ b ≫ i) ≫ p at hh
      simpa only [Category.assoc, reassoc_of% hi, hi, Category.comp_id] using hh
    have hr : LinearMap.range f < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro hh
      obtain ⟨a, ha⟩ : 𝟙 X ∈ LinearMap.range f := hh ▸ Submodule.mem_top
      apply hp
      calc
        p ≫ i = (p ≫ i) ≫ f a := by rw [ha, Category.comp_id]
        _ = f a := by simp [f, Category.assoc, reassoc_of% hi]
        _ = 𝟙 X := ha
    simpa [LinearMap.finrank_range_of_inj hf] using Submodule.finrank_lt_finrank_of_lt hr
  refine ⟨?_, hlocal⟩
  intro X
  let d (U : C) := Module.finrank k (U ⟶ U)
  induction X using (measure d).wf.induction with
  | h X ih =>
    by_cases hz : IsZero X
    · let Y : Fin 0 → C := Fin.elim0
      have hY : IsZero (⨁ Y) := (IsZero.iff_id_eq_zero _).2 (by
        apply biproduct.hom_ext
        intro i
        exact i.elim0)
      exact ⟨0, Y, fun i => i.elim0, ⟨hz.iso hY⟩⟩
    by_cases hl : IsLocalRing (End X)
    · exact ⟨1, fun _ => X, fun _ => hl, ⟨(biproductUniqueIso (fun _ : Fin 1 => X)).symm⟩⟩
    have hn : ¬ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X :=
      fun h => hl ((hlocal X).2 ⟨hz, h⟩)
    push_neg at hn
    obtain ⟨p, hp, hp0, hp1⟩ := hn
    let q : X ⟶ X := 𝟙 X - p
    have hq : q ≫ q = q := by
      simp [q, Preadditive.sub_comp, Preadditive.comp_sub, hp]
    have hpq : p ≫ q = 0 := by simp [q, Preadditive.comp_sub, hp]
    have hqp : q ≫ p = 0 := by simp [q, Preadditive.sub_comp, hp]
    have hq1 : q ≠ 𝟙 X := fun hh => hp0 (sub_eq_self.mp hh)
    obtain ⟨U, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split X p hp
    obtain ⟨V, j, s, hj, hs⟩ := IsIdempotentComplete.idempotents_split X q hq
    obtain ⟨n, Y, hY, ⟨eY⟩⟩ := ih U (smaller i r hi (hr ▸ hp1))
    obtain ⟨m, Z, hZ, ⟨eZ⟩⟩ := ih V (smaller j s hj (hs ▸ hq1))
    have his : i ≫ s = 0 := by
      simpa [← hr, ← hs, Category.assoc, reassoc_of% hi, hj] using
        congrArg (fun a => i ≫ a ≫ s) hpq
    have hjr : j ≫ r = 0 := by
      simpa [← hr, ← hs, Category.assoc, reassoc_of% hj, hi] using
        congrArg (fun a => j ≫ a ≫ r) hqp
    let B : BinaryBicone U V := ⟨X, r, s, i, j, hi, his, hjr, hj⟩
    have hB : B.IsBilimit := isBinaryBilimitOfTotal B (by change r ≫ i + s ≫ j = _; rw [hr, hs]; dsimp [q]; abel)
    let F : WalkingPair → Type := fun b => WalkingPair.casesOn b (Fin n) (Fin m)
    let G : (b : WalkingPair) → F b → C := fun b => WalkingPair.recOn b Y Z
    letI fF (b : WalkingPair) : Fintype (F b) := by cases b <;> dsimp [F] <;> infer_instance
    letI hGb (b : WalkingPair) : HasBiproduct (G b) := by
      cases b
      · exact inferInstanceAs (HasBiproduct Y)
      · exact inferInstanceAs (HasBiproduct Z)
    let E : (b : WalkingPair) → pairFunction U V b ≅ @biproduct _ _ _ _ (G b) (hGb b) := by
      intro b
      cases b
      · exact eY
      · exact eZ
    letI : Fintype (Σ b, F b) := @Sigma.instFintype WalkingPair F fF fintypeWalkingPair
    let P (A : C) := IsLocalRing (End A)
    have hG (b : WalkingPair) (a : F b) : P (G b a) := by
      cases b
      · exact hY a
      · exact hZ a
    let T : Fin (Fintype.card (Σ b, F b)) ≃ (Σ b, F b) := (Fintype.equivFin _).symm
    let GG : (Σ b, F b) → C := fun t => G t.1 t.2
    letI : HasBiproductsOfShape (Fin (Fintype.card (Σ b, F b))) C := HasFiniteBiproducts.out _
    letI hshape : HasBiproductsOfShape (Σ b, F b) C := hasBiproductsOfShape_of_equiv C T.symm
    letI hsum : HasBiproduct GG := hshape.has_biproduct GG
    let W := fun t => G (T t).1 (T t).2
    refine ⟨_, W, ?_, ⟨?_⟩⟩
    · intro t
      exact hG (T t).1 (T t).2
    · exact (biproduct.uniqueUpToIso _ (B.toBiconeIsBilimit.symm hB)).trans
        ((biproduct.mapIso E).trans ((@biproductBiproductIso C _ _ WalkingPair F G hGb (by infer_instance)).trans
          (@biproduct.whiskerEquiv _ _ C _ _ GG W T.symm
            (fun t => eqToIso (congrArg GG (T.apply_symm_apply t))) hsum (by infer_instance))))
