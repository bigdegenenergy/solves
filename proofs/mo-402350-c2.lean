import OMAStatements.S_mo_402350_c2

open OMA.S_mo_402350_c2 Matrix
open scoped BigOperators ComplexOrder

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_402350_c2.main := by
  classical
  intro n d a b hcard hind hdim
  have hc : Fintype.card (Cell a) = d + Fintype.card (Cell b) := by
    simpa [Cell, Fintype.card_sigma] using hcard
  have he : Nonempty (Retain a b) :=
    (Function.Embedding.nonempty_iff_card_le).2 (by omega)
  have ho : Nonempty (Orders a b d) := by
    refine ⟨fun e => Fintype.equivOfCardEq ?_⟩
    have hr : Fintype.card (Set.range e) = Fintype.card (Cell b) :=
      Fintype.card_congr (Equiv.ofInjective e e.injective).symm
    have hs := Fintype.card_subtype_compl (p := fun x => x ∈ Set.range e)
    rw [Fintype.card_fin]
    change Fintype.card ((Set.range e)ᶜ : Set (Cell a)) =
      Fintype.card (Cell a) - Fintype.card (Set.range e) at hs
    rw [hs, hc, hr, Nat.add_sub_cancel]
  have hind' : LinearIndependent ℂ (fun S : SSYT b => tab b S.val) := by
    apply LinearIndependent.of_comp (schur b).subtype
    exact hind
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hind' hdim.symm
  have hb (S : SSYT b) : B S = tab b S.val := by simp [B]
  have hm (c : SSYT b → ℂ) :
      columns b *ᵥ c = ∑ S : SSYT b, c S • (columns b).col S := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hi : Function.Injective (columns b).mulVec :=
    Matrix.mulVec_injective_iff.mpr hind
  have hg : IsUnit (gram b).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (gram b).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    apply hi
    rw [Matrix.mulVec_zero]
    exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hv
  have hx (c : SSYT b → ℂ) : extract b *ᵥ (columns b *ᵥ c) = c := by
    rw [extract, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change ((gram b)⁻¹ * gram b) *ᵥ c = c
    rw [Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec]
  have ht (v : schur b) (c : SSYT b → ℂ) :
      v = ∑ S : SSYT b, c S • tab b S.val ↔ c = extract b *ᵥ v.val := by
    have hsum (z : SSYT b → ℂ) :
        (∑ S : SSYT b, z S • tab b S.val : schur b).val = columns b *ᵥ z := by
      rw [hm]
      change (schur b).subtype (∑ S : SSYT b, z S • tab b S.val) = _
      simp only [map_sum, map_smul]
      rfl
    have hv : v = ∑ S : SSYT b, B.repr v S • tab b S.val := by
      simpa only [hb] using (B.sum_repr v).symm
    constructor
    · intro h
      have hs := congrArg Subtype.val h
      rw [hsum] at hs
      rw [hs, hx]
    · intro h
      have hs := congrArg Subtype.val hv
      rw [hsum] at hs
      rw [hs, hx] at h
      simpa only [h] using hv
  have hcol (U : Filling b) : (straighten b).col U = extract b *ᵥ (tab b U).val := rfl
  refine ⟨he, ho, ?_, hg, ?_, fun φ T c => ht _ _, ?_⟩
  · intro f o o' w
    have hEval (e : Retain a b) (U : Filling a) : evaluate f o e U = evaluate f o' e U := by
      symm
      let v : Fin d → Fin n → ℂ := fun i => Pi.single (U (o e i).val) (1 : ℂ)
      let σ := (o' e).trans (o e).symm
      have hs : v ∘ σ = fun i => Pi.single (U (o' e i).val) (1 : ℂ) := by
        funext i
        simp [v, σ]
      simpa only [hs, evaluate, v] using f.prop σ v
    simp only [contract, hEval]
  · intro U c
    rw [hcol]
    exact ht _ _
  · intro f o w T c
    rw [ht]
    suffices extract b *ᵥ (contract f o w (tab a T.val)).val = coefficients f o w T by rw [this]
    let L := Matrix.mulVecLin (extract b)
    change L (contract f o w (tab a T.val)).val = _
    simp only [contract, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_smul, coefficients]
    change L ((schur b).subtype (∑ U : Filling a, ∑ e : Retain a b,
      (young a U T.val * (w e * evaluate f o e U)) • tab b (U ∘ e))) = _
    simp only [map_sum, map_smul]
    rfl
