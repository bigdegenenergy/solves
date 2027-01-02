import OMAStatements.S_mo_346179_c3
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Order

/-!
Proof of `OMA.S_mo_346179_c3.main`: simultaneous gluing of trivializing commutative ring objects
in a cocomplete symmetric monoidal preadditive category via the filtered colimit of finite tensor
products, base change of left module isomorphisms along arbitrary monoid homomorphisms, coproduct
universal property in commutative monoids, and non-vanishing under AB5, flatness, and monomorphic
unit maps.
-/

open CategoryTheory MonoidalCategory Limits MonObj OMA.S_mo_346179_c3

universe u v

namespace OMA.P_mo_346179_c3

/-! Module base change along monoid homomorphisms -/

lemma isRightTrivializedBy_of_isLeftTrivializedBy
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    (A : C) [MonObj A] (X : C) (d : ℕ)
    (h : IsLeftTrivializedBy A X d) : IsRightTrivializedBy A X d := by
  let _ : ModObj A (A ⊗ X) := leftTensorModObj A X
  let _ : ModObj A (X ⊗ A) := rightTensorModObj A X
  let _ : ModObj A (⨁ fun _ : Fin d => A) := biproductModObj A d
  have _ : IsMonHom (Iso.refl A).hom := inferInstanceAs (IsMonHom (𝟙 A))
  rcases h with ⟨e, he⟩
  refine ⟨(β_ A X).symm ≪≫ e, ⟨?_⟩⟩
  change (ModObj.ofIso (Iso.refl A) (β_ A X) (M := A) (X := A ⊗ X)).smul ≫ ((β_ A X).inv ≫ e.hom) =
    (A ◁ ((β_ A X).inv ≫ e.hom)) ≫ γ[A, ⨁ fun _ : Fin d => A]
  rw [ModObj.ofIso_smul]
  simp only [Iso.refl_inv, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
  have hsm := he.smul_hom
  change γ[A, A ⊗ X] ≫ e.hom = (A ◁ e.hom) ≫ γ[A, ⨁ fun _ : Fin d => A] at hsm
  rw [hsm]
  change (𝟙 A ⊗ₘ (β_ A X).inv) ≫ (A ◁ e.hom) ≫ γ[A, ⨁ fun _ : Fin d => A] = _
  rw [id_tensorHom]

lemma isModHom_inv {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : C} [MonObj A] {M N : C} [ModObj A M] [ModObj A N]
    (e : M ≅ N) [he : IsModHom A e.hom] : IsModHom A e.inv := by
  constructor
  change γ[A, N] ≫ e.inv = (A ◁ e.inv) ≫ γ[A, M]
  have hsm := he.smul_hom
  change γ[A, M] ≫ e.hom = (A ◁ e.hom) ≫ γ[A, N] at hsm
  calc γ[A, N] ≫ e.inv
      = (A ◁ (e.inv ≫ e.hom)) ≫ γ[A, N] ≫ e.inv := by simp
    _ = (A ◁ e.inv) ≫ ((A ◁ e.hom) ≫ γ[A, N]) ≫ e.inv := by simp
    _ = (A ◁ e.inv) ≫ (γ[A, M] ≫ e.hom) ≫ e.inv := by rw [← hsm]
    _ = (A ◁ e.inv) ≫ γ[A, M] := by simp

lemma isLeftTrivializedBy_of_monHom
    {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B) [IsMonHom f]
    (X : C) (d : ℕ) (h : IsLeftTrivializedBy A X d) :
    IsLeftTrivializedBy B X d := by
  let _ : ModObj A (A ⊗ X) := leftTensorModObj A X
  let _ : ModObj A (⨁ fun _ : Fin d => A) := biproductModObj A d
  let _ : ModObj B (B ⊗ X) := leftTensorModObj B X
  let _ : ModObj B (⨁ fun _ : Fin d => B) := biproductModObj B d
  rcases h with ⟨e, he⟩
  have he_inv : IsModHom A e.inv := isModHom_inv e
  let mulBf : B ⊗ A ⟶ B := (B ◁ f) ≫ μ[B]
  have hmulBf_one : (B ◁ η[A]) ≫ mulBf = (ρ_ B).hom := by
    dsimp [mulBf]
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one]
  have hmulBf_mul : (B ◁ μ[A]) ≫ mulBf = (α_ B A A).inv ≫ (mulBf ▷ A) ≫ mulBf := by
    dsimp [mulBf]
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, whiskerLeft_comp_assoc,
      MonObj.mul_assoc_flip]
    simp only [Category.assoc, comp_whiskerRight, tensorHom_def, whiskerLeft_comp]
    rw [associator_inv_naturality_right_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc]
  have hmulBf_left : (μ[B] ▷ A) ≫ mulBf = (α_ B B A).hom ≫ (B ◁ mulBf) ≫ μ[B] := by
    dsimp [mulBf]
    rw [← whisker_exchange_assoc, MonObj.mul_assoc,
      associator_naturality_right_assoc, whiskerLeft_comp_assoc]
  let qX : B ⊗ (A ⊗ X) ⟶ B ⊗ X := (α_ B A X).inv ≫ (mulBf ▷ X)
  let sX : B ⊗ X ⟶ B ⊗ (A ⊗ X) := B ◁ ((λ_ X).inv ≫ (η[A] ▷ X))
  let qA : B ⊗ (⨁ fun _ : Fin d => A) ⟶ ⨁ fun _ : Fin d => B :=
    ∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
      biproduct.ι (fun _ : Fin d => B) k
  let sA : (⨁ fun _ : Fin d => B) ⟶ B ⊗ (⨁ fun _ : Fin d => A) :=
    ∑ k : Fin d, biproduct.π (fun _ : Fin d => B) k ≫ (ρ_ B).inv ≫
      (B ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k))
  have hsXqX : sX ≫ qX = 𝟙 (B ⊗ X) := by
    dsimp [sX, qX]
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, hmulBf_one]
    monoidal
  have hsAqA : sA ≫ qA = 𝟙 (⨁ fun _ : Fin d => B) := by
    dsimp [sA, qA]
    rw [Preadditive.sum_comp]
    have hterm : ∀ j : Fin d,
        biproduct.π (fun _ : Fin d => B) j ≫ (ρ_ B).inv ≫
          (B ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) j)) ≫
          (∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
            biproduct.ι (fun _ : Fin d => B) k) =
        biproduct.π (fun _ : Fin d => B) j ≫ biproduct.ι (fun _ : Fin d => B) j := by
      intro j
      rw [Preadditive.comp_sum]
      have hinner : ∀ k : Fin d,
          (B ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) j)) ≫
            (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
              biproduct.ι (fun _ : Fin d => B) k =
          if j = k then (ρ_ B).hom ≫ biproduct.ι (fun _ : Fin d => B) j else 0 := by
        intro k
        rw [← whiskerLeft_comp_assoc, Category.assoc, biproduct.ι_π]
        split_ifs with hjk
        · subst hjk
          simp only [eqToHom_refl, Category.comp_id]
          rw [← Category.assoc, hmulBf_one]
        · simp
      simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Iso.inv_hom_id_assoc]
    simp_rw [Category.assoc, hterm]
    exact biproduct.total
  have hqX_coeq : (B ◁ γ[A, A ⊗ X]) ≫ qX = (α_ B A (A ⊗ X)).inv ≫ (mulBf ▷ (A ⊗ X)) ≫ qX := by
    change (B ◁ ((α_ A A X).inv ≫ (μ[A] ▷ X))) ≫ (α_ B A X).inv ≫ (mulBf ▷ X) =
      (α_ B A (A ⊗ X)).inv ≫ (mulBf ▷ (A ⊗ X)) ≫ (α_ B A X).inv ≫ (mulBf ▷ X)
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      hmulBf_mul, comp_whiskerRight, comp_whiskerRight, associator_inv_naturality_left_assoc]
    have hpent : (B ◁ (α_ A A X).inv ≫ (α_ B (A ⊗ A) X).inv) ≫ (α_ B A A).inv ▷ X =
        (α_ B A (A ⊗ X)).inv ≫ (α_ (B ⊗ A) A X).inv := by
      monoidal
    rw [← Category.assoc (B ◁ (α_ A A X).inv), ← Category.assoc _ ((α_ B A A).inv ▷ X), hpent]
    simp only [Category.assoc]
  have hqA_coeq : (B ◁ γ[A, ⨁ fun _ : Fin d => A]) ≫ qA =
      (α_ B A (⨁ fun _ : Fin d => A)).inv ≫ (mulBf ▷ (⨁ fun _ : Fin d => A)) ≫ qA := by
    change (B ◁ (∑ k : Fin d, (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫
      biproduct.ι (fun _ : Fin d => A) k)) ≫ qA = _
    have hwl : (B ◁ (∑ k : Fin d, (A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫
        biproduct.ι (fun _ : Fin d => A) k)) =
        ∑ k : Fin d, B ◁ ((A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫
          biproduct.ι (fun _ : Fin d => A) k) :=
      (tensorLeft B).map_sum _ _
    dsimp [qA]
    rw [hwl, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.comp_sum]
    have hinner : ∀ j : Fin d,
        (B ◁ ((A ◁ biproduct.π (fun _ : Fin d => A) k) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) k)) ≫
          (B ◁ biproduct.π (fun _ : Fin d => A) j) ≫ mulBf ≫ biproduct.ι (fun _ : Fin d => B) j =
        if k = j then
          (α_ B A (⨁ fun _ : Fin d => A)).inv ≫ (mulBf ▷ (⨁ fun _ : Fin d => A)) ≫
            (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫ biproduct.ι (fun _ : Fin d => B) k
        else 0 := by
      intro j
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc (f := biproduct.ι _ k) (g := biproduct.π _ j),
        biproduct.ι_π]
      split_ifs with hkj
      · subst hkj
        simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
        rw [← Category.assoc (B ◁ μ[A]), hmulBf_mul, Category.assoc, Category.assoc,
          associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]
      · simp
    simp_rw [hinner]
    simp
  have hqA_sA_inv : qA ≫ sA ≫ (B ◁ e.inv) ≫ qX = (B ◁ e.inv) ≫ qX := by
    have hstep : qA ≫ sA =
        ∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫
          (B ◁ ((ρ_ A).inv ≫ (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)))) ≫
          (α_ B A (⨁ fun _ : Fin d => A)).inv ≫ (mulBf ▷ (⨁ fun _ : Fin d => A)) := by
      dsimp [qA, sA]
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Preadditive.comp_sum]
      have hinner : ∀ j : Fin d,
          (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫ biproduct.ι (fun _ : Fin d => B) k ≫
            biproduct.π (fun _ : Fin d => B) j ≫ (ρ_ B).inv ≫
            (B ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) j)) =
          if k = j then
            (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫
              (B ◁ ((ρ_ A).inv ≫ (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)))) ≫
              (α_ B A (⨁ fun _ : Fin d => A)).inv ≫ (mulBf ▷ (⨁ fun _ : Fin d => A))
          else 0 := by
        intro j
        rw [biproduct.ι_π_assoc]
        split_ifs with hkj
        · subst hkj
          simp only [eqToHom_refl, Category.id_comp]
          congr 1
          rw [whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
            whisker_exchange]
          have htri : (B ◁ (ρ_ A).inv) ≫ (α_ B A (𝟙_ C)).inv = (ρ_ (B ⊗ A)).inv := by
            monoidal
          rw [← Category.assoc (B ◁ (ρ_ A).inv), htri, ← rightUnitor_inv_naturality_assoc]
        · simp
      simp_rw [Category.assoc, hinner]
      simp
    rw [← Category.assoc qA sA, hstep, Preadditive.sum_comp]
    have hterm : ∀ k : Fin d,
        (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫
          (B ◁ ((ρ_ A).inv ≫ (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)))) ≫
          (α_ B A (⨁ fun _ : Fin d => A)).inv ≫ (mulBf ▷ (⨁ fun _ : Fin d => A)) ≫
          (B ◁ e.inv) ≫ qX =
        (B ◁ (biproduct.π (fun _ : Fin d => A) k ≫ biproduct.ι (fun _ : Fin d => A) k ≫ e.inv)) ≫ qX := by
      intro k
      rw [← whisker_exchange_assoc (f := mulBf) (g := e.inv),
        ← associator_inv_naturality_right_assoc, ← hqX_coeq]
      simp only [← whiskerLeft_comp_assoc]
      congr 2
      have hsm := he_inv.smul_hom
      change γ[A, ⨁ fun _ : Fin d => A] ≫ e.inv = (A ◁ e.inv) ≫ γ[A, A ⊗ X] at hsm
      rw [Category.assoc, ← hsm]
      have hact : (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)) ≫
          γ[A, ⨁ fun _ : Fin d => A] = (ρ_ A).hom ≫ biproduct.ι (fun _ : Fin d => A) k := by
        change (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)) ≫
          (∑ j : Fin d, (A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫
            biproduct.ι (fun _ : Fin d => A) j) = _
        rw [Preadditive.comp_sum]
        have hinner : ∀ j : Fin d,
            (A ◁ (η[A] ≫ biproduct.ι (fun _ : Fin d => A) k)) ≫
              (A ◁ biproduct.π (fun _ : Fin d => A) j) ≫ μ[A] ≫ biproduct.ι (fun _ : Fin d => A) j =
            if k = j then (ρ_ A).hom ≫ biproduct.ι (fun _ : Fin d => A) k else 0 := by
          intro j
          rw [← whiskerLeft_comp_assoc, Category.assoc, biproduct.ι_π]
          split_ifs with hkj
          · subst hkj
            simp only [eqToHom_refl, Category.comp_id, MonObj.mul_one_assoc]
          · simp
        simp_rw [hinner]
        simp
      rw [← Category.assoc _ _ e.inv, hact]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hwlB : (∑ k : Fin d, B ◁ (biproduct.π (fun _ : Fin d => A) k ≫
        biproduct.ι (fun _ : Fin d => A) k ≫ e.inv)) =
        B ◁ (∑ k : Fin d, biproduct.π (fun _ : Fin d => A) k ≫
          biproduct.ι (fun _ : Fin d => A) k ≫ e.inv) :=
      ((tensorLeft B).map_sum _ _).symm
    simp_rw [Category.assoc, hterm, ← Preadditive.sum_comp, hwlB]
    have htot : (∑ k : Fin d, biproduct.π (fun _ : Fin d => A) k ≫
        biproduct.ι (fun _ : Fin d => A) k ≫ e.inv) = e.inv := by
      simp_rw [← Category.assoc]
      rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
    rw [htot]
  have hqX_sX_hom : qX ≫ sX ≫ (B ◁ e.hom) ≫ qA = (B ◁ e.hom) ≫ qA := by
    let u : X ⟶ A ⊗ X := (λ_ X).inv ≫ (η[A] ▷ X)
    have hqXsX : qX ≫ sX =
        (B ◁ (A ◁ u)) ≫ (α_ B A (A ⊗ X)).inv ≫ (mulBf ▷ (A ⊗ X)) := by
      dsimp [qX, sX, u]
      rw [Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
    rw [← Category.assoc qX sX, hqXsX, Category.assoc, Category.assoc,
      ← whisker_exchange_assoc (f := mulBf) (g := e.hom),
      ← associator_inv_naturality_right_assoc, ← hqA_coeq]
    rw [← whiskerLeft_comp_assoc (f := A ◁ u), ← whiskerLeft_comp_assoc (f := A ◁ u ≫ A ◁ e.hom)]
    congr 2
    rw [Category.assoc]
    have hsm := he.smul_hom
    change γ[A, A ⊗ X] ≫ e.hom = (A ◁ e.hom) ≫ γ[A, ⨁ fun _ : Fin d => A] at hsm
    rw [← hsm]
    have hu : (A ◁ u) ≫ γ[A, A ⊗ X] = 𝟙 (A ⊗ X) := by
      change (A ◁ ((λ_ X).inv ≫ (η[A] ▷ X))) ≫ (α_ A A X).inv ≫ (μ[A] ▷ X) = 𝟙 (A ⊗ X)
      rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight, MonObj.mul_one]
      monoidal
    rw [← Category.assoc (A ◁ u), hu, Category.id_comp]
  let ψ : B ⊗ X ⟶ ⨁ fun _ : Fin d => B := sX ≫ (B ◁ e.hom) ≫ qA
  let ψ' : (⨁ fun _ : Fin d => B) ⟶ B ⊗ X := sA ≫ (B ◁ e.inv) ≫ qX
  have hψ_ψ' : ψ ≫ ψ' = 𝟙 (B ⊗ X) := by
    dsimp [ψ, ψ']
    rw [Category.assoc, Category.assoc, hqA_sA_inv, ← Category.assoc (B ◁ e.hom),
      ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, hsXqX]
  have hψ'_ψ : ψ' ≫ ψ = 𝟙 (⨁ fun _ : Fin d => B) := by
    dsimp [ψ, ψ']
    rw [Category.assoc, Category.assoc, hqX_sX_hom, ← Category.assoc (B ◁ e.inv),
      ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, hsAqA]
  refine ⟨⟨ψ, ψ', hψ_ψ', hψ'_ψ⟩, ⟨?_⟩⟩
  change (leftTensorModObj B X).smul ≫ ψ = (B ◁ ψ) ≫ (biproductModObj B d).smul
  have hqA_mod : (leftTensorModObj B (⨁ fun _ : Fin d => A)).smul ≫ qA =
      (B ◁ qA) ≫ (biproductModObj B d).smul := by
    change ((α_ B B (⨁ fun _ : Fin d => A)).inv ≫ (μ[B] ▷ (⨁ fun _ : Fin d => A))) ≫
      (∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
        biproduct.ι (fun _ : Fin d => B) k) =
      (B ◁ (∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
        biproduct.ι (fun _ : Fin d => B) k)) ≫
      (∑ j : Fin d, (B ◁ biproduct.π (fun _ : Fin d => B) j) ≫ μ[B] ≫
        biproduct.ι (fun _ : Fin d => B) j)
    have hwl : (B ◁ (∑ k : Fin d, (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
        biproduct.ι (fun _ : Fin d => B) k)) =
        ∑ k : Fin d, B ◁ ((B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫
          biproduct.ι (fun _ : Fin d => B) k) :=
      (tensorLeft B).map_sum _ _
    rw [Preadditive.comp_sum, hwl, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Preadditive.comp_sum]
    have hinner : ∀ j : Fin d,
        (B ◁ ((B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫ biproduct.ι (fun _ : Fin d => B) k)) ≫
          (B ◁ biproduct.π (fun _ : Fin d => B) j) ≫ μ[B] ≫ biproduct.ι (fun _ : Fin d => B) j =
        if k = j then
          ((α_ B B (⨁ fun _ : Fin d => A)).inv ≫ (μ[B] ▷ (⨁ fun _ : Fin d => A))) ≫
            (B ◁ biproduct.π (fun _ : Fin d => A) k) ≫ mulBf ≫ biproduct.ι (fun _ : Fin d => B) k
        else 0 := by
      intro j
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc (f := biproduct.ι _ k) (g := biproduct.π _ j),
        biproduct.ι_π]
      split_ifs with hkj
      · subst hkj
        simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
        have hstep : (B ◁ mulBf) ≫ μ[B] = (α_ B B A).inv ≫ (μ[B] ▷ A) ≫ mulBf := by
          rw [hmulBf_left, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (B ◁ mulBf), hstep, Category.assoc, Category.assoc,
          associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]
      · simp
    simp_rw [hinner]
    simp
  have hwl_mod : ∀ {Y Z : C} (g : Y ⟶ Z),
      (leftTensorModObj B Y).smul ≫ (B ◁ g) = (B ◁ (B ◁ g)) ≫ (leftTensorModObj B Z).smul := by
    intro Y Z g
    change ((α_ B B Y).inv ≫ (μ[B] ▷ Y)) ≫ (B ◁ g) =
      (B ◁ (B ◁ g)) ≫ (α_ B B Z).inv ≫ (μ[B] ▷ Z)
    rw [Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc]
  dsimp [ψ]
  rw [← Category.assoc _ sX, hwl_mod, Category.assoc, ← Category.assoc _ (B ◁ e.hom),
    hwl_mod, Category.assoc, hqA_mod]
  simp only [sX, whiskerLeft_comp, Category.assoc]

/-! Monoid homomorphism helpers -/

section MonHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

lemma tensor_comp_eq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  rw [tensorHom_def, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, ← whiskerLeft_comp, ← tensorHom_def]

lemma tensor_comp_eq_assoc {X₁ Y₁ Z₁ X₂ Y₂ Z₂ W : C}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h : Z₁ ⊗ Z₂ ⟶ W) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) ≫ h = ((f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂)) ≫ h := by
  rw [← Category.assoc, tensor_comp_eq]

lemma isMonHom_inv {M N : C} [MonObj M] [MonObj N] (e : M ≅ N) [IsMonHom e.hom] :
    IsMonHom e.inv where
  one_hom := by
    rw [← IsMonHom.one_hom (f := e.hom), Category.assoc, Iso.hom_inv_id, Category.comp_id]
  mul_hom := by
    have hcomp : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (N ⊗ N) := by
      rw [tensor_comp_eq, Iso.inv_hom_id, tensorHom_id, id_whiskerRight]
    calc μ[N] ≫ e.inv
        = (e.inv ⊗ₘ e.inv) ≫ ((e.hom ⊗ₘ e.hom) ≫ μ[N]) ≫ e.inv := by
          rw [← Category.assoc, ← Category.assoc, hcomp, Category.id_comp]
      _ = (e.inv ⊗ₘ e.inv) ≫ (μ[M] ≫ e.hom) ≫ e.inv := by rw [IsMonHom.mul_hom]
      _ = (e.inv ⊗ₘ e.inv) ≫ μ[M] := by simp

lemma isMonHom_one (M : C) [MonObj M] : IsMonHom (η[M] : 𝟙_ C ⟶ M) where
  one_hom := by
    change 𝟙 (𝟙_ C) ≫ η[M] = η[M]
    simp
  mul_hom := by
    change (λ_ (𝟙_ C)).hom ≫ η[M] = (η[M] ⊗ₘ η[M]) ≫ μ[M]
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

variable [SymmetricCategory C]

lemma isMonHom_leftUnitor_inv (M : C) [MonObj M] : IsMonHom (λ_ M).inv :=
  isMonHom_inv (λ_ M)

lemma isMonHom_rightUnitor_inv (M : C) [MonObj M] : IsMonHom (ρ_ M).inv :=
  isMonHom_inv (ρ_ M)

lemma isMonHom_mul_of_comm (M : C) [MonObj M] [IsCommMonObj M] :
    IsMonHom (μ[M] : M ⊗ M ⟶ M) where
  one_hom := by
    rw [MonObj.tensorObj.one_def, Category.assoc, tensorHom_def', Category.assoc,
      MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  mul_hom := by
    rw [MonObj.tensorObj.mul_def]
    have hmul4 : (μ[M] ⊗ₘ μ[M]) ≫ μ[M] =
        (α_ (M ⊗ M) M M).inv ≫ (μ[M] ▷ M) ▷ M ≫ (μ[M] ▷ M) ≫ μ[M] := by
      rw [tensorHom_def, Category.assoc, MonObj.mul_assoc_flip,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
    have hswap : (α_ M M M).hom ▷ M ≫ (M ◁ (β_ M M).hom) ▷ M ≫ (α_ M M M).inv ▷ M ≫
        (μ[M] ▷ M) ▷ M ≫ (μ[M] ▷ M) ≫ μ[M] =
        (μ[M] ▷ M) ▷ M ≫ (μ[M] ▷ M) ≫ μ[M] := by
      have h3 : (α_ M M M).hom ≫ (M ◁ (β_ M M).hom) ≫ (α_ M M M).inv ≫ (μ[M] ▷ M) ≫ μ[M] =
          (μ[M] ▷ M) ≫ μ[M] := by
        rw [← MonObj.mul_assoc_flip, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm,
          MonObj.mul_assoc]
      calc (α_ M M M).hom ▷ M ≫ (M ◁ (β_ M M).hom) ▷ M ≫ (α_ M M M).inv ▷ M ≫
            (μ[M] ▷ M) ▷ M ≫ (μ[M] ▷ M) ≫ μ[M]
          = (((α_ M M M).hom ≫ (M ◁ (β_ M M).hom) ≫ (α_ M M M).inv ≫ (μ[M] ▷ M) ≫ μ[M]) ▷ M) ≫
              μ[M] := by simp only [comp_whiskerRight, Category.assoc]
        _ = (((μ[M] ▷ M) ≫ μ[M]) ▷ M) ≫ μ[M] := by rw [h3]
        _ = (μ[M] ▷ M) ▷ M ≫ (μ[M] ▷ M) ≫ μ[M] := by simp only [comp_whiskerRight, Category.assoc]
    have htensorμ : tensorμ M M M M ≫ (α_ (M ⊗ M) M M).inv =
        (α_ (M ⊗ M) M M).inv ≫ (α_ M M M).hom ▷ M ≫ (M ◁ (β_ M M).hom) ▷ M ≫
          (α_ M M M).inv ▷ M := by
      dsimp [tensorμ]
      simp only [Category.assoc]
      have h1 : (α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv =
          (α_ (M ⊗ M) M M).inv ≫ (α_ M M M).hom ▷ M ≫ (α_ M (M ⊗ M) M).hom := by
        monoidal
      have h2 : (α_ M (M ⊗ M) M).hom ≫ M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫
          (α_ (M ⊗ M) M M).inv = (α_ M M M).inv ▷ M := by
        monoidal
      have h3 : (α_ M (M ⊗ M) M).hom ≫ M ◁ ((β_ M M).hom ▷ M) =
          (M ◁ (β_ M M).hom) ▷ M ≫ (α_ M (M ⊗ M) M).hom := by
        rw [associator_naturality_middle]
      calc (α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv ≫ M ◁ (β_ M M).hom ▷ M ≫
            M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫ (α_ (M ⊗ M) M M).inv
          = ((α_ M M (M ⊗ M)).hom ≫ M ◁ (α_ M M M).inv) ≫ M ◁ (β_ M M).hom ▷ M ≫
            M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫ (α_ (M ⊗ M) M M).inv := by
            simp only [Category.assoc]
        _ = (α_ (M ⊗ M) M M).inv ≫ (α_ M M M).hom ▷ M ≫
            ((α_ M (M ⊗ M) M).hom ≫ M ◁ (β_ M M).hom ▷ M) ≫
            M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫ (α_ (M ⊗ M) M M).inv := by
            rw [h1]; simp only [Category.assoc]
        _ = (α_ (M ⊗ M) M M).inv ≫ (α_ M M M).hom ▷ M ≫ (M ◁ (β_ M M).hom) ▷ M ≫
            ((α_ M (M ⊗ M) M).hom ≫ M ◁ (α_ M M M).hom ≫ (α_ M M (M ⊗ M)).inv ≫
              (α_ (M ⊗ M) M M).inv) := by
            rw [h3]; simp only [Category.assoc]
        _ = (α_ (M ⊗ M) M M).inv ≫ (α_ M M M).hom ▷ M ≫ (M ◁ (β_ M M).hom) ▷ M ≫
            (α_ M M M).inv ▷ M := by rw [h2]
    rw [Category.assoc, hmul4, ← Category.assoc (tensorμ M M M M), htensorμ]
    simp only [Category.assoc, hswap]

lemma tensor_split_id (M N : C) [MonObj M] [MonObj N] :
    (((ρ_ M).inv ≫ (M ◁ η[N])) ⊗ₘ ((λ_ N).inv ≫ (η[M] ▷ N))) ≫ μ[M ⊗ N] = 𝟙 (M ⊗ N) := by
  rw [MonObj.tensorObj.mul_def]
  have hnat : ((M ◁ η[N]) ⊗ₘ (η[M] ▷ N)) ≫ tensorμ M N M N =
      tensorμ M (𝟙_ C) (𝟙_ C) N ≫ ((M ◁ η[M]) ⊗ₘ (η[N] ▷ N)) := by
    have h := tensorμ_natural (𝟙 M) η[N] η[M] (𝟙 N)
    simpa only [id_tensorHom, tensorHom_id] using h
  rw [← tensor_comp_eq_assoc, ← Category.assoc _ (tensorμ M N M N), hnat, Category.assoc,
    tensor_comp_eq, MonObj.mul_one, MonObj.one_mul]
  dsimp [tensorμ]
  rw [braiding_tensorUnit_left]
  monoidal

end MonHelpers

/-! Filtered diagram of finite tensor products and its colimit -/

section FiniteTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {I : Type v} (A : I → C) [∀ i, MonObj (A i)]

lemma sublist_of_pairwise_lt [LinearOrder I] :
    ∀ (l₁ l₂ : List I), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂
  | [], [], _, _, _ => List.Sublist.slnil
  | [], _ :: _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => by
    exfalso; exact List.not_mem_nil (hsub a List.mem_cons_self)
  | a :: t₁, b :: t₂, h₁, h₂, hsub => by
    have ha : a ∈ b :: t₂ := hsub a List.mem_cons_self
    rcases List.mem_cons.mp ha with hab | hat₂
    · subst hab
      refine List.Sublist.cons_cons a (sublist_of_pairwise_lt t₁ t₂
        (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 ?_)
      intro x hx
      have hax : a < x := (List.pairwise_cons.mp h₁).1 x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with hxa | hxt₂
      · exact absurd hax (hxa ▸ lt_irrefl a)
      · exact hxt₂
    · refine List.Sublist.cons b (sublist_of_pairwise_lt (a :: t₁) t₂ h₁
        (List.pairwise_cons.mp h₂).2 ?_)
      have hba : b < a := (List.pairwise_cons.mp h₂).1 a hat₂
      intro x hx
      rcases List.mem_cons.mp (hsub x hx) with hxb | hxt₂
      · rcases List.mem_cons.mp hx with hxa | hxt₁
        · exact absurd (hxb.symm.trans hxa) (ne_of_lt hba)
        · exact absurd (lt_trans hba (hxb ▸ (List.pairwise_cons.mp h₁).1 x hxt₁)) (lt_irrefl b)
      · exact hxt₂

noncomputable abbrev tensorList : List I → C
  | [] => 𝟙_ C
  | a :: t => A a ⊗ tensorList t

noncomputable instance tensorListMonObj [SymmetricCategory C] :
    (l : List I) → MonObj (tensorList A l)
  | [] => inferInstanceAs (MonObj (𝟙_ C))
  | a :: t => by
    letI := tensorListMonObj t
    exact inferInstanceAs (MonObj (A a ⊗ tensorList A t))

instance tensorListIsCommMonObj [SymmetricCategory C] [∀ i, IsCommMonObj (A i)] :
    (l : List I) → IsCommMonObj (tensorList A l)
  | [] => inferInstanceAs (IsCommMonObj (𝟙_ C))
  | a :: t => by
    let _ := tensorListIsCommMonObj t
    exact inferInstanceAs (IsCommMonObj (A a ⊗ tensorList A t))

lemma eqToHom_tensorList_isMonHom [SymmetricCategory C] {l₁ l₂ : List I} (h : l₁ = l₂) :
    IsMonHom (eqToHom (congrArg (tensorList A) h)) := by
  subst h
  exact inferInstanceAs (IsMonHom (𝟙 (tensorList A l₁)))

variable [Preadditive C]

noncomputable def tensorSublistMap [DecidableEq I] :
    (l₁ l₂ : List I) → tensorList A l₁ ⟶ tensorList A l₂
  | [], [] => 𝟙 (𝟙_ C)
  | [], a :: t₂ => (λ_ (𝟙_ C)).inv ≫ (η[A a] ⊗ₘ tensorSublistMap [] t₂)
  | a :: t₁, b :: t₂ =>
    if h : a = b then
      (eqToHom (by rw [h]) : A a ⟶ A b) ⊗ₘ tensorSublistMap t₁ t₂
    else
      (λ_ (tensorList A (a :: t₁))).inv ≫ (η[A b] ⊗ₘ tensorSublistMap (a :: t₁) t₂)
  | _ :: _, [] => 0

lemma tensorSublistMap_nil_nil [DecidableEq I] :
    tensorSublistMap A [] [] = 𝟙 (𝟙_ C) := rfl

lemma tensorSublistMap_nil_cons [DecidableEq I] (a : I) (t₂ : List I) :
    tensorSublistMap A [] (a :: t₂) =
      (λ_ (𝟙_ C)).inv ≫ (η[A a] ⊗ₘ tensorSublistMap A [] t₂) := rfl

lemma tensorSublistMap_cons_cons_eq [DecidableEq I] (a : I) (t₁ t₂ : List I) :
    tensorSublistMap A (a :: t₁) (a :: t₂) = A a ◁ tensorSublistMap A t₁ t₂ := by
  dsimp only [tensorSublistMap]
  simp only [dif_pos rfl, eqToHom_refl, id_tensorHom]

lemma tensorSublistMap_cons_cons_ne [DecidableEq I] {a b : I} (hab : a ≠ b) (t₁ t₂ : List I) :
    tensorSublistMap A (a :: t₁) (b :: t₂) =
      (λ_ (tensorList A (a :: t₁))).inv ≫ (η[A b] ⊗ₘ tensorSublistMap A (a :: t₁) t₂) := by
  dsimp only [tensorSublistMap]
  simp only [dif_neg hab]

lemma tensorSublistMap_self [DecidableEq I] :
    ∀ l : List I, tensorSublistMap A l l = 𝟙 (tensorList A l)
  | [] => rfl
  | a :: t => by
    rw [tensorSublistMap_cons_cons_eq, tensorSublistMap_self t, whiskerLeft_id]

lemma tensorSublistMap_comp [LinearOrder I] :
    ∀ (l₃ l₂ l₁ : List I),
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₃.Pairwise (· < ·) →
      l₁.Sublist l₂ → l₂.Sublist l₃ →
      tensorSublistMap A l₁ l₂ ≫ tensorSublistMap A l₂ l₃ = tensorSublistMap A l₁ l₃
  | [], l₂, l₁, _, _, _, h₁₂, h₂₃ => by
    have hl₂ : l₂ = [] := List.eq_nil_of_sublist_nil h₂₃
    subst hl₂
    have hl₁ : l₁ = [] := List.eq_nil_of_sublist_nil h₁₂
    subst hl₁
    rw [tensorSublistMap_nil_nil, Category.id_comp]
  | c :: t₃, [], [], _, _, _, _, _ => by
    rw [tensorSublistMap_nil_nil, Category.id_comp]
  | c :: t₃, [], a :: t₁, _, _, _, h₁₂, _ => by
    exfalso; exact absurd (List.eq_nil_of_sublist_nil h₁₂) (List.cons_ne_nil a t₁)
  | c :: t₃, b :: t₂, [], _, h₂, h₃, _, h₂₃ => by
    by_cases hbc : b = c
    · subst hbc
      have h₂₃' : t₂.Sublist t₃ := by
        cases h₂₃ with
        | cons _ hs =>
          exfalso
          have hb : b ∈ t₃ := hs.subset List.mem_cons_self
          exact (lt_irrefl b) ((List.pairwise_cons.mp h₃).1 b hb)
        | cons_cons _ hs => exact hs
      rw [tensorSublistMap_nil_cons, tensorSublistMap_cons_cons_eq, tensorSublistMap_nil_cons,
        Category.assoc, ← id_tensorHom, tensor_comp_eq, Category.comp_id,
        tensorSublistMap_comp t₃ t₂ [] List.Pairwise.nil
          (List.pairwise_cons.mp h₂).2 (List.pairwise_cons.mp h₃).2 (List.nil_sublist _) h₂₃']
    · have h₂₃' : (b :: t₂).Sublist t₃ := by
        cases h₂₃ with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd rfl hbc
      rw [tensorSublistMap_cons_cons_ne A hbc, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
        tensor_comp_eq, Category.id_comp,
        tensorSublistMap_comp t₃ (b :: t₂) [] List.Pairwise.nil h₂
          (List.pairwise_cons.mp h₃).2 (List.nil_sublist _) h₂₃',
        tensorSublistMap_nil_cons]
  | c :: t₃, b :: t₂, a :: t₁, h₁, h₂, h₃, h₁₂, h₂₃ => by
    by_cases hbc : b = c
    · subst hbc
      have h₂₃' : t₂.Sublist t₃ := by
        cases h₂₃ with
        | cons _ hs =>
          exfalso
          exact (lt_irrefl b) ((List.pairwise_cons.mp h₃).1 b (hs.subset List.mem_cons_self))
        | cons_cons _ hs => exact hs
      by_cases hab : a = b
      · subst hab
        have h₁₂' : t₁.Sublist t₂ := by
          cases h₁₂ with
          | cons _ hs =>
            exfalso
            exact (lt_irrefl a) ((List.pairwise_cons.mp h₂).1 a (hs.subset List.mem_cons_self))
          | cons_cons _ hs => exact hs
        rw [tensorSublistMap_cons_cons_eq, tensorSublistMap_cons_cons_eq,
          tensorSublistMap_cons_cons_eq, ← whiskerLeft_comp,
          tensorSublistMap_comp t₃ t₂ t₁ (List.pairwise_cons.mp h₁).2
            (List.pairwise_cons.mp h₂).2 (List.pairwise_cons.mp h₃).2 h₁₂' h₂₃']
      · have h₁₂' : (a :: t₁).Sublist t₂ := by
          cases h₁₂ with
          | cons _ hs => exact hs
          | cons_cons _ _ => exact absurd rfl hab
        rw [tensorSublistMap_cons_cons_ne A hab, tensorSublistMap_cons_cons_eq,
          tensorSublistMap_cons_cons_ne A hab, Category.assoc, ← id_tensorHom, tensor_comp_eq,
          Category.comp_id, tensorSublistMap_comp t₃ t₂ (a :: t₁) h₁
            (List.pairwise_cons.mp h₂).2 (List.pairwise_cons.mp h₃).2 h₁₂' h₂₃']
    · have h₂₃' : (b :: t₂).Sublist t₃ := by
        cases h₂₃ with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd rfl hbc
      have hac : a ≠ c := by
        intro h
        subst h
        have ha : a ∈ t₃ := h₂₃'.subset (h₁₂.subset List.mem_cons_self)
        exact (lt_irrefl a) ((List.pairwise_cons.mp h₃).1 a ha)
      rw [tensorSublistMap_cons_cons_ne A hbc, tensorSublistMap_cons_cons_ne A hac,
        leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensor_comp_eq, Category.id_comp,
        tensorSublistMap_comp t₃ (b :: t₂) (a :: t₁) h₁ h₂
          (List.pairwise_cons.mp h₃).2 h₁₂ h₂₃']

variable [SymmetricCategory C]

lemma isMonHom_tensorSublistMap [LinearOrder I] :
    ∀ (l₂ l₁ : List I), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.Sublist l₂ →
      IsMonHom (tensorSublistMap A l₁ l₂)
  | [], l₁, _, _, h₁₂ => by
    have hl₁ : l₁ = [] := List.eq_nil_of_sublist_nil h₁₂
    subst hl₁
    exact inferInstanceAs (IsMonHom (𝟙 (𝟙_ C)))
  | b :: t₂, [], _, h₂, _ => by
    have : IsMonHom (tensorSublistMap A [] t₂) :=
      isMonHom_tensorSublistMap t₂ [] List.Pairwise.nil
        (List.pairwise_cons.mp h₂).2 (List.nil_sublist _)
    have : IsMonHom (η[A b] : 𝟙_ C ⟶ A b) := isMonHom_one (A b)
    have : IsMonHom (λ_ (𝟙_ C)).inv := isMonHom_leftUnitor_inv (𝟙_ C)
    rw [tensorSublistMap_nil_cons]
    exact inferInstanceAs (IsMonHom ((λ_ (𝟙_ C)).inv ≫ (η[A b] ⊗ₘ tensorSublistMap A [] t₂)))
  | b :: t₂, a :: t₁, h₁, h₂, h₁₂ => by
    by_cases hab : a = b
    · subst hab
      have h₁₂' : t₁.Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs =>
          exfalso
          exact (lt_irrefl a) ((List.pairwise_cons.mp h₂).1 a (hs.subset List.mem_cons_self))
        | cons_cons _ hs => exact hs
      have : IsMonHom (tensorSublistMap A t₁ t₂) :=
        isMonHom_tensorSublistMap t₂ t₁ (List.pairwise_cons.mp h₁).2
          (List.pairwise_cons.mp h₂).2 h₁₂'
      rw [tensorSublistMap_cons_cons_eq, ← id_tensorHom]
      exact inferInstanceAs (IsMonHom (𝟙 (A a) ⊗ₘ tensorSublistMap A t₁ t₂))
    · have h₁₂' : (a :: t₁).Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd rfl hab
      have : IsMonHom (tensorSublistMap A (a :: t₁) t₂) :=
        isMonHom_tensorSublistMap t₂ (a :: t₁) h₁ (List.pairwise_cons.mp h₂).2 h₁₂'
      have : IsMonHom (η[A b] : 𝟙_ C ⟶ A b) := isMonHom_one (A b)
      have : IsMonHom (λ_ (tensorList A (a :: t₁))).inv :=
        isMonHom_leftUnitor_inv (tensorList A (a :: t₁))
      rw [tensorSublistMap_cons_cons_ne A hab]
      exact inferInstanceAs (IsMonHom ((λ_ (tensorList A (a :: t₁))).inv ≫
        (η[A b] ⊗ₘ tensorSublistMap A (a :: t₁) t₂)))

omit [Preadditive C] in
lemma preservesMonomorphisms_tensorRight
    (hflat : ∀ Y : C, (tensorLeft Y).PreservesMonomorphisms) (Z : C) :
    (tensorRight Z).PreservesMonomorphisms := by
  have : (tensorLeft Z).PreservesMonomorphisms := hflat Z
  exact Functor.PreservesMonomorphisms.of_iso
    (NatIso.ofComponents (F := tensorLeft Z) (G := tensorRight Z)
      (fun X => β_ Z X) (fun f => by simp))

lemma mono_tensorSublistMap [LinearOrder I]
    (hflat : ∀ Y : C, (tensorLeft Y).PreservesMonomorphisms)
    (hmono : ∀ i : I, Mono η[A i]) :
    ∀ (l₂ l₁ : List I), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.Sublist l₂ →
      Mono (tensorSublistMap A l₁ l₂)
  | [], l₁, _, _, h₁₂ => by
    have hl₁ : l₁ = [] := List.eq_nil_of_sublist_nil h₁₂
    subst hl₁
    exact inferInstanceAs (Mono (𝟙 (𝟙_ C)))
  | b :: t₂, [], _, h₂, _ => by
    have : Mono (tensorSublistMap A [] t₂) :=
      mono_tensorSublistMap hflat hmono t₂ [] List.Pairwise.nil
        (List.pairwise_cons.mp h₂).2 (List.nil_sublist _)
    have : Mono η[A b] := hmono b
    have : (tensorRight (tensorList A [])).PreservesMonomorphisms :=
      preservesMonomorphisms_tensorRight hflat _
    have : (tensorLeft (A b)).PreservesMonomorphisms := hflat (A b)
    rw [tensorSublistMap_nil_cons, tensorHom_def]
    have : Mono (η[A b] ▷ tensorList A []) := (tensorRight (tensorList A [])).map_mono η[A b]
    have : Mono (A b ◁ tensorSublistMap A [] t₂) :=
      (tensorLeft (A b)).map_mono (tensorSublistMap A [] t₂)
    exact mono_comp _ _
  | b :: t₂, a :: t₁, h₁, h₂, h₁₂ => by
    by_cases hab : a = b
    · subst hab
      have h₁₂' : t₁.Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs =>
          exfalso
          exact (lt_irrefl a) ((List.pairwise_cons.mp h₂).1 a (hs.subset List.mem_cons_self))
        | cons_cons _ hs => exact hs
      have : Mono (tensorSublistMap A t₁ t₂) :=
        mono_tensorSublistMap hflat hmono t₂ t₁ (List.pairwise_cons.mp h₁).2
          (List.pairwise_cons.mp h₂).2 h₁₂'
      have : (tensorLeft (A a)).PreservesMonomorphisms := hflat (A a)
      rw [tensorSublistMap_cons_cons_eq]
      exact (tensorLeft (A a)).map_mono _
    · have h₁₂' : (a :: t₁).Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd rfl hab
      have : Mono (tensorSublistMap A (a :: t₁) t₂) :=
        mono_tensorSublistMap hflat hmono t₂ (a :: t₁) h₁
          (List.pairwise_cons.mp h₂).2 h₁₂'
      have : Mono η[A b] := hmono b
      have : (tensorRight (tensorList A (a :: t₁))).PreservesMonomorphisms :=
        preservesMonomorphisms_tensorRight hflat _
      have : (tensorLeft (A b)).PreservesMonomorphisms := hflat (A b)
      rw [tensorSublistMap_cons_cons_ne A hab, tensorHom_def]
      have : Mono (η[A b] ▷ tensorList A (a :: t₁)) :=
        (tensorRight (tensorList A (a :: t₁))).map_mono η[A b]
      have : Mono (A b ◁ tensorSublistMap A (a :: t₁) t₂) :=
        (tensorLeft (A b)).map_mono (tensorSublistMap A (a :: t₁) t₂)
      exact mono_comp _ _

noncomputable def finTensorFunctor [LinearOrder I] : Finset I ⥤ C where
  obj s := tensorList A (s.sort (· ≤ ·))
  map {s t} _ := tensorSublistMap A (s.sort (· ≤ ·)) (t.sort (· ≤ ·))
  map_id s := tensorSublistMap_self A (s.sort (· ≤ ·))
  map_comp {r s t} f g :=
    (tensorSublistMap_comp A (t.sort (· ≤ ·)) (s.sort (· ≤ ·)) (r.sort (· ≤ ·))
      (Finset.sortedLT_sort r).pairwise (Finset.sortedLT_sort s).pairwise
      (Finset.sortedLT_sort t).pairwise
      (sublist_of_pairwise_lt _ _ (Finset.sortedLT_sort r).pairwise (Finset.sortedLT_sort s).pairwise
        (fun _ hx => (Finset.mem_sort _).mpr ((leOfHom f) ((Finset.mem_sort _).mp hx))))
      (sublist_of_pairwise_lt _ _ (Finset.sortedLT_sort s).pairwise (Finset.sortedLT_sort t).pairwise
        (fun _ hx => (Finset.mem_sort _).mpr ((leOfHom g) ((Finset.mem_sort _).mp hx))))).symm

noncomputable instance finTensorFunctorMonObj [LinearOrder I] (s : Finset I) :
    MonObj ((finTensorFunctor A).obj s) :=
  tensorListMonObj A (s.sort (· ≤ ·))

instance finTensorFunctorIsCommMonObj [LinearOrder I] [∀ i, IsCommMonObj (A i)] (s : Finset I) :
    IsCommMonObj ((finTensorFunctor A).obj s) :=
  tensorListIsCommMonObj A (s.sort (· ≤ ·))

lemma isMonHom_finTensorFunctor_map [LinearOrder I] {s t : Finset I} (f : s ⟶ t) :
    IsMonHom ((finTensorFunctor A).map f) :=
  isMonHom_tensorSublistMap A (t.sort (· ≤ ·)) (s.sort (· ≤ ·))
    (Finset.sortedLT_sort s).pairwise (Finset.sortedLT_sort t).pairwise
    (sublist_of_pairwise_lt _ _ (Finset.sortedLT_sort s).pairwise (Finset.sortedLT_sort t).pairwise
      (fun _ hx => (Finset.mem_sort _).mpr ((leOfHom f) ((Finset.mem_sort _).mp hx))))

lemma tensorSublistMap_nil_eq_one [LinearOrder I] :
    ∀ l : List I, l.Pairwise (· < ·) → tensorSublistMap A [] l = η[tensorList A l]
  | [], _ => rfl
  | b :: t, hl => by
    rw [tensorSublistMap_nil_cons,
      tensorSublistMap_nil_eq_one t (List.pairwise_cons.mp hl).2,
      MonObj.tensorObj.one_def]

omit [SymmetricCategory C] in
lemma eqToHom_tensorSublistMap_left [DecidableEq I] {l₁ l₁' l₂ : List I} (h : l₁ = l₁') :
    eqToHom (congrArg (tensorList A) h) ≫ tensorSublistMap A l₁' l₂ =
      tensorSublistMap A l₁ l₂ := by
  subst h
  simp

omit [SymmetricCategory C] in
lemma eqToHom_tensorSublistMap_right [DecidableEq I] {l₁ l₂ l₂' : List I} (h : l₂ = l₂') :
    tensorSublistMap A l₁ l₂ ≫ eqToHom (congrArg (tensorList A) h) =
      tensorSublistMap A l₁ l₂' := by
  subst h
  simp

lemma finTensorFunctor_map_empty [LinearOrder I] (s : Finset I) :
    (finTensorFunctor A).map (homOfLE (Finset.empty_subset s)) =
      (eqToHom (by simp [finTensorFunctor, tensorList]) : (finTensorFunctor A).obj ∅ ⟶ 𝟙_ C) ≫
        η[(finTensorFunctor A).obj s] := by
  change tensorSublistMap A ((∅ : Finset I).sort (· ≤ ·)) (s.sort (· ≤ ·)) = _
  rw [← eqToHom_tensorSublistMap_left A (Finset.sort_empty (· ≤ ·)),
    tensorSublistMap_nil_eq_one A (s.sort (· ≤ ·)) (Finset.sortedLT_sort s).pairwise]
  rfl

section ColimitMon

variable [∀ i, IsCommMonObj (A i)]
variable [HasColimits C]
variable [∀ Y : C, PreservesFilteredColimitsOfSize.{v, v} (tensorLeft Y)]
variable [LinearOrder I]

instance instIsFilteredFinset : IsFiltered (Finset I) :=
  isFiltered_of_directed_le_nonempty (Finset I)

lemma preservesColimitsOfShape_tensorLeft (Y : C) :
    PreservesColimitsOfShape (Finset I) (tensorLeft Y) :=
  PreservesFilteredColimitsOfSize.preserves_filtered_colimits (Finset I)

lemma preservesColimitsOfShape_tensorRight (Y : C) :
    PreservesColimitsOfShape (Finset I) (tensorRight Y) := by
  have : PreservesColimitsOfShape (Finset I) (tensorLeft Y) :=
    preservesColimitsOfShape_tensorLeft Y
  exact preservesColimitsOfShape_of_natIso
    (NatIso.ofComponents (F := tensorLeft Y) (G := tensorRight Y)
      (fun X => β_ Y X) (fun f => by simp))

noncomputable abbrev gluedObj : C := colimit (finTensorFunctor A)

noncomputable def isColimitTensorLeft (Y : C) :
    IsColimit ((tensorLeft Y).mapCocone (colimit.cocone (finTensorFunctor A))) := by
  have : PreservesColimitsOfShape (Finset I) (tensorLeft Y) :=
    preservesColimitsOfShape_tensorLeft Y
  exact isColimitOfPreserves (tensorLeft Y) (colimit.isColimit (finTensorFunctor A))

noncomputable def isColimitTensorRight (Y : C) :
    IsColimit ((tensorRight Y).mapCocone (colimit.cocone (finTensorFunctor A))) := by
  have : PreservesColimitsOfShape (Finset I) (tensorRight Y) :=
    preservesColimitsOfShape_tensorRight Y
  exact isColimitOfPreserves (tensorRight Y) (colimit.isColimit (finTensorFunctor A))

lemma hom_ext_tensor {Z : C} {f g : gluedObj A ⊗ gluedObj A ⟶ Z}
    (h : ∀ s t : Finset I,
      (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫ f =
      (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫ g) : f = g := by
  refine (isColimitTensorRight A (gluedObj A)).hom_ext fun s => ?_
  refine (isColimitTensorLeft A ((finTensorFunctor A).obj s)).hom_ext fun t => ?_
  change ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫
      (colimit.ι (finTensorFunctor A) s ▷ gluedObj A) ≫ f =
    ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫
      (colimit.ι (finTensorFunctor A) s ▷ gluedObj A) ≫ g
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  exact h s t

lemma hom_ext_tensor₃ {Z : C} {f g : (gluedObj A ⊗ gluedObj A) ⊗ gluedObj A ⟶ Z}
    (h : ∀ r s t : Finset I,
      ((colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) s) ⊗ₘ
        colimit.ι (finTensorFunctor A) t) ≫ f =
      ((colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) s) ⊗ₘ
        colimit.ι (finTensorFunctor A) t) ≫ g) : f = g := by
  refine (isColimitTensorLeft A (gluedObj A ⊗ gluedObj A)).hom_ext fun t => ?_
  dsimp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
  rw [← cancel_epi (α_ (gluedObj A) (gluedObj A) ((finTensorFunctor A).obj t)).inv]
  refine (isColimitTensorRight A (gluedObj A ⊗ (finTensorFunctor A).obj t)).hom_ext fun r => ?_
  dsimp only [Functor.mapCocone_ι_app, colimit.cocone_ι]
  have : PreservesColimitsOfShape (Finset I) (tensorRight ((finTensorFunctor A).obj t)) :=
    preservesColimitsOfShape_tensorRight _
  have : PreservesColimitsOfShape (Finset I) (tensorLeft ((finTensorFunctor A).obj r)) :=
    preservesColimitsOfShape_tensorLeft _
  have hcol := isColimitOfPreserves
    (tensorRight ((finTensorFunctor A).obj t) ⋙ tensorLeft ((finTensorFunctor A).obj r))
    (colimit.isColimit (finTensorFunctor A))
  refine hcol.hom_ext fun s => ?_
  dsimp only [Functor.mapCocone_ι_app, Functor.comp_map, colimit.cocone_ι]
  have hlhs : ∀ (k : (gluedObj A ⊗ gluedObj A) ⊗ gluedObj A ⟶ Z),
      ((finTensorFunctor A).obj r ◁ (colimit.ι (finTensorFunctor A) s ▷ (finTensorFunctor A).obj t)) ≫
      (colimit.ι (finTensorFunctor A) r ▷ (gluedObj A ⊗ (finTensorFunctor A).obj t)) ≫
      (α_ (gluedObj A) (gluedObj A) ((finTensorFunctor A).obj t)).inv ≫
      ((gluedObj A ⊗ gluedObj A) ◁ colimit.ι (finTensorFunctor A) t) ≫ k =
      (α_ ((finTensorFunctor A).obj r) ((finTensorFunctor A).obj s) ((finTensorFunctor A).obj t)).inv ≫
      ((colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) s) ⊗ₘ
        colimit.ι (finTensorFunctor A) t) ≫ k := by
    intro k
    rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← tensorHom_def', ← tensorHom_def_assoc]
  change ((finTensorFunctor A).obj r ◁ (colimit.ι (finTensorFunctor A) s ▷ (finTensorFunctor A).obj t)) ≫
      (colimit.ι (finTensorFunctor A) r ▷ (gluedObj A ⊗ (finTensorFunctor A).obj t)) ≫
      (α_ (gluedObj A) (gluedObj A) ((finTensorFunctor A).obj t)).inv ≫
      ((gluedObj A ⊗ gluedObj A) ◁ colimit.ι (finTensorFunctor A) t) ≫ f =
      ((finTensorFunctor A).obj r ◁ (colimit.ι (finTensorFunctor A) s ▷ (finTensorFunctor A).obj t)) ≫
      (colimit.ι (finTensorFunctor A) r ▷ (gluedObj A ⊗ (finTensorFunctor A).obj t)) ≫
      (α_ (gluedObj A) (gluedObj A) ((finTensorFunctor A).obj t)).inv ≫
      ((gluedObj A ⊗ gluedObj A) ◁ colimit.ι (finTensorFunctor A) t) ≫ g
  rw [hlhs f, hlhs g, h r s t]

lemma mul_leg_indep (s t u v : Finset I) (hsu : s ⊆ u) (htu : t ⊆ u) (huv : u ⊆ v) :
    ((finTensorFunctor A).map (homOfLE (hsu.trans huv)) ⊗ₘ
      (finTensorFunctor A).map (homOfLE (htu.trans huv))) ≫
      μ[(finTensorFunctor A).obj v] ≫ colimit.ι (finTensorFunctor A) v =
    ((finTensorFunctor A).map (homOfLE hsu) ⊗ₘ (finTensorFunctor A).map (homOfLE htu)) ≫
      μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
  have hf : homOfLE (hsu.trans huv) = homOfLE hsu ≫ homOfLE huv := rfl
  have hg : homOfLE (htu.trans huv) = homOfLE htu ≫ homOfLE huv := rfl
  rw [hf, hg, Functor.map_comp, Functor.map_comp, ← tensor_comp_eq_assoc]
  have hmh := isMonHom_finTensorFunctor_map A (homOfLE huv)
  rw [← Category.assoc _ μ[(finTensorFunctor A).obj v], ← hmh.mul_hom, Category.assoc,
    colimit.w]

noncomputable def mulCoconeLeft (s : Finset I) :
    Cocone (finTensorFunctor A ⋙ tensorLeft ((finTensorFunctor A).obj s)) where
  pt := gluedObj A
  ι :=
    { app := fun t =>
        ((finTensorFunctor A).map (homOfLE Finset.subset_union_left) ⊗ₘ
          (finTensorFunctor A).map (homOfLE Finset.subset_union_right)) ≫
          μ[(finTensorFunctor A).obj (s ∪ t)] ≫ colimit.ι (finTensorFunctor A) (s ∪ t)
      naturality := fun {t t'} f => by
        dsimp
        rw [Category.comp_id]
        have htt' : t ⊆ t' := leOfHom f
        have huu' : s ∪ t ⊆ s ∪ t' := Finset.union_subset_union_right htt'
        rw [← id_tensorHom, tensor_comp_eq_assoc, Category.id_comp]
        have hcomp : (finTensorFunctor A).map f ≫
            (finTensorFunctor A).map (homOfLE Finset.subset_union_right) =
            (finTensorFunctor A).map (homOfLE (Finset.subset_union_right.trans huu')) := by
          rw [← Functor.map_comp]; rfl
        rw [hcomp]
        exact mul_leg_indep A s t (s ∪ t) (s ∪ t')
          Finset.subset_union_left Finset.subset_union_right huu' }

noncomputable def mulLeft (s : Finset I) :
    (finTensorFunctor A).obj s ⊗ gluedObj A ⟶ gluedObj A :=
  (isColimitTensorLeft A ((finTensorFunctor A).obj s)).desc (mulCoconeLeft A s)

lemma mulLeft_ι (s t : Finset I) :
    ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫ mulLeft A s =
    ((finTensorFunctor A).map (homOfLE Finset.subset_union_left) ⊗ₘ
      (finTensorFunctor A).map (homOfLE Finset.subset_union_right)) ≫
      μ[(finTensorFunctor A).obj (s ∪ t)] ≫ colimit.ι (finTensorFunctor A) (s ∪ t) :=
  (isColimitTensorLeft A ((finTensorFunctor A).obj s)).fac (mulCoconeLeft A s) t

noncomputable def mulCocone :
    Cocone (finTensorFunctor A ⋙ tensorRight (gluedObj A)) where
  pt := gluedObj A
  ι :=
    { app := fun s => mulLeft A s
      naturality := fun {s s'} f => by
        dsimp
        rw [Category.comp_id]
        refine (isColimitTensorLeft A ((finTensorFunctor A).obj s)).hom_ext fun t => ?_
        change ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫
            ((finTensorFunctor A).map f ▷ gluedObj A) ≫ mulLeft A s' =
          ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫ mulLeft A s
        rw [whisker_exchange_assoc, mulLeft_ι, mulLeft_ι]
        have hss' : s ⊆ s' := leOfHom f
        have huu' : s ∪ t ⊆ s' ∪ t := Finset.union_subset_union_left hss'
        rw [← tensorHom_id, tensor_comp_eq_assoc, Category.id_comp]
        have hcomp : (finTensorFunctor A).map f ≫
            (finTensorFunctor A).map (homOfLE Finset.subset_union_left) =
            (finTensorFunctor A).map (homOfLE (Finset.subset_union_left.trans huu')) := by
          rw [← Functor.map_comp]; rfl
        rw [hcomp]
        exact mul_leg_indep A s t (s ∪ t) (s' ∪ t)
          Finset.subset_union_left Finset.subset_union_right huu' }

noncomputable def gluedMul : gluedObj A ⊗ gluedObj A ⟶ gluedObj A :=
  (isColimitTensorRight A (gluedObj A)).desc (mulCocone A)

noncomputable def gluedOne : 𝟙_ C ⟶ gluedObj A :=
  (eqToHom (by simp [finTensorFunctor, tensorList]) : 𝟙_ C ⟶ (finTensorFunctor A).obj ∅) ≫
    colimit.ι (finTensorFunctor A) ∅

lemma ι_tensor_ι_gluedMul (s t u : Finset I) (hs : s ⊆ u) (ht : t ⊆ u) :
    (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫ gluedMul A =
    ((finTensorFunctor A).map (homOfLE hs) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
      μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
  have h1 : (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫ gluedMul A =
      ((finTensorFunctor A).obj s ◁ colimit.ι (finTensorFunctor A) t) ≫ mulLeft A s := by
    rw [tensorHom_def'_assoc]
    congr 1
    exact (isColimitTensorRight A (gluedObj A)).fac (mulCocone A) s
  rw [h1, mulLeft_ι]
  have hu : s ∪ t ⊆ u := Finset.union_subset hs ht
  exact (mul_leg_indep A s t (s ∪ t) u Finset.subset_union_left Finset.subset_union_right hu).symm

noncomputable def gluedMonObj : MonObj (gluedObj A) where
  one := gluedOne A
  mul := gluedMul A
  one_mul := by
    refine (isColimitTensorLeft A (𝟙_ C)).hom_ext fun t => ?_
    change (𝟙_ C ◁ colimit.ι (finTensorFunctor A) t) ≫ (gluedOne A ▷ gluedObj A) ≫ gluedMul A =
      (𝟙_ C ◁ colimit.ι (finTensorFunctor A) t) ≫ (λ_ (gluedObj A)).hom
    rw [← tensorHom_def'_assoc, gluedOne,
      ← Category.id_comp (colimit.ι (finTensorFunctor A) t), ← tensor_comp_eq_assoc]
    rw [ι_tensor_ι_gluedMul A ∅ t t (Finset.empty_subset t) (Finset.Subset.refl t)]
    rw [finTensorFunctor_map_empty,
      show (finTensorFunctor A).map (homOfLE (Finset.Subset.refl t)) = 𝟙 _ from
        (finTensorFunctor A).map_id t]
    rw [tensor_comp_eq_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.id_comp,
      tensorHom_id, MonObj.one_mul_assoc, ← leftUnitor_naturality]
    simp
  mul_one := by
    refine (isColimitTensorRight A (𝟙_ C)).hom_ext fun s => ?_
    change (colimit.ι (finTensorFunctor A) s ▷ 𝟙_ C) ≫ (gluedObj A ◁ gluedOne A) ≫ gluedMul A =
      (colimit.ι (finTensorFunctor A) s ▷ 𝟙_ C) ≫ (ρ_ (gluedObj A)).hom
    rw [← tensorHom_def_assoc, gluedOne,
      ← Category.id_comp (colimit.ι (finTensorFunctor A) s), ← tensor_comp_eq_assoc]
    rw [ι_tensor_ι_gluedMul A s ∅ s (Finset.Subset.refl s) (Finset.empty_subset s)]
    rw [finTensorFunctor_map_empty,
      show (finTensorFunctor A).map (homOfLE (Finset.Subset.refl s)) = 𝟙 _ from
        (finTensorFunctor A).map_id s]
    rw [tensor_comp_eq_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.id_comp,
      id_tensorHom, MonObj.mul_one_assoc, ← rightUnitor_naturality]
    simp
  mul_assoc := by
    change (gluedMul A ▷ gluedObj A) ≫ gluedMul A =
      (α_ (gluedObj A) (gluedObj A) (gluedObj A)).hom ≫ (gluedObj A ◁ gluedMul A) ≫ gluedMul A
    refine hom_ext_tensor₃ A fun r s t => ?_
    let u : Finset I := r ∪ s ∪ t
    have hr : r ⊆ u := Finset.subset_union_left.trans Finset.subset_union_left
    have hs : s ⊆ u := Finset.subset_union_right.trans Finset.subset_union_left
    have ht : t ⊆ u := Finset.subset_union_right
    have hL : ((colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) s) ⊗ₘ
          colimit.ι (finTensorFunctor A) t) ≫ (gluedMul A ▷ gluedObj A) ≫ gluedMul A =
        (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ⊗ₘ
          (finTensorFunctor A).map (homOfLE ht)) ≫
          (μ[(finTensorFunctor A).obj u] ▷ (finTensorFunctor A).obj u) ≫
          μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
      rw [← tensorHom_id (gluedMul A), tensor_comp_eq_assoc, Category.comp_id,
        ι_tensor_ι_gluedMul A r s u hr hs]
      have hmid : (colimit.ι (finTensorFunctor A) u ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫
          gluedMul A =
          (𝟙 ((finTensorFunctor A).obj u) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
            μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
        simpa using ι_tensor_ι_gluedMul A u t u (Finset.Subset.refl u) ht
      calc (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u ⊗ₘ
              colimit.ι (finTensorFunctor A) t) ≫ gluedMul A
          = (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ≫
              μ[(finTensorFunctor A).obj u] ⊗ₘ 𝟙 ((finTensorFunctor A).obj t)) ≫
              (colimit.ι (finTensorFunctor A) u ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫
              gluedMul A := by rw [tensor_comp_eq_assoc, Category.assoc, Category.id_comp]
        _ = (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ≫
              μ[(finTensorFunctor A).obj u] ⊗ₘ 𝟙 ((finTensorFunctor A).obj t)) ≫
              (𝟙 ((finTensorFunctor A).obj u) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by rw [hmid]
        _ = (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ⊗ₘ
              (finTensorFunctor A).map (homOfLE ht)) ≫
              (μ[(finTensorFunctor A).obj u] ▷ (finTensorFunctor A).obj u) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
            rw [tensor_comp_eq_assoc, Category.comp_id, Category.id_comp]
            symm
            rw [← tensorHom_id, tensor_comp_eq_assoc, Category.comp_id]
    have hR : ((colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) s) ⊗ₘ
          colimit.ι (finTensorFunctor A) t) ≫ (α_ (gluedObj A) (gluedObj A) (gluedObj A)).hom ≫
          (gluedObj A ◁ gluedMul A) ≫ gluedMul A =
        (((finTensorFunctor A).map (homOfLE hr) ⊗ₘ (finTensorFunctor A).map (homOfLE hs)) ⊗ₘ
          (finTensorFunctor A).map (homOfLE ht)) ≫
          (α_ ((finTensorFunctor A).obj u) ((finTensorFunctor A).obj u) ((finTensorFunctor A).obj u)).hom ≫
          ((finTensorFunctor A).obj u ◁ μ[(finTensorFunctor A).obj u]) ≫
          μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
      rw [associator_naturality_assoc, ← id_tensorHom (X := gluedObj A) (gluedMul A),
        tensor_comp_eq_assoc, Category.comp_id, ι_tensor_ι_gluedMul A s t u hs ht]
      have hmid : (colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) u) ≫
          gluedMul A =
          ((finTensorFunctor A).map (homOfLE hr) ⊗ₘ 𝟙 ((finTensorFunctor A).obj u)) ≫
            μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
        simpa using ι_tensor_ι_gluedMul A r u u hr (Finset.Subset.refl u)
      calc (α_ ((finTensorFunctor A).obj r) ((finTensorFunctor A).obj s) ((finTensorFunctor A).obj t)).hom ≫
            (colimit.ι (finTensorFunctor A) r ⊗ₘ
              ((finTensorFunctor A).map (homOfLE hs) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u) ≫ gluedMul A
          = (α_ ((finTensorFunctor A).obj r) ((finTensorFunctor A).obj s) ((finTensorFunctor A).obj t)).hom ≫
              (𝟙 ((finTensorFunctor A).obj r) ⊗ₘ
                ((finTensorFunctor A).map (homOfLE hs) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
                μ[(finTensorFunctor A).obj u]) ≫
              (colimit.ι (finTensorFunctor A) r ⊗ₘ colimit.ι (finTensorFunctor A) u) ≫
              gluedMul A := by rw [tensor_comp_eq_assoc, Category.assoc, Category.id_comp]
        _ = (α_ ((finTensorFunctor A).obj r) ((finTensorFunctor A).obj s) ((finTensorFunctor A).obj t)).hom ≫
              (𝟙 ((finTensorFunctor A).obj r) ⊗ₘ
                ((finTensorFunctor A).map (homOfLE hs) ⊗ₘ (finTensorFunctor A).map (homOfLE ht)) ≫
                μ[(finTensorFunctor A).obj u]) ≫
              ((finTensorFunctor A).map (homOfLE hr) ⊗ₘ 𝟙 ((finTensorFunctor A).obj u)) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by rw [hmid]
        _ = (α_ ((finTensorFunctor A).obj r) ((finTensorFunctor A).obj s) ((finTensorFunctor A).obj t)).hom ≫
              ((finTensorFunctor A).map (homOfLE hr) ⊗ₘ
                ((finTensorFunctor A).map (homOfLE hs) ⊗ₘ (finTensorFunctor A).map (homOfLE ht))) ≫
              ((finTensorFunctor A).obj u ◁ μ[(finTensorFunctor A).obj u]) ≫
              μ[(finTensorFunctor A).obj u] ≫ colimit.ι (finTensorFunctor A) u := by
            rw [tensor_comp_eq_assoc, Category.comp_id, Category.id_comp]
            congr 1
            symm
            rw [← id_tensorHom, tensor_comp_eq_assoc, Category.comp_id]
        _ = _ := by rw [← associator_naturality_assoc]
    rw [hL, hR, MonObj.mul_assoc_assoc]

lemma gluedIsCommMonObj : @IsCommMonObj C _ _ _ (gluedObj A) (gluedMonObj A) := by
  let _ : MonObj (gluedObj A) := gluedMonObj A
  refine ⟨?_⟩
  change (β_ (gluedObj A) (gluedObj A)).hom ≫ gluedMul A = gluedMul A
  refine hom_ext_tensor A fun s t => ?_
  rw [BraidedCategory.braiding_naturality_assoc]
  rw [ι_tensor_ι_gluedMul A t s (s ∪ t) Finset.subset_union_right Finset.subset_union_left,
    ι_tensor_ι_gluedMul A s t (s ∪ t) Finset.subset_union_left Finset.subset_union_right]
  rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm_assoc]

lemma isMonHom_colimit_ι (s : Finset I) :
    @IsMonHom C _ _ ((finTensorFunctor A).obj s) (gluedObj A) _ (gluedMonObj A)
      (colimit.ι (finTensorFunctor A) s) := by
  let _ : MonObj (gluedObj A) := gluedMonObj A
  constructor
  · change η[(finTensorFunctor A).obj s] ≫ colimit.ι (finTensorFunctor A) s = gluedOne A
    have h := finTensorFunctor_map_empty A s
    have h2 : (eqToHom (by simp [finTensorFunctor, tensorList]) :
        𝟙_ C ⟶ (finTensorFunctor A).obj ∅) ≫
        (finTensorFunctor A).map (homOfLE (Finset.empty_subset s)) =
        η[(finTensorFunctor A).obj s] := by
      rw [h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← h2, Category.assoc, colimit.w]
    rfl
  · change μ[(finTensorFunctor A).obj s] ≫ colimit.ι (finTensorFunctor A) s =
      (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) s) ≫ gluedMul A
    rw [ι_tensor_ι_gluedMul A s s s (Finset.Subset.refl s) (Finset.Subset.refl s)]
    simp

noncomputable def gluedIn (i : I) : A i ⟶ gluedObj A :=
  (ρ_ (A i)).inv ≫
    eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫
    colimit.ι (finTensorFunctor A) {i}

lemma isMonHom_gluedIn (i : I) :
    @IsMonHom C _ _ (A i) (gluedObj A) _ (gluedMonObj A) (gluedIn A i) := by
  letI : MonObj (gluedObj A) := gluedMonObj A
  have h1 : IsMonHom (ρ_ (A i)).inv := isMonHom_rightUnitor_inv (A i)
  have h2 : @IsMonHom C _ _ (A i ⊗ 𝟙_ C) ((finTensorFunctor A).obj {i})
      _ (finTensorFunctorMonObj A {i})
      (eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm)) :=
    eqToHom_tensorList_isMonHom A (Finset.sort_singleton (· ≤ ·) i).symm
  have h3 : IsMonHom (colimit.ι (finTensorFunctor A) {i}) := isMonHom_colimit_ι A {i}
  dsimp only [gluedIn]
  have h23 : IsMonHom (eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫
      colimit.ι (finTensorFunctor A) {i}) :=
    @instIsMonHomComp C _ _ (A i ⊗ 𝟙_ C) ((finTensorFunctor A).obj {i}) (gluedObj A) _ _ _ _ _ h2 h3
  exact @instIsMonHomComp C _ _ (A i) (A i ⊗ 𝟙_ C) (gluedObj A) _ _ _ _ _ h1 h23

noncomputable def listDesc {R : C} [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) : (l : List I) → tensorList A l ⟶ R
  | [] => η[R]
  | a :: t => (f a ⊗ₘ listDesc f t) ≫ μ[R]

lemma isMonHom_listDesc {R : C} [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) [∀ i, IsMonHom (f i)] :
    ∀ l : List I, IsMonHom (listDesc A f l)
  | [] => isMonHom_one R
  | a :: t => by
    have : IsMonHom (listDesc A f t) := isMonHom_listDesc f t
    have : IsMonHom μ[R] := isMonHom_mul_of_comm R
    exact inferInstanceAs (IsMonHom ((f a ⊗ₘ listDesc A f t) ≫ μ[R]))

lemma tensorSublistMap_listDesc {R : C} [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) [∀ i, IsMonHom (f i)] :
    ∀ (l₂ l₁ : List I), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.Sublist l₂ →
      tensorSublistMap A l₁ l₂ ≫ listDesc A f l₂ = listDesc A f l₁
  | [], l₁, _, _, h₁₂ => by
    have hl₁ : l₁ = [] := List.eq_nil_of_sublist_nil h₁₂
    subst hl₁
    rw [tensorSublistMap_nil_nil, Category.id_comp]
  | b :: t₂, [], _, h₂, _ => by
    rw [tensorSublistMap_nil_cons]
    dsimp only [listDesc]
    rw [Category.assoc, tensor_comp_eq_assoc, IsMonHom.one_hom,
      tensorSublistMap_listDesc f t₂ [] List.Pairwise.nil
        (List.pairwise_cons.mp h₂).2 (List.nil_sublist _)]
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
    rfl
  | b :: t₂, a :: t₁, h₁, h₂, h₁₂ => by
    by_cases hab : a = b
    · subst hab
      have h₁₂' : t₁.Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs =>
          exfalso
          exact (lt_irrefl a) ((List.pairwise_cons.mp h₂).1 a (hs.subset List.mem_cons_self))
        | cons_cons _ hs => exact hs
      rw [tensorSublistMap_cons_cons_eq]
      dsimp only [listDesc]
      rw [← id_tensorHom, tensor_comp_eq_assoc, Category.id_comp,
        tensorSublistMap_listDesc f t₂ t₁ (List.pairwise_cons.mp h₁).2
          (List.pairwise_cons.mp h₂).2 h₁₂']
    · have h₁₂' : (a :: t₁).Sublist t₂ := by
        cases h₁₂ with
        | cons _ hs => exact hs
        | cons_cons _ _ => exact absurd rfl hab
      rw [tensorSublistMap_cons_cons_ne A hab]
      dsimp only [listDesc]
      rw [Category.assoc, tensor_comp_eq_assoc, IsMonHom.one_hom,
        tensorSublistMap_listDesc f t₂ (a :: t₁) h₁ (List.pairwise_cons.mp h₂).2 h₁₂']
      rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
      rfl

lemma eqToHom_listDesc {R : C} [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) {l₁ l₂ : List I} (h : l₁ = l₂) :
    eqToHom (congrArg (tensorList A) h) ≫ listDesc A f l₂ = listDesc A f l₁ := by
  subst h
  simp

lemma tensorSublistMap_cons_self {a : I} {l : List I} (ha : a ∉ l) :
    tensorSublistMap A l (a :: l) = (λ_ (tensorList A l)).inv ≫ (η[A a] ▷ tensorList A l) := by
  cases l with
  | nil =>
    rw [tensorSublistMap_nil_cons, tensorSublistMap_nil_nil, tensorHom_id]
  | cons b t =>
    have hba : b ≠ a := fun h => ha (by simp [h])
    rw [tensorSublistMap_cons_cons_ne A hba, tensorSublistMap_self, tensorHom_id]

lemma listDesc_unique {R : C} [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) [∀ i, IsMonHom (f i)]
    (Ψ : gluedObj A ⟶ R) (hΨ : @IsMonHom C _ _ (gluedObj A) R (gluedMonObj A) _ Ψ)
    (hfac : ∀ i : I, gluedIn A i ≫ Ψ = f i) :
    ∀ s : Finset I, colimit.ι (finTensorFunctor A) s ≫ Ψ = listDesc A f (s.sort (· ≤ ·)) := by
  letI : MonObj (gluedObj A) := gluedMonObj A
  have : IsMonHom Ψ := hΨ
  intro s
  induction hcard : s.card generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs
    have hsort : (∅ : Finset I).sort (· ≤ ·) = [] := Finset.sort_empty _
    have h1 : gluedOne A ≫ Ψ = η[R] := hΨ.one_hom
    have h2 : eqToHom (congrArg (tensorList A) hsort) ≫ η[R] =
        listDesc A f ((∅ : Finset I).sort (· ≤ ·)) := eqToHom_listDesc A f hsort
    rw [← h2, ← h1]
    dsimp [gluedOne]
    simp only [← Category.assoc, eqToHom_trans]
    change colimit.ι (finTensorFunctor A) ∅ ≫ Ψ =
      (eqToHom rfl ≫ colimit.ι (finTensorFunctor A) ∅) ≫ Ψ
    simp
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let a : I := s.min' hne
    let s' : Finset I := s.erase a
    have ha : a ∈ s := Finset.min'_mem s hne
    have hcard' : s'.card = n := by
      dsimp [s']
      rw [Finset.card_erase_of_mem ha, hcard]
      rfl
    have hsort : s.sort (· ≤ ·) = a :: s'.sort (· ≤ ·) := by
      have hperm : List.Perm (s.sort (· ≤ ·)) (a :: s'.sort (· ≤ ·)) := by
        refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun x => ?_
        · rw [List.nodup_cons]
          exact ⟨by simp [s'], Finset.sort_nodup _ _⟩
        · simp only [Finset.mem_sort, List.mem_cons, s', Finset.mem_erase]
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · simp [hxa]
      have hlt : (a :: s'.sort (· ≤ ·)).Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, (Finset.sortedLT_sort s').pairwise⟩
        have hx' : x ∈ s' := (Finset.mem_sort _).mp hx
        have hxs : x ∈ s := Finset.mem_of_mem_erase hx'
        have hne_ax : x ≠ a := Finset.ne_of_mem_erase hx'
        exact lt_of_le_of_ne (Finset.min'_le s x hxs) hne_ax.symm
      exact List.Perm.eq_of_pairwise' (Finset.sortedLT_sort s).pairwise hlt hperm
    let eS : (finTensorFunctor A).obj s ≅ A a ⊗ (finTensorFunctor A).obj s' :=
      eqToIso (congrArg (tensorList A) hsort)
    have : IsMonHom (colimit.ι (finTensorFunctor A) s) := isMonHom_colimit_ι A s
    have hsplit := tensor_split_id (A a) ((finTensorFunctor A).obj s')
    let g : A a ⊗ (finTensorFunctor A).obj s' ⟶ R := eS.inv ≫ colimit.ι (finTensorFunctor A) s ≫ Ψ
    have : IsMonHom eS.inv := eqToHom_tensorList_isMonHom A hsort.symm
    have hg_mon : IsMonHom g := by dsimp [g]; infer_instance
    have hg_eq : g = (f a ⊗ₘ listDesc A f (s'.sort (· ≤ ·))) ≫ μ[R] := by
      have hfactor : g = (((ρ_ (A a)).inv ≫ (A a ◁ η[(finTensorFunctor A).obj s']) ≫ g) ⊗ₘ
          ((λ_ ((finTensorFunctor A).obj s')).inv ≫ (η[A a] ▷ (finTensorFunctor A).obj s') ≫ g)) ≫
          μ[R] := by
        calc g = 𝟙 (A a ⊗ (finTensorFunctor A).obj s') ≫ g := (Category.id_comp g).symm
          _ = (((ρ_ (A a)).inv ≫ (A a ◁ η[(finTensorFunctor A).obj s'])) ⊗ₘ
                ((λ_ ((finTensorFunctor A).obj s')).inv ≫ (η[A a] ▷ (finTensorFunctor A).obj s'))) ≫
              μ[A a ⊗ (finTensorFunctor A).obj s'] ≫ g := by
                rw [← hsplit, Category.assoc]
          _ = (((ρ_ (A a)).inv ≫ (A a ◁ η[(finTensorFunctor A).obj s'])) ⊗ₘ
                ((λ_ ((finTensorFunctor A).obj s')).inv ≫ (η[A a] ▷ (finTensorFunctor A).obj s'))) ≫
              (g ⊗ₘ g) ≫ μ[R] := by rw [hg_mon.mul_hom]
          _ = (((ρ_ (A a)).inv ≫ (A a ◁ η[(finTensorFunctor A).obj s']) ≫ g) ⊗ₘ
                ((λ_ ((finTensorFunctor A).obj s')).inv ≫ (η[A a] ▷ (finTensorFunctor A).obj s') ≫ g)) ≫
              μ[R] := by rw [tensor_comp_eq_assoc, Category.assoc, Category.assoc]
      have hleft : (ρ_ (A a)).inv ≫ (A a ◁ η[(finTensorFunctor A).obj s']) ≫ g = f a := by
        have hsub : ({a} : Finset I) ⊆ s := Finset.singleton_subset_iff.mpr ha
        have hsin : [a] = ({a} : Finset I).sort (· ≤ ·) := (Finset.sort_singleton _ _).symm
        have hmap : eqToHom (congrArg (tensorList A) hsin) ≫
            (finTensorFunctor A).map (homOfLE hsub) ≫ eS.hom =
            A a ◁ η[(finTensorFunctor A).obj s'] := by
          change eqToHom (congrArg (tensorList A) hsin) ≫
            tensorSublistMap A (({a} : Finset I).sort (· ≤ ·)) (s.sort (· ≤ ·)) ≫
            eqToHom (congrArg (tensorList A) hsort) = _
          rw [eqToHom_tensorSublistMap_right A hsort, eqToHom_tensorSublistMap_left A hsin,
            tensorSublistMap_cons_cons_eq,
            tensorSublistMap_nil_eq_one A (s'.sort (· ≤ ·)) (Finset.sortedLT_sort s').pairwise]
          rfl
        have hw : (finTensorFunctor A).map (homOfLE hsub) ≫ colimit.ι (finTensorFunctor A) s =
            colimit.ι (finTensorFunctor A) {a} :=
          colimit.w (finTensorFunctor A) (homOfLE hsub)
        rw [← hfac a]
        dsimp only [g, gluedIn]
        rw [← hmap]
        have hstep1 : ((eqToHom (congrArg (tensorList A) hsin) ≫
            (finTensorFunctor A).map (homOfLE hsub) ≫ eS.hom) ≫ eS.inv ≫
            colimit.ι (finTensorFunctor A) s ≫ Ψ) =
            eqToHom (congrArg (tensorList A) hsin) ≫
            ((finTensorFunctor A).map (homOfLE hsub) ≫ colimit.ι (finTensorFunctor A) s) ≫ Ψ := by
          rw [Category.assoc]
          congr 1
          exact (Category.assoc ((finTensorFunctor A).map (homOfLE hsub)) eS.hom _).trans
            (by rw [eS.hom_inv_id_assoc, ← Category.assoc]; rfl)
        have hstep2 : ((eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) a).symm) ≫
            colimit.ι (finTensorFunctor A) {a}) ≫ Ψ) =
            eqToHom (congrArg (tensorList A) hsin) ≫ colimit.ι (finTensorFunctor A) {a} ≫ Ψ :=
          Category.assoc _ _ _
        rw [hstep1, Category.assoc, hstep2]
        congr 2
        exact congrArg (· ≫ Ψ) hw
      have hright : (λ_ ((finTensorFunctor A).obj s')).inv ≫
            (η[A a] ▷ (finTensorFunctor A).obj s') ≫ g =
            listDesc A f (s'.sort (· ≤ ·)) := by
        have hsub : s' ⊆ s := Finset.erase_subset a s
        have hmap : (finTensorFunctor A).map (homOfLE hsub) ≫ eS.hom =
            (λ_ ((finTensorFunctor A).obj s')).inv ≫ (η[A a] ▷ (finTensorFunctor A).obj s') := by
          change tensorSublistMap A (s'.sort (· ≤ ·)) (s.sort (· ≤ ·)) ≫
            eqToHom (congrArg (tensorList A) hsort) = _
          rw [eqToHom_tensorSublistMap_right A hsort]
          exact tensorSublistMap_cons_self A (by simp [s'])
        have hw : (finTensorFunctor A).map (homOfLE hsub) ≫ colimit.ι (finTensorFunctor A) s =
            colimit.ι (finTensorFunctor A) s' :=
          colimit.w (finTensorFunctor A) (homOfLE hsub)
        rw [← ih s' hcard', ← hw, Category.assoc]
        dsimp only [g]
        rw [← Category.assoc (λ_ _).inv, ← hmap]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hfactor, hleft, hright]
      rfl
    have hstep : colimit.ι (finTensorFunctor A) s ≫ Ψ = eS.hom ≫ g := by
      dsimp only [g]; simp
    rw [hstep, hg_eq]
    exact eqToHom_listDesc A f hsort

lemma glued_universal (R : C) [MonObj R] [IsCommMonObj R]
    (f : ∀ i : I, A i ⟶ R) [∀ i, IsMonHom (f i)] :
    ∃! Φ : gluedObj A ⟶ R,
      @IsMonHom C _ _ (gluedObj A) R (gluedMonObj A) _ Φ ∧ ∀ i : I, gluedIn A i ≫ Φ = f i := by
  let _ : MonObj (gluedObj A) := gluedMonObj A
  let c : Cocone (finTensorFunctor A) :=
    { pt := R
      ι :=
        { app := fun s => listDesc A f (s.sort (· ≤ ·))
          naturality := fun {s t} g => by
            dsimp [finTensorFunctor]
            rw [Category.comp_id]
            exact tensorSublistMap_listDesc A f (t.sort (· ≤ ·)) (s.sort (· ≤ ·))
              (Finset.sortedLT_sort s).pairwise (Finset.sortedLT_sort t).pairwise
              (sublist_of_pairwise_lt _ _ (Finset.sortedLT_sort s).pairwise
                (Finset.sortedLT_sort t).pairwise
                (fun _ hx => (Finset.mem_sort _).mpr ((leOfHom g) ((Finset.mem_sort _).mp hx)))) } }
  let Φ : gluedObj A ⟶ R := colimit.desc (finTensorFunctor A) c
  have hΦ_ι : ∀ s : Finset I, colimit.ι (finTensorFunctor A) s ≫ Φ = listDesc A f (s.sort (· ≤ ·)) :=
    fun s => colimit.ι_desc c s
  have hΦ_mon : IsMonHom Φ := by
    constructor
    · change gluedOne A ≫ Φ = η[R]
      dsimp [gluedOne]
      rw [Category.assoc, hΦ_ι ∅]
      have hsort : [] = (∅ : Finset I).sort (· ≤ ·) := (Finset.sort_empty _).symm
      exact eqToHom_listDesc A f hsort
    · change gluedMul A ≫ Φ = (Φ ⊗ₘ Φ) ≫ μ[R]
      refine hom_ext_tensor A fun s t => ?_
      rw [← Category.assoc, ι_tensor_ι_gluedMul A s t (s ∪ t)
        Finset.subset_union_left Finset.subset_union_right, Category.assoc, Category.assoc,
        hΦ_ι (s ∪ t)]
      have hmh : IsMonHom (listDesc A f ((s ∪ t).sort (· ≤ ·))) :=
        isMonHom_listDesc A f ((s ∪ t).sort (· ≤ ·))
      have hmul := hmh.mul_hom
      change μ[(finTensorFunctor A).obj (s ∪ t)] ≫ listDesc A f ((s ∪ t).sort (· ≤ ·)) =
        (listDesc A f ((s ∪ t).sort (· ≤ ·)) ⊗ₘ listDesc A f ((s ∪ t).sort (· ≤ ·))) ≫ μ[R] at hmul
      rw [hmul]
      have h1 : (finTensorFunctor A).map (homOfLE Finset.subset_union_left) ≫
          listDesc A f ((s ∪ t).sort (· ≤ ·)) = listDesc A f (s.sort (· ≤ ·)) := by
        simpa [c] using c.w (homOfLE (Finset.subset_union_left : s ⊆ s ∪ t))
      have h2 : (finTensorFunctor A).map (homOfLE Finset.subset_union_right) ≫
          listDesc A f ((s ∪ t).sort (· ≤ ·)) = listDesc A f (t.sort (· ≤ ·)) := by
        simpa [c] using c.w (homOfLE (Finset.subset_union_right : t ⊆ s ∪ t))
      have hL : ((finTensorFunctor A).map (homOfLE Finset.subset_union_left) ⊗ₘ
            (finTensorFunctor A).map (homOfLE Finset.subset_union_right)) ≫
          ((listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R) ⊗ₘ
            (listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R)) ≫ μ[R] =
          ((listDesc A f (s.sort (· ≤ ·)) : (finTensorFunctor A).obj s ⟶ R) ⊗ₘ
            (listDesc A f (t.sort (· ≤ ·)) : (finTensorFunctor A).obj t ⟶ R)) ≫ μ[R] := by
        rw [← Category.assoc]
        have htc := tensor_comp_eq
          ((finTensorFunctor A).map (homOfLE Finset.subset_union_left))
          (listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R)
          ((finTensorFunctor A).map (homOfLE Finset.subset_union_right))
          (listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R)
        exact congrArg (· ≫ μ[R]) (htc.trans (by rw [h1, h2]; rfl))
      change ((finTensorFunctor A).map (homOfLE Finset.subset_union_left) ⊗ₘ
            (finTensorFunctor A).map (homOfLE Finset.subset_union_right)) ≫
          ((listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R) ⊗ₘ
            (listDesc A f ((s ∪ t).sort (· ≤ ·)) : (finTensorFunctor A).obj (s ∪ t) ⟶ R)) ≫ μ[R] = _
      rw [hL]
      have htc2 : ((listDesc A f (s.sort (· ≤ ·)) : (finTensorFunctor A).obj s ⟶ R) ⊗ₘ
            (listDesc A f (t.sort (· ≤ ·)) : (finTensorFunctor A).obj t ⟶ R)) ≫ μ[R] =
          (colimit.ι (finTensorFunctor A) s ⊗ₘ colimit.ι (finTensorFunctor A) t) ≫
            (Φ ⊗ₘ Φ) ≫ μ[R] := by
        rw [← hΦ_ι s, ← hΦ_ι t, ← Category.assoc]
        exact congrArg (· ≫ μ[R]) (tensor_comp_eq
          (colimit.ι (finTensorFunctor A) s) Φ
          (colimit.ι (finTensorFunctor A) t) Φ).symm
      exact htc2
  have hΦ_in : ∀ i : I, gluedIn A i ≫ Φ = f i := by
    intro i
    dsimp only [gluedIn]
    have hassoc : (eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫
        colimit.ι (finTensorFunctor A) {i}) ≫ Φ =
        eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫
        (colimit.ι (finTensorFunctor A) {i} ≫ Φ) := Category.assoc _ _ _
    rw [Category.assoc, hassoc]
    have hstep : eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫
        (colimit.ι (finTensorFunctor A) {i} ≫ Φ) = listDesc A f [i] := by
      have h1 := hΦ_ι {i}
      have h2 := eqToHom_listDesc A f (Finset.sort_singleton (· ≤ ·) i).symm
      exact (congrArg (eqToHom (congrArg (tensorList A) (Finset.sort_singleton (· ≤ ·) i).symm) ≫ ·) h1).trans h2
    rw [hstep]
    dsimp only [listDesc]
    rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  refine ⟨Φ, ⟨hΦ_mon, hΦ_in⟩, ?_⟩
  intro Ψ ⟨hΨ_mon, hΨ_in⟩
  refine colimit.hom_ext fun s => ?_
  rw [listDesc_unique A f Ψ hΨ_mon hΨ_in s, hΦ_ι s]

/-! Non-vanishing under AB5, flatness, and unit monomorphisms -/

omit [∀ i, IsCommMonObj (A i)] [∀ Y : C, PreservesFilteredColimitsOfSize.{v, v} (tensorLeft Y)] in
lemma mono_gluedOne
    [AB5OfSize.{v, v} C]
    (hflat : ∀ Y : C, (tensorLeft Y).PreservesMonomorphisms)
    (hmono : ∀ i : I, Mono η[A i]) :
    Mono (gluedOne A) := by
  let φ : (Functor.const (Finset I)).obj (𝟙_ C) ⟶ finTensorFunctor A :=
    { app := fun s =>
        (eqToHom (by simp [finTensorFunctor, tensorList]) : 𝟙_ C ⟶ (finTensorFunctor A).obj ∅) ≫
          (finTensorFunctor A).map (homOfLE (Finset.empty_subset s))
      naturality := fun {s t} g => by
        dsimp
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
        rfl }
  have : ∀ s : Finset I, Mono (φ.app s) := by
    intro s
    dsimp only [φ]
    have : Mono ((finTensorFunctor A).map (homOfLE (Finset.empty_subset s))) :=
      mono_tensorSublistMap A hflat hmono (s.sort (· ≤ ·)) ((∅ : Finset I).sort (· ≤ ·))
        (Finset.sortedLT_sort ∅).pairwise (Finset.sortedLT_sort s).pairwise
        (sublist_of_pairwise_lt _ _ (Finset.sortedLT_sort ∅).pairwise
          (Finset.sortedLT_sort s).pairwise (by simp))
    exact mono_comp _ _
  have : Mono φ := NatTrans.mono_of_mono_app φ
  have : IsConnected (Finset I) := IsFiltered.isConnected (Finset I)
  exact colim.map_mono' φ (isColimitConstCocone (Finset I) (𝟙_ C))
    (colimit.isColimit (finTensorFunctor A)) (gluedOne A) (fun s => by
      dsimp only [constCocone, colimit.cocone_ι, φ, gluedOne]
      simp only [NatTrans.id_app, Category.id_comp, Category.assoc, colimit.w])

end ColimitMon

end FiniteTensor

end OMA.P_mo_346179_c3

theorem OMA.solution : type_of% @OMA.S_mo_346179_c3.main := by
  intro C _ _ _ _ _ _ _ _ I X d A _ _ htriv
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B : C := OMA.P_mo_346179_c3.gluedObj A
  let _ : MonObj B := OMA.P_mo_346179_c3.gluedMonObj A
  have hcomm : IsCommMonObj B := OMA.P_mo_346179_c3.gluedIsCommMonObj A
  have hin_mon : ∀ i : I, IsMonHom (OMA.P_mo_346179_c3.gluedIn A i) :=
    OMA.P_mo_346179_c3.isMonHom_gluedIn A
  refine ⟨B, OMA.P_mo_346179_c3.gluedMonObj A, hcomm,
    ⟨OMA.P_mo_346179_c3.gluedIn A, hin_mon,
      fun R _ _ f _ => OMA.P_mo_346179_c3.glued_universal A R f⟩,
    ?_, ?_, ?_⟩
  · intro i
    have : IsMonHom (OMA.P_mo_346179_c3.gluedIn A i) := hin_mon i
    exact OMA.P_mo_346179_c3.isLeftTrivializedBy_of_monHom
      (OMA.P_mo_346179_c3.gluedIn A i) (X i) (d i) (htriv i)
  · intro i
    have : IsMonHom (OMA.P_mo_346179_c3.gluedIn A i) := hin_mon i
    exact OMA.P_mo_346179_c3.isRightTrivializedBy_of_isLeftTrivializedBy B (X i) (d i)
      (OMA.P_mo_346179_c3.isLeftTrivializedBy_of_monHom
        (OMA.P_mo_346179_c3.gluedIn A i) (X i) (d i) (htriv i))
  · intro hAB5 hflat hmono
    have hη : Mono η[B] := OMA.P_mo_346179_c3.mono_gluedOne A hflat hmono
    refine ⟨hη, fun hunit hBzero => hunit ?_⟩
    rw [IsZero.iff_id_eq_zero] at hBzero ⊢
    have hzero : (𝟙 (𝟙_ C)) ≫ η[B] = (0 : 𝟙_ C ⟶ 𝟙_ C) ≫ η[B] := by
      rw [Category.id_comp, Limits.zero_comp]
      calc η[B] = η[B] ≫ 𝟙 B := by simp
        _ = η[B] ≫ 0 := by rw [hBzero]
        _ = 0 := by simp
    exact hη.right_cancellation _ _ hzero
