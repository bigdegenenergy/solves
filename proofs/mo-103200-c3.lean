import OMAStatements.S_mo_103200_c3

/-!
The discrete natural-number fibre comes from mo-103200-c2. The three
examples use constant pseudofunctors with effective descent on the terminal
site. Translation equivalences give the comparison on every site.
-/

namespace OMA.P_mo_103200_c3

open CategoryTheory MonoidalCategory Bicategory Opposite OMA.S_mo_103200_c3

private theorem translation_iff (C : Type*) [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] :
    (∀ X : C, (tensorLeft X).IsEquivalence) ↔ TensorInverses C := by
  constructor
  · intro h X
    letI := h X
    let e := (tensorLeft X).asEquivalence
    exact ⟨e.inverse.obj (𝟙_ C), ⟨e.counitIso.app (𝟙_ C)⟩⟩
  · intro h X
    obtain ⟨Y, ⟨e⟩⟩ := h X
    let toId (A B : C) (i : A ⊗ B ≅ 𝟙_ C) :
        tensorLeft B ⋙ tensorLeft A ≅ 𝟭 C :=
      (tensorLeftTensor A B).symm ≪≫ (curriedTensor C).mapIso i ≪≫ leftUnitorNatIso C
    let eqv := CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
      (toId Y X (β_ Y X ≪≫ e)).symm (toId X Y e)
    exact eqv.isEquivalence_functor

private abbrev pointFamily (C : Type) [Category.{0} C] :
    LocallyDiscrete PointSiteᵒᵖ ⥤ᵖ Cat.{0,0} :=
  ((Functor.const PointSiteᵒᵖ).obj (Cat.of C)).toPseudofunctor'

private abbrev pointMonoidal (C : Type) [Category.{0} C] [MonoidalCategory C] :
    ∀ U, MonoidalCategory (Fibre (pointFamily C) U) :=
  fun _ => inferInstanceAs (MonoidalCategory C)

private abbrev pointSymmetric (C : Type) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    letI := pointMonoidal C
    ∀ U, SymmetricCategory (Fibre (pointFamily C) U) :=
  fun _ => inferInstanceAs (SymmetricCategory C)

private def pointRestrictions (C : Type) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    letI := pointMonoidal C
    letI := pointSymmetric C
    SymmetricRestrictions (pointFamily C) := by
  letI := pointMonoidal C
  letI := pointSymmetric C
  exact
    { braided := fun {_ _} _ => inferInstanceAs (𝟭 C).Braided
      mapIdMonoidal := fun _ => by
        change NatTrans.IsMonoidal (𝟙 (𝟭 C))
        infer_instance
      mapCompMonoidal := fun _ _ => by
        exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.leftUnitor (𝟭 C)).inv)) }

private theorem pointDescent (C : Type) [Category.{0} C] :
    (pointFamily C).IsStack pointTopology := by
  let F := pointFamily C
  apply Pseudofunctor.IsStack.of_isStackFor
  intro U R hR
  rw [GrothendieckTopology.bot_covering] at hR
  let f : Unit → (U ⟶ U) := fun _ => 𝟙 U
  have hs : Sieve.ofArrows (fun _ : Unit => U) f = ⊤ :=
    Sieve.id_mem_iff_eq_top.mp (Sieve.ofArrows_mk (fun _ : Unit => U) f ())
  rw [F.isStackFor_iff_of_sieve_eq (R' := Presieve.ofArrows (fun _ : Unit => U) f)
    (show Sieve.generate R.arrows = Sieve.ofArrows _ f by rwa [Sieve.generate_sieve, hs])]
  rw [F.isStackFor_ofArrows_iff]
  have trivialGluing (D : F.DescentData f) {Y : PointSite} (q : Y ⟶ U)
      (i : Unit) (g h : Y ⟶ U) (hg : g ≫ f i = q) (hh : h ≫ f i = q) :
      D.hom q (i₁ := i) (i₂ := i) g h hg hh = 𝟙 (D.obj i) := by
    have e : g = h := Subsingleton.elim _ _
    subst h
    exact D.hom_self q g hg
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y g h eq
    exact congrArg (fun k => Pseudofunctor.DescentData.Hom.hom k ()) eq
  · intro X Y g
    refine ⟨g.hom (), ?_⟩
    ext i
    cases i
    rfl
  · intro D
    refine ⟨D.obj (), ⟨Pseudofunctor.DescentData.isoMk
      (fun i => by cases i; exact Iso.refl _) ?_⟩⟩
    intro Y q i j g h hg hh
    cases i
    cases j
    simp only [trivialGluing, Iso.refl_hom]
    rfl

private instance : SymmetricCategory (Discrete ℕ) where
  braiding X Y := Discrete.eqToIso (Nat.add_comm X.as Y.as)
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _
  symmetry := by intros; exact Subsingleton.elim _ _

/-- Objects have grades in A. An arrow stays in its grade and carries a
weight in M. Both composition and tensor add weights. -/
private structure Weighted (A M : Type) where
  grade : A

private structure Arrow {A M : Type} (X Y : Weighted A M) where
  preserves : X = Y
  weight : M

private theorem arrow_ext {A M : Type} {X Y : Weighted A M} {f g : Arrow X Y}
    (h : f.weight = g.weight) : f = g := by
  cases f
  cases g
  cases h
  rfl

private instance {A M : Type} [AddMonoid M] : Category (Weighted A M) where
  Hom := Arrow
  id X := ⟨rfl, 0⟩
  comp f g := ⟨f.preserves.trans g.preserves, f.weight + g.weight⟩
  id_comp := by intros; apply arrow_ext; apply zero_add
  comp_id := by intros; apply arrow_ext; apply add_zero
  assoc := by intros; apply arrow_ext; apply add_assoc

private def zeroIso {A M : Type} [AddMonoid M] {X Y : Weighted A M}
    (h : X = Y) : X ≅ Y where
  hom := ⟨h, 0⟩
  inv := ⟨h.symm, 0⟩
  hom_inv_id := by apply arrow_ext; exact zero_add 0
  inv_hom_id := by apply arrow_ext; exact zero_add 0

private instance {A M : Type} [AddCommMonoid A] [AddCommMonoid M] :
    MonoidalCategory (Weighted A M) where
  tensorObj X Y := ⟨X.grade + Y.grade⟩
  whiskerLeft X {_ _} f := ⟨congrArg (fun Y => Weighted.mk (M := M) (X.grade + Y.grade)) f.preserves, f.weight⟩
  whiskerRight {_ _} f Y := ⟨congrArg (fun X => Weighted.mk (M := M) (X.grade + Y.grade)) f.preserves, f.weight⟩
  tensorHom f g :=
    ⟨congrArg₂ (fun X Y => Weighted.mk (M := M) (X.grade + Y.grade)) f.preserves g.preserves, f.weight + g.weight⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := zeroIso (congrArg Weighted.mk (add_assoc X.grade Y.grade Z.grade))
  leftUnitor X := zeroIso (congrArg Weighted.mk (zero_add X.grade))
  rightUnitor X := zeroIso (congrArg Weighted.mk (add_zero X.grade))
  tensorHom_def := by intros; apply arrow_ext; rfl
  id_tensorHom_id := by intros; apply arrow_ext; exact zero_add 0
  tensorHom_comp_tensorHom := by
    intro _ _ _ _ _ _ f₁ f₂ g₁ g₂
    apply arrow_ext
    exact add_add_add_comm f₁.weight f₂.weight g₁.weight g₂.weight
  whiskerLeft_id := by intros; apply arrow_ext; rfl
  id_whiskerRight := by intros; apply arrow_ext; rfl
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    apply arrow_ext
    change (f.weight + g.weight) + h.weight + 0 = 0 + (f.weight + (g.weight + h.weight))
    simp [add_assoc]
  leftUnitor_naturality := by
    intro _ _ f
    apply arrow_ext
    change f.weight + 0 = 0 + f.weight
    simp
  rightUnitor_naturality := by
    intro _ _ f
    apply arrow_ext
    change f.weight + 0 = 0 + f.weight
    simp
  pentagon := by intros; apply arrow_ext; change (0 : M) + (0 + 0) = 0 + 0; simp
  triangle := by intros; apply arrow_ext; exact zero_add 0

private def weightedSymmetry {A M : Type} [AddCommMonoid A] [AddCommMonoid M]
    (b : A → A → M)
    (leftAdd : ∀ x y z, b (x + y) z = b x z + b y z)
    (rightAdd : ∀ x y z, b x (y + z) = b x y + b x z)
    (skew : ∀ x y, b x y + b y x = 0) :
    SymmetricCategory (Weighted A M) where
  braiding X Y :=
    { hom := ⟨congrArg Weighted.mk (add_comm X.grade Y.grade), b X.grade Y.grade⟩
      inv := ⟨congrArg Weighted.mk (add_comm Y.grade X.grade), b Y.grade X.grade⟩
      hom_inv_id := by apply arrow_ext; exact skew _ _
      inv_hom_id := by apply arrow_ext; exact skew _ _ }
  braiding_naturality_right := by
    intro X Y Z f
    apply arrow_ext
    change f.weight + b X.grade Z.grade = b X.grade Y.grade + f.weight
    rw [congrArg Weighted.grade f.preserves, add_comm]
  braiding_naturality_left := by
    intro X Y f Z
    apply arrow_ext
    change f.weight + b Y.grade Z.grade = b X.grade Z.grade + f.weight
    rw [congrArg Weighted.grade f.preserves, add_comm]
  hexagon_forward := by
    intro X Y Z
    apply arrow_ext
    change 0 + (b X.grade (Y.grade + Z.grade) + 0) =
      b X.grade Y.grade + (0 + b X.grade Z.grade)
    simpa using rightAdd X.grade Y.grade Z.grade
  hexagon_reverse := by
    intro X Y Z
    apply arrow_ext
    change 0 + (b (X.grade + Y.grade) Z.grade + 0) =
      b Y.grade Z.grade + (0 + b X.grade Z.grade)
    simpa [add_comm] using leftAdd X.grade Y.grade Z.grade
  symmetry := by intros; apply arrow_ext; apply skew

private theorem weightedInverses {A M : Type} [AddCommGroup A] [AddCommMonoid M] :
    TensorInverses (Weighted A M) := by
  intro X
  exact ⟨⟨-X.grade⟩, ⟨zeroIso (congrArg Weighted.mk (add_neg_cancel X.grade))⟩⟩

private theorem noninvertibleArrows :
    ¬ AllArrowsInvertible (Weighted (ZMod 2) ℕ) := by
  intro h
  let X : Weighted (ZMod 2) ℕ := ⟨0⟩
  let f : X ⟶ X := ⟨rfl, 1⟩
  letI := h f
  have eq := congrArg Arrow.weight (IsIso.hom_inv_id f)
  change 1 + (inv f).weight = 0 at eq
  omega

private theorem signsAreInvertible : AllArrowsInvertible (Weighted (ZMod 2) (ZMod 2)) := by
  intro X Y f
  let e : X ≅ Y :=
    { hom := f
      inv := ⟨f.preserves.symm, -f.weight⟩
      hom_inv_id := by apply arrow_ext; exact add_neg_cancel f.weight
      inv_hom_id := by apply arrow_ext; exact neg_add_cancel f.weight }
  exact e.isIso_hom

private def signSymmetry : SymmetricCategory (Weighted (ZMod 2) (ZMod 2)) :=
  weightedSymmetry (· * ·) add_mul mul_add fun x y => by
    rw [mul_comm y x, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

end OMA.P_mo_103200_c3

open CategoryTheory MonoidalCategory Opposite OMA.S_mo_103200_c3 OMA.P_mo_103200_c3

theorem OMA.solution : type_of% @OMA.S_mo_103200_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ J F _ _ restrictions stack
    constructor
    · rintro ⟨_, hf⟩
      exact ⟨fun U => (hf U).1, fun U => (translation_iff _).mp (hf U).2.1,
        fun U => (hf U).2.2⟩
    · rintro ⟨ha, ht, hd⟩
      exact ⟨stack, fun U => ⟨ha U, (translation_iff _).mpr (ht U), hd U⟩⟩
  · let C := Weighted (ZMod 2) ℕ
    letI : SymmetricCategory C := weightedSymmetry (fun _ _ => 0)
      (by simp) (by simp) (by simp)
    refine ⟨pointFamily C, pointMonoidal C, pointSymmetric C, pointRestrictions C, pointDescent C,
      fun h => noninvertibleArrows (h.2 (op ⟨()⟩)).1,
      fun _ => noninvertibleArrows, fun _ => weightedInverses, ?_⟩
    intro U X
    apply arrow_ext
    rfl
  · let C := Discrete ℕ
    have noInverse : ¬ TensorInverses C := by
      intro h
      obtain ⟨Y, ⟨e⟩⟩ := h (Discrete.mk 1)
      have he : 1 + Y.as = 0 := Discrete.eq_of_hom e.hom
      omega
    have arrows : AllArrowsInvertible (Discrete ℕ) := by
      intro X Y f
      infer_instance
    have diagonal : DiagonalSymmetry (Discrete ℕ) := by
      intro X
      exact Subsingleton.elim _ _
    exact ⟨pointFamily C, pointMonoidal C, pointSymmetric C, pointRestrictions C, pointDescent C,
      fun h => noInverse ((translation_iff C).mp (h.2 (op ⟨()⟩)).2.1),
      fun _ => arrows, fun _ => noInverse, fun _ => diagonal⟩
  · let C := Weighted (ZMod 2) (ZMod 2)
    letI : SymmetricCategory C := signSymmetry
    have noDiagonal : ¬ DiagonalSymmetry C := by
      intro h
      have eq := congrArg Arrow.weight (h ⟨1⟩)
      change (1 : ZMod 2) * 1 = 0 at eq
      exact one_ne_zero (α := ZMod 2) (by simpa using eq)
    exact ⟨pointFamily C, pointMonoidal C, pointSymmetric C, pointRestrictions C, pointDescent C,
      fun h => noDiagonal (h.2 (op ⟨()⟩)).2.2,
      fun _ => signsAreInvertible, fun _ => weightedInverses, fun _ => noDiagonal⟩
