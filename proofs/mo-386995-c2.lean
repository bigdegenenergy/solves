import OMAStatements.S_mo_386995_c2

open OMA.S_mo_386995_c2 CategoryTheory CategoryTheory.Functor

namespace OMA.P_mo_386995_c2

universe u

def rels (S : Semigrp.{u}) : Set (FreeGroup S) :=
  {r | ∃ x y : S, r = FreeGroup.of (x * y) * (FreeGroup.of x * FreeGroup.of y)⁻¹}

abbrev completion (S : Semigrp.{u}) : GrpCat.{u} := GrpCat.of (PresentedGroup (rels S))

def gen (S : Semigrp.{u}) : S ⟶ forgetGrpSemigrp.obj (completion S) :=
  Semigrp.ofHom {
    toFun := PresentedGroup.of
    map_mul' := fun x y => by
      change PresentedGroup.mk (rels S) (FreeGroup.of (x * y)) =
        PresentedGroup.mk (rels S) (FreeGroup.of x) * PresentedGroup.mk (rels S) (FreeGroup.of y)
      rw [← map_mul]
      exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨x, y, rfl⟩ }

theorem gen_apply (S : Semigrp.{u}) (x : S) : gen S x = PresentedGroup.of x := rfl

theorem respects {S : Semigrp.{u}} {G : GrpCat.{u}}
    (f : S ⟶ forgetGrpSemigrp.obj G) :
    ∀ r ∈ rels S, FreeGroup.lift (β := (G : Type u)) (fun x : S => f x) r = 1 := by
  rintro _ ⟨x, y, rfl⟩
  simp only [_root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of, mul_inv_cancel]

def extend {S : Semigrp.{u}} {G : GrpCat.{u}}
    (f : S ⟶ forgetGrpSemigrp.obj G) : completion S ⟶ G :=
  GrpCat.ofHom (PresentedGroup.toGroup (respects f))

theorem extend_gen {S : Semigrp.{u}} {G : GrpCat.{u}}
    (f : S ⟶ forgetGrpSemigrp.obj G) (x : S) : extend f (gen S x) = f x :=
  PresentedGroup.toGroup.of (respects f)

theorem completion_ext {S : Semigrp.{u}} {G : GrpCat.{u}} {f g : completion S ⟶ G}
    (h : ∀ x : S, f (gen S x) = g (gen S x)) : f = g :=
  GrpCat.hom_ext (PresentedGroup.ext h)

def reflect : Semigrp.{u} ⥤ GrpCat.{u} where
  obj := completion
  map f := extend (f ≫ gen _)
  map_id S := by
    apply completion_ext
    intro x
    exact extend_gen (𝟙 S ≫ gen S) x
  map_comp f g := by
    apply completion_ext
    intro x
    change extend ((f ≫ g) ≫ gen _) (gen _ x) =
      extend (g ≫ gen _) (extend (f ≫ gen _) (gen _ x))
    rw [extend_gen, extend_gen]
    change gen _ (g (f x)) = extend (g ≫ gen _) (gen _ (f x))
    rw [extend_gen]
    rfl

def homEquiv (S : Semigrp.{u}) (G : GrpCat.{u}) :
    (completion S ⟶ G) ≃ (S ⟶ forgetGrpSemigrp.obj G) where
  toFun f := gen S ≫ forgetGrpSemigrp.map f
  invFun := extend
  left_inv f := completion_ext fun x => extend_gen _ x
  right_inv f := Semigrp.ext fun x => extend_gen f x

def adj : reflect.{u} ⊣ forgetGrpSemigrp.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv
    homEquiv_naturality_left_symm := by
      intro S T G f g
      apply completion_ext
      intro x
      change extend (f ≫ g) (gen S x) = extend g (extend (f ≫ gen T) (gen S x))
      rw [extend_gen, extend_gen]
      change g (f x) = extend g (gen T (f x))
      rw [extend_gen]
    homEquiv_naturality_right := by
      intros
      apply Semigrp.ext
      intro x
      rfl }

theorem fullForget : forgetGrpSemigrp.{u}.Full where
  map_surjective {G H} f :=
    ⟨GrpCat.ofHom (MonoidHom.mk' (fun x : G => (f x : H)) f.hom.map_mul),
      Semigrp.ext fun _ => rfl⟩

theorem image_iff (S : Semigrp.{u}) :
    (∃ G : GrpCat.{u}, Nonempty (forgetGrpSemigrp.obj G ≅ S)) ↔
      (Nonempty S ∧ ∀ a : S, Function.Surjective (fun x : S => a * x) ∧
        Function.Surjective (fun x : S => x * a)) := by
  constructor
  · rintro ⟨G, ⟨i⟩⟩
    let e : G ≃* S := i.semigrpIsoToMulEquiv
    refine ⟨⟨e 1⟩, ?_⟩
    intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    constructor <;> intro b <;> obtain ⟨y, rfl⟩ := e.surjective b
    · exact ⟨e (x⁻¹ * y), by
        change e x * e (x⁻¹ * y) = e y
        rw [← map_mul, mul_inv_cancel_left]⟩
    · exact ⟨e (y * x⁻¹), by
        change e (y * x⁻¹) * e x = e y
        rw [← map_mul, inv_mul_cancel_right]⟩
  · rintro ⟨⟨a⟩, h⟩
    obtain ⟨e, he⟩ := (h a).1 a
    change a * e = a at he
    have rightId (x : S) : x * e = x := by
      obtain ⟨y, rfl⟩ := (h a).2 x
      change (y * a) * e = y * a
      rw [mul_assoc, he]
    have leftId (x : S) : e * x = x := by
      obtain ⟨y, rfl⟩ := (h e).1 x
      change e * (e * y) = e * y
      rw [← mul_assoc, rightId]
    have hasInv (x : S) : ∃ y : S, y * x = e := (h x).2 e
    letI : One S := ⟨e⟩
    letI : Inv S := ⟨fun x => Classical.choose (hasInv x)⟩
    let group : Group S := Group.ofLeftAxioms mul_assoc leftId
      (fun x => Classical.choose_spec (hasInv x))
    exact ⟨@GrpCat.of S group, ⟨Iso.refl S⟩⟩

end OMA.P_mo_386995_c2

open OMA.P_mo_386995_c2

theorem OMA.solution : type_of% @OMA.S_mo_386995_c2.main := by
  letI := fullForget
  letI : forgetGrpSemigrp.Faithful := inferInstance
  letI : Reflective forgetGrpSemigrp := { L := reflect, adj := adj }
  refine ⟨inferInstance, inferInstance, ⟨inferInstance⟩, ?_, image_iff⟩
  intro L h
  refine ⟨inferInstance, ?_⟩
  change IsIso (whiskerRight (whiskerLeft L h.counit) forgetGrpSemigrp)
  infer_instance
