import OMAStatements.S_mo_230947_c3
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
Proof of `OMA.S_mo_230947_c3.main`.

The unit characterization for `T P`, the free-group/abelianization basis equivalence, and the
injectivity of the diagonal map `T P → ℤ[F P]` are adapted from `mo-230947-c2`.
-/

namespace OMA.P_mo_230947_c3

open OMA.S_mo_230947_c3 CategoryTheory Limits Opposite Simplicial
open scoped TensorProduct

lemma F.map_gen {P Q : Pointed.{0}} (f : P ⟶ Q) (x : P.X) :
    F.map f (gen P x) = gen Q (f.toFun x) :=
  PresentedGroup.toGroup.of _

lemma F.map_id (P : Pointed.{0}) : F.map (𝟙 P) = MonoidHom.id (F P) := by
  apply PresentedGroup.ext
  intro x
  exact F.map_gen (𝟙 P) x

lemma F.map_comp {P Q R : Pointed.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
    F.map (f ≫ g) = (F.map g).comp (F.map f) := by
  apply PresentedGroup.ext
  intro x
  change F.map (f ≫ g) (gen P x) = F.map g (F.map f (gen P x))
  rw [F.map_gen, F.map_gen, F.map_gen]
  rfl

lemma ZF.map_id (P : Pointed.{0}) : ZF.map (𝟙 P) = RingHom.id (ZF P) := by
  unfold ZF.map
  rw [F.map_id, MonoidAlgebra.mapDomainRingHom_id]

lemma ZF.map_comp {P Q R : Pointed.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
    ZF.map (f ≫ g) = (ZF.map g).comp (ZF.map f) := by
  unfold ZF.map
  rw [F.map_comp, MonoidAlgebra.mapDomainRingHom_comp]

lemma T.map_id (P : Pointed.{0}) : T.map (𝟙 P) = RingHom.id (T P) := by
  have h : (T.map (𝟙 P)).toIntAlgHom = AlgHom.id ℤ (T P) := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ x) = TensorAlgebra.ι ℤ x
    rw [TensorAlgebra.lift_ι_apply]
    simp [F.map_id]
  ext a
  exact DFunLike.congr_fun h a

lemma T.map_comp {P Q R : Pointed.{0}} (f : P ⟶ Q) (g : Q ⟶ R) :
    T.map (f ≫ g) = (T.map g).comp (T.map f) := by
  have h : (T.map (f ≫ g)).toIntAlgHom = ((T.map g).toIntAlgHom).comp (T.map f).toIntAlgHom := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ x) =
      T.map g (TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ x))
    rw [TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
    change TensorAlgebra.ι ℤ _ = TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ _)
    rw [TensorAlgebra.lift_ι_apply]
    simp [F.map_comp]
  ext a
  exact DFunLike.congr_fun h a

/- Part 1: Units and basis helpers (reused from mo-230947-c2) -/

section units
variable {S : Type}

noncomputable def gr : FreeAlgebra ℤ S →ₐ[ℤ] Polynomial (FreeAlgebra ℤ S) :=
  FreeAlgebra.lift ℤ fun s => Polynomial.C (FreeAlgebra.ι ℤ s) * Polynomial.X

noncomputable def evOne : Polynomial (FreeAlgebra ℤ S) →+* FreeAlgebra ℤ S :=
  Polynomial.eval₂RingHom' (RingHom.id _) 1 fun a => Commute.one_right a

lemma evOne_gr (a : FreeAlgebra ℤ S) : evOne (gr a) = a := by
  have : (evOne.toIntAlgHom.comp gr : FreeAlgebra ℤ S →ₐ[ℤ] FreeAlgebra ℤ S) = AlgHom.id ℤ _ := by
    apply FreeAlgebra.hom_ext
    funext s
    change evOne (gr (FreeAlgebra.ι ℤ s)) = FreeAlgebra.ι ℤ s
    simp [gr, evOne]
  exact DFunLike.congr_fun this a

lemma coeff_gr (a : FreeAlgebra ℤ S) :
    (gr a).coeff 0 = algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) a) := by
  have : (Polynomial.constantCoeff.toIntAlgHom.comp gr : FreeAlgebra ℤ S →ₐ[ℤ] FreeAlgebra ℤ S) =
      (Algebra.ofId ℤ _).comp (FreeAlgebra.lift ℤ fun _ => (0 : ℤ)) := by
    apply FreeAlgebra.hom_ext
    funext s
    change Polynomial.constantCoeff (gr (FreeAlgebra.ι ℤ s)) =
      algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) (FreeAlgebra.ι ℤ s))
    simp [gr]
  exact DFunLike.congr_fun this a

lemma unit_free {u : FreeAlgebra ℤ S} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have h1 : (gr u).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hu.map gr)
  have h2 := Polynomial.eq_C_of_natDegree_eq_zero h1
  have h3 : u = algebraMap ℤ _ (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) u) := by
    rw [← coeff_gr]
    conv_lhs => rw [← evOne_gr u, h2]
    simp [evOne]
  have h4 : IsUnit (FreeAlgebra.lift ℤ (fun _ => (0 : ℤ)) u) := hu.map _
  rcases Int.isUnit_iff.1 h4 with h | h
  · left; rw [h3, h, map_one]
  · right; rw [h3, h, map_neg, map_one]

end units

abbrev S (P : Pointed.{0}) : Type := {x : P.X // x ≠ P.point}

lemma gen_point (P : Pointed.{0}) : gen P P.point = 1 := PresentedGroup.one_of_mem rfl

open Classical in
noncomputable def toFree (P : Pointed.{0}) : F P →* FreeGroup (S P) :=
  PresentedGroup.toGroup (f := fun x => if h : x = P.point then 1 else FreeGroup.of ⟨x, h⟩) (by
    rintro _ rfl
    simp)

lemma toFree_gen {P : Pointed.{0}} (s : S P) : toFree P (gen P s) = FreeGroup.of s := by
  unfold toFree gen
  rw [PresentedGroup.toGroup.of]
  simp [s.2]

def ofFree (P : Pointed.{0}) : FreeGroup (S P) →* F P := FreeGroup.lift fun s => gen P s

lemma ofFree_toFree (P : Pointed.{0}) : (ofFree P).comp (toFree P) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  by_cases h : x = P.point
  · subst h
    change ofFree P (toFree P (gen P P.point)) = gen P P.point
    rw [gen_point, map_one, map_one]
  · change ofFree P (toFree P (gen P (⟨x, h⟩ : S P))) = gen P x
    rw [toFree_gen]; simp [ofFree]

lemma toFree_ofFree (P : Pointed.{0}) : (toFree P).comp (ofFree P) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro s
  simp [ofFree, toFree_gen]

noncomputable def freeEquiv (P : Pointed.{0}) : F P ≃* FreeGroup (S P) :=
  MonoidHom.toMulEquiv (toFree P) (ofFree P) (ofFree_toFree P) (toFree_ofFree P)

noncomputable def abEquiv (P : Pointed.{0}) : Fab P ≃+ FreeAbelianGroup (S P) :=
  MulEquiv.toAdditive (freeEquiv P).abelianizationCongr

lemma abEquiv_cls {P : Pointed.{0}} (s : S P) : abEquiv P (cls P s) = FreeAbelianGroup.of s := by
  change Additive.ofMul (Abelianization.of (toFree P (gen P s))) = _
  rw [toFree_gen]; rfl

noncomputable def basis (P : Pointed.{0}) : Module.Basis (S P) ℤ (Fab P) :=
  (FreeAbelianGroup.basis (S P)).map (abEquiv P).symm.toIntLinearEquiv

lemma basis_apply {P : Pointed.{0}} (s : S P) : basis P s = cls P s := by
  rw [basis, Module.Basis.map_apply]
  change (abEquiv P).symm _ = _
  rw [AddEquiv.symm_apply_eq, abEquiv_cls]
  simp [FreeAbelianGroup.basis]

lemma cls_point (P : Pointed.{0}) : cls P P.point = 0 := by
  rw [cls, gen_point, map_one]; rfl

lemma unit_T {P : Pointed.{0}} {u : T P} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  let e := TensorAlgebra.equivFreeAlgebra (basis P)
  rcases unit_free (hu.map e) with h | h
  · left; apply e.injective; rw [h, map_one]
  · right; apply e.injective; rw [h, map_neg, map_one]

lemma T_map_cls {P Q : Pointed.{0}} (f : P ⟶ Q) (x : P.X) :
    T.map f (TensorAlgebra.ι ℤ (cls P x)) = TensorAlgebra.ι ℤ (cls Q (f.toFun x)) := by
  change TensorAlgebra.lift ℤ _ (TensorAlgebra.ι ℤ (cls P x)) = _
  rw [TensorAlgebra.lift_ι_apply]
  change TensorAlgebra.ι ℤ (Additive.ofMul (Abelianization.of (F.map f (gen P x)))) = _
  rw [F.map_gen]
  rfl

lemma ZF_map_of {P Q : Pointed.{0}} (f : P ⟶ Q) (g : F P) :
    ZF.map f (MonoidAlgebra.of ℤ _ g) = MonoidAlgebra.of ℤ _ (F.map f g) := by
  simp [ZF.map]

noncomputable def psi (P : Pointed.{0}) : T P →ₐ[ℤ] ZF P :=
  TensorAlgebra.lift ℤ ((basis P).constr ℤ fun s => MonoidAlgebra.of ℤ _ (gen P s) - 1)

lemma psi_cls (P : Pointed.{0}) (x : P.X) :
    psi P (TensorAlgebra.ι ℤ (cls P x)) = MonoidAlgebra.of ℤ _ (gen P x) - 1 := by
  by_cases h : x = P.point
  · subst h
    rw [cls_point, gen_point, map_zero, map_zero, map_one, sub_self]
  · rw [psi, TensorAlgebra.lift_ι_apply]
    have := (basis P).constr_basis ℤ (fun s => MonoidAlgebra.of ℤ _ (gen P s) - 1) ⟨x, h⟩
    rw [basis_apply] at this
    exact this

lemma psi_nat {P Q : Pointed.{0}} (f : P ⟶ Q) (a : T P) : psi Q (T.map f a) = ZF.map f (psi P a) := by
  have : (psi Q).comp (T.map f).toIntAlgHom = (ZF.map f).toIntAlgHom.comp (psi P) := by
    apply TensorAlgebra.hom_ext
    apply (basis P).ext
    intro s
    rw [basis_apply]
    change psi Q (T.map f (TensorAlgebra.ι ℤ (cls P s))) = ZF.map f (psi P (TensorAlgebra.ι ℤ (cls P s)))
    rw [T_map_cls, psi_cls, psi_cls, map_sub, map_one, ZF_map_of, F.map_gen]
  exact DFunLike.congr_fun this a

lemma words_injective (A : Type) :
    Function.Injective (FreeMonoid.lift (FreeGroup.of : A → FreeGroup A)) := by
  classical
  have h : ∀ w : FreeMonoid A, FreeMonoid.lift (FreeGroup.of : A → FreeGroup A) w =
      FreeGroup.mk (w.toList.map fun a => (a, true)) := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one => simp [FreeGroup.one_eq_mk]
    | of_mul a w ih => rw [map_mul, ih]; simp [FreeGroup.of, FreeGroup.mul_mk]
  have hr : ∀ l : List A, FreeGroup.reduce (l.map fun a => (a, true)) = l.map fun a => (a, true) := by
    intro l
    apply FreeGroup.IsReduced.reduce_eq
    unfold FreeGroup.IsReduced
    rw [List.isChain_map]
    induction l with
    | nil => exact List.isChain_nil
    | cons a l ih => cases l <;> simp_all
  intro v w hvw
  rw [h, h] at hvw
  have h2 := congrArg FreeGroup.toWord hvw
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hr, hr] at h2
  exact FreeMonoid.toList.injective
    (List.map_injective_iff.2 (fun a b h => congrArg Prod.fst h) h2)

lemma psi_injective (P : Pointed.{0}) : Function.Injective (psi P) := by
  let e := TensorAlgebra.equivFreeAlgebra (basis P)
  let up : FreeAlgebra ℤ (S P) →ₐ[ℤ] FreeAlgebra ℤ (S P) := FreeAlgebra.lift ℤ fun s => FreeAlgebra.ι ℤ s + 1
  let dn : FreeAlgebra ℤ (S P) →ₐ[ℤ] FreeAlgebra ℤ (S P) := FreeAlgebra.lift ℤ fun s => FreeAlgebra.ι ℤ s - 1
  have hud : up.comp dn = AlgHom.id ℤ _ := by
    apply FreeAlgebra.hom_ext; funext s; simp [up, dn]
  let j : FreeMonoid (S P) →* F P := FreeMonoid.lift fun s => gen P s
  have hj : Function.Injective j := by
    have : (toFree P).comp j = FreeMonoid.lift FreeGroup.of := by
      apply FreeMonoid.hom_eq; intro s; simp [j, toFree_gen]
    have h2 := words_injective (S P)
    rw [← this] at h2
    exact Function.Injective.of_comp h2
  let J : FreeAlgebra ℤ (S P) →ₐ[ℤ] ZF P :=
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ j).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom
  have hJ : Function.Injective J :=
    (MonoidAlgebra.mapDomain_injective hj).comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  have hfac : psi P = (J.comp dn).comp e.toAlgHom := by
    apply TensorAlgebra.hom_ext
    apply (basis P).ext
    intro s
    have h1 : e (TensorAlgebra.ι ℤ (basis P s)) = FreeAlgebra.ι ℤ s := TensorAlgebra.equivFreeAlgebra_ι_apply _ _
    change psi P (TensorAlgebra.ι ℤ (basis P s)) = J (dn (e (TensorAlgebra.ι ℤ (basis P s))))
    rw [h1, basis_apply, psi_cls]
    have h2 : J (FreeAlgebra.ι ℤ s) = MonoidAlgebra.of ℤ _ (gen P s) := by
      simp [J, j, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    have h3 : dn (FreeAlgebra.ι ℤ s) = FreeAlgebra.ι ℤ s - 1 := by simp [dn]
    rw [h3, map_sub, map_one, h2]
  have hdn : Function.Injective dn := by
    intro a b hab
    have := congrArg up hab
    have h1 : ∀ c, up (dn c) = c := fun c => DFunLike.congr_fun hud c
    rwa [h1, h1] at this
  rw [hfac]
  exact (hJ.comp hdn).comp e.injective

/- Part 2: Primitive elements in group rings and general bialgebra rigidity -/

lemma primitive_eq_zero_monoidAlgebra_aux {R G : Type*} [CommRing R] [Group G]
    (p : MonoidAlgebra R G)
    (hp : Bialgebra.comulAlgHom R (MonoidAlgebra R G) p =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) p +
        Algebra.TensorProduct.includeRight (R := R) p) : p = 0 := by
  classical
  ext g
  let ev : MonoidAlgebra R G ⊗[R] MonoidAlgebra R G →ₗ[R] R :=
    TensorProduct.lift (LinearMap.mk₂ R (fun a b => a.coeff g * b.coeff g)
      (fun a₁ a₂ b => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul])
      (fun r a b => by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
      (fun a b₁ b₂ => by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add])
      (fun r a b => by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]))
  have hev_tmul : ∀ a b : MonoidAlgebra R G, ev (a ⊗ₜ[R] b) = a.coeff g * b.coeff g := fun a b => by
    dsimp only [ev]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  have hev_comul : ∀ q : MonoidAlgebra R G, ev (Bialgebra.comulAlgHom R (MonoidAlgebra R G) q) = q.coeff g := by
    intro q
    induction q using MonoidAlgebra.induction_on with
    | of x =>
      change ev (Coalgebra.comul (R := R) (MonoidAlgebra.single x (1 : R))) = _
      rw [MonoidAlgebra.comul_single]
      have h1 : Coalgebra.comul (R := R) (1 : R) = 1 ⊗ₜ[R] 1 := by simp
      rw [h1, TensorProduct.map_tmul]
      change ev (MonoidAlgebra.single x (1 : R) ⊗ₜ[R] MonoidAlgebra.single x (1 : R)) = _
      rw [hev_tmul]
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    | smul z a ha =>
      rw [map_smul, map_smul, ha, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1 := congrArg ev hp
  rw [hev_comul, map_add, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, hev_tmul, hev_tmul] at h1
  have hone : (1 : MonoidAlgebra R G).coeff g = if (1 : G) = g then 1 else 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [hone] at h1
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hg : (1 : G) = g
  · simp only [hg, ite_true, mul_one, one_mul] at h1
    have : p.coeff g + p.coeff g = p.coeff g + 0 := by simpa using h1.symm
    exact add_left_cancel this
  · simp only [hg, ite_false, mul_zero, zero_mul, add_zero] at h1
    exact h1

lemma primitive_eq_zero_monoidAlgebra {G : Type*} [Group G] (p : MonoidAlgebra ℤ G)
    (hp : Bialgebra.comulAlgHom ℤ (MonoidAlgebra ℤ G) p =
      Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) p +
        Algebra.TensorProduct.includeRight (R := ℤ) p) : p = 0 :=
  primitive_eq_zero_monoidAlgebra_aux p hp

/-- Any `RingEquiv` between `ℤ`-algebras is a `ℤ`-algebra equivalence. -/
def ringEquivToIntAlgEquiv {A B : Type*} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B]
    (e : A ≃+* B) : A ≃ₐ[ℤ] B :=
  { e with commutes' := fun r => by simp }

lemma bialgHom_ZF_to_B (P : Pointed.{0}) (B : BialgCat.{0} ℤ) (e : B ≃+* T P)
    (φ : ZF_Bialg.obj P ⟶ B) (a : ZF P) :
    φ.toBialgHom a = algebraMap ℤ _ (aug P a) := by
  let f : ZF P →ₐc[ℤ] B := φ.toBialgHom
  have h1 : ∀ g : F P, f (MonoidAlgebra.of ℤ _ g) = 1 := by
    intro g
    have hu : IsUnit (e (f (MonoidAlgebra.of ℤ _ g))) :=
      (((Group.isUnit g).map (MonoidAlgebra.of ℤ (F P))).map f.toAlgHom.toRingHom).map e
    rcases unit_T hu with h | h
    · apply e.injective; rw [h, map_one]
    · exfalso
      have hneg : f (MonoidAlgebra.of ℤ _ g) = -1 := by
        apply e.injective; rw [h, map_neg, map_one]
      have hc := congrArg (Bialgebra.counitAlgHom ℤ B) hneg
      have hlhs : Bialgebra.counitAlgHom ℤ B (f (MonoidAlgebra.of ℤ _ g)) = 1 := by
        have hcomp := AlgHom.congr_fun (BialgHom.counitAlgHom_comp f) (MonoidAlgebra.of ℤ _ g)
        change Bialgebra.counitAlgHom ℤ B (f (MonoidAlgebra.of ℤ _ g)) =
          Bialgebra.counitAlgHom ℤ (ZF P) (MonoidAlgebra.of ℤ _ g) at hcomp
        rw [hcomp]
        change Coalgebra.counit (R := ℤ) (MonoidAlgebra.single g (1 : ℤ)) = 1
        rw [MonoidAlgebra.counit_single]
        rfl
      rw [hlhs, map_neg, map_one] at hc
      omega
  change f a = algebraMap ℤ B (aug P a)
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [h1]; simp [aug]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul z x hx => rw [map_zsmul, map_zsmul, map_zsmul, hx]

lemma counit_eq_zero_of_primitive_aux {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A] {u : A}
    (hu : Bialgebra.comulAlgHom R A u =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) u +
        Algebra.TensorProduct.includeRight (R := R) u) :
    Bialgebra.counitAlgHom R A u = 0 := by
  let proj : A ⊗[R] A →ₐ[R] A :=
    Algebra.TensorProduct.lift (AlgHom.id R A)
      ((Algebra.ofId R A).comp (Bialgebra.counitAlgHom R A))
      (fun a b => Commute.symm (Algebra.commutes (Bialgebra.counitAlgHom R A b) a))
  have h := congrArg proj hu
  have hlhs : proj (Bialgebra.comulAlgHom R A u) = u := by
    have hlin : proj.toLinearMap =
        LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R)).lTensor A := by
      ext x y
      change proj (x ⊗ₜ[R] y) = x * algebraMap R A (Coalgebra.counit (R := R) y)
      dsimp only [proj]
      rw [Algebra.TensorProduct.lift_tmul]
      simp
    have hlt := Coalgebra.lTensor_counit_comul (R := R) u
    change proj.toLinearMap (Coalgebra.comul (R := R) u) = u
    rw [hlin, LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply, hlt,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, LinearMap.mul'_apply, mul_one]
  rw [hlhs, map_add] at h
  dsimp only [proj] at h
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul] at h
  simp only [AlgHom.id_apply, AlgHom.comp_apply, map_one, Algebra.ofId_apply, mul_one, one_mul] at h
  have h1 : algebraMap R A (Bialgebra.counitAlgHom R A u) = 0 := by
    have : u + algebraMap R A (Bialgebra.counitAlgHom R A u) = u + 0 := by
      simpa using h.symm
    exact add_left_cancel this
  exact Bialgebra.algebraMap_injective (R := R) A (by simpa using h1)

lemma map_primitive_aux {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Bialgebra R A] [Bialgebra R B] (f : A →ₐc[R] B) {u : A}
    (hu : Bialgebra.comulAlgHom R A u =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) u +
        Algebra.TensorProduct.includeRight (R := R) u) :
    Bialgebra.comulAlgHom R B (f u) =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) (f u) +
        Algebra.TensorProduct.includeRight (R := R) (f u) := by
  have hcom := AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) u
  change (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom) (Bialgebra.comulAlgHom R A u) =
    Bialgebra.comulAlgHom R B (f u) at hcom
  rw [← hcom, hu]
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]

lemma counit_eq_zero_of_primitive {A : Type*} [Ring A] [Bialgebra ℤ A] {u : A}
    (hu : Bialgebra.comulAlgHom ℤ A u =
      Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
        Algebra.TensorProduct.includeRight (R := ℤ) u) :
    Bialgebra.counitAlgHom ℤ A u = 0 :=
  counit_eq_zero_of_primitive_aux hu

lemma bialgHom_B_to_ZF_of_prim (P : Pointed.{0}) (B : BialgCat.{0} ℤ) (e : B ≃+* T P)
    (hprim : ∀ v : Fab P,
      let u := e.symm (TensorAlgebra.ι ℤ v)
      Bialgebra.comulAlgHom ℤ B u =
        Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
          Algebra.TensorProduct.includeRight (R := ℤ) u)
    (ψ : B ⟶ ZF_Bialg.obj P) (a : B) :
    ψ.toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ B a) := by
  let f : B →ₐc[ℤ] ZF P := ψ.toBialgHom
  let eAlg : B ≃ₐ[ℤ] T P := ringEquivToIntAlgEquiv e
  let lhs : T P →ₐ[ℤ] ZF P := f.toAlgHom.comp eAlg.symm.toAlgHom
  let rhs : T P →ₐ[ℤ] ZF P := (Algebra.ofId ℤ (ZF P)).comp ((Bialgebra.counitAlgHom ℤ B).comp eAlg.symm.toAlgHom)
  have heq : lhs = rhs := by
    apply TensorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change f (e.symm (TensorAlgebra.ι ℤ v)) =
      algebraMap ℤ (ZF P) (Bialgebra.counitAlgHom ℤ B (e.symm (TensorAlgebra.ι ℤ v)))
    set u := e.symm (TensorAlgebra.ι ℤ v)
    have hpu := hprim v
    have hcu : Bialgebra.counitAlgHom ℤ B u = 0 := counit_eq_zero_of_primitive hpu
    rw [hcu, map_zero]
    exact primitive_eq_zero_monoidAlgebra _ (map_primitive_aux f hpu)
  have hres := AlgHom.congr_fun heq (eAlg a)
  change f (e.symm (e a)) = algebraMap ℤ (ZF P) (Bialgebra.counitAlgHom ℤ B (e.symm (e a))) at hres
  rwa [RingEquiv.symm_apply_apply] at hres

/- Part 3: Every Hopf algebra structure on `R[x]` (domain `R`) makes `x - ε(x)` primitive -/

lemma hopf_poly_primitive_aux {R H : Type} [CommRing R] [IsDomain R] [CommRing H] [HopfAlgebra R H]
    (eAlg : H ≃ₐ[R] Polynomial R) :
    let x := eAlg.symm Polynomial.X
    let y := x - algebraMap R H (Bialgebra.counitAlgHom R H x)
    Bialgebra.comulAlgHom R H y =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) y +
        Algebra.TensorProduct.includeRight (R := R) y := by
  intro x y
  let c : R := Bialgebra.counitAlgHom R H x
  have hy_counit : Bialgebra.counitAlgHom R H y = 0 := by
    change Bialgebra.counitAlgHom R H (x - algebraMap R H c) = 0
    rw [map_sub, AlgHom.commutes]
    simp [c]
  let shift : Polynomial R ≃ₐ[R] Polynomial R :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X + Polynomial.C c))
      (Polynomial.aeval (Polynomial.X - Polynomial.C c))
      (by apply Polynomial.algHom_ext; simp)
      (by apply Polynomial.algHom_ext; simp)
  let eY : H ≃ₐ[R] Polynomial R := eAlg.trans shift
  have heY_y : eY y = Polynomial.X := by
    change shift (eAlg (eAlg.symm Polynomial.X - algebraMap R H c)) = Polynomial.X
    simp [shift, map_sub]
  have hsymm : eY.symm Polynomial.X = y := eY.injective (by simp [heY_y])
  let evY : ∀ {S : Type} [CommRing S] [Algebra R S], S → (H →ₐ[R] S) :=
    fun {S} _ _ a => (Polynomial.aeval a).comp eY.toAlgHom
  have hevY_y : ∀ {S : Type} [CommRing S] [Algebra R S] (a : S), evY a y = a := by
    intro S _ _ a
    simp [evY, heY_y]
  have hevY_zero : ∀ {S : Type} [CommRing S] [Algebra R S],
      evY (0 : S) = (Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H) := by
    intro S _ _
    have h1 : (evY (0 : S)).comp eY.symm.toAlgHom =
        ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H)).comp eY.symm.toAlgHom := by
      apply Polynomial.algHom_ext
      simp [evY, hsymm, heY_y, hy_counit]
    ext a
    simpa using AlgHom.congr_fun h1 (eY a)
  have hevY_id : evY y = AlgHom.id R H := by
    have h1 : (evY y).comp eY.symm.toAlgHom = (AlgHom.id R H).comp eY.symm.toAlgHom := by
      apply Polynomial.algHom_ext
      simp [evY, hsymm, heY_y]
    ext a
    simpa using AlgHom.congr_fun h1 (eY a)
  let S_alg : H →ₐ[R] H := HopfAlgebra.antipodeAlgHom R H
  have hevY_S : evY (HopfAlgebra.antipode R y) = S_alg := by
    have h1 : (evY (HopfAlgebra.antipode R y)).comp eY.symm.toAlgHom =
        S_alg.comp eY.symm.toAlgHom := by
      apply Polynomial.algHom_ext
      simp [evY, S_alg, hsymm, heY_y]
    ext a
    simpa using AlgHom.congr_fun h1 (eY a)
  let toP2 : H ⊗[R] H →ₐ[R] Polynomial (Polynomial R) :=
    Algebra.TensorProduct.lift
      (evY (Polynomial.C (Polynomial.X : Polynomial R)))
      (evY (Polynomial.X : Polynomial (Polynomial R)))
      (fun _ _ => Commute.all _ _)
  let ofP2 : Polynomial (Polynomial R) →+* H ⊗[R] H :=
    Polynomial.eval₂RingHom
      ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := H) (B := H)).comp eY.symm.toAlgHom).toRingHom
      (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := H) y)
  have hof_to : ∀ t : H ⊗[R] H, ofP2 (toP2 t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul a b =>
      have ha : ∀ p : Polynomial R, ofP2 (Polynomial.C p) = eY.symm p ⊗ₜ[R] 1 := by
        intro p
        simp [ofP2, Algebra.TensorProduct.includeLeft_apply]
      have haevalC : ∀ p : Polynomial R,
          Polynomial.aeval (Polynomial.C (Polynomial.X : Polynomial R)) p = Polynomial.C p := by
        intro p
        induction p using Polynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | monomial n r _ => simp
      have hb : ∀ p : Polynomial R, ofP2 (Polynomial.aeval Polynomial.X p) = 1 ⊗ₜ[R] eY.symm p := by
        intro p
        induction p using Polynomial.induction_on with
        | C r =>
          rw [Polynomial.aeval_C, show algebraMap R (Polynomial (Polynomial R)) r = Polynomial.C (Polynomial.C r) by rfl,
            ha, show eY.symm (Polynomial.C r) = algebraMap R H r from eY.symm.commutes r]
          simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, TensorProduct.tmul_add]
        | monomial n r _ =>
          rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            show algebraMap R (Polynomial (Polynomial R)) r = Polynomial.C (Polynomial.C r) by rfl,
            map_mul, map_pow, ha, show ofP2 Polynomial.X = 1 ⊗ₜ[R] y by simp [ofP2, Algebra.TensorProduct.includeRight_apply],
            Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            map_mul, map_pow, hsymm, show eY.symm (Polynomial.C r) = algebraMap R H r from eY.symm.commutes r]
          simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      have h1 : toP2 (a ⊗ₜ[R] b) = Polynomial.C (eY a) * Polynomial.aeval Polynomial.X (eY b) := by
        change Polynomial.aeval (Polynomial.C (Polynomial.X : Polynomial R)) (eY a) *
          Polynomial.aeval Polynomial.X (eY b) = _
        rw [haevalC]
      rw [h1, map_mul, ha, hb]
      simp
  let eval2 : ∀ {S : Type} [CommRing S] [Algebra R S],
      Polynomial (Polynomial R) → S → S → S :=
    fun {S} _ _ p a b => p.eval₂ (Polynomial.aeval a).toRingHom b
  have heval2_toP2 : ∀ {S : Type} [CommRing S] [Algebra R S] (t : H ⊗[R] H) (a b : S),
      eval2 (toP2 t) a b = Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _) t := by
    intro S _ _ t a b
    induction t using TensorProduct.induction_on with
    | zero => simp [eval2]
    | add t₁ t₂ h₁ h₂ =>
      simp only [eval2] at h₁ h₂ ⊢
      rw [map_add, Polynomial.eval₂_add, map_add, h₁, h₂]
    | tmul u v =>
      simp only [toP2, Algebra.TensorProduct.lift_tmul, eval2, Polynomial.eval₂_mul]
      congr 1
      · change ((Polynomial.aeval (Polynomial.C (Polynomial.X : Polynomial R))) (eY u)).eval₂
          (Polynomial.aeval a).toRingHom b = (Polynomial.aeval a) (eY u)
        induction (eY u) using Polynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
        | monomial n r _ => simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
      · change ((Polynomial.aeval (Polynomial.X : Polynomial (Polynomial R))) (eY v)).eval₂
          (Polynomial.aeval a).toRingHom b = (Polynomial.aeval b) (eY v)
        induction (eY v) using Polynomial.induction_on with
        | C r => simp
        | add p q hp hq => rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
        | monomial n r _ => simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  let P : Polynomial (Polynomial R) := toP2 (Bialgebra.comulAlgHom R H y)
  have hP_zero_left : ∀ {S : Type} [CommRing S] [Algebra R S] (b : S), eval2 P 0 b = b := by
    intro S _ _ b
    rw [heval2_toP2, hevY_zero]
    have hcomp : (Algebra.TensorProduct.lift ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H))
        (evY b) (fun _ _ => Commute.all _ _)).toLinearMap =
        (evY b).toLinearMap ∘ₗ (TensorProduct.lid R H).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).rTensor H := by
      ext u v
      simp [Algebra.algebraMap_eq_smul_one]
    change (Algebra.TensorProduct.lift ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H))
      (evY b) (fun _ _ => Commute.all _ _)).toLinearMap (Coalgebra.comul (R := R) y) = b
    rw [hcomp]
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, one_smul, AlgHom.toLinearMap_apply, hevY_y]
  have hP_zero_right : ∀ {S : Type} [CommRing S] [Algebra R S] (a : S), eval2 P a 0 = a := by
    intro S _ _ a
    rw [heval2_toP2, hevY_zero]
    have hcomp : (Algebra.TensorProduct.lift (evY a)
        ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H)) (fun _ _ => Commute.all _ _)).toLinearMap =
        (evY a).toLinearMap ∘ₗ (TensorProduct.rid R H).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).lTensor H := by
      ext u v
      simp [Algebra.algebraMap_eq_smul_one]
    change (Algebra.TensorProduct.lift (evY a)
      ((Algebra.ofId R S).comp (Bialgebra.counitAlgHom R H)) (fun _ _ => Commute.all _ _)).toLinearMap
      (Coalgebra.comul (R := R) y) = a
    rw [hcomp]
    simp only [LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, one_smul, AlgHom.toLinearMap_apply, hevY_y]
  have hP_antipode : eval2 P (HopfAlgebra.antipode R y) y = 0 := by
    rw [heval2_toP2, hevY_S, hevY_id]
    have hcomp : (Algebra.TensorProduct.lift S_alg (AlgHom.id R H) (fun _ _ => Commute.all _ _)).toLinearMap =
        LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).rTensor H := by
      ext u v
      simp [S_alg]
    change (Algebra.TensorProduct.lift S_alg (AlgHom.id R H) (fun _ _ => Commute.all _ _)).toLinearMap
      (Coalgebra.comul (R := R) y) = 0
    rw [hcomp]
    have hmul_anti := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) y
    rw [show Coalgebra.counit (R := R) y = 0 from hy_counit, map_zero] at hmul_anti
    exact hmul_anti
  have hP_assoc : ∀ {S : Type} [CommRing S] [Algebra R S] (a b d : S),
      eval2 P (eval2 P a b) d = eval2 P a (eval2 P b d) := by
    intro S _ _ a b d
    conv_lhs => rw [show P = toP2 (Bialgebra.comulAlgHom R H y) from rfl, heval2_toP2]
    conv_rhs => rw [show P = toP2 (Bialgebra.comulAlgHom R H y) from rfl, heval2_toP2]
    have h1 : evY (eval2 P a b) =
        (Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom R H) := by
      have hh : (evY (eval2 P a b)).comp eY.symm.toAlgHom =
          ((Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _)).comp
            (Bialgebra.comulAlgHom R H)).comp eY.symm.toAlgHom := by
        apply Polynomial.algHom_ext
        simp [evY, hsymm, heY_y, ← heval2_toP2, P]
      ext u
      simpa using AlgHom.congr_fun hh (eY u)
    have h2 : evY (eval2 P b d) =
        (Algebra.TensorProduct.lift (evY b) (evY d) (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom R H) := by
      have hh : (evY (eval2 P b d)).comp eY.symm.toAlgHom =
          ((Algebra.TensorProduct.lift (evY b) (evY d) (fun _ _ => Commute.all _ _)).comp
            (Bialgebra.comulAlgHom R H)).comp eY.symm.toAlgHom := by
        apply Polynomial.algHom_ext
        simp [evY, hsymm, heY_y, ← heval2_toP2, P]
      ext u
      simpa using AlgHom.congr_fun hh (eY u)
    rw [h1, h2]
    let L : (H ⊗[R] H) ⊗[R] H →ₗ[R] S :=
      (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _))
        (evY d) (fun _ _ => Commute.all _ _)).toLinearMap
    let Rmap : H ⊗[R] (H ⊗[R] H) →ₗ[R] S :=
      (Algebra.TensorProduct.lift
        (evY a)
        (Algebra.TensorProduct.lift (evY b) (evY d) (fun _ _ => Commute.all _ _))
        (fun _ _ => Commute.all _ _)).toLinearMap
    have hLR : Rmap ∘ₗ (TensorProduct.assoc R H H H).toLinearMap = L := by
      ext u v w
      simp [L, Rmap, mul_assoc]
    have hlhs : Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom R H))
        (evY d) (fun _ _ => Commute.all _ _) (Bialgebra.comulAlgHom R H y) =
        L (((Coalgebra.comul (R := R)).rTensor H) (Coalgebra.comul (R := R) y)) := by
      have : (Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift (evY a) (evY b) (fun _ _ => Commute.all _ _)).comp
            (Bialgebra.comulAlgHom R H))
          (evY d) (fun _ _ => Commute.all _ _)).toLinearMap =
          L ∘ₗ (Coalgebra.comul (R := R)).rTensor H := by
        ext u v; simp [L]
      exact LinearMap.congr_fun this (Coalgebra.comul (R := R) y)
    have hrhs : Algebra.TensorProduct.lift (evY a)
        ((Algebra.TensorProduct.lift (evY b) (evY d) (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom R H))
        (fun _ _ => Commute.all _ _) (Bialgebra.comulAlgHom R H y) =
        Rmap (((Coalgebra.comul (R := R)).lTensor H) (Coalgebra.comul (R := R) y)) := by
      have : (Algebra.TensorProduct.lift (evY a)
          ((Algebra.TensorProduct.lift (evY b) (evY d) (fun _ _ => Commute.all _ _)).comp
            (Bialgebra.comulAlgHom R H))
          (fun _ _ => Commute.all _ _)).toLinearMap =
          Rmap ∘ₗ (Coalgebra.comul (R := R)).lTensor H := by
        ext u v; simp [Rmap]
      exact LinearMap.congr_fun this (Coalgebra.comul (R := R) y)
    rw [hlhs, hrhs, ← hLR]
    simp only [LinearMap.comp_apply]
    congr 1
    exact LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := H)) y
  let q : Polynomial R := eY (HopfAlgebra.antipode R y)
  have hP_q_X : eval2 P q Polynomial.X = 0 := by
    have := congrArg eY hP_antipode
    have hcomm : ∀ (p : Polynomial (Polynomial R)) (a b : H),
        eY (eval2 p a b) = eval2 p (eY a) (eY b) := by
      intro p a b
      change eY.toRingHom (Polynomial.eval₂ (Polynomial.aeval a).toRingHom b p) = _
      rw [Polynomial.hom_eval₂]
      congr 1
      ext r
      · simp
      · simp
    rw [hcomm, heY_y] at this
    simpa [q] using this
  let f : Polynomial (Polynomial R) := P.map (Polynomial.aeval q).toRingHom
  have hcomp_eq_X : f.comp P = Polynomial.X := by
    have h1 := hP_assoc (S := Polynomial (Polynomial R)) (Polynomial.C q)
      (Polynomial.C (Polynomial.X : Polynomial R)) Polynomial.X
    have hleft : eval2 P (Polynomial.C q) (Polynomial.C Polynomial.X) = 0 := by
      have hcomm : ∀ (p : Polynomial (Polynomial R)) (a b : Polynomial R),
          Polynomial.C (eval2 p a b) = eval2 p (Polynomial.C a) (Polynomial.C b) := by
        intro p a b
        simp only [eval2]
        rw [Polynomial.hom_eval₂]
        congr 1
        ext r
        · simp
        · simp
      rw [← hcomm, hP_q_X, map_zero]
    rw [hleft, hP_zero_left] at h1
    have hP_eval : eval2 P (Polynomial.C (Polynomial.X : Polynomial R)) Polynomial.X = P := by
      simp only [eval2]
      have hae : (Polynomial.aeval (Polynomial.C (Polynomial.X : Polynomial R) : Polynomial (Polynomial R))).toRingHom =
          Polynomial.C := by
        ext r
        · simp
        · simp
      rw [hae]
      exact Polynomial.eval₂_C_X
    have hf_eval : ∀ g : Polynomial (Polynomial R), eval2 P (Polynomial.C q) g = f.comp g := by
      intro g
      simp only [eval2, f, Polynomial.comp, Polynomial.eval₂_map]
      congr 1
      ext r
      · simp
      · simp
    rw [hP_eval, hf_eval] at h1
    exact h1.symm
  have hdeg : f.natDegree * P.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, hcomp_eq_X, Polynomial.natDegree_X]
  have hPdeg : P.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hdeg
  have hfdeg : f.natDegree = 1 := Nat.eq_one_of_mul_eq_one_right hdeg
  have hP_lin : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have : P.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]
  have hP0 : P.coeff 0 = Polynomial.X := by
    have h := hP_zero_right (S := Polynomial R) Polynomial.X
    simp only [eval2] at h
    have hae : (Polynomial.aeval (Polynomial.X : Polynomial R)).toRingHom = RingHom.id _ := by
      ext r
      · simp
      · simp
    rw [hae, Polynomial.eval₂_at_zero] at h
    exact h
  have hP1_unit : IsUnit (P.coeff 1) := by
    have hlc := congrArg Polynomial.leadingCoeff hcomp_eq_X
    rw [Polynomial.leadingCoeff_X, Polynomial.leadingCoeff_comp (by rw [hPdeg]; omega)] at hlc
    simp only [Polynomial.leadingCoeff, hfdeg, hPdeg, pow_one] at hlc
    exact ⟨⟨P.coeff 1, f.coeff 1, by rw [mul_comm]; exact hlc, hlc⟩, rfl⟩
  have hP1_deg0 : (P.coeff 1).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hP1_unit
  have hP1_C : P.coeff 1 = Polynomial.C ((P.coeff 1).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP1_deg0
  have hP1 : P.coeff 1 = 1 := by
    have h := hP_zero_left (S := Polynomial R) Polynomial.X
    rw [hP_lin, hP0, hP1_C] at h
    simp only [eval2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at h
    have hc := congrArg (fun p : Polynomial R => p.coeff 1) h
    simp at hc
    rw [hP1_C, hc, map_one]
  have hP_eq : P = Polynomial.X + Polynomial.C Polynomial.X := by
    rw [hP_lin, hP1, hP0, map_one, one_mul]
  have hfinal := congrArg ofP2 hP_eq
  rw [show ofP2 P = Bialgebra.comulAlgHom R H y from hof_to _] at hfinal
  rw [hfinal]
  simp [ofP2, hsymm, add_comm]

lemma hopf_poly_primitive {H : Type} [Ring H] [HopfAlgebra ℤ H] (e : H ≃+* Polynomial ℤ) :
    let x := e.symm Polynomial.X
    let y := x - algebraMap ℤ H (Bialgebra.counitAlgHom ℤ H x)
    Bialgebra.comulAlgHom ℤ H y =
      Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) y +
        Algebra.TensorProduct.includeRight (R := ℤ) y := by
  let _ : CommRing H :=
    { (inferInstance : Ring H) with
      mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]) }
  exact hopf_poly_primitive_aux (R := ℤ) (ringEquivToIntAlgEquiv e)

/- Part 4: The reduced simplicial circle `circle` and homology obstruction -/

abbrev CircleNonBase (n : SimplexCategoryᵒᵖ) : Type :=
  { α : n.unop ⟶ ⦋1⦌ // ∃ i j : Fin (n.unop.len + 1), α.toOrderHom i = 0 ∧ α.toOrderHom j = 1 }

open Classical in
noncomputable def circle : SimplexCategoryᵒᵖ ⥤ Pointed.{0} where
  obj n := ⟨Option (CircleNonBase n), none⟩
  map {n m} f :=
    { toFun := fun o =>
        match o with
        | none => none
        | some ⟨α, _⟩ =>
          if h : ∃ i j, (f.unop ≫ α).toOrderHom i = 0 ∧ (f.unop ≫ α).toOrderHom j = 1 then
            some ⟨f.unop ≫ α, h⟩
          else none
      map_point := rfl }
  map_id n := by
    apply Pointed.Hom.ext
    funext o
    cases o with
    | none => rfl
    | some a =>
      rcases a with ⟨α, i, j, hi, hj⟩
      dsimp only
      rw [dif_pos (by exact ⟨i, j, by simpa using hi, by simpa using hj⟩)]
      congr 1; exact Subtype.ext (Category.id_comp α)
  map_comp {n m k} f g := by
    apply Pointed.Hom.ext
    funext o
    cases o with
    | none => rfl
    | some a =>
      rcases a with ⟨α, hα⟩
      have hcomp_app : ∀ {A B C : Pointed.{0}} (u : A ⟶ B) (v : B ⟶ C) (x : A.X),
          (u ≫ v).toFun x = v.toFun (u.toFun x) := fun _ _ _ => rfl
      rw [hcomp_app]
      dsimp only
      by_cases hf : ∃ i j, (f.unop ≫ α).toOrderHom i = 0 ∧ (f.unop ≫ α).toOrderHom j = 1
      · rw [dif_pos hf]
        dsimp only
        by_cases hgf : ∃ i j, ((f ≫ g).unop ≫ α).toOrderHom i = 0 ∧
            ((f ≫ g).unop ≫ α).toOrderHom j = 1
        · have hgf' : ∃ i j, (g.unop ≫ f.unop ≫ α).toOrderHom i = 0 ∧
              (g.unop ≫ f.unop ≫ α).toOrderHom j = 1 := by
            simpa [Category.assoc] using hgf
          rw [dif_pos hgf, dif_pos hgf']
          exact congrArg some (Subtype.ext (Category.assoc g.unop f.unop α))
        · have hgf' : ¬ ∃ i j, (g.unop ≫ f.unop ≫ α).toOrderHom i = 0 ∧
              (g.unop ≫ f.unop ≫ α).toOrderHom j = 1 := by
            simpa [Category.assoc] using hgf
          rw [dif_neg hgf, dif_neg hgf']
      · rw [dif_neg hf]
        rw [dif_neg]
        rintro ⟨i, j, hi, hj⟩
        exact hf ⟨g.unop.toOrderHom i, g.unop.toOrderHom j, hi, hj⟩

lemma circle_reduced : Subsingleton (circle.obj (op ⦋0⦌)).X := by
  constructor
  intro a b
  have hnone : ∀ x : (circle.obj (op ⦋0⦌)).X, x = none := by
    intro x
    cases x with
    | none => rfl
    | some val =>
      rcases val with ⟨α, i, j, hi, hj⟩
      have hij : i = j := by
        apply Fin.ext
        have hi' := i.isLt
        have hj' := j.isLt
        change i.val < 0 + 1 at hi'
        change j.val < 0 + 1 at hj'
        omega
      subst hij
      rw [hi] at hj
      exact absurd hj (by decide)
  rw [hnone a, hnone b]

def sigma1 : (circle.obj (op ⦋1⦌)).X :=
  some ⟨𝟙 ⦋1⦌, ⟨0, 1, rfl, rfl⟩⟩

lemma circle1_eq (x : (circle.obj (op ⦋1⦌)).X) : x = none ∨ x = sigma1 := by
  cases x with
  | none => left; rfl
  | some val =>
    rcases val with ⟨α, i, j, hi, hj⟩
    right
    unfold sigma1
    congr 1
    apply Subtype.ext
    ext k
    fin_cases k
    · have h0 : α.toOrderHom 0 ≤ α.toOrderHom i := α.toOrderHom.monotone (Fin.zero_le i)
      rw [hi] at h0
      exact le_antisymm h0 (Fin.zero_le _)
    · have h1 : α.toOrderHom j ≤ α.toOrderHom 1 := α.toOrderHom.monotone (Fin.le_last j)
      rw [hj] at h1
      exact le_antisymm (Fin.le_last _) h1

lemma sigma1_ne_point : sigma1 ≠ (circle.obj (op ⦋1⦌)).point := by
  intro h; cases h

noncomputable def circle1_T_equiv_poly : T (circle.obj (op ⦋1⦌)) ≃ₐ[ℤ] Polynomial ℤ :=
  AlgEquiv.ofAlgHom
    (TensorAlgebra.lift ℤ ((basis (circle.obj (op ⦋1⦌))).constr ℤ fun _ => (Polynomial.X : Polynomial ℤ)))
    (Polynomial.aeval (TensorAlgebra.ι ℤ (cls (circle.obj (op ⦋1⦌)) sigma1)))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.id_apply]
      have h := (basis (circle.obj (op ⦋1⦌))).constr_basis ℤ (fun _ => (Polynomial.X : Polynomial ℤ))
        ⟨sigma1, sigma1_ne_point⟩
      rw [basis_apply] at h
      simpa using h)
    (by
      apply TensorAlgebra.hom_ext
      apply (basis (circle.obj (op ⦋1⦌))).ext
      intro s
      have hs : s = ⟨sigma1, sigma1_ne_point⟩ := by
        apply Subtype.ext
        rcases circle1_eq s.1 with h | h
        · exact absurd h s.2
        · exact h
      subst hs
      change Polynomial.aeval (TensorAlgebra.ι ℤ (cls (circle.obj (op ⦋1⦌)) sigma1))
        (TensorAlgebra.lift ℤ ((basis (circle.obj (op ⦋1⦌))).constr ℤ fun _ => (Polynomial.X : Polynomial ℤ))
          (TensorAlgebra.ι ℤ (basis (circle.obj (op ⦋1⦌)) ⟨sigma1, sigma1_ne_point⟩))) =
        TensorAlgebra.ι ℤ (basis (circle.obj (op ⦋1⦌)) ⟨sigma1, sigma1_ne_point⟩)
      rw [TensorAlgebra.lift_ι_apply, Module.Basis.constr_basis, Polynomial.aeval_X, basis_apply])

def u2 : (circle.obj (op ⦋2⦌)).X :=
  some ⟨SimplexCategory.σ 0, ⟨0, 2, by decide, by decide⟩⟩

def v2 : (circle.obj (op ⦋2⦌)).X :=
  some ⟨SimplexCategory.σ 1, ⟨0, 2, by decide, by decide⟩⟩

lemma circle2_eq (x : (circle.obj (op ⦋2⦌)).X) : x = none ∨ x = u2 ∨ x = v2 := by
  cases x with
  | none => left; rfl
  | some val =>
    rcases val with ⟨α, i, j, hi, hj⟩
    have h0 : α.toOrderHom 0 = 0 := by
      have := α.toOrderHom.monotone (Fin.zero_le i)
      rw [hi] at this
      exact le_antisymm this (Fin.zero_le _)
    have h2 : α.toOrderHom 2 = 1 := by
      have := α.toOrderHom.monotone (Fin.le_last j)
      rw [hj] at this
      exact le_antisymm (Fin.le_last _) this
    have h1cases : α.toOrderHom 1 = 0 ∨ α.toOrderHom 1 = 1 := by
      have hlt := (α.toOrderHom 1).isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · left; exact Fin.ext (Nat.lt_one_iff.mp h)
      · right; exact Fin.ext h
    rcases h1cases with h1 | h1
    · right; left
      unfold u2; congr 1; apply Subtype.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    · right; right
      unfold v2; congr 1; apply Subtype.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
      fin_cases k
      · exact h0
      · exact h1
      · exact h2

lemma circle_d0_u2 : (circle.map (SimplexCategory.δ (0 : Fin 3)).op).toFun u2 = sigma1 := by
  dsimp only [circle, u2, Quiver.Hom.unop_op]
  have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))
  rw [dif_pos ⟨0, 1, by rw [hcomp]; rfl, by rw [hcomp]; rfl⟩]
  exact congrArg some (Subtype.ext hcomp)

lemma circle_d1_u2 : (circle.map (SimplexCategory.δ (1 : Fin 3)).op).toFun u2 = sigma1 := by
  dsimp only [circle, u2, Quiver.Hom.unop_op]
  have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))
  rw [dif_pos ⟨0, 1, by rw [hcomp]; rfl, by rw [hcomp]; rfl⟩]
  exact congrArg some (Subtype.ext hcomp)

lemma circle_d2_u2 : (circle.map (SimplexCategory.δ (2 : Fin 3)).op).toFun u2 = none := by
  dsimp only [circle, u2, Quiver.Hom.unop_op]
  rw [dif_neg]
  rintro ⟨i, j, _, hj⟩
  fin_cases j
  · simp [SimplexCategory.δ, SimplexCategory.σ] at hj
  · exact absurd hj (by decide)

lemma circle_d0_v2 : (circle.map (SimplexCategory.δ (0 : Fin 3)).op).toFun v2 = none := by
  dsimp only [circle, v2, Quiver.Hom.unop_op]
  rw [dif_neg]
  rintro ⟨i, j, hi, _⟩
  fin_cases i
  · simp [SimplexCategory.δ, SimplexCategory.σ] at hi; exact absurd hi (by decide)
  · simp [SimplexCategory.δ, SimplexCategory.σ] at hi; exact absurd hi (by decide)

lemma circle_d1_v2 : (circle.map (SimplexCategory.δ (1 : Fin 3)).op).toFun v2 = sigma1 := by
  dsimp only [circle, v2, Quiver.Hom.unop_op]
  have hcomp : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))
  rw [dif_pos ⟨0, 1, by rw [hcomp]; rfl, by rw [hcomp]; rfl⟩]
  exact congrArg some (Subtype.ext hcomp)

lemma circle_d2_v2 : (circle.map (SimplexCategory.δ (2 : Fin 3)).op).toFun v2 = sigma1 := by
  dsimp only [circle, v2, Quiver.Hom.unop_op]
  have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))
  rw [dif_pos ⟨0, 1, by rw [hcomp]; rfl, by rw [hcomp]; rfl⟩]
  exact congrArg some (Subtype.ext hcomp)

lemma circle_d_sigma1 (i : Fin 2) :
    (circle.map (SimplexCategory.δ i).op).toFun sigma1 = none := by
  have := circle_reduced
  exact Subsingleton.elim _ _

/- Part 5: General chain complex obstruction (shared by SSet.homology and alternatingFaceMapComplex) -/

lemma not_isIso_homologyMap_of_fac_and_cocycle {K L : ChainComplex AddCommGrpCat.{0} ℕ}
    (F : K ⟶ L)
    (h : K.X 1 ⟶ L.X 2) (hfac : F.f 1 = h ≫ L.d 2 1)
    (z : AddCommGrpCat.of ℤ ⟶ L.X 1) (hz : z ≫ L.d 1 0 = 0)
    (Λ : L.X 1 ⟶ AddCommGrpCat.of ℤ) (hΛ : L.d 2 1 ≫ Λ = 0)
    (hnz : z ≫ Λ ≠ 0) :
    ¬ IsIso (HomologicalComplex.homologyMap F 1) := by
  let S₁ : ShortComplex AddCommGrpCat.{0} := K.sc' 2 1 0
  let S₂ : ShortComplex AddCommGrpCat.{0} := L.sc' 2 1 0
  let φ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0).map F
  let h' : S₁.X₂ ⟶ S₂.X₁ := h
  let z' : AddCommGrpCat.of ℤ ⟶ S₂.X₂ := z
  let Λ' : S₂.X₂ ⟶ AddCommGrpCat.of ℤ := Λ
  have hzero' : ShortComplex.homologyMap φ = 0 := by
    rw [← cancel_epi S₁.homologyπ, comp_zero, ShortComplex.homologyπ_naturality]
    have hcyc : ShortComplex.cyclesMap φ = (S₁.iCycles ≫ h') ≫ S₂.toCycles := by
      rw [← cancel_mono S₂.iCycles, ShortComplex.cyclesMap_i, Category.assoc, ShortComplex.toCycles_i]
      exact congrArg (S₁.iCycles ≫ ·) hfac
    rw [hcyc, Category.assoc, ShortComplex.toCycles_comp_homologyπ, comp_zero]
  intro hiso
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 by rfl)
  have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 by rfl)
  let eIso := CategoryTheory.Functor.isoWhiskerRight
    (HomologicalComplex.natIsoSc' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0 hprev hnext)
    (ShortComplex.homologyFunctor AddCommGrpCat.{0})
  let f1 := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) 1 ⋙
    ShortComplex.homologyFunctor AddCommGrpCat.{0}).map F
  let f2 := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 2 1 0 ⋙
    ShortComplex.homologyFunctor AddCommGrpCat.{0}).map F
  have hf1_iso : IsIso f1 := hiso
  have hnat : f1 ≫ eIso.hom.app L = eIso.hom.app K ≫ f2 :=
    eIso.hom.naturality F
  have hf2_iso : IsIso f2 := by
    have : f2 = eIso.inv.app K ≫ f1 ≫ eIso.hom.app L := by
      rw [hnat, Iso.inv_hom_id_app_assoc]
    rw [this]
    infer_instance
  have hiso' : IsIso (ShortComplex.homologyMap φ) := hf2_iso
  have hS₂zero : IsZero S₂.homology := by
    rw [IsZero.iff_id_eq_zero]
    have h1 : inv (ShortComplex.homologyMap φ) ≫ (0 : S₁.homology ⟶ S₂.homology) = 𝟙 S₂.homology := by
      rw [← hzero']
      exact IsIso.inv_hom_id (ShortComplex.homologyMap φ)
    rw [comp_zero] at h1
    exact h1.symm
  let zc : AddCommGrpCat.of ℤ ⟶ S₂.cycles := S₂.liftCycles z' hz
  let Λh : S₂.homology ⟶ AddCommGrpCat.of ℤ :=
    S₂.descHomology (S₂.iCycles ≫ Λ') (by rw [ShortComplex.toCycles_i_assoc]; exact hΛ)
  have hcomp : zc ≫ S₂.homologyπ ≫ Λh = z' ≫ Λ' := by
    rw [ShortComplex.π_descHomology]
    exact ShortComplex.liftCycles_i_assoc S₂ z' hz Λ'
  have h0 : zc ≫ S₂.homologyπ ≫ Λh = 0 := by
    rw [hS₂zero.eq_of_src Λh 0, comp_zero, comp_zero]
  exact hnz (hcomp.symm.trans h0)

/- Part 6: Circle 1-cocycles, 1-cycles, and homology obstructions -/

lemma not_isSimplicialHomotopyEquiv_of_not_isIso_homology {A B : SSet.{0}} (f : A ⟶ B)
    (h : ¬ IsIso (SSet.homologyMap f (AddCommGrpCat.of ℤ) 1)) :
    ¬ IsSimplicialHomotopyEquiv f := by
  rintro ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩
  apply h
  refine ⟨⟨SSet.homologyMap g (AddCommGrpCat.of ℤ) 1, ?_, ?_⟩⟩
  · rw [← SSet.homologyMap_comp, SSet.Homotopy.congr_homologyMap H₁, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, SSet.Homotopy.congr_homologyMap H₂, SSet.homologyMap_id]

/-- Simplicial identity: `δ₀(σ₀(σ₀ y)) - δ₁(σ₀(σ₀ y)) + δ₂(σ₀(σ₀ y)) = σ₀ y` on `SSet`. -/
lemma sSet_d2_s0_s0 {Y : SSet.{0}} (y : Y _⦋0⦌) :
    Y.ιChainComplex (R := AddCommGrpCat.of ℤ) (Y.σ 0 (Y.σ 0 y)) ≫
      (Y.chainComplex (AddCommGrpCat.of ℤ)).d 2 1 =
      Y.ιChainComplex (R := AddCommGrpCat.of ℤ) (Y.σ 0 y) := by
  rw [SSet.ιChainComplex_d]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul]
  have h0 : Y.δ 0 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have := ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := (0 : Fin 2))) (Y.σ 0 y)
    simpa using this
  have h1 : Y.δ 1 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (0 : Fin 2))) (Y.σ 0 y)
    simpa using this
  have h2 : Y.δ 2 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have hgt : Y.δ 2 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 (Y.δ 1 (Y.σ 0 y)) := by
      have := ConcreteCategory.congr_hom (Y.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) (Y.σ 0 y)
      simpa using this
    rw [hgt]
    have h1' : Y.δ 1 (Y.σ 0 y) = y := by
      have := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (0 : Fin 1))) y
      simpa using this
    rw [h1']
  rw [h0, h1, h2]
  abel

/-- Simplicial identity on `SimplicialObject AddCommGrpCat`: `d₂₁ (σ₀ (σ₀ y)) = σ₀ y`. -/
lemma sAb_d2_s0_s0 {Y : SimplicialObject AddCommGrpCat.{0}} (y : Y _⦋0⦌) :
    ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj Y).d 2 1
      (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
  change ((AlgebraicTopology.AlternatingFaceMapComplex.obj Y).d 2 1) (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • Y.δ i) (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul,
    AddCommGrpCat.hom_add_apply]
  have hneg : ∀ {A B : AddCommGrpCat.{0}} (f : A ⟶ B) (x : A), (-f) x = -(f x) := fun _ _ => rfl
  rw [hneg]
  have h0 : Y.δ 0 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have := ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := (0 : Fin 2))) (Y.σ 0 y)
    simpa using this
  have h1 : Y.δ 1 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (0 : Fin 2))) (Y.σ 0 y)
    simpa using this
  have h2 : Y.δ 2 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 y := by
    have hgt : Y.δ 2 (Y.σ 0 (Y.σ 0 y)) = Y.σ 0 (Y.δ 1 (Y.σ 0 y)) := by
      have := ConcreteCategory.congr_hom (Y.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) (Y.σ 0 y)
      simpa using this
    rw [hgt]
    have h1' : Y.δ 1 (Y.σ 0 y) = y := by
      have := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (0 : Fin 1))) y
      simpa using this
    rw [h1']
  rw [h0, h1, h2]
  abel

open Classical in
/-- Exponent-sum character on `F(S¹₁)`. -/
noncomputable def expSum1 : F (circle.obj (op ⦋1⦌)) →* Multiplicative ℤ :=
  PresentedGroup.toGroup
    (f := fun x => if x = sigma1 then Multiplicative.ofAdd (1 : ℤ) else 1) (by
      rintro _ rfl
      rw [FreeGroup.lift_apply_of]
      have : (circle.obj (op ⦋1⦌)).point ≠ sigma1 := sigma1_ne_point.symm
      simp [this])

lemma expSum1_sigma1 : expSum1 (gen _ sigma1) = Multiplicative.ofAdd (1 : ℤ) := by
  unfold expSum1 gen
  rw [PresentedGroup.toGroup.of]
  simp

lemma expSum1_none : expSum1 (gen _ none) = 1 := by
  change expSum1 (gen _ (circle.obj (op ⦋1⦌)).point) = 1
  rw [gen_point, map_one]

noncomputable def lambdaZF : ZF (circle.obj (op ⦋1⦌)) →+ ℤ :=
  (Finsupp.lsum ℤ (fun g : F (circle.obj (op ⦋1⦌)) =>
    (Multiplicative.toAdd (expSum1 g)) • LinearMap.id (R := ℤ) (M := ℤ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap).toAddMonoidHom

lemma lambdaZF_of (g : F (circle.obj (op ⦋1⦌))) :
    lambdaZF (MonoidAlgebra.of ℤ _ g) = Multiplicative.toAdd (expSum1 g) := by
  change Finsupp.lsum ℤ _ (Finsupp.single g (1 : ℤ)) = _
  simp

lemma lambdaZF_d2 (a : ZF (circle.obj (op ⦋2⦌))) :
    lambdaZF (ZF.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) a) -
      lambdaZF (ZF.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) a) +
      lambdaZF (ZF.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) a) = 0 := by
  have hgrp : ∀ g : F (circle.obj (op ⦋2⦌)),
      Multiplicative.toAdd (expSum1 (F.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) g)) -
      Multiplicative.toAdd (expSum1 (F.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) g)) +
      Multiplicative.toAdd (expSum1 (F.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) g)) = 0 := by
    let χ : F (circle.obj (op ⦋2⦌)) →* Multiplicative ℤ :=
      (expSum1.comp (F.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op))) *
      ((expSum1.comp (F.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op)))⁻¹) *
      (expSum1.comp (F.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op)))
    have hχ : χ = 1 := by
      apply PresentedGroup.ext
      intro x
      change expSum1 (F.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) (gen _ x)) *
          (expSum1 (F.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) (gen _ x)))⁻¹ *
          expSum1 (F.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) (gen _ x)) = 1
      rw [F.map_gen, F.map_gen, F.map_gen]
      rcases circle2_eq x with rfl | rfl | rfl
      · change expSum1 (gen _ none) * (expSum1 (gen _ none))⁻¹ * expSum1 (gen _ none) = 1
        simp [expSum1_none]
      · rw [circle_d0_u2, circle_d1_u2, circle_d2_u2, expSum1_sigma1, expSum1_none]
        simp
      · rw [circle_d0_v2, circle_d1_v2, circle_d2_v2, expSum1_sigma1, expSum1_none]
        simp
    intro g
    have hg := congrArg Multiplicative.toAdd (DFunLike.congr_fun hχ g)
    simp only [χ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      MonoidHom.one_apply, toAdd_mul, toAdd_inv, toAdd_one] at hg
    linarith
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [ZF_map_of, ZF_map_of, ZF_map_of, lambdaZF_of, lambdaZF_of, lambdaZF_of]
    exact hgrp g
  | add x y hx hy =>
    simp only [map_add] at *
    linarith
  | smul z x hx =>
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [← mul_sub, ← mul_add, hx, mul_zero]

open Classical in
/-- Degree-1 dual-number functional on `T(S¹₁)`. -/
noncomputable def evDual1 : T (circle.obj (op ⦋1⦌)) →ₐ[ℤ] TrivSqZeroExt ℤ ℤ :=
  TensorAlgebra.lift ℤ ((basis (circle.obj (op ⦋1⦌))).constr ℤ fun _ => TrivSqZeroExt.inr 1)

open Classical in
lemma evDual1_cls (x : (circle.obj (op ⦋1⦌)).X) :
    evDual1 (TensorAlgebra.ι ℤ (cls _ x)) = if x = sigma1 then TrivSqZeroExt.inr 1 else 0 := by
  rcases circle1_eq x with h | rfl
  · subst h
    have hne : (circle.obj (op ⦋1⦌)).point ≠ sigma1 := fun h => by cases h
    change evDual1 (TensorAlgebra.ι ℤ (cls (circle.obj (op ⦋1⦌)) (circle.obj (op ⦋1⦌)).point)) =
      if (circle.obj (op ⦋1⦌)).point = sigma1 then TrivSqZeroExt.inr 1 else (0 : TrivSqZeroExt ℤ ℤ)
    rw [if_neg hne, cls_point, map_zero, map_zero]
  · simp only [ite_true]
    rw [evDual1, TensorAlgebra.lift_ι_apply]
    have h := (basis (circle.obj (op ⦋1⦌))).constr_basis ℤ (fun _ => (TrivSqZeroExt.inr (1 : ℤ) : TrivSqZeroExt ℤ ℤ))
      ⟨sigma1, sigma1_ne_point⟩
    rw [basis_apply] at h
    exact h

noncomputable def lambdaT : T (circle.obj (op ⦋1⦌)) →+ ℤ where
  toFun a := (evDual1 a).snd
  map_zero' := by simp
  map_add' a b := by simp

lemma lambdaT_d2 (a : T (circle.obj (op ⦋2⦌))) :
    lambdaT (T.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) a) -
      lambdaT (T.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) a) +
      lambdaT (T.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) a) = 0 := by
  open Classical in
  let Φ : T (circle.obj (op ⦋2⦌)) →ₐ[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ) :=
    TensorAlgebra.lift ℤ ((basis (circle.obj (op ⦋2⦌))).constr ℤ fun s =>
      if s.1 = u2 then TrivSqZeroExt.inr (1, 0) else TrivSqZeroExt.inr (0, 1))
  let mapLin : ((ℤ × ℤ) →ₗ[ℤ] ℤ) → (TrivSqZeroExt ℤ (ℤ × ℤ) →ₐ[ℤ] TrivSqZeroExt ℤ ℤ) :=
    fun L => TrivSqZeroExt.liftEquivOfComm ⟨(TrivSqZeroExt.inrHom ℤ ℤ).comp L, fun x y => by simp⟩
  have hΦ_s : ∀ s : S (circle.obj (op ⦋2⦌)),
      Φ (TensorAlgebra.ι ℤ (cls _ s.1)) =
        if s.1 = u2 then TrivSqZeroExt.inr (1, 0) else TrivSqZeroExt.inr (0, 1) := by
    intro s
    rw [← basis_apply]
    simp [Φ]
  have hu2_ne_v2 : u2 ≠ v2 := by
    intro h
    have h1 := congrArg (fun o : Option (CircleNonBase (op ⦋2⦌)) =>
      match o with | none => (0 : Fin 2) | some ⟨α, _⟩ => α.toOrderHom 1) h
    simp [u2, v2, SimplexCategory.σ] at h1
    exact absurd h1 (by decide)
  have hnone_ne_sigma1 : (none : (circle.obj (op ⦋1⦌)).X) ≠ sigma1 := fun h => by cases h
  have h0 : evDual1.comp (T.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op)).toIntAlgHom =
      (mapLin (LinearMap.fst ℤ ℤ ℤ)).comp Φ := by
    apply TensorAlgebra.hom_ext
    apply (basis _).ext
    intro s
    rw [basis_apply]
    change evDual1 (T.map _ (TensorAlgebra.ι ℤ (cls _ s.1))) =
      mapLin (LinearMap.fst ℤ ℤ ℤ) (Φ (TensorAlgebra.ι ℤ (cls _ s.1)))
    rw [T_map_cls, evDual1_cls, hΦ_s]
    rcases circle2_eq s.1 with h | h | h
    · exact absurd h s.2
    · rw [h, circle_d0_u2]; simp [mapLin]
    · rw [h, circle_d0_v2, if_neg (Ne.symm hu2_ne_v2)]
      change (if (circle.obj (op ⦋1⦌)).point = sigma1 then TrivSqZeroExt.inr (1 : ℤ) else 0) = _
      rw [if_neg sigma1_ne_point.symm]
      simp [mapLin]
  have h1 : evDual1.comp (T.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op)).toIntAlgHom =
      (mapLin (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ)).comp Φ := by
    apply TensorAlgebra.hom_ext
    apply (basis _).ext
    intro s
    rw [basis_apply]
    change evDual1 (T.map _ (TensorAlgebra.ι ℤ (cls _ s.1))) =
      mapLin (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) (Φ (TensorAlgebra.ι ℤ (cls _ s.1)))
    rw [T_map_cls, evDual1_cls, hΦ_s]
    rcases circle2_eq s.1 with h | h | h
    · exact absurd h s.2
    · rw [h, circle_d1_u2]; simp [mapLin]
    · rw [h, circle_d1_v2, if_neg (Ne.symm hu2_ne_v2)]; simp [mapLin]
  have h2 : evDual1.comp (T.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op)).toIntAlgHom =
      (mapLin (LinearMap.snd ℤ ℤ ℤ)).comp Φ := by
    apply TensorAlgebra.hom_ext
    apply (basis _).ext
    intro s
    rw [basis_apply]
    change evDual1 (T.map _ (TensorAlgebra.ι ℤ (cls _ s.1))) =
      mapLin (LinearMap.snd ℤ ℤ ℤ) (Φ (TensorAlgebra.ι ℤ (cls _ s.1)))
    rw [T_map_cls, evDual1_cls, hΦ_s]
    rcases circle2_eq s.1 with h | h | h
    · exact absurd h s.2
    · rw [h, circle_d2_u2]
      change (if (circle.obj (op ⦋1⦌)).point = sigma1 then TrivSqZeroExt.inr (1 : ℤ) else 0) = _
      rw [if_neg sigma1_ne_point.symm]
      simp [mapLin]
    · rw [h, circle_d2_v2, if_neg (Ne.symm hu2_ne_v2)]; simp [mapLin]
  have hsnd : ∀ (L : (ℤ × ℤ) →ₗ[ℤ] ℤ) (z : TrivSqZeroExt ℤ (ℤ × ℤ)),
      (mapLin L z).snd = L z.snd := by
    intro L z
    have hz : z = TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd := by
      apply TrivSqZeroExt.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add]
    simp [mapLin]
  have e0 := congrArg (fun f => (f a).snd) h0
  have e1 := congrArg (fun f => (f a).snd) h1
  have e2 := congrArg (fun f => (f a).snd) h2
  change (evDual1 (T.map _ a)).snd = (mapLin (LinearMap.fst ℤ ℤ ℤ) (Φ a)).snd at e0
  change (evDual1 (T.map _ a)).snd = (mapLin (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) (Φ a)).snd at e1
  change (evDual1 (T.map _ a)).snd = (mapLin (LinearMap.snd ℤ ℤ ℤ) (Φ a)).snd at e2
  rw [hsnd] at e0 e1 e2
  simp only [LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.add_apply] at e0 e1 e2
  change (evDual1 _).snd - (evDual1 _).snd + (evDual1 _).snd = 0
  rw [e0, e1, e2]
  ring

/- Part 7: Primitive Hopf algebra `Tprim` and diagonal bialgebra `Tdiag` -/

/-- Wrapper for `T P` with the standard primitive Hopf algebra structure. -/
def TPrimObj (P : Pointed.{0}) : Type := T P

noncomputable instance (P : Pointed.{0}) : Ring (TPrimObj P) :=
  inferInstanceAs (Ring (T P))

noncomputable instance (P : Pointed.{0}) : Algebra ℤ (TPrimObj P) :=
  inferInstanceAs (Algebra ℤ (T P))

noncomputable def comulPrim (P : Pointed.{0}) : T P →ₐ[ℤ] T P ⊗[ℤ] T P :=
  TensorAlgebra.lift ℤ
    ((Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := T P) (B := T P)).toLinearMap.comp
        (TensorAlgebra.ι ℤ) +
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := T P) (B := T P)).toLinearMap.comp
        (TensorAlgebra.ι ℤ))

noncomputable def counitPrim (P : Pointed.{0}) : T P →ₐ[ℤ] ℤ :=
  TensorAlgebra.algebraMapInv

lemma counitPrim_ι (P : Pointed.{0}) (v : Fab P) :
    counitPrim P (TensorAlgebra.ι ℤ v) = 0 := by
  simp [counitPrim, TensorAlgebra.algebraMapInv]

noncomputable instance instBialgebraTPrim (P : Pointed.{0}) : Bialgebra ℤ (TPrimObj P) :=
  Bialgebra.ofAlgHom (A := T P) (comulPrim P) (counitPrim P)
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      simp only [AlgHom.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        comulPrim, TensorAlgebra.lift_ι_apply, LinearMap.add_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
        Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      simp [comulPrim, counitPrim_ι])
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      simp [comulPrim, counitPrim_ι])

noncomputable def antipodePrimOp (P : Pointed.{0}) : T P →ₐ[ℤ] (T P)ᵐᵒᵖ :=
  TensorAlgebra.lift ℤ ((MulOpposite.opLinearEquiv ℤ).toLinearMap.comp (-(TensorAlgebra.ι ℤ)))

noncomputable def antipodePrim (P : Pointed.{0}) : T P →ₗ[ℤ] T P :=
  (MulOpposite.opLinearEquiv ℤ).symm.toLinearMap.comp (antipodePrimOp P).toLinearMap

lemma antipodePrim_one (P : Pointed.{0}) : antipodePrim P 1 = 1 := by
  simp [antipodePrim, antipodePrimOp]

lemma antipodePrim_mul (P : Pointed.{0}) (a b : T P) :
    antipodePrim P (a * b) = antipodePrim P b * antipodePrim P a := by
  simp [antipodePrim, map_mul]

lemma antipodePrim_ι (P : Pointed.{0}) (v : Fab P) :
    antipodePrim P (TensorAlgebra.ι ℤ v) = -TensorAlgebra.ι ℤ v := by
  simp [antipodePrim, antipodePrimOp]

lemma antipode_rTensor_mul_aux {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : A →ₗ[R] A) (hSmul : ∀ a b, S (a * b) = S b * S a)
    (ta tb : A ⊗[R] A)
    (hcomm : ∀ c : A, Commute (LinearMap.mul' R A (S.rTensor A ta)) c) :
    LinearMap.mul' R A (S.rTensor A (ta * tb)) =
      LinearMap.mul' R A (S.rTensor A ta) * LinearMap.mul' R A (S.rTensor A tb) := by
  induction tb using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, map_zero, mul_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
  | tmul b₁ b₂ =>
    have h1 : ∀ ta' : A ⊗[R] A,
        LinearMap.mul' R A (S.rTensor A (ta' * (b₁ ⊗ₜ[R] b₂))) =
          S b₁ * LinearMap.mul' R A (S.rTensor A ta') * b₂ := by
      intro ta'
      induction ta' using TensorProduct.induction_on with
      | zero => rw [zero_mul, map_zero, map_zero, mul_zero, zero_mul]
      | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, map_add, mul_add, add_mul]
      | tmul a₁ a₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hSmul, mul_assoc]
    rw [h1 ta]
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    rw [← (hcomm (S b₁)).eq, mul_assoc]

lemma antipode_lTensor_mul_aux {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : A →ₗ[R] A) (hSmul : ∀ a b, S (a * b) = S b * S a)
    (ta tb : A ⊗[R] A)
    (hcomm : ∀ c : A, Commute (LinearMap.mul' R A (S.lTensor A tb)) c) :
    LinearMap.mul' R A (S.lTensor A (ta * tb)) =
      LinearMap.mul' R A (S.lTensor A ta) * LinearMap.mul' R A (S.lTensor A tb) := by
  induction ta using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, map_zero, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, map_add, add_mul]
  | tmul a₁ a₂ =>
    have h1 : ∀ tb' : A ⊗[R] A,
        LinearMap.mul' R A (S.lTensor A ((a₁ ⊗ₜ[R] a₂) * tb')) =
          a₁ * LinearMap.mul' R A (S.lTensor A tb') * S a₂ := by
      intro tb'
      induction tb' using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, map_zero, mul_zero, zero_mul]
      | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add, add_mul]
      | tmul b₁ b₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hSmul, mul_assoc]
    rw [h1 tb]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    rw [mul_assoc, (hcomm (S a₂)).eq, ← mul_assoc]

noncomputable instance instHopfAlgebraTPrim (P : Pointed.{0}) : HopfAlgebra ℤ (TPrimObj P) where
  antipode := antipodePrim P
  mul_antipode_rTensor_comul := by
    ext a
    change LinearMap.mul' ℤ (T P) ((antipodePrim P).rTensor (T P) (comulPrim P a)) =
      algebraMap ℤ (T P) (counitPrim P a)
    induction a using TensorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one,
        Algebra.algebraMap_eq_smul_one, map_zsmul, antipodePrim_one]
      simp
    | ι v =>
      rw [counitPrim_ι, map_zero]
      simp [comulPrim, antipodePrim_ι, antipodePrim_one]
    | add a b ha hb =>
      simp [map_add, ha, hb]
    | mul a b ha hb =>
      rw [map_mul (comulPrim P), map_mul (counitPrim P), map_mul (algebraMap ℤ (T P))]
      rw [antipode_rTensor_mul_aux (R := ℤ) (antipodePrim P) (antipodePrim_mul P)
        (comulPrim P a) (comulPrim P b) (by rw [ha]; intro c; exact Algebra.commutes _ _)]
      rw [ha, hb]
  mul_antipode_lTensor_comul := by
    ext a
    change LinearMap.mul' ℤ (T P) ((antipodePrim P).lTensor (T P) (comulPrim P a)) =
      algebraMap ℤ (T P) (counitPrim P a)
    induction a using TensorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodePrim_one, mul_one]
      simp
    | ι v =>
      rw [counitPrim_ι, map_zero]
      simp [comulPrim, antipodePrim_ι, antipodePrim_one]
    | add a b ha hb =>
      simp [map_add, ha, hb]
    | mul a b ha hb =>
      rw [map_mul (comulPrim P), map_mul (counitPrim P), map_mul (algebraMap ℤ (T P))]
      rw [antipode_lTensor_mul_aux (R := ℤ) (antipodePrim P) (antipodePrim_mul P)
        (comulPrim P a) (comulPrim P b) (by rw [hb]; intro c; exact Algebra.commutes _ _)]
      rw [ha, hb]

noncomputable def TprimFunctor : Pointed.{0} ⥤ HopfAlgCat.{0} ℤ where
  obj P := HopfAlgCat.of ℤ (TPrimObj P)
  map {P Q} f := HopfAlgCat.ofHom <| BialgHom.ofAlgHom (A := TPrimObj P) (B := TPrimObj Q)
    (T.map f).toIntAlgHom
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      change counitPrim Q (T.map f (TensorAlgebra.ι ℤ v)) = counitPrim P (TensorAlgebra.ι ℤ v)
      simp [T.map, counitPrim_ι])
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      change (Algebra.TensorProduct.map (T.map f).toIntAlgHom (T.map f).toIntAlgHom)
        (comulPrim P (TensorAlgebra.ι ℤ v)) = comulPrim Q (T.map f (TensorAlgebra.ι ℤ v))
      simp [T.map, comulPrim])
  map_id P := by
    apply HopfAlgCat.hom_ext
    apply BialgHom.ext
    intro a
    change T.map (𝟙 P) a = a
    rw [T.map_id]; rfl
  map_comp f g := by
    apply HopfAlgCat.hom_ext
    apply BialgHom.ext
    intro a
    change T.map (f ≫ g) a = T.map g (T.map f a)
    rw [T.map_comp]; rfl

/-- Wrapper for `T P` with the diagonal (James) bialgebra structure. -/
def TDiagObj (P : Pointed.{0}) : Type := T P

noncomputable instance (P : Pointed.{0}) : Ring (TDiagObj P) :=
  inferInstanceAs (Ring (T P))

noncomputable instance (P : Pointed.{0}) : Algebra ℤ (TDiagObj P) :=
  inferInstanceAs (Algebra ℤ (T P))

noncomputable def comulDiag (P : Pointed.{0}) : T P →ₐ[ℤ] T P ⊗[ℤ] T P :=
  TensorAlgebra.lift ℤ ((basis P).constr ℤ fun s =>
    let u := TensorAlgebra.ι ℤ (cls P s.1)
    u ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] u + u ⊗ₜ[ℤ] u)

lemma comulDiag_cls (P : Pointed.{0}) (x : P.X) :
    comulDiag P (TensorAlgebra.ι ℤ (cls P x)) =
      TensorAlgebra.ι ℤ (cls P x) ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] TensorAlgebra.ι ℤ (cls P x) +
        TensorAlgebra.ι ℤ (cls P x) ⊗ₜ[ℤ] TensorAlgebra.ι ℤ (cls P x) := by
  by_cases h : x = P.point
  · subst h; simp [cls_point]
  · rw [comulDiag, TensorAlgebra.lift_ι_apply]
    have hb := (basis P).constr_basis ℤ (fun s : S P =>
      let u := TensorAlgebra.ι ℤ (cls P s.1)
      u ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] u + u ⊗ₜ[ℤ] u) ⟨x, h⟩
    rw [basis_apply] at hb
    exact hb

noncomputable instance instBialgebraTDiag (P : Pointed.{0}) : Bialgebra ℤ (TDiagObj P) :=
  Bialgebra.ofAlgHom (A := T P) (comulDiag P) (counitPrim P)
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change (Algebra.TensorProduct.assoc ℤ ℤ ℤ (T P) (T P) (T P))
        ((Algebra.TensorProduct.map (comulDiag P) (AlgHom.id ℤ (T P)))
          (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1)))) =
        (Algebra.TensorProduct.map (AlgHom.id ℤ (T P)) (comulDiag P))
          (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1)))
      rw [comulDiag_cls]
      simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulDiag_cls]
      rw [show comulDiag P 1 = 1 from (comulDiag P).toRingHom.map_one, Algebra.TensorProduct.one_def]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
        Algebra.TensorProduct.assoc_tmul]
      abel)
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change (Algebra.TensorProduct.map (counitPrim P) (AlgHom.id ℤ (T P)))
        (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1))) = _
      rw [comulDiag_cls]
      simp [counitPrim_ι])
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change (Algebra.TensorProduct.map (AlgHom.id ℤ (T P)) (counitPrim P))
        (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1))) = _
      rw [comulDiag_cls]
      simp [counitPrim_ι])

noncomputable def TdiagFunctor : Pointed.{0} ⥤ BialgCat.{0} ℤ where
  obj P := BialgCat.of ℤ (TDiagObj P)
  map {P Q} f := BialgCat.ofHom <| BialgHom.ofAlgHom (A := TDiagObj P) (B := TDiagObj Q)
    (T.map f).toIntAlgHom
    (by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      change counitPrim Q (T.map f (TensorAlgebra.ι ℤ v)) = counitPrim P (TensorAlgebra.ι ℤ v)
      simp [T.map, counitPrim_ι])
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change (Algebra.TensorProduct.map (T.map f).toIntAlgHom (T.map f).toIntAlgHom)
        (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1))) =
        comulDiag Q (T.map f (TensorAlgebra.ι ℤ (cls P s.1)))
      rw [comulDiag_cls, T_map_cls, comulDiag_cls]
      simp [T_map_cls])
  map_id P := by
    apply BialgCat.hom_ext
    apply BialgHom.ext
    intro a
    change T.map (𝟙 P) a = a
    rw [T.map_id]; rfl
  map_comp f g := by
    apply BialgCat.hom_ext
    apply BialgHom.ext
    intro a
    change T.map (f ≫ g) a = T.map g (T.map f a)
    rw [T.map_comp]; rfl

noncomputable def psiBialg (P : Pointed.{0}) : TdiagFunctor.obj P ⟶ ZF_Bialg.obj P :=
  BialgCat.ofHom <| BialgHom.ofAlgHom (A := TDiagObj P) (B := ZF P) (psi P)
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change Coalgebra.counit (R := ℤ) (psi P (TensorAlgebra.ι ℤ (cls P s.1))) =
        counitPrim P (TensorAlgebra.ι ℤ (cls P s.1))
      rw [psi_cls, counitPrim_ι]
      simp [MonoidAlgebra.of_apply])
    (by
      apply TensorAlgebra.hom_ext
      apply (basis P).ext
      intro s
      rw [basis_apply]
      change (Algebra.TensorProduct.map (psi P) (psi P))
        (comulDiag P (TensorAlgebra.ι ℤ (cls P s.1))) =
        Bialgebra.comulAlgHom ℤ (ZF P) (psi P (TensorAlgebra.ι ℤ (cls P s.1)))
      rw [comulDiag_cls, psi_cls]
      have hcom : Bialgebra.comulAlgHom ℤ (ZF P) (MonoidAlgebra.of ℤ _ (gen P s.1)) =
          MonoidAlgebra.of ℤ _ (gen P s.1) ⊗ₜ[ℤ] MonoidAlgebra.of ℤ _ (gen P s.1) := by
        change Coalgebra.comul (R := ℤ) (MonoidAlgebra.single (gen P s.1) (1 : ℤ)) = _
        rw [MonoidAlgebra.comul_single]
        simp [MonoidAlgebra.of_apply]
      simp only [map_add, map_sub, map_one, Algebra.TensorProduct.map_tmul, psi_cls, hcom]
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, Algebra.TensorProduct.one_def]
      abel)

noncomputable def psiNatTrans : TdiagFunctor ⟶ ZF_Bialg where
  app := psiBialg
  naturality _ _ f := by
    apply BialgCat.hom_ext
    apply BialgHom.ext
    intro a
    exact psi_nat f a

lemma isUnit_of_grouplike_aux {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] {u : H}
    (hcom : Bialgebra.comulAlgHom R H u =
      Algebra.TensorProduct.includeLeft (R := R) (S := R) u +
        Algebra.TensorProduct.includeRight (R := R) u +
        Algebra.TensorProduct.includeLeft (R := R) (S := R) u *
          Algebra.TensorProduct.includeRight (R := R) u)
    (hcounit : Bialgebra.counitAlgHom R H u = 0) : IsUnit (1 + u) := by
  let g : H := 1 + u
  have hg_comul : Coalgebra.comul (R := R) g = g ⊗ₜ[R] g := by
    change Bialgebra.comulAlgHom R H (1 + u) = (1 + u) ⊗ₜ[R] (1 + u)
    rw [map_add, map_one, hcom]
    simp only [Algebra.TensorProduct.one_def, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have hg_counit : Coalgebra.counit (R := R) g = 1 := by
    change Bialgebra.counitAlgHom R H (1 + u) = 1
    rw [map_add, map_one, hcounit, add_zero]
  have hmul_r : HopfAlgebra.antipode R g * g = 1 := by
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) g
    rw [hg_comul, hg_counit, map_one] at h
    simpa using h
  have hmul_l : g * HopfAlgebra.antipode R g = 1 := by
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) g
    rw [hg_comul, hg_counit, map_one] at h
    simpa using h
  exact ⟨⟨g, HopfAlgebra.antipode R g, hmul_l, hmul_r⟩, rfl⟩

/-- No Hopf algebra structure on `T P` can satisfy the diagonal comultiplication on a non-basepoint. -/
lemma no_antipode_diag (P : Pointed.{0}) (x : P.X) (hx : x ≠ P.point)
    (H : HopfAlgCat.{0} ℤ) (e : H ≃+* T P) :
    let u := e.symm (TensorAlgebra.ι ℤ (cls P x))
    ¬ (Bialgebra.comulAlgHom ℤ _ u =
        Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
          Algebra.TensorProduct.includeRight (R := ℤ) u +
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u *
            Algebra.TensorProduct.includeRight (R := ℤ) u ∧
      Bialgebra.counitAlgHom ℤ _ u = 0) := by
  intro u ⟨hcom, hcounit⟩
  have hg_unit : IsUnit (1 + u) := isUnit_of_grouplike_aux hcom hcounit
  have he_unit : IsUnit (1 + TensorAlgebra.ι ℤ (cls P x)) := by
    have := hg_unit.map e
    simpa [u] using this
  rcases unit_T he_unit with h1 | h2
  · have h0 : TensorAlgebra.ι ℤ (cls P x) = 0 := by
      have : 1 + TensorAlgebra.ι ℤ (cls P x) = 1 + 0 := by simpa using h1
      exact add_left_cancel this
    let ev : T P →ₐ[ℤ] ℤ := TensorAlgebra.lift ℤ ((basis P).constr ℤ fun _ => (1 : ℤ))
    have hev := congrArg ev h0
    rw [map_zero] at hev
    have h1' : ev (TensorAlgebra.ι ℤ (cls P x)) = 1 := by
      dsimp only [ev]
      rw [TensorAlgebra.lift_ι_apply]
      have hb := (basis P).constr_basis ℤ (fun _ : S P => (1 : ℤ)) ⟨x, hx⟩
      rw [basis_apply] at hb
      exact hb
    rw [h1'] at hev
    omega
  · have h0 : TensorAlgebra.ι ℤ (cls P x) = -(2 : T P) := by
      have : TensorAlgebra.ι ℤ (cls P x) = -1 - 1 := eq_sub_of_add_eq' h2
      rw [this, show (-1 : T P) - 1 = -(2 : T P) by rw [sub_eq_add_neg, ← neg_add, one_add_one_eq_two]]
    have hev := congrArg (counitPrim P) h0
    rw [counitPrim_ι, map_neg, map_ofNat] at hev
    omega

/- Part 8: Assembly of `main` -/

lemma circle_obstruction :
    Subsingleton (circle.obj (op ⦋0⦌)).X ∧
    ∀ (A : SimplicialObject (HopfAlgCat.{0} ℤ))
      (e : ∀ n, A.obj n ≃+* T (circle.obj n)),
      (∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : A.obj n),
        e m ((A.map f).toBialgHom a) = T.map (circle.map f) (e n a)) →
      (∀ ψ : A ⟶ ZF_sHopf circle,
        (∀ a : A.obj (op ⦋1⦌),
          (ψ.app (op ⦋1⦌)).toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a)) ∧
        ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map ψ) ∧
        ¬ IsIso (SSet.homologyMap (hopfToSSet.map ψ) (AddCommGrpCat.of ℤ) 1) ∧
        ¬ IsIso (HomologicalComplex.homologyMap
          ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
            (hopfToSAb.map ψ)) 1)) ∧
      (∀ φ : ZF_sHopf circle ⟶ A,
        (∀ n (a : ZF (circle.obj n)),
          (φ.app n).toBialgHom a = algebraMap ℤ _ (aug _ a)) ∧
        ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map φ) ∧
        ¬ IsIso (SSet.homologyMap (hopfToSSet.map φ) (AddCommGrpCat.of ℤ) 1) ∧
        ¬ IsIso (HomologicalComplex.homologyMap
          ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
            (hopfToSAb.map φ)) 1)) := by
  refine ⟨circle_reduced, fun A e he => ⟨?_, ?_⟩⟩
  · -- Forward direction: ψ : A ⟶ ZF_sHopf circle
    intro ψ
    have hψ1 : ∀ a : A.obj (op ⦋1⦌),
        (ψ.app (op ⦋1⦌)).toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a) := by
      let ePoly : A.obj (op ⦋1⦌) ≃+* Polynomial ℤ :=
        (e (op ⦋1⦌)).trans circle1_T_equiv_poly.toRingEquiv
      let x : A.obj (op ⦋1⦌) := ePoly.symm Polynomial.X
      let y : A.obj (op ⦋1⦌) := x - algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ x)
      have hy_prim := hopf_poly_primitive ePoly
      have hψy : (ψ.app (op ⦋1⦌)).toBialgHom y = 0 := by
        let f1 : A.obj (op ⦋1⦌) →ₐc[ℤ] ZF (circle.obj (op ⦋1⦌)) := (ψ.app (op ⦋1⦌)).toBialgHom
        change f1 y = 0
        exact primitive_eq_zero_monoidAlgebra _ (map_primitive_aux f1 hy_prim)
      have hψx : (ψ.app (op ⦋1⦌)).toBialgHom x = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ x) := by
        have : (ψ.app (op ⦋1⦌)).toBialgHom x - algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ x) = 0 := by
          simpa [y] using hψy
        exact sub_eq_zero.mp this
      let ePolyAlg : A.obj (op ⦋1⦌) ≃ₐ[ℤ] Polynomial ℤ := ringEquivToIntAlgEquiv ePoly
      have heq : (ψ.app (op ⦋1⦌)).toBialgHom.toAlgHom.comp ePolyAlg.symm.toAlgHom =
          ((Algebra.ofId ℤ _).comp (Bialgebra.counitAlgHom ℤ _)).comp ePolyAlg.symm.toAlgHom := by
        apply Polynomial.algHom_ext
        change (ψ.app (op ⦋1⦌)).toBialgHom (ePoly.symm Polynomial.X) =
          algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ (ePoly.symm Polynomial.X))
        exact hψx
      intro a
      have hres := AlgHom.congr_fun heq (ePoly a)
      change (ψ.app (op ⦋1⦌)).toBialgHom (ePoly.symm (ePoly a)) =
        algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ (ePoly.symm (ePoly a))) at hres
      rwa [RingEquiv.symm_apply_apply] at hres
    -- Show ¬ IsIso on SSet.homologyMap
    have hnot_sSet : ¬ IsIso (SSet.homologyMap (hopfToSSet.map ψ) (AddCommGrpCat.of ℤ) 1) := by
      let Y := hopfToSSet.obj (ZF_sHopf circle)
      let X := hopfToSSet.obj A
      let f : X ⟶ Y := hopfToSSet.map ψ
      let R := AddCommGrpCat.of ℤ
      -- Factor f₁ through d 2 1
      let y0 : X _⦋1⦌ → Y _⦋0⦌ := fun (a : A.obj (op ⦋1⦌)) =>
        (algebraMap ℤ (ZF (circle.obj (op ⦋0⦌))) (Bialgebra.counitAlgHom ℤ (A.obj (op ⦋1⦌)) a) : Y _⦋0⦌)
      have hf1 : ∀ a : X _⦋1⦌, f.app (op ⦋1⦌) a = Y.σ 0 (y0 a) := by
        intro a
        change (ψ.app (op ⦋1⦌)).toBialgHom a = ZF.map (circle.map (SimplexCategory.σ (0 : Fin 1)).op) (y0 a)
        rw [hψ1 a]
        simp [y0]; rfl
      let h : (X.chainComplex R).X 1 ⟶ (Y.chainComplex R).X 2 :=
        Limits.Sigma.desc (fun a : X _⦋1⦌ => Y.ιChainComplex (R := R) (Y.σ 0 (Y.σ 0 (y0 a))))
      have hfac : (SSet.chainComplexMap f R).f 1 = h ≫ (Y.chainComplex R).d 2 1 := by
        apply SSet.chainComplex_hom_ext
        intro a
        rw [SSet.ι_chainComplexMap_f, hf1 a]
        have hiota : X.ιChainComplex (R := R) a ≫ h =
            Y.ιChainComplex (R := R) (Y.σ 0 (Y.σ 0 (y0 a))) :=
          Limits.colimit.ι_desc _ _
        rw [← Category.assoc, hiota]
        exact (sSet_d2_s0_s0 (y0 a)).symm
      -- 1-cycle z and 1-cocycle Λ on Y
      let z0 : Y _⦋1⦌ := (MonoidAlgebra.of ℤ _ (gen _ sigma1) : ZF (circle.obj (op ⦋1⦌)))
      let z : R ⟶ (Y.chainComplex R).X 1 := Y.ιChainComplex z0
      have hz : z ≫ (Y.chainComplex R).d 1 0 = 0 := by
        rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
        have hd : ∀ i : Fin 2, Y.δ i z0 = (1 : ZF (circle.obj (op ⦋0⦌))) := by
          intro i
          change ZF.map (circle.map (SimplexCategory.δ i).op) (MonoidAlgebra.of ℤ _ (gen _ sigma1)) = 1
          rw [ZF_map_of, F.map_gen, circle_d_sigma1 i]
          change MonoidAlgebra.of ℤ _ (gen _ (circle.obj (op ⦋0⦌)).point) = 1
          rw [gen_point, map_one]
        rw [hd 0, hd 1]
        abel
      let Λ : (Y.chainComplex R).X 1 ⟶ R :=
        Limits.Sigma.desc (fun a : Y _⦋1⦌ => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaZF a)))
      have hΛ : (Y.chainComplex R).d 2 1 ≫ Λ = 0 := by
        apply SSet.chainComplex_hom_ext
        intro a
        rw [SSet.ιChainComplex_d_assoc, Fin.sum_univ_three]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul,
          Preadditive.add_comp, Preadditive.neg_comp, comp_zero]
        have hι : ∀ b : Y _⦋1⦌, Y.ιChainComplex (R := R) b ≫ Λ =
            AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaZF b)) := fun b =>
          Limits.colimit.ι_desc _ _
        rw [hι, hι, hι]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro k
        change lambdaZF (ZF.map _ a) * k + -(lambdaZF (ZF.map _ a) * k) + lambdaZF (ZF.map _ a) * k = 0
        have hd2 := lambdaZF_d2 a
        rw [← neg_mul, ← add_mul, ← add_mul]
        have : lambdaZF (ZF.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) a) +
            -lambdaZF (ZF.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) a) +
            lambdaZF (ZF.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) a) = 0 := by
          simpa [sub_eq_add_neg] using hd2
        rw [this, zero_mul]
      have hnz : z ≫ Λ ≠ 0 := by
        intro h0
        have hι : z ≫ Λ = AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaZF z0)) :=
          Limits.colimit.ι_desc _ _
        rw [hι] at h0
        have h1 := ConcreteCategory.congr_hom h0 (1 : ℤ)
        change lambdaZF z0 * (1 : ℤ) = 0 at h1
        rw [lambdaZF_of, expSum1_sigma1] at h1
        simp at h1
      exact not_isIso_homologyMap_of_fac_and_cocycle (SSet.chainComplexMap f R) h hfac z hz Λ hΛ hnz
    -- Show ¬ IsIso on alternatingFaceMapComplex
    have hnot_sAb : ¬ IsIso (HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
          (hopfToSAb.map ψ)) 1) := by
      let K := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj (hopfToSAb.obj A)
      let L := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj (hopfToSAb.obj (ZF_sHopf circle))
      let Fmap : K ⟶ L := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map (hopfToSAb.map ψ)
      let Yab := hopfToSAb.obj (ZF_sHopf circle)
      let y0Hom : A.obj (op ⦋1⦌) →+ Yab _⦋0⦌ :=
        (algebraMap ℤ (ZF (circle.obj (op ⦋0⦌)))).toAddMonoidHom.comp
          (Bialgebra.counitAlgHom ℤ (A.obj (op ⦋1⦌))).toRingHom.toAddMonoidHom
      let h : K.X 1 ⟶ L.X 2 :=
        AddCommGrpCat.ofHom y0Hom ≫ Yab.σ 0 ≫ Yab.σ 0
      have hfac : Fmap.f 1 = h ≫ L.d 2 1 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (a : A.obj (op ⦋1⦌))
        change (ψ.app (op ⦋1⦌)).toBialgHom a =
          ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj Yab).d 2 1
            (Yab.σ 0 (Yab.σ 0 (y0Hom a)))
        rw [sAb_d2_s0_s0]
        change (ψ.app (op ⦋1⦌)).toBialgHom a = ZF.map (circle.map (SimplexCategory.σ (0 : Fin 1)).op) (y0Hom a)
        rw [hψ1 a]
        change algebraMap ℤ (ZF (circle.obj (op ⦋1⦌))) (Bialgebra.counitAlgHom ℤ _ a) =
          ZF.map (circle.map (SimplexCategory.σ (0 : Fin 1)).op)
            (algebraMap ℤ (ZF (circle.obj (op ⦋0⦌))) (Bialgebra.counitAlgHom ℤ _ a))
        exact ((ZF.map (circle.map (SimplexCategory.σ (0 : Fin 1)).op)).toIntAlgHom.commutes _).symm
      let z0 : ZF (circle.obj (op ⦋1⦌)) := MonoidAlgebra.of ℤ _ (gen _ sigma1)
      let zHom : ℤ →+ ZF (circle.obj (op ⦋1⦌)) :=
        { toFun := fun k => k • z0
          map_zero' := zero_zsmul z0
          map_add' := fun a b => add_zsmul z0 a b }
      let z : AddCommGrpCat.of ℤ ⟶ L.X 1 := AddCommGrpCat.ofHom zHom
      have hz : z ≫ L.d 1 0 = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (k : ℤ)
        let z0' : L.X 1 := z0
        have hdz : (L.d 1 0).hom z0' = 0 := by
          change ((AlgebraicTopology.AlternatingFaceMapComplex.obj Yab).d 1 0) z0 = 0
          rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
          change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • Yab.δ i) z0 = 0
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
          change Yab.δ 0 z0 + -(Yab.δ 1 z0) = 0
          have hd : ∀ i : Fin 2, Yab.δ i z0 = (1 : ZF (circle.obj (op ⦋0⦌))) := by
            intro i
            change ZF.map (circle.map (SimplexCategory.δ i).op) z0 = 1
            rw [ZF_map_of, F.map_gen, circle_d_sigma1 i]
            change MonoidAlgebra.of ℤ _ (gen _ (circle.obj (op ⦋0⦌)).point) = 1
            rw [gen_point, map_one]
          rw [hd 0, hd 1]
          abel
        change (L.d 1 0).hom (k • z0') = 0
        rw [AddMonoidHom.map_zsmul (L.d 1 0).hom k z0', hdz, smul_zero]
      let Λ : L.X 1 ⟶ AddCommGrpCat.of ℤ := AddCommGrpCat.ofHom lambdaZF
      have hΛ : L.d 2 1 ≫ Λ = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (a : ZF (circle.obj (op ⦋2⦌)))
        change lambdaZF ((AlgebraicTopology.AlternatingFaceMapComplex.obj Yab).d 2 1 a) = 0
        rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
        change lambdaZF ((∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • Yab.δ i) a) = 0
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul]
        have hsum : (Yab.δ 0 + -Yab.δ 1 + Yab.δ 2 : Yab _⦋2⦌ ⟶ Yab _⦋1⦌) a =
            (ZF.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) a +
              -(ZF.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) a) +
              ZF.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) a : ZF (circle.obj (op ⦋1⦌))) := rfl
        rw [hsum, map_add, map_add, map_neg]
        simpa [sub_eq_add_neg] using lambdaZF_d2 a
      have hnz : z ≫ Λ ≠ 0 := by
        intro h0
        have h1 := ConcreteCategory.congr_hom h0 (1 : ℤ)
        change lambdaZF ((1 : ℤ) • z0) = 0 at h1
        rw [one_zsmul, lambdaZF_of, expSum1_sigma1] at h1
        simp at h1
      exact not_isIso_homologyMap_of_fac_and_cocycle Fmap h hfac z hz Λ hΛ hnz
    exact ⟨hψ1, not_isSimplicialHomotopyEquiv_of_not_isIso_homology _ hnot_sSet, hnot_sSet, hnot_sAb⟩
  · -- Reverse direction: φ : ZF_sHopf circle ⟶ A
    intro φ
    have hφ : ∀ n (a : ZF (circle.obj n)),
        (φ.app n).toBialgHom a = algebraMap ℤ _ (aug _ a) := by
      intro n a
      let B : BialgCat.{0} ℤ := BialgCat.of ℤ (A.obj n)
      let φB : ZF_Bialg.obj (circle.obj n) ⟶ B := BialgCat.ofHom (φ.app n).toBialgHom
      exact bialgHom_ZF_to_B (circle.obj n) B (e n) φB a
    -- Show ¬ IsIso on SSet.homologyMap
    have hnot_sSet : ¬ IsIso (SSet.homologyMap (hopfToSSet.map φ) (AddCommGrpCat.of ℤ) 1) := by
      let X := hopfToSSet.obj (ZF_sHopf circle)
      let Y := hopfToSSet.obj A
      let f : X ⟶ Y := hopfToSSet.map φ
      let R := AddCommGrpCat.of ℤ
      let y0 : X _⦋1⦌ → Y _⦋0⦌ := fun (a : ZF (circle.obj (op ⦋1⦌))) =>
        (algebraMap ℤ (A.obj (op ⦋0⦌)) (aug _ a) : Y _⦋0⦌)
      have hf1 : ∀ a : X _⦋1⦌, f.app (op ⦋1⦌) a = Y.σ 0 (y0 a) := by
        intro a
        change (φ.app (op ⦋1⦌)).toBialgHom a = (A.map (SimplexCategory.σ (0 : Fin 1)).op).toBialgHom (y0 a)
        rw [hφ (op ⦋1⦌) a]
        simp [y0]
      let h : (X.chainComplex R).X 1 ⟶ (Y.chainComplex R).X 2 :=
        Limits.Sigma.desc (fun a : X _⦋1⦌ => Y.ιChainComplex (R := R) (Y.σ 0 (Y.σ 0 (y0 a))))
      have hfac : (SSet.chainComplexMap f R).f 1 = h ≫ (Y.chainComplex R).d 2 1 := by
        apply SSet.chainComplex_hom_ext
        intro a
        rw [SSet.ι_chainComplexMap_f, hf1 a]
        have hiota : X.ιChainComplex (R := R) a ≫ h =
            Y.ιChainComplex (R := R) (Y.σ 0 (Y.σ 0 (y0 a))) :=
          Limits.colimit.ι_desc _ _
        rw [← Category.assoc, hiota]
        exact (sSet_d2_s0_s0 (y0 a)).symm
      let z0 : Y _⦋1⦌ := ((e (op ⦋1⦌)).symm (TensorAlgebra.ι ℤ (cls _ sigma1)) : A.obj (op ⦋1⦌))
      let z : R ⟶ (Y.chainComplex R).X 1 := Y.ιChainComplex z0
      have hz : z ≫ (Y.chainComplex R).d 1 0 = 0 := by
        rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
        have hd : ∀ i : Fin 2, Y.δ i z0 = (0 : A.obj (op ⦋0⦌)) := by
          intro i
          apply (e (op ⦋0⦌)).injective
          rw [map_zero]
          change e (op ⦋0⦌) ((A.map (SimplexCategory.δ i).op).toBialgHom z0) = 0
          rw [he, RingEquiv.apply_symm_apply, T_map_cls, circle_d_sigma1 i]
          change TensorAlgebra.ι ℤ (cls _ (circle.obj (op ⦋0⦌)).point) = 0
          rw [cls_point, map_zero]
        rw [hd 0, hd 1]
        abel
      let Λ : (Y.chainComplex R).X 1 ⟶ R :=
        Limits.Sigma.desc (fun a : Y _⦋1⦌ => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaT (e (op ⦋1⦌) a))))
      have hΛ : (Y.chainComplex R).d 2 1 ≫ Λ = 0 := by
        apply SSet.chainComplex_hom_ext
        intro a
        rw [SSet.ιChainComplex_d_assoc, Fin.sum_univ_three]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul,
          Preadditive.add_comp, Preadditive.neg_comp, comp_zero]
        have hι : ∀ b : Y _⦋1⦌, Y.ιChainComplex (R := R) b ≫ Λ =
            AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaT (e (op ⦋1⦌) b))) := fun b =>
          Limits.colimit.ι_desc _ _
        rw [hι, hι, hι]
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro k
        change lambdaT (e (op ⦋1⦌) ((A.map (SimplexCategory.δ (0 : Fin 3)).op).toBialgHom a)) * k +
          -(lambdaT (e (op ⦋1⦌) ((A.map (SimplexCategory.δ (1 : Fin 3)).op).toBialgHom a)) * k) +
          lambdaT (e (op ⦋1⦌) ((A.map (SimplexCategory.δ (2 : Fin 3)).op).toBialgHom a)) * k = 0
        rw [he (SimplexCategory.δ (0 : Fin 3)).op a, he (SimplexCategory.δ (1 : Fin 3)).op a,
          he (SimplexCategory.δ (2 : Fin 3)).op a]
        have hd2 := lambdaT_d2 (e (op ⦋2⦌) a)
        rw [← neg_mul, ← add_mul, ← add_mul]
        have : lambdaT (T.map (circle.map (SimplexCategory.δ (0 : Fin 3)).op) (e (op ⦋2⦌) a)) +
            -lambdaT (T.map (circle.map (SimplexCategory.δ (1 : Fin 3)).op) (e (op ⦋2⦌) a)) +
            lambdaT (T.map (circle.map (SimplexCategory.δ (2 : Fin 3)).op) (e (op ⦋2⦌) a)) = 0 := by
          simpa [sub_eq_add_neg] using hd2
        rw [this, zero_mul]
      have hnz : z ≫ Λ ≠ 0 := by
        intro h0
        have hι : z ≫ Λ = AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (lambdaT (e (op ⦋1⦌) z0))) :=
          Limits.colimit.ι_desc _ _
        rw [hι] at h0
        have h1 := ConcreteCategory.congr_hom h0 (1 : ℤ)
        change lambdaT (e (op ⦋1⦌) z0) * (1 : ℤ) = 0 at h1
        rw [RingEquiv.apply_symm_apply] at h1
        change (evDual1 (TensorAlgebra.ι ℤ (cls _ sigma1))).snd * 1 = 0 at h1
        rw [evDual1_cls] at h1
        simp at h1
      exact not_isIso_homologyMap_of_fac_and_cocycle (SSet.chainComplexMap f R) h hfac z hz Λ hΛ hnz
    -- Show ¬ IsIso on alternatingFaceMapComplex
    have hnot_sAb : ¬ IsIso (HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
          (hopfToSAb.map φ)) 1) := by
      let K := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj (hopfToSAb.obj (ZF_sHopf circle))
      let L := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj (hopfToSAb.obj A)
      let Fmap : K ⟶ L := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map (hopfToSAb.map φ)
      let Yab := hopfToSAb.obj A
      let y0Hom : ZF (circle.obj (op ⦋1⦌)) →+ Yab _⦋0⦌ :=
        (algebraMap ℤ (A.obj (op ⦋0⦌))).toAddMonoidHom.comp (aug _).toRingHom.toAddMonoidHom
      let h : K.X 1 ⟶ L.X 2 :=
        AddCommGrpCat.ofHom y0Hom ≫ Yab.σ 0 ≫ Yab.σ 0
      have hfac : Fmap.f 1 = h ≫ L.d 2 1 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (a : ZF (circle.obj (op ⦋1⦌)))
        change (φ.app (op ⦋1⦌)).toBialgHom a =
          ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).obj Yab).d 2 1
            (Yab.σ 0 (Yab.σ 0 (y0Hom a)))
        rw [sAb_d2_s0_s0]
        change (φ.app (op ⦋1⦌)).toBialgHom a = (A.map (SimplexCategory.σ (0 : Fin 1)).op).toBialgHom (y0Hom a)
        rw [hφ (op ⦋1⦌) a]
        change algebraMap ℤ _ (aug _ a) = (A.map (SimplexCategory.σ (0 : Fin 1)).op).toBialgHom (algebraMap ℤ _ (aug _ a))
        exact ((A.map (SimplexCategory.σ (0 : Fin 1)).op).toBialgHom.toAlgHom.commutes _).symm
      let z0 : A.obj (op ⦋1⦌) := (e (op ⦋1⦌)).symm (TensorAlgebra.ι ℤ (cls _ sigma1))
      let zHom : ℤ →+ A.obj (op ⦋1⦌) :=
        { toFun := fun k => k • z0
          map_zero' := zero_zsmul z0
          map_add' := fun a b => add_zsmul z0 a b }
      let z : AddCommGrpCat.of ℤ ⟶ L.X 1 := AddCommGrpCat.ofHom zHom
      have hz : z ≫ L.d 1 0 = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (k : ℤ)
        let z0' : L.X 1 := z0
        have hdz : (L.d 1 0).hom z0' = 0 := by
          change ((AlgebraicTopology.AlternatingFaceMapComplex.obj Yab).d 1 0) z0 = 0
          rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
          change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • Yab.δ i) z0 = 0
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
          change Yab.δ 0 z0 + -(Yab.δ 1 z0) = 0
          have hd : ∀ i : Fin 2, Yab.δ i z0 = (0 : A.obj (op ⦋0⦌)) := by
            intro i
            apply (e (op ⦋0⦌)).injective
            rw [map_zero]
            change e (op ⦋0⦌) ((A.map (SimplexCategory.δ i).op).toBialgHom z0) = 0
            rw [he, RingEquiv.apply_symm_apply, T_map_cls, circle_d_sigma1 i]
            change TensorAlgebra.ι ℤ (cls _ (circle.obj (op ⦋0⦌)).point) = 0
            rw [cls_point, map_zero]
          rw [hd 0, hd 1]
          abel
        change (L.d 1 0).hom (k • z0') = 0
        rw [AddMonoidHom.map_zsmul (L.d 1 0).hom k z0', hdz, smul_zero]
      let Λ : L.X 1 ⟶ AddCommGrpCat.of ℤ :=
        AddCommGrpCat.ofHom (lambdaT.comp (e (op ⦋1⦌)).toAddMonoidHom)
      have hΛ : L.d 2 1 ≫ Λ = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro (a : A.obj (op ⦋2⦌))
        change lambdaT (e (op ⦋1⦌) ((AlgebraicTopology.AlternatingFaceMapComplex.obj Yab).d 2 1 a)) = 0
        rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
        change lambdaT (e (op ⦋1⦌) ((∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • Yab.δ i) a)) = 0
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
          Fin.val_two, Even.neg_pow (by decide : Even 2), one_pow, one_zsmul]
        have hsum : (Yab.δ 0 + -Yab.δ 1 + Yab.δ 2 : Yab _⦋2⦌ ⟶ Yab _⦋1⦌) a =
            ((A.map (SimplexCategory.δ (0 : Fin 3)).op).toBialgHom a +
              -((A.map (SimplexCategory.δ (1 : Fin 3)).op).toBialgHom a) +
              (A.map (SimplexCategory.δ (2 : Fin 3)).op).toBialgHom a : A.obj (op ⦋1⦌)) := rfl
        rw [hsum]
        simp only [map_add, map_neg]
        rw [he (SimplexCategory.δ (0 : Fin 3)).op a, he (SimplexCategory.δ (1 : Fin 3)).op a,
          he (SimplexCategory.δ (2 : Fin 3)).op a]
        simpa [sub_eq_add_neg] using lambdaT_d2 (e (op ⦋2⦌) a)
      have hnz : z ≫ Λ ≠ 0 := by
        intro h0
        have h1 := ConcreteCategory.congr_hom h0 (1 : ℤ)
        change lambdaT (e (op ⦋1⦌) ((1 : ℤ) • z0)) = 0 at h1
        rw [one_zsmul, RingEquiv.apply_symm_apply] at h1
        change (evDual1 (TensorAlgebra.ι ℤ (cls _ sigma1))).snd = 0 at h1
        rw [evDual1_cls] at h1
        simp at h1
      exact not_isIso_homologyMap_of_fac_and_cocycle Fmap h hfac z hz Λ hΛ hnz
    exact ⟨hφ, not_isSimplicialHomotopyEquiv_of_not_isIso_homology _ hnot_sSet, hnot_sSet, hnot_sAb⟩

lemma main_proof :
    (∃ X : SimplexCategoryᵒᵖ ⥤ Pointed.{0},
      Subsingleton (X.obj (op ⦋0⦌)).X ∧
      ∀ (A : SimplicialObject (HopfAlgCat.{0} ℤ))
        (e : ∀ n, A.obj n ≃+* T (X.obj n)),
        (∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (a : A.obj n),
          e m ((A.map f).toBialgHom a) = T.map (X.map f) (e n a)) →
        (∀ ψ : A ⟶ ZF_sHopf X,
          (∀ a : A.obj (op ⦋1⦌),
            (ψ.app (op ⦋1⦌)).toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a)) ∧
          ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map ψ) ∧
          ¬ IsIso (SSet.homologyMap (hopfToSSet.map ψ) (AddCommGrpCat.of ℤ) 1) ∧
          ¬ IsIso (HomologicalComplex.homologyMap
            ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
              (hopfToSAb.map ψ)) 1)) ∧
        (∀ φ : ZF_sHopf X ⟶ A,
          (∀ n (a : ZF (X.obj n)),
            (φ.app n).toBialgHom a = algebraMap ℤ _ (aug _ a)) ∧
          ¬ IsSimplicialHomotopyEquiv (hopfToSSet.map φ) ∧
          ¬ IsIso (SSet.homologyMap (hopfToSSet.map φ) (AddCommGrpCat.of ℤ) 1) ∧
          ¬ IsIso (HomologicalComplex.homologyMap
            ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{0}).map
              (hopfToSAb.map φ)) 1))) ∧
    (∃ (Tprim : Pointed.{0} ⥤ HopfAlgCat.{0} ℤ) (e : ∀ P, Tprim.obj P ≃+* T P),
      (∀ {P Q : Pointed.{0}} (f : P ⟶ Q) (a : Tprim.obj P),
        e Q ((Tprim.map f).toBialgHom a) = T.map f (e P a)) ∧
      (∀ (P : Pointed.{0}) (v : Fab P),
        let u := (e P).symm (TensorAlgebra.ι ℤ v)
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u ∧
        Bialgebra.counitAlgHom ℤ _ u = 0 ∧
        HopfAlgebra.antipode ℤ u = -u)) ∧
    (∀ (P : Pointed.{0}) (B : BialgCat.{0} ℤ) (e : B ≃+* T P),
      (∀ v : Fab P,
        let u := e.symm (TensorAlgebra.ι ℤ v)
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u) →
      ∀ (ψ : B ⟶ ZF_Bialg.obj P) (a : B),
        ψ.toBialgHom a = algebraMap ℤ _ (Bialgebra.counitAlgHom ℤ _ a)) ∧
    (∀ (P : Pointed.{0}) (B : BialgCat.{0} ℤ), Nonempty (B ≃+* T P) →
      ∀ (φ : ZF_Bialg.obj P ⟶ B) (a : ZF P),
        φ.toBialgHom a = algebraMap ℤ _ (aug P a)) ∧
    (∃ (Tdiag : Pointed.{0} ⥤ BialgCat.{0} ℤ) (e : ∀ P, Tdiag.obj P ≃+* T P)
      (ψ : Tdiag ⟶ ZF_Bialg),
      (∀ {P Q : Pointed.{0}} (f : P ⟶ Q) (a : Tdiag.obj P),
        e Q ((Tdiag.map f).toBialgHom a) = T.map f (e P a)) ∧
      (∀ (P : Pointed.{0}) (x : P.X),
        let u := (e P).symm (TensorAlgebra.ι ℤ (cls P x))
        Bialgebra.comulAlgHom ℤ _ u =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
            Algebra.TensorProduct.includeRight (R := ℤ) u +
            Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u *
              Algebra.TensorProduct.includeRight (R := ℤ) u ∧
        Bialgebra.counitAlgHom ℤ _ u = 0 ∧
        (ψ.app P).toBialgHom u = (MonoidAlgebra.of ℤ _ (gen P x) - 1 : ZF P)) ∧
      (∀ P : Pointed.{0}, Function.Injective (ψ.app P).toBialgHom)) ∧
    (∀ (P : Pointed.{0}) (x : P.X), x ≠ P.point →
      ∀ (H : HopfAlgCat.{0} ℤ) (e : H ≃+* T P),
        let u := e.symm (TensorAlgebra.ι ℤ (cls P x))
        ¬ (Bialgebra.comulAlgHom ℤ _ u =
            Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u +
              Algebra.TensorProduct.includeRight (R := ℤ) u +
              Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) u *
                Algebra.TensorProduct.includeRight (R := ℤ) u ∧
          Bialgebra.counitAlgHom ℤ _ u = 0)) := by
  refine ⟨⟨circle, circle_obstruction⟩, ?_, bialgHom_B_to_ZF_of_prim, ?_, ?_, no_antipode_diag⟩
  · refine ⟨TprimFunctor, fun P => RingEquiv.refl (T P), fun _ _ => rfl, fun P v => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · change comulPrim P (TensorAlgebra.ι ℤ v) =
        Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ v) +
          Algebra.TensorProduct.includeRight (R := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ v)
      simp [comulPrim]
    · exact counitPrim_ι P v
    · exact antipodePrim_ι P v
  · intro P B ⟨e⟩ φ a
    exact bialgHom_ZF_to_B P B e φ a
  · refine ⟨TdiagFunctor, fun P => RingEquiv.refl (T P), psiNatTrans, fun _ _ => rfl, ?_, ?_⟩
    · intro P x
      refine ⟨?_, ?_, ?_⟩
      · change comulDiag P (TensorAlgebra.ι ℤ (cls P x)) =
          Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ (cls P x)) +
            Algebra.TensorProduct.includeRight (R := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ (cls P x)) +
            Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ (cls P x)) *
              Algebra.TensorProduct.includeRight (R := ℤ) (A := T P) (B := T P) (TensorAlgebra.ι ℤ (cls P x))
        rw [comulDiag_cls]
        simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul]
      · exact counitPrim_ι P (cls P x)
      · exact psi_cls P x
    · intro P
      exact psi_injective P

end OMA.P_mo_230947_c3

theorem OMA.solution : type_of% @OMA.S_mo_230947_c3.main :=
  OMA.P_mo_230947_c3.main_proof
