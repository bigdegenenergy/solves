import OMAStatements.S_mo_328337_c3

/-!
Proof of `OMA.S_mo_328337_c3.main`.

The homogeneous commutator cancellation adapts the algebraic calculation from
`mo-328337-c2`, generalized to arbitrary commutative rings and arbitrary
(not necessarily central) group degrees, alongside proofs of the grading
automorphism equivalence, ungraded and integer-graded specializations, basic
derivation properties, squaring of minus-one-twisted derivations, and color Lie
bracket identities.
-/

namespace OMA.P_mo_328337_c3

open OMA.S_mo_328337_c3 Classical
open scoped DirectSum

variable {R G A : Type} [CommRing R] [Group G] [Ring A] [Algebra R A]

noncomputable def gradingEquiv (P : Grading R G A) : (⨁ g : G, P.part g) ≃ₗ[R] A :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap P.part) P.internal

lemma gradingEquiv_of (P : Grading R G A) (g : G) (y : P.part g) :
    gradingEquiv P (DirectSum.of (fun k => P.part k) g y) = (y : A) := by
  change DirectSum.coeLinearMap P.part (DirectSum.of (fun k => P.part k) g y) = (y : A)
  exact DirectSum.coeLinearMap_of P.part g y

lemma gradingEquiv_symm_mem (P : Grading R G A) {g : G} {x : A} (hx : x ∈ P.part g) :
    (gradingEquiv P).symm x = DirectSum.of (fun k => P.part k) g ⟨x, hx⟩ := by
  apply (gradingEquiv P).injective
  rw [LinearEquiv.apply_symm_apply, gradingEquiv_of]

lemma grading_induction (P : Grading R G A) {Q : A → Prop}
    (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b))
    (hpart : ∀ g x, x ∈ P.part g → Q x) : ∀ x : A, Q x := by
  intro x
  have hx : x = gradingEquiv P ((gradingEquiv P).symm x) := by simp
  rw [hx]
  refine DirectSum.induction_on ((gradingEquiv P).symm x) ?_ ?_ ?_
  · simpa using h0
  · intro g y
    rw [gradingEquiv_of]
    exact hpart g y y.2
  · intro f₁ f₂ ih₁ ih₂
    rw [map_add]
    exact hadd _ _ ih₁ ih₂

lemma one_mem_part_one (P : Grading R G A) : (1 : A) ∈ P.part 1 := by
  let e := gradingEquiv P
  let u : ⨁ g : G, P.part g := e.symm 1
  have hu_mul : ∀ g : G, g ≠ 1 → ∀ h : G, ∀ x : A, x ∈ P.part h → (u g : A) * x = 0 := by
    intro g hg h x hx
    let shift : (k : G) → P.part k →ₗ[R] (⨁ m : G, P.part m) := fun k =>
      (DirectSum.lof R G (fun m => P.part m) (k * h)).comp
        ({ toFun := fun y => ⟨(y : A) * x, P.mul_mem y.2 hx⟩
           map_add' := fun y₁ y₂ => by ext; simp [add_mul]
           map_smul' := fun r y => by ext; simp } : P.part k →ₗ[R] P.part (k * h))
    let F : (⨁ k : G, P.part k) →ₗ[R] (⨁ m : G, P.part m) :=
      DirectSum.toModule R G (⨁ m : G, P.part m) shift
    have hFof : ∀ (k : G) (y : P.part k),
        F (DirectSum.of (fun m => P.part m) k y) =
        DirectSum.of (fun m => P.part m) (k * h) ⟨(y : A) * x, P.mul_mem y.2 hx⟩ := by
      intro k y
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
      simp [shift, DirectSum.lof_eq_of]
    have hFe : ∀ v : ⨁ k : G, P.part k, e (F v) = e v * x := by
      intro v
      refine DirectSum.induction_on v ?_ ?_ ?_
      · simp
      · intro k y
        rw [hFof, gradingEquiv_of, gradingEquiv_of]
      · intro v₁ v₂ ih₁ ih₂
        simp [map_add, ih₁, ih₂, add_mul]
    have hFu : F u = DirectSum.of (fun m => P.part m) h ⟨x, hx⟩ := by
      apply e.injective
      rw [hFe, gradingEquiv_of]
      have heu : e u = 1 := e.apply_symm_apply 1
      rw [heu, one_mul]
    have hcoord : ∀ v : ⨁ k : G, P.part k, ((F v) (g * h) : A) = (v g : A) * x := by
      intro v
      refine DirectSum.induction_on v ?_ ?_ ?_
      · simp
      · intro k y
        rw [hFof]
        by_cases hkg : k = g
        · subst hkg
          simp
        · have hne : g * h ≠ k * h := fun hc => hkg (mul_right_cancel hc).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hne, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkg)]
          simp
      · intro v₁ v₂ ih₁ ih₂
        simp [map_add, ih₁, ih₂, add_mul]
    have hgh : g * h ≠ h := by
      intro hc
      apply hg
      have hc' : g * h = 1 * h := by simpa using hc
      exact mul_right_cancel hc'
    have hzero : ((F u) (g * h) : A) = 0 := by
      rw [hFu, DirectSum.of_eq_of_ne _ _ _ hgh]
      simp
    rw [hcoord u] at hzero
    exact hzero
  have hu_zero : ∀ g : G, g ≠ 1 → (u g : A) = 0 := by
    intro g hg
    have hall : ∀ y : A, (u g : A) * y = 0 :=
      grading_induction P (by simp) (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])
        (fun h x hx => hu_mul g hg h x hx)
    simpa using hall 1
  have hu_eq : u = DirectSum.of (fun k => P.part k) 1 (u 1) := by
    ext g
    by_cases hg : g = 1
    · subst hg
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hg]
      simpa using hu_zero g hg
  have h1 : (1 : A) = (u 1 : A) := by
    calc
      (1 : A) = e u := (e.apply_symm_apply 1).symm
      _ = e (DirectSum.of (fun k => P.part k) 1 (u 1)) := by rw [← hu_eq]
      _ = (u 1 : A) := gradingEquiv_of P 1 (u 1)
  rw [h1]
  exact (u 1).2

def invChar (χ : G →* R) : G →* R where
  toFun g := χ g⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_inv_rev, mul_comm]

noncomputable def gradingLinear (P : Grading R G A) (χ : G →* R) : A →ₗ[R] A :=
  (DirectSum.toModule R G A (fun g => χ g • (P.part g).subtype)).comp
    (gradingEquiv P).symm.toLinearMap

lemma gradingLinear_apply_mem (P : Grading R G A) (χ : G →* R)
    {g : G} {x : A} (hx : x ∈ P.part g) :
    gradingLinear P χ x = χ g • x := by
  rw [gradingLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    gradingEquiv_symm_mem P hx, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  simp

lemma gradingLinear_comp_inv (P : Grading R G A) (χ : G →* R) :
    ∀ x : A, gradingLinear P χ (gradingLinear P (invChar χ) x) = x := by
  refine grading_induction P (by simp)
    (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro g y hy
  rw [gradingLinear_apply_mem P (invChar χ) hy]
  have hmem : invChar χ g • y ∈ P.part g := Submodule.smul_mem _ _ hy
  rw [gradingLinear_apply_mem P χ hmem, smul_smul]
  change (χ g * χ g⁻¹) • y = y
  rw [← map_mul, mul_inv_cancel, map_one, one_smul]

lemma gradingLinear_inv_comp (P : Grading R G A) (χ : G →* R) :
    ∀ x : A, gradingLinear P (invChar χ) (gradingLinear P χ x) = x := by
  refine grading_induction P (by simp)
    (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro g y hy
  rw [gradingLinear_apply_mem P χ hy]
  have hmem : χ g • y ∈ P.part g := Submodule.smul_mem _ _ hy
  rw [gradingLinear_apply_mem P (invChar χ) hmem, smul_smul]
  change (χ g⁻¹ * χ g) • y = y
  rw [← map_mul, inv_mul_cancel, map_one, one_smul]

lemma gradingLinear_mul (P : Grading R G A) (χ : G →* R) :
    ∀ x y : A, gradingLinear P χ (x * y) = gradingLinear P χ x * gradingLinear P χ y := by
  refine grading_induction P (fun y => by simp)
    (fun a b ha hb y => by simp [add_mul, map_add, ha y, hb y]) ?_
  intro g a ha
  refine grading_induction P (by simp)
    (fun b c hb hc => by simp [mul_add, map_add, hb, hc]) ?_
  intro h b hb
  rw [gradingLinear_apply_mem P χ (P.mul_mem ha hb),
    gradingLinear_apply_mem P χ ha,
    gradingLinear_apply_mem P χ hb,
    map_mul, smul_mul_smul_comm]

lemma gradingLinear_one (P : Grading R G A) (χ : G →* R) :
    gradingLinear P χ 1 = 1 := by
  rw [gradingLinear_apply_mem P χ (one_mem_part_one P), map_one, one_smul]

noncomputable def gradingAut (P : Grading R G A) (χ : G →* R) : A ≃ₐ[R] A where
  toFun := gradingLinear P χ
  invFun := gradingLinear P (invChar χ)
  left_inv := gradingLinear_inv_comp P χ
  right_inv := gradingLinear_comp_inv P χ
  map_mul' := gradingLinear_mul P χ
  map_add' := map_add (gradingLinear P χ)
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, gradingLinear_one]

lemma gradingAut_apply_mem (P : Grading R G A) (χ : G →* R)
    {g : G} {x : A} (hx : x ∈ P.part g) :
    gradingAut P χ x = χ g • x :=
  gradingLinear_apply_mem P χ hx

lemma gradingAut_unique (P : Grading R G A) (χ : G →* R)
    (σ : A ≃ₐ[R] A) (hσ : ∀ g x, x ∈ P.part g → σ x = χ g • x) :
    σ = gradingAut P χ := by
  ext x
  revert x
  refine grading_induction P (by simp)
    (fun a b ha hb => by simp [map_add, ha, hb]) ?_
  intro g a ha
  rw [hσ g a ha, gradingAut_apply_mem P χ ha]

lemma isGradedDerivation_iff_sigma (P : Grading R G A) (χ : G →* R)
    (σ : A ≃ₐ[R] A) (hσ : ∀ g x, x ∈ P.part g → σ x = χ g • x)
    (D : A →ₗ[R] A) :
    IsGradedDerivation P χ D ↔ ∀ x y : A, D (x * y) = D x * y + σ x * D y := by
  constructor
  · intro hD x y
    revert x
    refine grading_induction P (by simp)
      (fun a b ha hb => by
        rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul]
        abel) ?_
    intro g a ha
    rw [hD g a ha y, hσ g a ha, smul_mul_assoc]
  · intro hD g x hx y
    rw [hD x y, hσ g x hx, smul_mul_assoc]

lemma twistedInner_isGradedDerivation (P : Grading R G A) (χ : G →* R)
    (σ : A ≃ₐ[R] A) (hσ : ∀ g x, x ∈ P.part g → σ x = χ g • x) (a : A) :
    ∃ D : A →ₗ[R] A, (∀ x : A, D x = a * x - σ x * a) ∧ IsGradedDerivation P χ D := by
  let D : A →ₗ[R] A :=
    { toFun := fun x => a * x - σ x * a
      map_add' := fun x y => by
        simp only [mul_add, map_add, add_mul]
        abel
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, mul_smul_comm, map_smul, smul_mul_assoc, smul_sub] }
  refine ⟨D, fun _ => rfl, (isGradedDerivation_iff_sigma P χ σ hσ D).2 ?_⟩
  intro x y
  change a * (x * y) - σ (x * y) * a = (a * x - σ x * a) * y + σ x * (a * y - σ y * a)
  rw [map_mul]
  noncomm_ring

lemma isGradedDerivation_one_iff (P : Grading R G A) (D : A →ₗ[R] A) :
    IsGradedDerivation P 1 D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y := by
  have hrefl : ∀ g x, x ∈ P.part g → (AlgEquiv.refl : A ≃ₐ[R] A) x = (1 : G →* R) g • x := by
    intro g x _
    simp
  simpa using isGradedDerivation_iff_sigma P 1 AlgEquiv.refl hrefl D

lemma trivialGrading_exists (R A : Type) [CommRing R] [Ring A] [Algebra R A] :
    ∃ P : Grading R Unit A,
      (∀ x : A, x ∈ P.part ()) ∧
      ∀ D : A →ₗ[R] A,
        IsGradedDerivation P 1 D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y := by
  let part : Unit → Submodule R A := fun _ => ⊤
  have hcoe : ∀ f : (⨁ u : Unit, part u), DirectSum.coeAddMonoidHom part f = (f () : A) := by
    intro f
    refine DirectSum.induction_on f ?_ ?_ ?_
    · simp
    · intro u y
      cases u
      simp
    · intro f₁ f₂ ih₁ ih₂
      simp [map_add, ih₁, ih₂]
  have hint : DirectSum.IsInternal part := by
    constructor
    · intro f₁ f₂ h
      ext u
      cases u
      have h' : (f₁ () : A) = (f₂ () : A) := by
        rw [← hcoe f₁, ← hcoe f₂]
        exact h
      exact h'
    · intro x
      refine ⟨DirectSum.of (fun u => part u) () ⟨x, trivial⟩, ?_⟩
      simp
  let P : Grading R Unit A :=
    { part := part
      internal := by convert hint
      mul_mem := fun _ _ => trivial }
  refine ⟨P, fun _ => trivial, fun D => isGradedDerivation_one_iff P D⟩

lemma int_unit_neg_one_zpow (n : ℤ) :
    (((-1 : Rˣ) ^ n : Rˣ) : R) = if Even n then 1 else -1 := by
  by_cases h : Even n
  · obtain ⟨k, rfl⟩ := h
    have h2 : (-1 : Rˣ) ^ (k + k) = 1 := by
      rw [← two_mul, zpow_mul]
      have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by
        ext
        simp [sq]
      rw [hsq, one_zpow]
    simp [h2, Even.add_self]
  · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp h
    have h2 : (-1 : Rˣ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add, zpow_mul, zpow_one]
      have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by
        ext
        simp [sq]
      rw [hsq, one_zpow, one_mul]
    simp [h, h2]

lemma isGradedDerivation_pow (P : Grading R G A) (χ : G →* R) (D : A →ₗ[R] A)
    (hD : IsGradedDerivation P χ D) (hD1 : D 1 = 0)
    {g : G} {x : A} (hx : x ∈ P.part g) :
    ∀ n : ℕ,
      D (x ^ n) = ∑ k ∈ Finset.range n, (χ g ^ k) • (x ^ k * D x * x ^ (n - 1 - k)) := by
  intro n
  induction n with
  | zero =>
    simp [hD1]
  | succ n ih =>
    rw [pow_succ', hD g x hx (x ^ n), ih, Finset.mul_sum, Finset.smul_sum,
      Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [mul_smul_comm, smul_smul, ← pow_succ', ← mul_assoc, ← mul_assoc, ← pow_succ']
      have hsub : n - 1 - k = n + 1 - 1 - (k + 1) := by omega
      rw [hsub]
    · simp

lemma general_commutator (P : Grading R G A) (χ ψ : G →* R)
    (σ_χ σ_ψ : A ≃ₐ[R] A)
    (hσχ : ∀ g x, x ∈ P.part g → σ_χ x = χ g • x)
    (hσψ : ∀ g x, x ∈ P.part g → σ_ψ x = ψ g • x)
    (D E : A →ₗ[R] A) (c : R)
    (hD : IsGradedDerivation P χ D) (hE : IsGradedDerivation P ψ E)
    (hEcomm : ∀ x : A, σ_χ (E x) = c • E (σ_χ x))
    (hDcomm : ∀ x : A, D (σ_ψ x) = c • σ_ψ (D x)) :
    IsGradedDerivation P (χ * ψ) (D.comp E - c • E.comp D) := by
  have hDσ := (isGradedDerivation_iff_sigma P χ σ_χ hσχ D).1 hD
  have hEσ := (isGradedDerivation_iff_sigma P ψ σ_ψ hσψ E).1 hE
  intro g x hx y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, MonoidHom.mul_apply]
  rw [hEσ x y, map_add, hDσ (E x) y, hDσ (σ_ψ x) (E y)]
  rw [hDσ x y, map_add, hEσ (D x) y, hEσ (σ_χ x) (D y)]
  rw [hEcomm x, hDcomm x]
  have h1 : σ_χ (σ_ψ x) = (χ g * ψ g) • x := by
    rw [hσψ g x hx, map_smul, hσχ g x hx, smul_smul, mul_comm]
  have h2 : σ_ψ (σ_χ x) = (χ g * ψ g) • x := by
    rw [hσχ g x hx, map_smul, hσψ g x hx, smul_smul, mul_comm]
  rw [h1, h2]
  simp only [smul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub]
  module

lemma homogeneous_commutator (P : Grading R G A) (t u : G) (χ ψ : G →* R)
    (D E : A →ₗ[R] A)
    (hD : IsGradedDerivation P χ D) (hE : IsGradedDerivation P ψ E)
    (ht : IsHomogeneous P t D) (hu : IsHomogeneous P u E)
    (hc : χ u * ψ t = 1) :
    IsGradedDerivation P (χ * ψ) (D.comp E - χ u • E.comp D) ∧
    (t * u = u * t → IsHomogeneous P (t * u) (D.comp E - χ u • E.comp D)) := by
  constructor
  · intro g x hx y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, MonoidHom.mul_apply]
    rw [hE g x hx, map_add, map_smul, hD _ _ (hu g x hx), hD g x hx,
      hD g x hx, map_add, map_smul, hE _ _ (ht g x hx), hE g x hx]
    have hcancel : χ u * (ψ t * ψ g) = ψ g := by rw [← mul_assoc, hc, one_mul]
    simp only [map_mul, smul_add, smul_smul, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub, hcancel]
    module
  · intro htu g x hx
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    apply Submodule.sub_mem
    · rw [mul_assoc]
      exact ht _ _ (hu g x hx)
    · apply Submodule.smul_mem
      rw [htu, mul_assoc]
      exact hu _ _ (ht g x hx)

lemma square_minus_one_derivation (P : Grading R G A) (t : G) (χ : G →* R)
    (D : A →ₗ[R] A)
    (hD : IsGradedDerivation P χ D) (ht : IsHomogeneous P t D) (hχt : χ t = -1) :
    IsGradedDerivation P (χ * χ) (D.comp D) ∧ IsHomogeneous P (t * t) (D.comp D) := by
  constructor
  · intro g x hx y
    simp only [LinearMap.comp_apply, MonoidHom.mul_apply]
    rw [hD g x hx y, map_add, map_smul, hD _ _ (ht g x hx) y, hD g x hx (D y)]
    rw [map_mul, hχt, neg_one_mul, neg_smul, smul_add, smul_smul]
    abel
  · intro g x hx
    simp only [LinearMap.comp_apply]
    rw [mul_assoc]
    exact ht _ _ (ht g x hx)

lemma colorBracket_identities (ε : G →* (G →* R)) (hε : ∀ g h : G, ε g h * ε h g = 1) :
    (∀ (t u : G) (D E : A →ₗ[R] A),
      colorBracket ε u t E D = -(ε u t) • colorBracket ε t u D E) ∧
    (∀ (t u v : G) (D E F : A →ₗ[R] A),
      ε v t • colorBracket ε t (u * v) D (colorBracket ε u v E F) +
      ε t u • colorBracket ε u (v * t) E (colorBracket ε v t F D) +
      ε u v • colorBracket ε v (t * u) F (colorBracket ε t u D E) = 0) := by
  constructor
  · intro t u D E
    ext x
    simp only [colorBracket, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, smul_sub, smul_smul, neg_smul]
    rw [neg_mul, hε u t, neg_one_smul, sub_neg_eq_add]
    abel
  · intro t u v D E F
    ext x
    simp only [colorBracket, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, map_sub, map_smul, smul_sub,
      smul_smul, map_mul]
    have hvt : ε v t * (ε t u * ε t v) = ε t u := by
      calc
        ε v t * (ε t u * ε t v) = ε t u * (ε v t * ε t v) := by ring
        _ = ε t u := by rw [hε v t, mul_one]
    have htu : ε t u * (ε u v * ε u t) = ε u v := by
      calc
        ε t u * (ε u v * ε u t) = ε u v * (ε t u * ε u t) := by ring
        _ = ε u v := by rw [hε t u, mul_one]
    have huv : ε u v * (ε v t * ε v u) = ε v t := by
      calc
        ε u v * (ε v t * ε v u) = ε v t * (ε u v * ε v u) := by ring
        _ = ε v t := by rw [hε u v, mul_one]
    have h12 : ε v t * ε u v = ε u v * ε v t := mul_comm _ _
    have h23 : ε t u * ε v t = ε v t * ε t u := mul_comm _ _
    have h31 : ε u v * ε t u = ε t u * ε u v := mul_comm _ _
    rw [hvt, htu, huv, h12, h23, h31]
    module

end OMA.P_mo_328337_c3

theorem OMA.solution : type_of% @OMA.S_mo_328337_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R G A _ _ _ _ P χ
    refine ⟨OMA.P_mo_328337_c3.one_mem_part_one P, ?_, ?_⟩
    · refine ⟨OMA.P_mo_328337_c3.gradingAut P χ,
        fun g x hx => OMA.P_mo_328337_c3.gradingAut_apply_mem P χ hx,
        fun σ hσ => OMA.P_mo_328337_c3.gradingAut_unique P χ σ hσ⟩
    · intro σ hσ
      exact ⟨fun D => OMA.P_mo_328337_c3.isGradedDerivation_iff_sigma P χ σ hσ D,
        fun a => OMA.P_mo_328337_c3.twistedInner_isGradedDerivation P χ σ hσ a⟩
  · intro R G A _ _ _ _ P D
    exact OMA.P_mo_328337_c3.isGradedDerivation_one_iff P D
  · intro R A _ _ _
    exact OMA.P_mo_328337_c3.trivialGrading_exists R A
  · intro R A _ _ _ P D
    constructor
    · intro hD n x hx y
      simpa [OMA.S_mo_328337_c3.parityChar] using hD (.ofAdd n) x hx y
    · intro hD g x hx y
      simpa [OMA.S_mo_328337_c3.parityChar] using hD g.toAdd x hx y
  · intro R _ n
    exact OMA.P_mo_328337_c3.int_unit_neg_one_zpow n
  · intro R G A _ _ _ _ P χ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g x _ y
      simp
    · intro D E hD hE g x hx y
      simp only [LinearMap.add_apply, add_mul, mul_add, smul_add]
      rw [hD g x hx y, hE g x hx y]
      abel
    · intro r D hD g x hx y
      simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
      rw [hD g x hx y, smul_add, smul_comm]
    · intro D hD
      have hD1 : D 1 = 0 := by
        have h := hD 1 1 (OMA.P_mo_328337_c3.one_mem_part_one P) 1
        simp only [mul_one, one_mul, map_one, one_smul] at h
        have h' : D 1 + 0 = D 1 + D 1 := by simpa using h
        exact (add_left_cancel h').symm
      refine ⟨hD1, ?_, ?_, ?_⟩
      · intro r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
      · intro x y hx hy
        have hσ := (OMA.P_mo_328337_c3.isGradedDerivation_iff_sigma P χ
          (OMA.P_mo_328337_c3.gradingAut P χ)
          (fun g a ha => OMA.P_mo_328337_c3.gradingAut_apply_mem P χ ha) D).1 hD x y
        rw [hσ, hx, hy, zero_mul, mul_zero, add_zero]
      · intro g x hx n
        exact OMA.P_mo_328337_c3.isGradedDerivation_pow P χ D hD hD1 hx n
  · intro R G A _ _ _ _ P χ ψ σ_χ σ_ψ D E c hσχ hσψ hD hE hEcomm hDcomm
    exact OMA.P_mo_328337_c3.general_commutator P χ ψ σ_χ σ_ψ hσχ hσψ D E c hD hE hEcomm hDcomm
  · intro R G A _ _ _ _ P t u χ ψ D E hD hE ht hu hc
    exact OMA.P_mo_328337_c3.homogeneous_commutator P t u χ ψ D E hD hE ht hu hc
  · intro R G A _ _ _ _ P t χ D hD ht hχt
    exact OMA.P_mo_328337_c3.square_minus_one_derivation P t χ D hD ht hχt
  · intro R G A _ _ _ _ ε hε
    exact OMA.P_mo_328337_c3.colorBracket_identities ε hε
